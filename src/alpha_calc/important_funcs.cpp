#include "important_funcs.hpp"
#include "impartial_term_algebra.hpp"
#include "constants.hpp"
#include "ring_buffer_queue.hpp"
#include "calculation_logger.hpp"
#include "calc_trace.hpp"
#include "../number_theory/nt_funcs.hpp"
#include "../misc.hpp"
#include "../safeguard.hpp"
#include "../kummer_lift/kummer_lift.hpp"

#include <cstdint>
#include <cstdlib>
#include <string>
#include <vector>
#include <utility>
#include <set>
#include <map>
#include <algorithm>
#include <thread>
#include <mutex>
#include <atomic>
#include <iostream>
#include <boost/multiprecision/cpp_int.hpp>

using std::vector;
using std::set;
using std::map;
using std::sort;
using std::unique;
using std::string;
using std::to_string;
using uint256_t = boost::multiprecision::checked_uint256_t; // throws instead of wrapping (issue #20)
using boost::multiprecision::msb;
using namespace nt_funcs;

uint32_t MAX_TERM_COUNT = 1000000;
uint64_t MAX_MEMORY_BYTES = 0;

//TODO check when calculations failed and report so appropriately
// only succesful calculations will return a pair with first component =0, otherwise term_count which caused problems

namespace important_funcs {
    namespace {
        // "{a, b, c}" — the shape every "components = {...}"/"Q-Set = {...}" message here uses.
        string to_braced_string(const vector<uint16_t>& v) {
            if (v.empty()) return "{}";
            string s = "{" + to_string(v[0]);
            for (size_t i = 1; i < v.size(); i++) s += ", " + to_string(v[i]);
            return s + "}";
        }

        map<uint16_t, vector<uint16_t>> q_set_cache{};
        // every excess for primes p <= 709 is at most 4
        map<uint16_t, uint8_t> excess_cache{};
        std::mutex q_set_cache_mutex;
        std::mutex excess_cache_mutex;

        map<uint16_t, uint32_t> degree_kappa_cache{};
        std::mutex degree_kappa_cache_mutex;

        void cache_q_set(uint16_t p, vector<uint16_t> q_set_p) {
            std::lock_guard<std::mutex> lock(q_set_cache_mutex);
            if (q_set_cache.find(p) == q_set_cache.end()) {
                q_set_cache[p] = q_set_p;
                record_values::cache_q_set(p, q_set_p);
            }
        };

        void cache_excess(uint16_t p, uint8_t excess_p) {
            std::lock_guard<std::mutex> lock(excess_cache_mutex);
            if (excess_cache.find(p) == excess_cache.end()) {
                // new excess found!
                excess_cache[p] = excess_p;
                record_values::cache_excess(p, excess_p);
            }
        };

        void cache_degree_kappa(uint16_t h, uint32_t degree_kappa_h) {
            std::lock_guard<std::mutex> lock(degree_kappa_cache_mutex);
            if (degree_kappa_cache.find(h) == degree_kappa_cache.end()) {
                degree_kappa_cache[h] = degree_kappa_h;
                record_values::cache_degree_kappa(h, degree_kappa_h);
            }
        }

        std::pair<uint32_t, uint256_t> finite_summand(uint16_t p, uint16_t excess) {
            calc_trace::scope trace(p);
            const string what = "finite_summand(" + to_string(p) + ")";
            calc_trace::log_entering(what, "q_set(" + to_string(p) + ")");
            const auto q_set_r = q_set(p);
            if (q_set_r.first != 0) {
                calc_trace::log_propagated_failure(what, "q_set(" + to_string(p) + ")");
                return {q_set_r.first, 0};
            }
            const vector<uint16_t> q_set1 = q_set_r.second;
            uint256_t base_finite_summand = 0;
            if (!q_set1.empty() && (q_set1[0] & 1) == 0) {
                if (q_set1[0] >= 512) {
                    safeguard::fail(what + ": finite summand 2^" + to_string(q_set1[0] >> 1) + " wouldn't fit in uint256_t");
                }
                base_finite_summand = ((uint256_t)1) << (q_set1[0] >> 1);
            }
            // checked_uint256_t throws on overflow; stop here rather than let a caller such as the
            // Kummer lift (which falls back on any exception) swallow it
            try {
                return {0, base_finite_summand + (uint256_t)excess};
            } catch (const std::exception& e) {
                safeguard::fail(what + ": finite summand + excess " + to_string(excess) + " overflows uint256_t (" + e.what() + ")");
            }
        }

        std::pair<uint32_t, vector<uint16_t>> finite_components(uint16_t p, uint16_t excess) {
            calc_trace::scope trace(p);
            const string what = "finite_components(" + to_string(p) + ")";
            calc_trace::log_entering(what, "finite_summand(" + to_string(p) + ")");
            const auto finite_summand_r = finite_summand(p, excess);
            if (finite_summand_r.first != 0) {
                calc_trace::log_propagated_failure(what, "finite_summand(" + to_string(p) + ")");
                return {finite_summand_r.first, {}};
            }
            const uint256_t finite_summand1 = finite_summand_r.second;
            if (finite_summand1 <= 1) {
                return {0, {}};
            } else {
                vector<uint16_t> result;
                for (uint8_t k = 0; k <= msb(msb(finite_summand1)); k++) result.push_back(((uint16_t)1) << (k + 1)); // k <= 7 because we chose `uint256_t`
                return {0, result};
            }
        }

        std::pair<uint32_t, set<uint16_t>> primitive_components(uint16_t q) {
            calc_trace::scope trace(q);
            const string what = "primitive_components(" + to_string(q) + ")";
            const uint16_t p = prime_pow(q).first;
            set<uint16_t> components;
            uint16_t pn = 1;
            while (pn < q) {
                pn *= p;
                components.insert(pn);
            }

            calc_trace::log_entering(what, "q_set(" + to_string(p) + ")");
            const auto q_set_r = q_set(p);
            if (q_set_r.first != 0) {
                calc_trace::log_propagated_failure(what, "q_set(" + to_string(p) + ")");
                return {q_set_r.first, {}};
            }
            for (const uint16_t q1 : q_set_r.second) {
                const auto prqr = primitive_components(q1);
                if (prqr.first != 0) {
                    calc_trace::log_propagated_failure(what, "primitive_components(" + to_string(q1) + ")");
                    return {prqr.first, {}};
                }
                for (const uint16_t q2 : prqr.second) {
                    components.insert(q2);
                }
            }
            calc_trace::log_entering(what, "excess(" + to_string(p) + ")");
            const excess_return ex = excess(p);
            if (ex.failed) {
                calc_trace::log_propagated_failure(what, "excess(" + to_string(p) + ")");
                return {ex.term_count, {}};
            }
            const uint16_t exr = ex.result;
            const auto fin_comps_r = finite_components(p, exr);
            if (fin_comps_r.first != 0) {
                calc_trace::log_propagated_failure(what, "finite_components(" + to_string(p) + ")");
                return {fin_comps_r.first, {}};
            }
            const vector<uint16_t> fin_comps = fin_comps_r.second;
            components.insert(fin_comps.begin(), fin_comps.end());
            return {0, components};
        }

        // ---- Skipping degree() in kappa_set (see lean/TransfiniteNim/KappaDegree.lean) ----------
        //
        // kappa_set(h) only needs to know whether q | deg(kappa(g)), q = l0^e. That depends only on
        // v_l0(deg kappa(g)), which can usually be read off without computing deg kappa(g):
        //  - deg(kappa_q) = q * deg(alpha_l) for odd q = l^n (Lean `deg_kappa_eq`; hypotheses:
        //    kappa_q^q = alpha_l, which is how impartial_term_algebra builds its kappa table, and
        //    alpha_l not an l-th power in GF(2^T) with l | 2^T - 1, which excess(l) verified);
        //  - v_l0(deg(a + b + ...)) = max of the terms' valuations, even when several terms
        //    attain it: the sums here (kappa(g) = kappa_q1 + kappa_q2 + ..., alpha_p = F + kappa_q1
        //    + ..., ascending primes) are built by Kummer steps of the algebra's monomial basis, so
        //    deg(z + y) = lcm(deg z, deg y) (Lean KummerSum.lean, `deg_add_kummer`). Lean proves
        //    these sums are Kummer steps (TermAlgebra.lean, `towerSteps_kappaSet`,
        //    `towerSteps_alpha`, `combine2_sound_kappaH`, `combine2_sound_alpha`), and that
        //    impartial_term_algebra's term basis is a basis of GF(2^T) (`termBasis`). Set
        //    NIM_STRICT_TIES=1 to only trust a unique maximum (Lean
        //    `factorization_deg_sum_of_unique_max`);
        //  - a finite nimber F >= 2 has degree 2^j, j minimal with F < 2^(2^j) (Lean
        //    `deg_finite_summand`, from Conway's fact that the nimbers below 2^(2^j) form the
        //    field GF(2^(2^j)), proved as `FiniteNimber.isField_two_two_pow`).
        // Every value computed below is an upper bound on the true valuation; `exact` records
        // whether it is also equal to it.
        // The bookkeeping (combine_deg_vals, kappa_q_deg_val, valuation, the j loop and both
        // decisions in kappa_set) is proved sound in lean/TransfiniteNim/DegreeShortcut.lean, and
        // the tie rule in KummerSum.lean (`combine2_sound`).
        struct deg_val {
            bool ok;     // false: something needed failed or a hypothesis didn't hold -> fall back
            uint32_t v;  // upper bound on v_l0(deg)
            bool exact;  // v is the exact valuation
        };

        uint32_t valuation(uint64_t n, uint16_t l) {
            uint32_t v = 0;
            while (n != 0 && n % l == 0) { n /= l; v++; }
            return v;
        }

        bool strict_ties() {
            static const bool strict = (std::getenv("NIM_STRICT_TIES") != nullptr);
            return strict;
        }

        deg_val combine_deg_vals(const vector<deg_val>& parts) {
            deg_val r{true, 0, true};
            uint32_t at_max = 0;
            bool max_exact = true;
            for (const auto& x : parts) {
                if (!x.ok) return {false, 0, false};
                if (x.v > r.v) { r.v = x.v; at_max = 1; max_exact = x.exact; }
                else if (x.v == r.v) { at_max++; max_exact = max_exact && x.exact; }
            }
            // valuation 0 is a lower bound too, so an upper bound of 0 is always exact
            r.exact = (r.v == 0) || ((at_max == 1 || !strict_ties()) && max_exact);
            return r;
        }

        deg_val kappa_q_deg_val(uint16_t q, uint16_t l0);

        // v_l0(deg alpha_p), assembled the same way excess(p) assembles alpha_p:
        // finite summand + sum of kappa_q over the odd q in Q(p).
        deg_val alpha_deg_val(uint16_t p, uint16_t l0) {
            if (p == 2) return {true, 0, true}; // alpha_2 = 1
            const auto q_set_r = q_set(p);
            if (q_set_r.first != 0) return {false, 0, false};
            const excess_return ex = excess(p);
            if (ex.failed) return {false, 0, false};

            // Hypothesis of `deg_kappa_eq`: p | 2^T - 1 for the field GF(2^T) excess(p) tested
            // in (otherwise excess() accepted its candidate via the "div_2_pow_min_1 failed"
            // branch, which certifies nothing).
            vector<uint16_t> components{};
            for (const auto q : q_set_r.second) {
                const auto prqr = primitive_components(q);
                if (prqr.first != 0) return {false, 0, false};
                components.insert(components.end(), prqr.second.begin(), prqr.second.end());
            }
            const auto fin_comps_r = finite_components(p, ex.result);
            if (fin_comps_r.first != 0) return {false, 0, false};
            components.insert(components.end(), fin_comps_r.second.begin(), fin_comps_r.second.end());
            const uint32_t T = term_count_calc(components);
            if (T == TERM_COUNT_SATURATED || !div_2_pow_min_1(p, T)) return {false, 0, false};

            const auto fin_r = finite_summand(p, ex.result);
            if (fin_r.first != 0) return {false, 0, false};
            uint32_t j = 0; // deg(finite summand) = 2^j
            if (fin_r.second > 1) {
                const unsigned top = msb(fin_r.second);
                while (((uint32_t)1 << j) <= top) j++;
            }
            vector<deg_val> parts{{true, l0 == 2 ? j : 0, true}};
            for (const auto q : q_set_r.second) {
                if ((q & 1) != 0) parts.push_back(kappa_q_deg_val(q, l0));
            }
            return combine_deg_vals(parts);
        }

        // v_l0(deg kappa_q) for odd q = l^n: v_l0(q) + v_l0(deg alpha_l).
        deg_val kappa_q_deg_val(uint16_t q, uint16_t l0) {
            if ((q & 1) == 0) return {false, 0, false}; // deg_kappa_eq needs l odd
            deg_val a = alpha_deg_val(prime_pow(q).first, l0);
            if (!a.ok) return a;
            a.v += valuation(q, l0);
            return a;
        }

        // Whether `what`'s algebra with these components is over MAX_TERM_COUNT (term_count above
        // it: roughly more than 100 days of computing time at the time of writing) or over
        // MAX_MEMORY_BYTES. Logs the failure if so.
        bool algebra_over_limits(const string& what, const vector<uint16_t>& components, uint32_t term_count) {
            // TERM_COUNT_SATURATED: the true term_count doesn't fit in 32 bits, so the algebra can't
            // be built whatever MAX_TERM_COUNT says (even when that is UINT32_MAX itself)
            if (term_count > MAX_TERM_COUNT || term_count == TERM_COUNT_SATURATED) {
                calc_trace::log_own_limit_failure(what, term_count, MAX_TERM_COUNT);
                return true;
            }
            if (MAX_MEMORY_BYTES != 0) {
                const uint64_t bytes = algebra_memory_estimate(components);
                if (bytes > MAX_MEMORY_BYTES) {
                    calc_trace::log_memory_limit_failure(what, bytes, MAX_MEMORY_BYTES);
                    return true;
                }
            }
            return false;
        }

        bool degree_shortcut_enabled() {
            static const bool enabled = (std::getenv("NIM_NO_DEGREE_SHORTCUT") == nullptr);
            return enabled;
        }

        std::pair<uint32_t, vector<uint16_t>> kappa_set(uint16_t h) {
            const uint16_t q = max_pow_min_prime_div(h).second;
            if (h == q) return {0, {h}};

            calc_trace::scope trace(h);
            const string what = "kappa_set(" + to_string(h) + ")";
            const uint16_t g = h/q;
            calc_trace::log_entering(what, "kappa_set(" + to_string(g) + ")");
            const auto kappag_set_r = kappa_set(g);
            if (kappag_set_r.first != 0) {
                calc_trace::log_propagated_failure(what, "kappa_set(" + to_string(g) + ")");
                return {kappag_set_r.first, {}};
            }
            vector<uint16_t> kappag_set(kappag_set_r.second);

            // degree being the smallest degree of a field extension of {0,1} containing kappa(g)
            uint32_t degree = 0;
            {
                std::lock_guard<std::mutex> lock(degree_kappa_cache_mutex);
                if (degree_kappa_cache.find(g) != degree_kappa_cache.end()) {
                    degree = degree_kappa_cache[g];
                }
            }
            if (degree == 0 && degree_shortcut_enabled()) {
                const auto l0e = prime_pow(q); // q = l0^e
                vector<deg_val> parts;
                for (const auto q1 : kappag_set) parts.push_back(kappa_q_deg_val(q1, l0e.first));
                const deg_val d = combine_deg_vals(parts);
                const string vs = "v_" + to_string(l0e.first) + "(degree of kappa(" + to_string(g) + "))";
                if (d.ok && d.v < l0e.second) {
                    calc_trace::log(what + ": " + vs + " <= " + to_string(d.v) + " < " + to_string(l0e.second)
                        + ", so " + to_string(q) + " is in the set (degree() skipped)");
                    kappag_set.insert(kappag_set.begin(), q);
                    return {0, kappag_set};
                } else if (d.ok && d.exact) {
                    calc_trace::log(what + ": " + vs + " = " + to_string(d.v) + " >= " + to_string(l0e.second)
                        + ", so " + to_string(q) + " is not in the set (degree() skipped)");
                    return {0, kappag_set};
                }
                calc_trace::log(what + ": " + vs + " not determined without degree() ("
                    + (d.ok ? "tie at the maximum" : "a needed value or hypothesis is missing") + ")");
            }
            if (degree != 0) {
                calc_trace::log_cached("degree of kappa(" + to_string(g) + ")", to_string(degree));
            } else { // not found in cache
                calc_trace::log(what + ": computing the degree of kappa(" + to_string(g) + ")");
                vector<uint16_t> components{};
                for (const auto q1 : kappag_set) {
                    const auto prqr = primitive_components(q1);
                    if (prqr.first != 0) {
                        calc_trace::log_propagated_failure(what, "primitive_components(" + to_string(q1) + ")");
                        return {prqr.first, {}};
                    }
                    for (const auto n : prqr.second) {
                        components.push_back(n);
                    }
                }
                sort(components.begin(), components.end(), [](uint16_t a, uint16_t b)
                                            {
                                                return prime_pow(a) < prime_pow(b);
                                            });
                components.erase(unique(components.begin(), components.end()), components.end());

                calc_trace::log(what + ": constructing algebra (components = " + to_braced_string(components) + ")");

                // Check if the algebra won't be too big
                const uint32_t term_count_check = term_count_calc(components);
                if (algebra_over_limits(what, components, term_count_check)) return {term_count_check, {}};

                // Shared resources
                ring_buffer_calculation_queue log_queue;
                std::atomic<bool> calculation_done{false};

                // Create objects
                impartial_term_algebra algebra(log_queue, calculation_done, components);
                calculation_logger logger(log_queue, calculation_done, logs_dir + "/calculation.log");

                calc_trace::log(what + ": field has exponent " + to_string(algebra.get_term_count()));
                term_array kappag_in_algebra(algebra.get_term_count());
                for (const auto r : kappag_set) {
                    kappag_in_algebra.set(algebra.get_basis()[find(algebra.get_q_components().begin(),
                        algebra.get_q_components().end(), r) - algebra.get_q_components().begin()]);
                }

                if (algebra.get_term_count() < ((uint32_t)1 << 14)) {
                    degree = algebra.degree(kappag_in_algebra);
                } else {
                    calc_trace::log(what + ": starting multithreaded calculation...");

                    // Start threads
                    std::thread calc_thread(&impartial_term_algebra::q_set_degree, &algebra, kappag_in_algebra, std::ref(degree));
                    std::thread log_thread(&calculation_logger::progress_calculation_logger, &logger);

                    // Wait for completion
                    calc_thread.join();
                    log_thread.join();

                    calc_trace::log(what + ": all threads completed, check calculation.log for full log");
                }
            }
            calc_trace::log(what + ": degree is " + to_string(degree));
            cache_degree_kappa(g, degree);

            if (degree % q == 0) {
                return {0, kappag_set};
            } else {
                kappag_set.insert(kappag_set.begin(), q); // prime powers are stored from lowest prime to highest prime
                return {0, kappag_set};
            }
        }
    }

    void init() {
        ensure_dir_exists(logs_dir);
        record_values::init();
        {
            std::lock_guard<std::mutex> lock_q_set(q_set_cache_mutex);
            q_set_cache = record_values::q_set_cache;
            std::lock_guard<std::mutex> lock_excess(excess_cache_mutex);
            excess_cache = record_values::excess_cache;
            std::lock_guard<std::mutex> lock_degree_kappa(degree_kappa_cache_mutex);
            degree_kappa_cache = record_values::degree_kappa_cache;
        }
    }

    const std::map<uint16_t, std::vector<uint16_t>> get_q_set_cache() {
        std::lock_guard<std::mutex> lock(q_set_cache_mutex);
        return std::map<uint16_t, std::vector<uint16_t>>(q_set_cache);
    }

    std::pair<uint32_t, vector<uint16_t>> q_set(uint16_t p) {
        if (p == 2) {
            return {0, {}};
        }
        calc_trace::scope trace(p);
        const string what = "q_set(" + to_string(p) + ")";
        {
            std::lock_guard<std::mutex> lock(q_set_cache_mutex);
            if (q_set_cache.find(p) != q_set_cache.end()) {
                calc_trace::log_cached(what, to_braced_string(q_set_cache[p]));
                return {0, q_set_cache[p]};
            }
        }

        const uint16_t h = f(p);
        calc_trace::log_entering(what, "kappa_set(" + to_string(h) + ")");
        const std::pair<uint32_t, vector<uint16_t>> result = kappa_set(h);
        if (result.first == 0) {
            cache_q_set(p, result.second);
        } else {
            calc_trace::log_propagated_failure(what, "kappa_set(" + to_string(h) + ")");
        }
        return result;
    }

    const std::map<uint16_t, uint8_t> get_excess_cache() {
        std::lock_guard<std::mutex> lock(excess_cache_mutex);
        return std::map<uint16_t, uint8_t>(excess_cache);
    }
    
    excess_return excess(uint16_t p) {
        if (p == 2) {
            excess_return r;
            r.failed = false;
            r.result = 0U;
            r.used_cache = false;
            return r;
        }
        calc_trace::scope trace(p);
        const string what = "excess(" + to_string(p) + ")";
        {
            std::lock_guard<std::mutex> lock(excess_cache_mutex);
            if (excess_cache.find(p) != excess_cache.end()) {
                calc_trace::log_cached(what, to_string((unsigned)excess_cache[p]));
                excess_return r;
                r.failed = false;
                r.result = excess_cache[p];
                r.used_cache = true;
                return r;
            }
        }

        calc_trace::log_entering(what, "q_set(" + to_string(p) + ")");
        const auto q_set_r = q_set(p);
        if (q_set_r.first != 0) {
            calc_trace::log_propagated_failure(what, "q_set(" + to_string(p) + ")");
            excess_return r;
            r.failed = true;
            r.term_count = q_set_r.first;
            r.used_cache = false;
            return r;
        }
        const vector<uint16_t> q_set1 = q_set_r.second;
        calc_trace::log(what + ": Q-Set = " + to_braced_string(q_set1));

        vector<uint16_t> components = {};
        for (const auto q : q_set1) {
            const auto prqr = primitive_components(q);
            if (prqr.first != 0) {
                calc_trace::log_propagated_failure(what, "primitive_components(" + to_string(q) + ")");
                excess_return r;
                r.failed = true;
                r.term_count = prqr.first;
                r.used_cache = false;
                return r;
            }
            for (const auto n : prqr.second) {
                components.push_back(n);
            }
        }
        sort(components.begin(), components.end(), [](uint16_t a, uint16_t b)
                                    {
                                        return prime_pow(a) < prime_pow(b);
                                    });
        components.erase(unique(components.begin(), components.end()), components.end());
        calc_trace::log(what + ": subfield has components = " + to_braced_string(components)
            + " and term_count = " + to_string(term_count_calc(components)));

        // Starting guess. The loop below only counts *up*, so every value below the guess is
        // assumed (never checked) to make the candidate a p-th power. Both guesses are proved
        // sound (lean/TransfiniteNim/ExcessSearch.lean `guess_le`, from Lenstra.lean `rule_4_3`
        // and `rule_4_4`), and the whole search is proved to return Lenstra's excess
        // (`isSearchResult_iff`, `cpp_excess_correct`):
        //  - guess 1 (Q-set = {q}, q = l^n odd): kappa_q itself is a p-th power. Proved in
        //    lean/TransfiniteNim/Excess.lean (`kappa_isPthPower`) from Lenstra's kappa_q^q = alpha_l
        //    and l ∤ deg(alpha_l). The latter is proved for the alpha this code assembles
        //    (lean/TransfiniteNim/AlphaDegree.lean, `not_dvd_deg_alpha`); kappa_q^q = alpha_l is how
        //    impartial_term_algebra builds its kappa table. Also checked against the records by
        //    lean/scripts/check_conjectures.py.
        //  - guess 4 (f(p) = 2*3^k): m = 0 is covered by the same theorem. m = 1, 2, 3 is
        //    lean/TransfiniteNim/Lenstra.lean `rule_4_4_pos`: x -> x^(2^(3^k)) sends kappa_{3^k} + m
        //    to (kappa_{3^k} + m) * m^2 / kappa_{3^k}, and p ∤ 2^(3^k) - 1 since f(p) = 2*3^k.
        uint8_t excess1 = 0;
        const uint16_t fp = f(p);
        if (fp != 2 && (fp & 1) == 0 && is_3_pow(fp >> 1)) {
            excess1 = 4;
        } else if (q_set1.size() == 1 && (q_set1[0] & 1) != 0) {
            excess1 = 1;
        }

        // Fast path: the Kummer lift (src/kummer_lift) tests each candidate through its norm to
        // GF(2^f), building only a field of degree d/q. It returns -1 when it does not apply (the
        // top prime power of Q(f) does not split off, the field is over the limits, or a needed
        // value is unavailable); then the term-algebra search below runs as before.
        // NIM_NO_LIFT=1 disables it.
        if (kummer_lift::enabled()) {
            kummer_lift::providers pr;
            pr.q_set = [](uint16_t r, vector<uint16_t>& out) {
                const auto res = q_set(r);
                if (res.first != 0) return false;
                out = res.second;
                return true;
            };
            pr.excess = [](uint16_t r, uint8_t& out) {
                const excess_return res = excess(r);
                if (res.failed) return false;
                out = res.result;
                return true;
            };
            pr.checkpoint_dir = logs_dir;
            uint8_t m = excess1;
            string lift_info;
            while (true) {
                string info;
                const int t = kummer_lift::test(p, m, pr, &info);
                lift_info = info;
                calc_trace::log(what + ": candidate " + to_string((unsigned)m) + ": " + info
                    + (t < 0 ? "" : (t == 1 ? " -> not a p-th power" : " -> p-th power")));
                if (t < 0) break;
                if (t == 1) {
                    cache_excess(p, m);
                    excess_return r;
                    r.failed = false;
                    r.result = m;
                    r.used_cache = false;
                    return r;
                }
                m = safeguard::add<uint8_t>(m, 1, "excess: candidate (Kummer lift)"); // excesses are stored as uint8_t
            }
            // Only reached when the lift does not apply (t < 0). Under NIM_LIFT_ONLY, stop here
            // instead of starting a term-algebra search that may take days.
            if (kummer_lift::only()) {
                calc_trace::log_lift_only_failure(what, lift_info.empty() ? "Kummer lift not used" : lift_info);
                excess_return r;
                r.failed = true;
                r.term_count = term_count_calc(components);
                r.used_cache = false;
                return r;
            }
        }

        bool done = false;
        vector<uint16_t> q_components{};
        while (!done) {
            const auto fin_sum_r = finite_summand(p, excess1);
            if (fin_sum_r.first != 0) {
                calc_trace::log_propagated_failure(what, "finite_summand(" + to_string(p) + ")");
                excess_return r;
                r.failed = true;
                r.term_count = fin_sum_r.first;
                r.used_cache = false;
                return r;
            }
            const uint256_t finite_summand1 = fin_sum_r.second;
            const auto fin_comps_r = finite_components(p, excess1);
            if (fin_comps_r.first != 0) {
                calc_trace::log_propagated_failure(what, "finite_components(" + to_string(p) + ")");
                excess_return r;
                r.failed = true;
                r.term_count = fin_comps_r.first;
                r.used_cache = false;
                return r;
            }
            const vector<uint16_t> finite_components1(fin_comps_r.second);
            q_components = components;
            q_components.insert(q_components.end(), finite_components1.begin(), finite_components1.end());

            calc_trace::log(what + ": constructing algebra (components = " + to_braced_string(q_components) + ")");

            // Check if the algebra won't be too big
            const uint32_t term_count_check = term_count_calc(q_components);
            if (algebra_over_limits(what, q_components, term_count_check)) {
                excess_return r;
                r.failed = true;
                r.term_count = term_count_check;
                r.used_cache = false;
                return r;
            }

            // Shared resources
            ring_buffer_calculation_queue log_queue;
            std::atomic<bool> calculation_done{false};

            // Create objects
            impartial_term_algebra algebra(log_queue, calculation_done, q_components); //TODO make constructor faster?
            calculation_logger logger(log_queue, calculation_done, logs_dir + "/calculation.log");

            vector<uint32_t> alpha1{}; // actually alpha_finite_terms, but reused later for saving space
            if (finite_summand1 != 0) {
                for (uint32_t i = 0; i <= msb(finite_summand1); i++) {
                    if ((finite_summand1 & (((uint256_t)1) << i)) != 0) {
                        alpha1.push_back(i);
                    }
                }
            }
            vector<uint32_t> alpha_large_terms{};
            for (uint16_t q : q_set1) { // already sorted
                if ((q & 1) != 0) {
                    alpha_large_terms.push_back(algebra.get_basis()[find(algebra.get_q_components().begin(),
                        algebra.get_q_components().end(), q) - algebra.get_q_components().begin()]);
                }
            }
            alpha1.insert(alpha1.end(), alpha_large_terms.begin(), alpha_large_terms.end());
            sort(alpha1.begin(), alpha1.end()); // make this sorting more efficient

            {
                string alpha1_str = "[";
                if (!alpha1.empty()) {
                    alpha1_str += to_string(alpha1[0]);
                    for (size_t i = 1; i < alpha1.size(); i++) alpha1_str += ", " + to_string(alpha1[i]);
                }
                alpha1_str += "]";
                calc_trace::log(what + ": trying excess = " + to_string((unsigned)excess1) + ", alpha = " + alpha1_str
                    + " (" + to_string(algebra.get_term_count()) + " terms)");
            }

            if (div_2_pow_min_1(p, algebra.get_term_count())) {
                const cpp_int testpow(((cpp_int(1) << algebra.get_term_count()) - 1) / p);
                // we need to exploit more properties of `testpow`

                term_array alpha_terms(algebra.get_term_count());
                for (uint32_t i = 0; i < alpha1.size(); i++) {
                    alpha_terms.set(alpha1[i]);
                }

                term_array respow = term_array(algebra.get_term_count());
                if (testpow < 1 << 7) {
                    respow = algebra.power(alpha_terms, testpow);
                } else {
                    calc_trace::log(what + ": starting multithreaded calculation...");

                    // Start threads
                    std::thread calc_thread(&impartial_term_algebra::excess_power, &algebra, alpha_terms, testpow, std::ref(respow), p, excess1);
                    std::thread log_thread(&calculation_logger::progress_calculation_logger, &logger);

                    // Wait for completion
                    calc_thread.join();
                    log_thread.join();

                    calc_trace::log(what + ": all threads completed, check calculation.log for full log");
                }

                // Field size: Lenstra's test (L1977 (3.6)) uses the exponent (2^d - 1)/p with
                // d = degree of the candidate; we use (2^T - 1)/p with T = term_count, d | T.
                // PROVED (lean/TransfiniteNim/FieldSize.lean): both tests give the same answer
                // provided p does not divide T/d (`pow_test_eq_of_not_dvd`,
                // `pow_test_eq_one_of_not_dvd`); `respow != one` means "not a p-th power in
                // GF(2^T)" (PthPower.lean, `isPthPower_iff_pow_eq_one`).
                // Also PROVED: p ∤ T, every component prime being < p
                // (ExcessSearch.lean `not_dvd_trialT`), so the C++ test is Lenstra's
                // (`cppTest_iff`).
                term_array one(respow.capacity_bits);
                one.set(0);
                if (respow != one) done = true;
            } else {
                // p ∤ 2^T - 1. Then every element of GF(2^T) is a p-th power (PROVED:
                // PthPower.lean `isPthPower_of_coprime`), so accepting the candidate here, as
                // this branch used to (`done = true`), would record a wrong excess.
                // The branch should be unreachable: p | 2^T - 1 ⇔ f(p) | T (PROVED:
                // Basic.lean `dvd_two_pow_sub_one_iff`), and f(p) | T because the algebra
                // contains kappa_{f(p)}, whose degree is divisible by f(p) (Lenstra 1977, §2).
                // PROVED in Lean (ExcessSearch.lean `dvd_two_pow_trialT_sub_one`, from
                // TermAlgebra.lean `hD_true`). Kept as a hard error rather than a guess.
                calc_trace::log(what + ": p = " + to_string(p) + " does not divide 2^T - 1 (T = term_count = "
                    + to_string(algebra.get_term_count()) + ", f(p) = " + to_string(fp)
                    + "), so every element of GF(2^T) is a p-th power and no candidate can be certified"
                    + " -- this should be impossible (see lean/TransfiniteNim/FieldSize.lean) -- FATAL");
                exit(1);
            }

            if (!done) excess1 = safeguard::add<uint8_t>(excess1, 1, "excess: candidate"); // excesses are stored as uint8_t
        }

        cache_excess(p, excess1);
        excess_return r;
        r.failed = false;
        r.result = excess1;
        r.used_cache = false;
        return r;
    }
};