#include "impartial_term_algebra.hpp"
#include "important_funcs.hpp"
#include "calc_trace.hpp"
#include "excess_power_checkpoint.hpp"
#include "sparse_apply_pool.hpp"
#include "../number_theory/nt_funcs.hpp"

#include <cstddef>
#include <cstdint>
#include <iostream>
#include <vector>
#include <memory>
#include <set>
#include <ctime>
#include <thread>
#include <chrono>
#include <mutex>
#include <boost/multiprecision/cpp_int.hpp>
#include <boost/multiprecision/integer.hpp>

using std::size_t;
using std::vector;
using std::set;
using std::cout;
using boost::multiprecision::cpp_int;
using boost::multiprecision::msb;
using boost::multiprecision::bit_test;
using namespace nt_funcs;

constexpr unsigned PUSH_INTERVAL = 6; // how often (in iterations, as a power of 2) to check whether it's time to push a progress update
constexpr time_t PROGRESS_LOG_SECONDS = 60; // matches calculation_logger's own 60s print threshold

uint32_t term_count_calc(const vector<uint16_t>& q_components_) {
    vector<uint16_t> q_components = q_components_;
    sort(q_components.begin(), q_components.end(), [](uint16_t a, uint16_t b)
                                        {
                                            return prime_pow(a) < prime_pow(b);
                                        });
    q_components.erase(unique(q_components.begin(), q_components.end()), q_components.end());
    uint32_t term_count = 1;
    for (size_t i = 0; i < q_components.size(); i++) {
        term_count *= prime_pow(q_components[i]).first;
    }
    return term_count;
}

impartial_term_algebra::impartial_term_algebra(ring_buffer_calculation_queue& log_queue, std::atomic<bool>& calculation_done,
    vector<uint16_t>& q_components_): log_queue_(log_queue), calculation_done_(calculation_done),
    q_components(q_components_), q_degrees(new uint16_t[q_components.size()]),
    basis(new uint32_t[q_components.size() + 1]), accumulator(), kappa_table(new term_array[q_components.size()]),
    component_offsets(nullptr) {
    
    sort(q_components.begin(), q_components.end(), [](uint16_t a, uint16_t b)
                                        {
                                            return prime_pow(a) < prime_pow(b);
                                        });
    q_components.erase(unique(q_components.begin(), q_components.end()), q_components.end());
    
    basis[0] = 1;
    for (size_t i = 0; i < q_components.size(); i++) {
        q_degrees[i] = prime_pow(q_components[i]).first;
        basis[i + 1] = basis[i] * q_degrees[i];
    }
    term_count = basis[q_components.size()];
    accumulator = term_array(term_count);

    for (size_t i = 0; i < q_components.size(); i++) {
        if (q_degrees[i] == 2) {
            kappa_table[i] = term_array(term_count);
            kappa_table[i].set(basis[i] - 1);
            kappa_table[i].set(basis[i]);
        } else if (q_components[i] == q_degrees[i]) {
            const uint16_t p = q_degrees[i];
            const auto q_set_r = important_funcs::q_set(p);
            const excess_return exr = important_funcs::excess(p);
            if (q_set_r.first != 0 || exr.failed) {
                calc_trace::log_propagated_failure(
                    "algebra construction (term_count was " + std::to_string(term_count) + ")",
                    q_set_r.first != 0 ? ("q_set(" + std::to_string(p) + ")") : ("excess(" + std::to_string(p) + ")"));
                if (basis != nullptr) delete[] basis;
                basis = nullptr;
                if (basis_search != nullptr) delete[] basis_search;
                basis_search = nullptr;
                if (kappa_table != nullptr) delete[] kappa_table;
                kappa_table = nullptr;
                if (q_degrees != nullptr) delete[] q_degrees;
                q_degrees = nullptr;
                term_count = 0;
                return;
            }
            const vector<uint16_t> q_set = q_set_r.second;
            const uint16_t excess = exr.result;

            // kappa(p)^p = alpha_p = (sum of kappa(q) over the odd q in q_set) + finite_summand,
            // where finite_summand = kappa(q_0) + excess (as integers) if q_0 = q_set[0] is a
            // power of 2, written in binary over the 2-power components (term i is the finite
            // nimber 2^i). This is the same encoding excess() uses; Lean proves it equal to alpha_p
            // (Lenstra.alpha_eq_oddSum_add_finiteSummand). Encoding the excess as the single
            // term msb(excess) next to kappa(q_0) is only right when the excess is 0 or a power of
            // two different from kappa(q_0) -- true for all recorded primes, but not in general.
            vector<uint32_t> kappa_blocks;
            cpp_int finite_part = excess;
            for (const uint16_t q : q_set) {
                if ((q & 1) != 0) {
                    kappa_blocks.push_back(basis[find(q_components.begin(), q_components.end(), q) - q_components.begin()]);
                } else {
                    finite_part += cpp_int(1) << (q >> 1); // kappa(2^k) = 2^(2^(k-1)) = 2^(q >> 1)
                }
            }
            for (uint32_t bit = 0; finite_part != 0; bit++, finite_part >>= 1) {
                if ((finite_part & 1) != 0) {
                    assert(bit < term_count); // finite_components(p, excess) supplies these terms
                    kappa_blocks.push_back(bit);
                }
            }
            sort(kappa_blocks.begin(), kappa_blocks.end());
            kappa_table[i] = term_array(term_count);
            for (uint32_t j = 0; j < kappa_blocks.size(); j++) {
                kappa_table[i].set(kappa_blocks[j]);
            }
        } else {
            kappa_table[i] = term_array(term_count);
            kappa_table[i].set(basis[i - 1]);
        }
    }

    component_offsets = new size_t[q_components.size()];
    component_offsets[0] = 0;
    size_t q_power_times_term_table_size = 0;
    for (size_t q_index = 0; q_index < q_components.size()-1; q_index++) {
        const size_t component_size = (size_t)(q_degrees[q_index] - 1) * term_count;
        component_offsets[q_index+1] = component_offsets[q_index] + component_size;
        q_power_times_term_table_size += component_size;
    }
    q_power_times_term_table_size += (size_t)(q_degrees[q_components.size()-1] - 1) * term_count;

    // Entries here are as sparse as square_term_table's rows (see its density diagnostic) —
    // a dense term_count-sized bitset per entry would need tens of GB for realistic algebras.
    // index_estimate is just a reserve() hint (observed average ~1.3 set bits/entry; 2x for
    // headroom) — a wrong guess costs reallocations, not correctness.
    q_power_times_term_table = flat_term_table((uint32_t)q_power_times_term_table_size, term_count,
        q_power_times_term_table_size * 2);
    build_q_power_times_term_table();

    basis_search = new uint32_t[term_count];
    basis_search[0] = 0; // dummy value
    uint32_t index = 0;
    for (uint32_t term = 1; term < term_count; term++) {
        index = q_components.size();
        while (term < basis[index]) index--;
        basis_search[term] = index;
    }

    // Same reserve()-hint reasoning as above (observed average ~2 set bits/row; 4x for headroom).
    square_term_table = small_flat_term_table(term_count, term_count, (size_t)term_count * 4);
    for (uint32_t term = 0; term < term_count; term++) {
        accumulator.clear_all();
        accumulate_term_product(term, term);
        square_term_table.add_row(accumulator);
    }
}

impartial_term_algebra::~impartial_term_algebra() {
    if (kappa_table != nullptr) delete[] kappa_table;
    kappa_table = nullptr;
    if (basis != nullptr) delete[] basis;
    basis = nullptr;
    if (q_degrees != nullptr) delete[] q_degrees;
    q_degrees = nullptr;
    if (basis_search != nullptr) delete[] basis_search;
    basis_search = nullptr;
    if (component_offsets != nullptr) delete[] component_offsets;
    component_offsets = nullptr;
}

// XOR (symmetric-difference) merges the source's set-bit indices into sorted, duplicate-free
// `dst`. `scratch` is caller-owned so repeated calls in a loop don't reallocate.
// These per-term intermediate results (unlike `accumulator`/`result` in excess_power's hot
// loop) stay sparse regardless of term_count, so tracking them as index lists rather than
// dense term_count-sized bitsets avoids doing O(term_count) work for O(1)-ish content.

// Source is one row of a flat_term_table (the row-index-keyed q_power_times_term_table).
static void xor_merge_row_into(vector<uint32_t>& dst, const flat_term_table& table, uint32_t row, vector<uint32_t>& scratch) {
    scratch.clear();
    scratch.reserve(dst.size() + table.row_bit_count(row));
    size_t a = 0;
    table.for_each_set_bit_in_row(row, [&](uint32_t idx) {
        while (a < dst.size() && dst[a] < idx) scratch.push_back(dst[a++]);
        if (a < dst.size() && dst[a] == idx) a++; // cancels
        else scratch.push_back(idx);
    });
    while (a < dst.size()) scratch.push_back(dst[a++]);
    dst.swap(scratch);
}

// Source is another already-sorted, duplicate-free index vector.
static void xor_merge_vec_into(vector<uint32_t>& dst, const vector<uint32_t>& src, vector<uint32_t>& scratch) {
    scratch.clear();
    scratch.reserve(dst.size() + src.size());
    size_t a = 0, b = 0;
    while (a < dst.size() && b < src.size()) {
        if (dst[a] < src[b]) scratch.push_back(dst[a++]);
        else if (dst[a] > src[b]) scratch.push_back(src[b++]);
        else { a++; b++; } // cancels
    }
    while (a < dst.size()) scratch.push_back(dst[a++]);
    while (b < src.size()) scratch.push_back(src[b++]);
    dst.swap(scratch);
}

inline size_t impartial_term_algebra::q_power_times_term_row(size_t q_index, uint16_t q_exponent, uint32_t term) const {
    return component_offsets[q_index] +
           (size_t)term_count * (q_exponent - 1) + // we ignore q_exponent=0, which is the trivial case result = 1 = term_array({0})
           term;
}

// Returns a reference to scratch.qptc_result_, valid until the next call made with that same
// scratch instance — safe for concurrent calls from different threads as long as each has its
// own `scratch` (see build_q_power_times_term_table()). Entries here average ~1-2 set bits, so
// building the result as a sparse vector end-to-end (rather than through a dense
// term_count-sized term_array) avoids O(term_count) work for O(1)-ish content, same reasoning
// as square_term_table's rows.
const vector<uint32_t>& impartial_term_algebra::q_power_times_term_calc(size_t q_index, uint16_t q_exponent, uint32_t term, calc_scratch& scratch) const {
    const uint16_t p = q_degrees[q_index];
    const uint16_t q_exponent_in_term = (uint16_t)((term % basis[q_index + 1]) / basis[q_index]); // see headerfile why I'm casting
    const uint16_t q_exponent_new = q_exponent + q_exponent_in_term;
    vector<uint32_t>& qptc_result_ = scratch.qptc_result_;
    vector<uint32_t>& qptc_merged_ = scratch.qptc_merged_;
    qptc_result_.clear();
    if (q_exponent_new < p) {
        qptc_result_.push_back(term + (uint32_t)q_exponent * basis[q_index]);
    } else {
        const uint32_t high_order_part = (term / basis[q_index + 1]) * basis[q_index + 1] + (q_exponent_new % p) * basis[q_index];
        const uint32_t low_order_part = term % basis[q_index];
        const term_array& kappa_expansion = kappa_table[q_index];

        qptc_merged_.clear();
        kappa_expansion.for_each_set_bit([&](uint32_t i) {
            xor_merge_vec_into(qptc_merged_, term_times_term(low_order_part, i, scratch), scratch.qptc_scratch_);
        });

        for (uint32_t i : qptc_merged_) qptc_result_.push_back(high_order_part + i);
    }
    return qptc_result_;
}

const vector<uint32_t>& impartial_term_algebra::term_times_term(uint32_t x, uint32_t y, calc_scratch& scratch) const {
    vector<uint32_t>& ttt_result_ = scratch.ttt_result_;
    vector<uint32_t>& ttt_next_ = scratch.ttt_next_;
    ttt_result_.clear();
    ttt_result_.push_back(y);
    for (size_t xip1 = q_components.size(); xip1 > 0; xip1--) { // `xip1` is `xi + 1` because `0 - 1` will cause overflow
        const uint16_t x_exp = (uint16_t)((x % basis[xip1]) / basis[xip1 - 1]); // see headerfile why I'm casting
        if (x_exp > 0) {
            ttt_next_.clear();
            for (uint32_t i : ttt_result_) {
                const uint32_t row = (uint32_t)q_power_times_term_row(xip1 - 1, x_exp, i);
                xor_merge_row_into(ttt_next_, q_power_times_term_table, row, scratch.ttt_scratch_);
            }
            ttt_result_.swap(ttt_next_);
        }
    }
    return ttt_result_;
}

// Parallelizes q_power_times_term_table's construction level-by-level (by q_index). Within one
// level, q_power_times_term_calc(q_index, q_exp, term) for every (q_exp, term) only ever reads
// q_power_times_term_table rows belonging to STRICTLY LOWER q_index values: term_times_term only
// follows rows for x's nonzero digits, and it's only ever called here with
// low_order_part = term % basis[q_index], which by construction has no nonzero digits at or
// above q_index. So every row within a level is independent of every other row in that level,
// and depends only on lower levels — which are already fully finalized by the time this level
// runs. That makes each level parallel-safe: every worker thread only ever *reads*
// q_power_times_term_table (all writes for a level happen after every thread for it has joined,
// so there's no race), as long as each thread uses its own calc_scratch — the two functions are
// otherwise stateless.
//
// Each thread accumulates its chunk of the level into its own local flat_term_table (built up
// sequentially within the thread — safe, since it's a fully independent object) rather than a
// vector<vector<uint32_t>> per row, to avoid millions of tiny heap allocations for a large,
// sparse level. After joining, the chunks are appended into q_power_times_term_table in order;
// that final step is single-threaded but just a bulk copy, cheap given how sparse the data is.
void impartial_term_algebra::build_q_power_times_term_table() {
    const unsigned hw_threads = std::max(1u, std::thread::hardware_concurrency());
    // Below this many rows, thread spawn/join overhead isn't worth it — just do it inline.
    constexpr size_t MIN_ROWS_PER_LEVEL_TO_PARALLELIZE = 20000;
    // Rough per-thread reserve() hint, same reasoning as the global table's own hint.
    constexpr size_t INDEX_ESTIMATE_PER_ROW = 2;

    for (size_t q_index = 0; q_index < q_components.size(); q_index++) {
        const size_t level_row_count = (size_t)(q_degrees[q_index] - 1) * term_count;
        if (level_row_count == 0) continue;

        const unsigned num_threads = (unsigned)std::min<size_t>(
            level_row_count < MIN_ROWS_PER_LEVEL_TO_PARALLELIZE ? 1 : hw_threads, level_row_count);

        if (num_threads <= 1) {
            calc_scratch scratch;
            for (uint16_t q_exp = 1; q_exp < q_degrees[q_index]; q_exp++) {
                for (uint32_t term = 0; term < term_count; term++) {
                    q_power_times_term_table.add_row(q_power_times_term_calc(q_index, q_exp, term, scratch));
                }
            }
            continue;
        }

        vector<size_t> chunk_starts(num_threads + 1);
        for (unsigned t = 0; t <= num_threads; t++) {
            chunk_starts[t] = level_row_count * t / num_threads;
        }
        vector<flat_term_table> chunks;
        chunks.reserve(num_threads);
        for (unsigned t = 0; t < num_threads; t++) {
            const size_t chunk_size = chunk_starts[t + 1] - chunk_starts[t];
            chunks.emplace_back((uint32_t)chunk_size, term_count, chunk_size * INDEX_ESTIMATE_PER_ROW);
        }

        vector<std::thread> workers;
        workers.reserve(num_threads);
        for (unsigned t = 0; t < num_threads; t++) {
            workers.emplace_back([this, q_index, &chunk_starts, &chunks, t]() {
                calc_scratch scratch;
                for (size_t local_row = chunk_starts[t]; local_row < chunk_starts[t + 1]; local_row++) {
                    const uint16_t q_exp = (uint16_t)(1 + local_row / term_count);
                    const uint32_t term = (uint32_t)(local_row % term_count);
                    chunks[t].add_row(q_power_times_term_calc(q_index, q_exp, term, scratch));
                }
            });
        }
        for (auto& w : workers) w.join();

        for (unsigned t = 0; t < num_threads; t++) {
            const flat_term_table& chunk = chunks[t];
            const uint64_t base = (uint64_t)q_power_times_term_table.index_data.size();
            q_power_times_term_table.index_data.insert(q_power_times_term_table.index_data.end(),
                chunk.index_data.begin(), chunk.index_data.end());
            for (size_t k = 1; k < chunk.row_offsets.size(); k++) {
                q_power_times_term_table.row_offsets.push_back(base + chunk.row_offsets[k]);
            }
        }
    }
}

void impartial_term_algebra::accumulate_term_product(uint32_t x, uint32_t y) {
    if (y == 0) {
        accumulator.flip_no_count(x);
        return;
    } else {
        const uint32_t bi = basis[basis_search[y]];
        // 0 <= `y / bi` < some prime from `q_degrees`
        const uint32_t row = (uint32_t)q_power_times_term_row(basis_search[y], (uint16_t)(y / bi), x);
        q_power_times_term_table.for_each_set_bit_in_row(row, [&](uint32_t i) {
            accumulate_term_product(i, y % bi);
        });
        return;
    }
}

const vector<uint16_t>& impartial_term_algebra::get_q_components() const {
    return q_components;
}

uint32_t impartial_term_algebra::get_term_count() const {
    return term_count;
}

uint32_t* impartial_term_algebra::get_basis() const {
    return basis;
}

// a and b must already be sorted
term_array impartial_term_algebra::multiply(const term_array& a, const term_array& b) {
    accumulator.clear_all();
    a.for_each_set_bit([&](uint32_t i) {
        b.for_each_set_bit([&](uint32_t j) {
            accumulate_term_product(i, j);
        });
    });
    accumulator.bit_count = accumulator.recompute_bit_count();

    term_array result = accumulator;
    return result;
}

// a must have enough allocated memory for the result. bit_count is only ever read back for
// progress logging, which fires once every PUSH_INTERVAL iterations — pass need_bit_count=false
// on the other calls to skip the O(word_count) popcount scan entirely; a's bit_count is then
// left stale (whatever accumulator's was before this call) until the next call that does pass
// true, which is harmless as long as nothing reads it in between.
void impartial_term_algebra::square_with_table(term_array& a, bool need_bit_count) {
    accumulator.clear_all();
    a.for_each_set_bit([&](uint32_t i) {
        square_term_table.for_each_set_bit_in_row(i, [&](uint32_t idx) {
            accumulator.flip_no_count(idx);
        });
    });
    if (need_bit_count) accumulator.bit_count = accumulator.recompute_bit_count();
    a.swap(accumulator);
    return;
}

// In-place a := a^2 for the long squaring loops (excess_power, degree, q_set_degree): on `pool`'s
// threads when there is one (see sparse_apply_pool.hpp), else square_with_table. Like that
// function, a's bit_count is only refreshed when need_bit_count is set.
void impartial_term_algebra::square_step(term_array& a, bool need_bit_count, sparse_apply_pool* pool) {
    if (!pool) {
        square_with_table(a, need_bit_count);
        return;
    }
    pool->apply(a, square_term_table, accumulator);
    if (need_bit_count) accumulator.bit_count = accumulator.recompute_bit_count();
    a.swap(accumulator);
}

// x := (the linear map given by `table`)(x), using `accumulator` as the output buffer (then
// swapped into x): on `pool`'s threads when there is one, else a serial scatter.
template <typename Offset>
static void apply_table_step(term_array& x, const flat_term_table_base<Offset>& table, term_array& accumulator,
                             bool need_bit_count, sparse_apply_pool* pool) {
    if (pool) {
        pool->apply(x, table, accumulator);
    } else {
        accumulator.clear_all();
        x.for_each_set_bit([&](uint32_t i) {
            table.for_each_set_bit_in_row(i, [&](uint32_t idx) { accumulator.flip_no_count(idx); });
        });
    }
    if (need_bit_count) accumulator.bit_count = accumulator.recompute_bit_count();
    x.swap(accumulator);
}

// A pool for this algebra's squaring loops, or null when the algebra is too small for threads to
// pay off (or threading is disabled; see excess_power_thread_count).
static std::unique_ptr<sparse_apply_pool> make_pool(uint32_t term_count) {
    std::unique_ptr<sparse_apply_pool> pool;
    const unsigned threads = excess_power_thread_count(term_array::words_for(term_count));
    if (threads > 1) pool.reset(new sparse_apply_pool(threads, term_count));
    return pool;
}

// a must already be sorted. need_bit_count skips the O(word_count) popcount scan when the
// caller knows it won't read the result's bit_count (see square_with_table for the same idea).
term_array impartial_term_algebra::square(const term_array& a, bool need_bit_count) {
    accumulator.clear_all();
    a.for_each_set_bit([&](uint32_t i) {
        square_term_table.for_each_set_bit_in_row(i, [&](uint32_t idx) {
            accumulator.flip_no_count(idx);
        });
    });
    if (need_bit_count) accumulator.bit_count = accumulator.recompute_bit_count();
    term_array result = accumulator;
    return result;
}

// a must already be sorted
term_array impartial_term_algebra::power(const term_array& a, const cpp_int& n) {
    term_array result(term_count);
    result.set(0);
    if(n.is_zero()) return result;

    term_array curpow(a);
    unsigned index = 0;
    const unsigned msbnp1 = msb(n) + 1;

    while (index < msbnp1) {
        if (bit_test(n, index)) {
            result = multiply(result, curpow);
        }
        curpow = square(curpow, false); // bit_count is never read here
        index++;
    }
    return result;
}

// a must already be sorted
void impartial_term_algebra::excess_power(const term_array&a, const cpp_int& n, term_array& res, uint16_t p, uint8_t excess_trying) {
    term_array result(term_count);
    result.set(0);
    if(n.is_zero()) {
        res = result;
        return;
    }

    unsigned index = 0;
    const unsigned msbnp1 = msb(n) + 1;
    constexpr unsigned MASK = ((unsigned)1 << PUSH_INTERVAL) - 1; // only log when first PUSH_INTERVAL bits are off

    vector<bool> vn = vector<bool>(msbnp1); // less overhead
    for (unsigned i = 0; i < msbnp1; i++) {
        vn[i] = bit_test(n, i);
    }

    // Fused table for the loop's "square, then multiply by a" steps: row t is a * t^2, i.e. the
    // XOR of term_times_a_table's rows over square_term_table's row t. One pass over x per such
    // step instead of two (and one clear/swap/barrier round instead of two). Rows come out about
    // as long as the two tables' rows combined (8.6 vs 4.3 + 2.0 for alpha(269), no
    // cancellation), so a fused step does more flips but saves a pass: measured 3% faster
    // single-threaded, more with threads. term_times_a_table is only needed to build it.
    // Same reserve()-hint reasoning as square_term_table's: rows scale with a.bit_count.
    flat_term_table square_times_a_table(term_count, term_count,
        (size_t)term_count * std::max<uint32_t>(a.bit_count, 1) * 5);
    {
        flat_term_table term_times_a_table(term_count, term_count,
            (size_t)term_count * std::max<uint32_t>(a.bit_count, 1) * 2);
        term_array term_as_array(term_count);
        for (uint32_t term = 0; term < term_count; term++) {
            term_as_array.set(term);
            term_times_a_table.add_row(multiply(term_as_array, a));
            term_as_array.clear_bit(term);
        }

        term_array row(term_count);
        vector<uint32_t> touched;
        for (uint32_t term = 0; term < term_count; term++) {
            square_term_table.for_each_set_bit_in_row(term, [&](uint32_t sq) {
                term_times_a_table.for_each_set_bit_in_row(sq, [&](uint32_t idx) {
                    row.flip_no_count(idx);
                    touched.push_back(idx);
                });
            });
            square_times_a_table.add_row(row);
            for (uint32_t idx : touched) row.words[idx >> 6] = 0; // clear only what this row touched
            touched.clear();
        }
    }
    {
        // Runs on calc_thread, concurrently with the paired log_thread's own cout writes
        // (calculation_logger::write_to_console) — share calc_trace's cout_mutex so the two
        // can't interleave mid-line.
        std::lock_guard<std::mutex> lock(calc_trace::cout_mutex);
        cout << "Precomputed values done." << '\n';
    }

    // a's set-bit indices — needed both to validate a resumed checkpoint against this exact
    // trial (below) and to save one for whichever trial we end up running.
    vector<uint32_t> alpha_terms;
    a.for_each_set_bit([&](uint32_t idx) { alpha_terms.push_back(idx); });

    // Resume from a matching checkpoint if one is on disk for this prime. Every field is
    // compared against the trial actually being run — q_components/term_count/testpow/
    // alpha_terms/excess_trying all have to match exactly — since a checkpoint left over from a
    // different (or long-finished) trial must never be partially trusted; if anything doesn't
    // match, this just silently falls through to the normal fresh start below.
    size_t ip1 = (size_t)msbnp1;
    {
        excess_power_checkpoint ckpt;
        if (excess_power_checkpoint::try_load(p, ckpt)
            && ckpt.excess_trying == excess_trying
            && ckpt.term_count == term_count
            && ckpt.testpow == n
            && ckpt.q_components == q_components
            && ckpt.alpha_terms == alpha_terms
            && ckpt.ip1 > 0 && ckpt.ip1 <= (size_t)msbnp1
            && ckpt.result.capacity_bits == term_count) {
            result = ckpt.result;
            ip1 = ckpt.ip1;
            index = (unsigned)(msbnp1 - ip1);
            calc_trace::log("excess_power(p=" + std::to_string(p) + "): resuming from checkpoint at bit "
                + std::to_string(index) + "/" + std::to_string(msbnp1));
        }
    }

    while (!log_queue_.push({(unsigned)index, msbnp1, a.bit_count, result.bit_count})) {
        std::this_thread::sleep_for(std::chrono::microseconds(10));
    }
    // Both kinds of step in the loop below (squaring, and squaring then multiplying by a) apply a
    // sparse linear map; for large algebras they're spread over all available cores (see
    // sparse_apply_pool.hpp).
    // The pool's threads exist (spinning) only for the duration of this loop.
    std::unique_ptr<sparse_apply_pool> pool = make_pool(term_count);

    time_t last_push_time = time(nullptr);
    while (ip1 > 0) {
        const bool is_last = (ip1 == 1);
        // Checking the wall clock is cheap (a vDSO read, no real syscall), but there's still no
        // reason to do it more often than every MASK+1 iterations. Once we do check, only
        // actually push — and only then need the freshly-recomputed bit_count for it — if
        // PROGRESS_LOG_SECONDS of real time have passed since the last push. The previous
        // fixed "every 64 iterations" schedule fired far more often than the logger's own 60s
        // threshold could ever use, for large term_count — that's wasted pushes and wasted
        // popcount scans with nothing shown for it.
        time_t now = 0;
        bool due = false;
        if (!((index + 1) & MASK)) {
            now = time(nullptr);
            due = now - last_push_time >= PROGRESS_LOG_SECONDS;
        }
        const bool need_bit_count = is_last || due;
        if (vn[ip1-1]) {
            apply_table_step(result, square_times_a_table, accumulator, need_bit_count, pool.get());
        } else {
            square_step(result, need_bit_count, pool.get());
        }
        index++;
        if (due) { // Send progress update
            last_push_time = now;
            while (!log_queue_.push({index, msbnp1, a.bit_count, result.bit_count})) {
                std::this_thread::sleep_for(std::chrono::microseconds(10));
            }
            // Piggyback the checkpoint save on this same wall-clock-throttled interval — no
            // separate timer/thread needed. ip1-1 (rather than the current, not-yet-decremented
            // ip1) is what the *next* iteration will see as ip1, matching where `result` above
            // actually stands right now.
            excess_power_checkpoint ckpt;
            ckpt.p = p;
            ckpt.excess_trying = excess_trying;
            ckpt.q_components = q_components;
            ckpt.term_count = term_count;
            ckpt.testpow = n;
            ckpt.alpha_terms = alpha_terms;
            ckpt.ip1 = ip1 - 1;
            ckpt.result = result;
            ckpt.save();
        }
        ip1--;
    }
    pool.reset(); // stop the spinning workers before handing back to the caller
    while (!log_queue_.push({msbnp1, msbnp1, a.bit_count, result.bit_count})) {
        std::this_thread::sleep_for(std::chrono::microseconds(10));
    }
    calculation_done_ = true;
    while (!log_queue_.push({UNSIGNED_MAX, 0, 0, 0})) { // Signal completion to logger
        std::this_thread::sleep_for(std::chrono::microseconds(10));
    }

    excess_power_checkpoint::remove(p); // this trial is done (successfully or not) either way
    res = result;
    return;
}

// a must already be sorted
uint32_t impartial_term_algebra::degree(const term_array& a) {
    std::unique_ptr<sparse_apply_pool> pool = make_pool(term_count);
    term_array respow = square(a, false); // bit_count is never read here
    uint32_t result = 1;
    while (respow != a) {
        square_step(respow, false, pool.get());
        result++;
    }
    return result;
}

// a must already be sorted
void impartial_term_algebra::q_set_degree(const term_array& a, uint32_t& res) {
    std::unique_ptr<sparse_apply_pool> pool = make_pool(term_count); // see excess_power
    term_array respow = square(a, true); // logged unconditionally right after
    uint32_t result = 1;
    constexpr unsigned MASK = ((unsigned)1 << PUSH_INTERVAL) - 1; // only check the wall clock when first PUSH_INTERVAL bits are off

    while (!log_queue_.push({0, 0, respow.bit_count, 0})) {
        std::this_thread::sleep_for(std::chrono::microseconds(10));
    }
    time_t last_push_time = time(nullptr);
    while (respow != a) {
        // Same idea as excess_power's loop: only actually push (and only then need a fresh
        // bit_count) once PROGRESS_LOG_SECONDS have genuinely passed, not every fixed number of
        // iterations — degree() calls can run for a long time on large term_count too.
        time_t now = 0;
        bool due = false;
        if (!((result + 1) & MASK)) {
            now = time(nullptr);
            due = now - last_push_time >= PROGRESS_LOG_SECONDS;
        }
        square_step(respow, due, pool.get());
        result++;
        if (due) { // Send progress update
            last_push_time = now;
            while (!log_queue_.push({result, 0, respow.bit_count, 0})) {
                std::this_thread::sleep_for(std::chrono::microseconds(10));
            }
        }
    }
    // The loop's last squaring may not have refreshed bit_count (it's not known to be the last
    // iteration in advance, since the loop ends on a data-dependent condition) — this final log
    // line needs it accurate regardless.
    pool.reset(); // stop the spinning workers before handing back to the caller
    respow.bit_count = respow.recompute_bit_count();
    while (!log_queue_.push({result, result, respow.bit_count, 0})) {
        std::this_thread::sleep_for(std::chrono::microseconds(10));
    }
    calculation_done_ = true;
    while (!log_queue_.push({UNSIGNED_MAX, 0, 0, 0})) { // Signal completion to logger
        std::this_thread::sleep_for(std::chrono::microseconds(10));
    }

    res = result; return;
}