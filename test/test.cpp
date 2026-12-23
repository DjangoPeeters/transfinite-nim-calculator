#include "acutest.h"
#include "../src/alpha_calc/calc_trace.hpp"
#include "../src/alpha_calc/calculation_logger.hpp"
#include "../src/alpha_calc/constants.hpp"
#include "../src/alpha_calc/excess_power_checkpoint.hpp"
#include "../src/alpha_calc/impartial_term_algebra.hpp"
#include "../src/alpha_calc/important_funcs.hpp"
#include "../src/kummer_lift/kummer_lift.hpp"
#include "../src/alpha_calc/ring_buffer_queue.hpp"
#include "../src/alpha_calc/sparse_apply_pool.hpp"
#include "../src/number_theory/nt_funcs.hpp"
#include "../src/number_theory/prime_generator.hpp"
#include "../src/www_nim_calc/fin_nim.hpp"
#include "../src/www_nim_calc/kappa_component.hpp"
#include "../src/www_nim_calc/ww.hpp"
#include "../src/www_nim_calc/www.hpp"
#include "../src/www_nim_calc/www_nim.hpp"
#include "../src/misc.hpp"
#include "../src/safeguard.hpp"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <utility>
#include <vector>
#include <unistd.h> // truncate, fork
#include <sys/wait.h> // waitpid

using namespace prime_generator;
using namespace fin_nim;
using namespace www_nim;
using important_funcs::excess;
using important_funcs::q_set;
using std::cout;
using std::vector;

// A fresh, empty logs directory for one test (acutest runs each test in its own process), so
// nothing is read from a cache left by an earlier run: every excess / Q-set / algebra value below
// is really computed. Never the repo's real logs/, which holds genuinely accumulated data.
static std::string fresh_logs_dir() {
    ensure_dir_exists("test_logs");
    char tmpl[] = "test_logs/run_XXXXXX";
    char* dir = mkdtemp(tmpl);
    TEST_ASSERT(dir != nullptr);
    return std::string(dir);
}

static void remove_logs_dir(const std::string& dir) {
    if (std::system(("rm -rf '" + dir + "'").c_str()) != 0) {
        cout << "warning: could not remove " << dir << "\n";
    }
}

void test_miscelaneous(void) {
    TEST_CHECK(strtou16("123") == (uint16_t)123);
    TEST_CHECK(strtou32("0123") == (uint32_t)123);
    TEST_CHECK(strtosize("00123") == (size_t)123);
}

void test_prime_generator(void) {
    TEST_CHECK(nth_prime(1) == 2);
    TEST_CHECK(nth_prime(2) == 3);
    TEST_CHECK(nth_prime(3) == 5);

    TEST_CHECK(prime_pi(100) == 25);

    for (const uint16_t p : primes(10, 100)) {
        TEST_CHECK(10 < p && p < 100);
    }
}

void test_nt_funcs(void) {
    TEST_CHECK(nt_funcs::f(3) == 2);
    TEST_CHECK(nt_funcs::f(5) == 4);
    TEST_CHECK(nt_funcs::f(7) == 3);
    TEST_CHECK(nt_funcs::f(9) == 6);

    TEST_CHECK(!nt_funcs::div_2_pow_min_1(11,19));
    TEST_CHECK(nt_funcs::div_2_pow_min_1(11,20));
    TEST_CHECK(!nt_funcs::div_2_pow_min_1(11,21));

    TEST_CHECK(!nt_funcs::is_3_pow(242));
    TEST_CHECK(nt_funcs::is_3_pow(243));
    TEST_CHECK(!nt_funcs::is_3_pow(244));

    TEST_CHECK(nt_funcs::max_pow_min_prime_div(2*2*3) == (std::pair<uint16_t, uint16_t>{2, 2*2}));
    TEST_CHECK(nt_funcs::max_pow_min_prime_div(3*3*7) == (std::pair<uint16_t, uint16_t>{3, 3*3}));
    TEST_CHECK(nt_funcs::max_pow_min_prime_div(5*5*13) == (std::pair<uint16_t, uint16_t>{5, 5*5}));

    TEST_CHECK(nt_funcs::prime_pow(2) == (std::pair<uint16_t, uint16_t>{2, 1}));
    TEST_CHECK(nt_funcs::prime_pow(3*3) == (std::pair<uint16_t, uint16_t>{3, 2}));
    TEST_CHECK(nt_funcs::prime_pow(5*5*5) == (std::pair<uint16_t, uint16_t>{5, 3}));
}

void test_fin_nim(void) {
    for (int i = 0; i < 7; i++) {
        TEST_CHECK(fin_nim_add(1 << i,1 << (i + 1)) == (1 << i) + (1 << (i + 1)));
    }

    TEST_CHECK(fin_nim_mul(2,2) == 3);
    TEST_CHECK(fin_nim_mul(2,3) == 1);
    TEST_CHECK(fin_nim_mul(2,4) == 8);

    TEST_CHECK(fin_to_2_pow(123456) == (std::vector<uint8_t>{16, 15, 14, 13, 9, 6}));
}

void test_kappa_component(void) {
    kappa_component kc(1, 2, 3);
    TEST_CHECK(kc.get_exponent() == 3);
    TEST_CHECK(kc.get_k() == 1);
    TEST_CHECK(kc.get_n() == 2);
    TEST_CHECK(kc.get_p() == 5);

    kappa_component kc1(kc);
    TEST_CHECK(kc1.get_exponent() == 3);
    TEST_CHECK(kc1.get_k() == 1);
    TEST_CHECK(kc1.get_n() == 2);
    TEST_CHECK(kc1.get_p() == 5);

    TEST_CHECK(kc == kc1);

    kappa_component kc2(2, 3, 4);
    TEST_CHECK(kc > kc2);

    kc2 = kc1;
    TEST_CHECK(kc == kc2);
}

void test_ww(void) {
    ww zero = 0;
    ww one(1);
    ww two = ww(2);
    TEST_CHECK(zero < one);
    TEST_CHECK(two > zero);
    TEST_CHECK(one == one);
    TEST_CHECK(one <= two);

    ww result = two * two + two;
    TEST_CHECK(result != two);
    ww result_copy = result;
    TEST_CHECK(result_copy == 6);

    result += one;
    TEST_CHECK(result == 7);

    ww omega({{1, 1}});
    TEST_CHECK(zero < omega);
    TEST_CHECK(one < omega);
    TEST_CHECK(two < omega);
    TEST_CHECK(result < omega);
    TEST_CHECK(omega == ww());

    result += omega;
    TEST_CHECK(result == omega);
    result_copy = result_copy * omega;
    TEST_CHECK(result_copy == omega);
}

void test_www(void) {
    www zero = 0;
    www one(1);
    www two = www(2);
    TEST_CHECK(zero < one);
    TEST_CHECK(two > zero);
    TEST_CHECK(one == one);
    TEST_CHECK(one <= two);

    www result = two * two + two;
    TEST_CHECK(result != two);
    www result_copy = result;
    TEST_CHECK(result_copy == 6);

    result += one;
    TEST_CHECK(result == 7);

    www omega({{ww(1), 1}});
    TEST_CHECK(zero < omega);
    TEST_CHECK(one < omega);
    TEST_CHECK(two < omega);
    TEST_CHECK(result < omega);
    TEST_CHECK(omega == www(ww()));

    result += omega;
    TEST_CHECK(result == omega);
    result_copy = result_copy * omega;
    TEST_CHECK(result_copy == omega);
}

void test_www_nim(void) {
    logs_dir = fresh_logs_dir(); // alpha() computes excesses; never use the real logs/
    important_funcs::init();
    TEST_CHECK(alpha(2).result == 0);
    TEST_CHECK(alpha(3).result == 2);
    TEST_CHECK(alpha(5).result == 4);
    TEST_CHECK(alpha(7).result == ww() + 1);
    TEST_CHECK(alpha(11).result == www() + 1);
    TEST_CHECK(alpha(47).result == www({{ww({{7,1}}),1}}) + 1);
    
    TEST_CHECK(kappa(4) == 4);
    TEST_CHECK(kappa(8) == 16);
    TEST_CHECK(kappa(3) == ww());
    TEST_CHECK(kappa(9) == ww({{3,1}}));
    TEST_CHECK(kappa(5) == www());

    TEST_CHECK(www_nim_add(1, 2) == 3);
    TEST_CHECK(www_nim_add(ww(), ww()*2 + 1) == ww()*3 + 1);

    TEST_CHECK(www_nim_mul(2, 3) == 1);
    TEST_CHECK(www_nim_mul(ww(), ww()*ww()) == 2);
    TEST_CHECK(www_nim_mul(www(), www()*www()*www()*www()) == 4);

    TEST_CHECK(www_nim_square(2) == 3);
    TEST_CHECK(www_nim_square(4) == 6);
    TEST_CHECK(www_nim_square(ww()) == ww()*ww());
    TEST_CHECK(www_nim_square(ww() + 2) == ww()*ww() + 3);

    TEST_CHECK(www_nim_pow(ww(), 3) == 2);
    TEST_CHECK(www_nim_pow(ww(), 4) == ww()*2);
    TEST_CHECK(www_nim_pow(www(), 5) == 4);
    TEST_CHECK(www_nim_pow(www()*ww(), 15) == 9);

    remove_logs_dir(logs_dir);
}

void test_important_funcs(void) {
    logs_dir = fresh_logs_dir();
    important_funcs::init();

    // Excess of alpha_p over kappa_{f(p)}: Lenstra's table (4.1) for p < 43, the logs beyond.
    const vector<std::pair<uint16_t, uint8_t>> expected_excess{
        {2, 0}, {3, 0}, {5, 0}, {7, 1}, {11, 1}, {13, 0}, {17, 0}, {19, 4}, {23, 1}, {29, 0},
        {31, 1}, {37, 0}, {41, 1}, {43, 1}, {47, 1}, {53, 1}};
    for (const auto& pe : expected_excess) {
        const excess_return first = excess(pe.first);
        TEST_CHECK(!first.failed);
        TEST_CHECK_(first.result == pe.second, "excess(%u) = %u, expected %u",
                    (unsigned)pe.first, (unsigned)first.result, (unsigned)pe.second);
        TEST_CHECK_(!first.used_cache, "excess(%u) was computed, not cached", (unsigned)pe.first);
        const excess_return again = excess(pe.first); // now from the in-process cache
        TEST_CHECK(again.result == first.result);
        if (pe.first != 2) { // excess(2) = 0 is a constant, never cached
            TEST_CHECK_(again.used_cache, "excess(%u) cached on second call", (unsigned)pe.first);
        }
    }

    TEST_CHECK(q_set(2).second == vector<uint16_t>{});
    TEST_CHECK(q_set(3).second == vector<uint16_t>{2});
    TEST_CHECK(q_set(5).second == vector<uint16_t>{4});
    TEST_CHECK(q_set(7).second == vector<uint16_t>{3});
    TEST_CHECK(q_set(11).second == vector<uint16_t>{5});
    TEST_CHECK(q_set(13).second == vector<uint16_t>({4, 3}));
    TEST_CHECK(q_set(17).second == vector<uint16_t>{8});
    TEST_CHECK(q_set(19).second == vector<uint16_t>{9});
    TEST_CHECK(q_set(31).second == vector<uint16_t>{5});   // f(31) = 5
    TEST_CHECK(q_set(37).second == vector<uint16_t>({4, 9})); // f(37) = 36

    remove_logs_dir(logs_dir);
}

// The memory guard: algebra_memory_estimate() and MAX_MEMORY_BYTES.
void test_memory_limit(void) {
    // alpha(653)'s algebra: term_count 2*2*3*3*3*3*163 = 52812, and sum(l - 1) over the components
    // 1+1+2+2+2+2+162 = 172 rows of q_power_times_term_table per term. Measured peak: 144 MB.
    const vector<uint16_t> comps653{2, 4, 3, 9, 27, 81, 163};
    const uint64_t est = algebra_memory_estimate(comps653);
    TEST_CHECK_(est == 16ull * 52812 * 172 + 64ull * 52812, "estimate %llu", (unsigned long long)est);
    TEST_CHECK_(est > 120000000ull && est < 180000000ull, "estimate %llu near the measured 144 MB",
                (unsigned long long)est);
    // Order and duplicates don't matter (callers pass merged, possibly repeated component lists).
    TEST_CHECK(algebra_memory_estimate({163, 81, 2, 27, 4, 9, 3, 2, 4}) == est);
    // alpha(7109)'s algebra: 1818 * 2366964 rows, past 2^32 -- the estimate must not wrap.
    TEST_CHECK(algebra_memory_estimate({2, 4, 3, 9, 37, 1777}) > 16ull * 4294967296ull);

    logs_dir = fresh_logs_dir();
    important_funcs::init();
    const uint64_t saved = MAX_MEMORY_BYTES;

    // Over the budget: excess(7) fails, at its first algebra (excess(3)'s, on the way), as an
    // own-limit failure reported in GB...
    MAX_MEMORY_BYTES = 1;
    calc_trace::reset_own_limit_failure();
    const excess_return over = excess(7);
    TEST_CHECK(over.failed);
    const std::string why = calc_trace::last_own_limit_failure();
    TEST_CHECK_(why == "excess(3) needs 0.0 GB", "failure description: %s", why.c_str());

    // ...and isn't cached as a failure: with the budget lifted it computes normally.
    MAX_MEMORY_BYTES = 0;
    const excess_return ok = excess(7);
    TEST_CHECK(!ok.failed);
    TEST_CHECK(ok.result == 1);

    MAX_MEMORY_BYTES = saved;
    remove_logs_dir(logs_dir);
}

// --- impartial_term_algebra checks ---------------------------------------------------------

static term_array alg_add(const term_array& a, const term_array& b) {
    term_array r(a);
    b.for_each_set_bit([&](uint32_t i) { r.flip(i); });
    return r;
}

static term_array alg_one(uint32_t term_count) {
    term_array r(term_count);
    r.set(0);
    return r;
}

static bool alg_eq(const term_array& a, const term_array& b) { return !(a != b); }

static bool alg_is_zero(const term_array& a) { return a.recompute_bit_count() == 0; }

// A random element with up to `max_terms` terms (deterministic: fixed-seed generator).
static term_array alg_random(uint32_t term_count, std::mt19937& rng, unsigned max_terms) {
    term_array r(term_count);
    const unsigned k = 1 + rng() % max_terms;
    for (unsigned j = 0; j < k; j++) r.flip(rng() % term_count);
    return r;
}

// The nimber a term array stands for, computed with the independent www_nim arithmetic: term t
// is the monomial prod_i kappa(c_i)^(e_i), e_i the mixed-radix digits of t.
static www alg_to_www(const impartial_term_algebra& algebra, const term_array& a) {
    const vector<uint16_t>& comps = algebra.get_q_components();
    const uint32_t* basis = algebra.get_basis();
    www sum(0u);
    a.for_each_set_bit([&](uint32_t t) {
        www mono(1u);
        for (size_t i = 0; i < comps.size(); i++) {
            const uint32_t radix = basis[i + 1] / basis[i];
            const uint32_t e = (t / basis[i]) % radix;
            if (e != 0) mono = www_nim_mul(mono, www_nim_pow(kappa(comps[i]), e));
        }
        sum = www_nim_add(sum, mono);
    });
    return sum;
}

// Field and consistency checks on the algebra generated by the kappa(q), q in `components`
// (which must be closed under primitive_components). `cross_terms` bounds the size of the
// random elements that are also cross-checked against www_nim (that arithmetic is slow).
static void check_algebra(vector<uint16_t> components, unsigned samples, unsigned cross_terms) {
    ring_buffer_calculation_queue log_queue;
    std::atomic<bool> calculation_done{false};
    impartial_term_algebra algebra(log_queue, calculation_done, components);
    calculation_logger logger(log_queue, calculation_done, logs_dir + "/calculation.log");

    const uint32_t T = algebra.get_term_count();
    TEST_ASSERT(T != 0); // construction succeeded
    TEST_CHECK(T == term_count_calc(components));
    const cpp_int field_size = cpp_int(1) << T;
    const term_array one = alg_one(T);
    std::mt19937 rng(12345u + T);

    // Generators: kappa(q)^l is what Lenstra says, checked in www_nim (independent of the table).
    const vector<uint16_t>& comps = algebra.get_q_components();
    const uint32_t* basis = algebra.get_basis();
    for (size_t i = 0; i < comps.size(); i++) {
        term_array k(T);
        k.set(basis[i]);
        TEST_CHECK(alg_to_www(algebra, k) == kappa(comps[i]));
        const uint16_t l = (uint16_t)(basis[i + 1] / basis[i]);
        TEST_CHECK_(alg_to_www(algebra, algebra.power(k, l)) == www_nim_pow(kappa(comps[i]), l),
                    "kappa(%u)^%u", (unsigned)comps[i], (unsigned)l);
    }

    for (unsigned s = 0; s < samples; s++) {
        const term_array a = alg_random(T, rng, 1 + T / 3);
        const term_array b = alg_random(T, rng, 1 + T / 3);
        const term_array c = alg_random(T, rng, 1 + T / 3);
        const term_array ab = algebra.multiply(a, b);
        TEST_CHECK(alg_eq(ab, algebra.multiply(b, a)));                                // commutative
        TEST_CHECK(alg_eq(algebra.multiply(ab, c), algebra.multiply(a, algebra.multiply(b, c)))); // associative
        TEST_CHECK(alg_eq(algebra.multiply(a, alg_add(b, c)),
                          alg_add(ab, algebra.multiply(a, c))));                          // distributive
        TEST_CHECK(alg_eq(algebra.multiply(a, one), a));                               // unit
        TEST_CHECK(alg_eq(algebra.square(a, true), algebra.multiply(a, a)));
        TEST_CHECK(alg_eq(algebra.power(a, field_size), a));                           // a^(2^T) = a
        if (!alg_is_zero(a)) {
            TEST_CHECK(alg_eq(algebra.power(a, field_size - 1), one));                // a field
        }
        // Products agree with www_nim on small elements.
        const term_array x = alg_random(T, rng, cross_terms);
        const term_array y = alg_random(T, rng, cross_terms);
        TEST_CHECK(alg_to_www(algebra, algebra.multiply(x, y)) ==
                   www_nim_mul(alg_to_www(algebra, x), alg_to_www(algebra, y)));
    }
}

void test_impartial_term_algebra(void) {
    logs_dir = fresh_logs_dir();
    important_funcs::init();

    check_algebra({2, 4, 3, 5}, 20, 4);       // kappa(5)^5 = alpha_5 = 4
    check_algebra({2, 3, 7}, 20, 4);          // alpha_7 = omega + 1 (excess 1)
    check_algebra({2, 4, 3, 9, 19}, 6, 2);    // alpha_19 = omega^3 + 4 (excess 4)
    check_algebra({2, 4, 8, 16}, 10, 4);      // finite field 2^(2^4)

    remove_logs_dir(logs_dir);
}

// --- excess_power checks ---------------------------------------------------------------------

// excess_power(a, n). Nothing drains the algebra's log queue in these tests: each call pushes only
// a handful of progress records, far below the ring size, so no logger thread is needed.
static term_array run_excess_power(impartial_term_algebra& algebra, const term_array& a, const cpp_int& n,
                                   uint16_t p, uint8_t excess_trying) {
    term_array res;
    algebra.excess_power(a, n, res, p, excess_trying);
    return res;
}

static bool file_exists(const std::string& path) {
    std::ifstream f(path);
    return f.good();
}

// excess_power (the hot, table-driven square-and-multiply loop) agrees with the plain power().
void test_excess_power(void) {
    logs_dir = fresh_logs_dir();
    important_funcs::init();

    // {components, sampled bases, random exponents}: power() is the slow reference here (a full
    // general multiply per set exponent bit), so the T = 684 algebra only gets the
    // exponents excess() actually uses.
    struct excess_case { vector<uint16_t> components; unsigned samples; int random_exponents; };
    const vector<excess_case> cases{
        {{2, 4, 3, 5}, 4, 4}, {{2, 3, 7}, 4, 4}, {{2, 4, 8, 16}, 4, 4}, {{2, 4, 3, 9, 19}, 1, 0}};
    for (const excess_case& ec : cases) {
        ring_buffer_calculation_queue log_queue;
        std::atomic<bool> calculation_done{false};
        vector<uint16_t> comps = ec.components; // the constructor takes a mutable reference
        impartial_term_algebra algebra(log_queue, calculation_done, comps);
        const uint32_t T = algebra.get_term_count();
        TEST_ASSERT(T != 0);
        const cpp_int order = (cpp_int(1) << T) - 1;
        std::mt19937 rng(777u + T);

        vector<cpp_int> exponents{0, 1, 2, 3};
        if (ec.random_exponents > 0) { exponents.push_back(order); exponents.push_back(order + 1); }
        for (uint32_t p : {3u, 5u, 7u, 17u, 257u, 524287u}) { // 2^19 - 1 divides 2^684 - 1
            if (order % p == 0) exponents.push_back(order / p); // the exponents excess() really uses
        }
        for (int k = 0; k < ec.random_exponents; k++) { // random exponents of up to 2T bits
            cpp_int n = 0;
            for (uint32_t b = 0; b < 2 * T; b += 32) n = (n << 32) | cpp_int(rng());
            exponents.push_back(n);
        }

        vector<term_array> bases, expected; // expected[s * |exponents| + e] = bases[s]^exponents[e]
        for (unsigned s = 0; s < ec.samples; s++) {
            bases.push_back(alg_random(T, rng, 1 + T / 4));
            for (const cpp_int& n : exponents) {
                expected.push_back(algebra.power(bases.back(), n));
                TEST_CHECK_(alg_eq(run_excess_power(algebra, bases.back(), n, 3, 0), expected.back()),
                            "excess_power == power, T=%u, n has %u bits", (unsigned)T,
                            n.is_zero() ? 0u : (unsigned)msb(n) + 1);
            }
        }
        // No checkpoint is left behind once a trial finishes.
        TEST_CHECK(!file_exists(excess_power_checkpoint::file_path(3)));

        // Same with the multi-threaded loop forced on (these algebras are far below the size
        // where excess_power would choose it by itself).
        const uint32_t saved_min_words = PARALLEL_MIN_WORDS;
        const unsigned saved_threads = EXCESS_POWER_THREADS;
        const uint32_t saved_min_bits = PARALLEL_MIN_BITS;
        PARALLEL_MIN_WORDS = 0;
        PARALLEL_MIN_BITS = 0;
        EXCESS_POWER_THREADS = 4;
        for (size_t s = 0; s < bases.size(); s++) {
            for (size_t e = 0; e < exponents.size(); e++) {
                TEST_CHECK_(alg_eq(run_excess_power(algebra, bases[s], exponents[e], 3, 0),
                                   expected[s * exponents.size() + e]),
                            "threaded excess_power == power, T=%u", (unsigned)T);
            }
        }
        PARALLEL_MIN_WORDS = saved_min_words;
        PARALLEL_MIN_BITS = saved_min_bits;
        EXCESS_POWER_THREADS = saved_threads;
    }

    remove_logs_dir(logs_dir);
}

// sparse_apply_pool computes the same table application as the serial scatter loop, for every
// thread count, on a random sparse table large enough to have many scatter blocks.
void test_sparse_apply_pool(void) {
    std::mt19937 rng(99u);
    for (uint32_t T : {1u, 64u, 700u, 5000u, 20011u}) {
        flat_term_table table(T, T);
        for (uint32_t row = 0; row < T; row++) {
            term_array bits(T);
            const unsigned len = rng() % 12; // includes empty rows
            for (unsigned k = 0; k < len; k++) bits.flip(rng() % T);
            table.add_row(bits);
        }
        for (int sample = 0; sample < 3; sample++) {
            term_array x(T);
            const uint32_t set = sample == 0 ? T : 1 + rng() % T; // sample 0: every bit set
            for (uint32_t k = 0; k < set; k++) {
                if (sample == 0) x.set(k); else x.flip(rng() % T);
            }
            term_array expected(T);
            x.for_each_set_bit([&](uint32_t i) {
                table.for_each_set_bit_in_row(i, [&](uint32_t idx) { expected.flip_no_count(idx); });
            });
            const uint32_t saved_min_bits = PARALLEL_MIN_BITS;
            for (uint32_t min_bits : {0u, 64u, saved_min_bits}) { // threaded / either / mostly serial
                PARALLEL_MIN_BITS = min_bits;
                for (unsigned threads = 1; threads <= 7; threads++) {
                    sparse_apply_pool pool(threads, T);
                    term_array out(T);
                    for (int rep = 0; rep < 3; rep++) { // reuse: no state leaks between applications
                        pool.apply(x, table, out);
                        TEST_CHECK_(alg_eq(out, expected), "T=%u threads=%u min_bits=%u rep=%d",
                                    (unsigned)T, threads, (unsigned)min_bits, rep);
                    }
                }
            }
            PARALLEL_MIN_BITS = saved_min_bits;
        }
    }
}

// The multi-threaded table builds (q_power_times_term_table's levels, excess_power's fused table)
// give the same algebra as the single-threaded ones: an algebra built with threads forced on
// agrees with a serially built one on products, squares and excess_power.
void test_parallel_construction(void) {
    logs_dir = fresh_logs_dir();
    important_funcs::init();

    const vector<vector<uint16_t>> algebras{{2, 4, 3, 5}, {2, 3, 7}, {2, 4, 8, 16}, {2, 4, 3, 9, 19}};
    for (const auto& components : algebras) {
        ring_buffer_calculation_queue log_queue_s, log_queue_p;
        std::atomic<bool> done_s{false}, done_p{false};
        vector<uint16_t> comps_s = components, comps_p = components;
        impartial_term_algebra serial(log_queue_s, done_s, comps_s);

        const uint32_t saved_min_rows = PARALLEL_MIN_ROWS;
        PARALLEL_MIN_ROWS = 0;
        impartial_term_algebra parallel(log_queue_p, done_p, comps_p);
        const uint32_t T = serial.get_term_count();
        TEST_ASSERT(T != 0 && parallel.get_term_count() == T);
        std::mt19937 rng(2024u + T);

        for (int s = 0; s < 6; s++) {
            const term_array x = alg_random(T, rng, 1 + T / 3);
            const term_array y = alg_random(T, rng, 1 + T / 3);
            TEST_CHECK_(alg_eq(serial.multiply(x, y), parallel.multiply(x, y)), "multiply, T=%u", (unsigned)T);
            TEST_CHECK_(alg_eq(serial.square(x, false), parallel.square(x, false)), "square, T=%u", (unsigned)T);
        }
        // excess_power builds its fused table with threads too (still forced on here).
        const term_array a = alg_random(T, rng, 1 + T / 4);
        const cpp_int order = (cpp_int(1) << T) - 1;
        const vector<cpp_int> exps{cpp_int(5), cpp_int(order / 3), order};
        for (const cpp_int& n : exps) {
            term_array rs, rp;
            serial.excess_power(a, n, rs, 3, 0);
            parallel.excess_power(a, n, rp, 3, 0);
            TEST_CHECK_(alg_eq(rs, rp), "excess_power, T=%u", (unsigned)T);
        }
        PARALLEL_MIN_ROWS = saved_min_rows;
    }

    remove_logs_dir(logs_dir);
}

// degree() and q_set_degree() (the other two squaring loops) give the true degree of a over F_2 —
// the least d with a^(2^d) = a, checked with power() — both serially and with threads forced on.
void test_degree(void) {
    logs_dir = fresh_logs_dir();
    important_funcs::init();

    const vector<vector<uint16_t>> algebras{{2, 4, 3, 5}, {2, 3, 7}, {2, 4, 8, 16}, {2, 4, 3, 9, 19}};
    for (const auto& components : algebras) {
        ring_buffer_calculation_queue log_queue;
        std::atomic<bool> calculation_done{false};
        vector<uint16_t> comps = components;
        impartial_term_algebra algebra(log_queue, calculation_done, comps);
        const uint32_t T = algebra.get_term_count();
        TEST_ASSERT(T != 0);
        std::mt19937 rng(31u + T);

        vector<term_array> elements;
        elements.push_back(alg_one(T)); // degree 1
        for (size_t i = 0; i < comps.size(); i++) { // the generators kappa(q)
            term_array k(T);
            k.set(algebra.get_basis()[i]);
            k.bit_count = 1;
            elements.push_back(k);
        }
        for (int s = 0; s < 3; s++) {
            term_array r = alg_random(T, rng, 1 + T / 4);
            r.bit_count = r.recompute_bit_count();
            elements.push_back(r);
        }

        for (const term_array& a : elements) {
            if (alg_is_zero(a)) continue;
            const uint32_t d = algebra.degree(a);
            TEST_CHECK_(T % d == 0, "degree %u divides T=%u", (unsigned)d, (unsigned)T);
            TEST_CHECK(alg_eq(algebra.power(a, cpp_int(1) << d), a));
            for (uint32_t e = 1; e < d; e++) { // and no smaller one works (proper divisors suffice)
                if (d % e == 0) TEST_CHECK(!alg_eq(algebra.power(a, cpp_int(1) << e), a));
            }

            const uint32_t saved_min_words = PARALLEL_MIN_WORDS;
            const uint32_t saved_min_bits = PARALLEL_MIN_BITS;
            const unsigned saved_threads = EXCESS_POWER_THREADS;
            for (int threaded = 0; threaded < 2; threaded++) {
                PARALLEL_MIN_WORDS = threaded ? 0 : saved_min_words;
                PARALLEL_MIN_BITS = threaded ? 0 : saved_min_bits;
                EXCESS_POWER_THREADS = threaded ? 4 : 1;
                TEST_CHECK_(algebra.degree(a) == d, "degree, T=%u threaded=%d", (unsigned)T, threaded);
                uint32_t qd = 0;
                algebra.q_set_degree(a, qd);
                TEST_CHECK_(qd == d, "q_set_degree, T=%u threaded=%d", (unsigned)T, threaded);
            }
            PARALLEL_MIN_WORDS = saved_min_words;
            PARALLEL_MIN_BITS = saved_min_bits;
            EXCESS_POWER_THREADS = saved_threads;
        }
    }

    remove_logs_dir(logs_dir);
}

// A checkpoint on disk is resumed from when (and only when) it matches the trial exactly.
void test_excess_power_checkpoint(void) {
    logs_dir = fresh_logs_dir();
    important_funcs::init();

    vector<uint16_t> components{2, 4, 3, 9, 19};
    ring_buffer_calculation_queue log_queue;
    std::atomic<bool> calculation_done{false};
    impartial_term_algebra algebra(log_queue, calculation_done, components);
    const uint32_t T = algebra.get_term_count();
    TEST_ASSERT(T != 0);
    const uint16_t p = 19;
    const uint8_t excess_trying = 4;
    std::mt19937 rng(4242u);

    term_array a(T);
    a.set(0); // 1 + kappa: never 0 or 1, so distinct exponents below give distinct powers
    a.set(algebra.get_basis()[1]);
    a.bit_count = a.recompute_bit_count();
    cpp_int n = 0;
    for (uint32_t b = 0; b < T; b += 32) n = (n << 32) | cpp_int(rng());
    n |= cpp_int(1) << (T - 1); // exactly T bits
    const size_t bits = (size_t)msb(n) + 1;
    const term_array expected = algebra.power(a, n);

    // A checkpoint "after the top bits - ip1 bits of n" holds a^(n >> ip1). Plant a deliberately
    // different value, a^((n >> ip1) ^ 1), so the result proves the loop really resumed from the
    // file: it must come out as a^(n ^ (1 << ip1)), not a^n.
    const size_t ip1 = bits / 2;
    auto make_ckpt = [&]() {
        excess_power_checkpoint c;
        c.p = p;
        c.excess_trying = excess_trying;
        c.q_components = algebra.get_q_components();
        c.term_count = T;
        c.testpow = n;
        a.for_each_set_bit([&](uint32_t idx) { c.alpha_terms.push_back(idx); });
        c.ip1 = ip1;
        c.result = algebra.power(a, (n >> ip1) ^ 1);
        return c;
    };
    const term_array tampered = algebra.power(a, n ^ (cpp_int(1) << ip1));
    TEST_ASSERT(!alg_eq(tampered, expected));

    // Round trip through the file.
    {
        const excess_power_checkpoint c = make_ckpt();
        c.save();
        excess_power_checkpoint loaded;
        TEST_ASSERT(excess_power_checkpoint::try_load(p, loaded));
        TEST_CHECK(loaded.p == p && loaded.excess_trying == excess_trying);
        TEST_CHECK(loaded.q_components == c.q_components && loaded.term_count == T);
        TEST_CHECK(loaded.testpow == n && loaded.alpha_terms == c.alpha_terms && loaded.ip1 == ip1);
        TEST_CHECK(alg_eq(loaded.result, c.result));
        excess_power_checkpoint other;
        TEST_CHECK(!excess_power_checkpoint::try_load(p + 4, other)); // no file for 23
    }

    // Matching checkpoint: resumed, and removed afterwards.
    TEST_CHECK(alg_eq(run_excess_power(algebra, a, n, p, excess_trying), tampered));
    TEST_CHECK(!file_exists(excess_power_checkpoint::file_path(p)));

    // Any mismatch: ignored, computed from scratch.
    for (int field = 0; field < 4; field++) {
        excess_power_checkpoint c = make_ckpt();
        cpp_int run_n = n;
        uint8_t run_excess = excess_trying;
        if (field == 0) run_excess = excess_trying + 1;      // a different trial of excess(p)
        if (field == 1) { c.testpow = n + 2; }               // a different exponent
        if (field == 2) { c.alpha_terms.push_back(1); }      // a different base
        if (field == 3) { c.ip1 = bits + 1; }                // out of range position
        c.save();
        TEST_CHECK_(alg_eq(run_excess_power(algebra, a, run_n, p, run_excess), expected),
                    "mismatched checkpoint (field %d) ignored", field);
        TEST_CHECK(!file_exists(excess_power_checkpoint::file_path(p)));
    }

    // A truncated file is treated as no checkpoint.
    {
        make_ckpt().save();
        const std::string path = excess_power_checkpoint::file_path(p);
        TEST_ASSERT(truncate(path.c_str(), 20) == 0);
        excess_power_checkpoint loaded;
        TEST_CHECK(!excess_power_checkpoint::try_load(p, loaded));
        TEST_CHECK(alg_eq(run_excess_power(algebra, a, n, p, excess_trying), expected));
    }

    remove_logs_dir(logs_dir);
}

// should we constants.hpp, calculation_logger.hpp, ring_buffer_queue.hpp?

// The Kummer lift (src/kummer_lift) against Lenstra's excess as recorded in logs/. For each prime
// below, the Q-set is a single odd prime power, so candidate 0 (kappa_q itself) is provably a p-th
// power, and candidate 1 is the recorded excess, so it must not be one. Each prime is run with one
// level, then with the second level forced (NIM_LIFT_TWO_K=1) and threaded Frobenius columns.
void test_kummer_lift(void) {
    // {r, Q-set of r, excess of r}: every value the lifts below ask for, copied from logs/
    static const struct { uint16_t r; std::vector<uint16_t> q; uint8_t e; } recs[] = {
        {3, {2}, 0}, {5, {4}, 0}, {7, {3}, 1}, {11, {5}, 1}, {13, {4, 3}, 0}, {23, {11}, 1},
        {29, {4, 7}, 0}, {41, {5}, 1}, {47, {23}, 1}, {53, {13}, 1}, {59, {29}, 1}, {83, {41}, 1},
        {127, {7}, 1}, {3049, {127}, 1}, {3541, {59}, 1}, {6361, {53}, 1},
    };
    kummer_lift::providers pr;
    pr.q_set = [](uint16_t r, std::vector<uint16_t>& out) {
        for (const auto& x : recs) if (x.r == r) { out = x.q; return true; }
        return false;
    };
    pr.excess = [](uint16_t r, uint8_t& out) {
        for (const auto& x : recs) if (x.r == r) { out = x.e; return true; }
        return false;
    };
    const uint16_t primes[] = {47, 83, 3049, 3541, 6361};
    const char* saved_two_k = std::getenv("NIM_LIFT_TWO_K");
    const char* saved_threads = std::getenv("NIM_LIFT_THREADS");
    const std::string two_k = saved_two_k ? saved_two_k : "", threads = saved_threads ? saved_threads : "";
    for (int pass = 0; pass < 2; pass++) {
        if (pass == 0) { setenv("NIM_LIFT_TWO_K", "100000000", 1); setenv("NIM_LIFT_THREADS", "1", 1); }
        else { setenv("NIM_LIFT_TWO_K", "1", 1); setenv("NIM_LIFT_THREADS", "2", 1); }
        for (const auto p : primes) {
            std::string info;
            TEST_CHECK(kummer_lift::test(p, 0, pr, &info) == 0);
            TEST_MSG("p = %u, candidate 0, pass %d: %s", (unsigned)p, pass, info.c_str());
            const bool two_levels = info.find("two levels") != std::string::npos;
            TEST_CHECK(kummer_lift::test(p, 1, pr, &info) == 1);
            TEST_MSG("p = %u, candidate 1, pass %d: %s", (unsigned)p, pass, info.c_str());
            if (pass == 1) {
                TEST_CHECK(two_levels);
                TEST_MSG("p = %u: the second level was not used: %s", (unsigned)p, info.c_str());
            }
        }
    }
    if (saved_two_k) setenv("NIM_LIFT_TWO_K", two_k.c_str(), 1); else unsetenv("NIM_LIFT_TWO_K");
    if (saved_threads) setenv("NIM_LIFT_THREADS", threads.c_str(), 1); else unsetenv("NIM_LIFT_THREADS");

    // A value the planner needs but cannot get: the lift declines (-1) instead of guessing.
    kummer_lift::providers none;
    none.q_set = [](uint16_t, std::vector<uint16_t>&) { return false; };
    none.excess = [](uint16_t, uint8_t&) { return false; };
    TEST_CHECK(kummer_lift::test(47, 1, none) == -1);
}

// Whether `fn`, run in a child process, stops the way a safeguard does: exit code
// safeguard::EXIT_CODE (its message goes to the child's stdout/stderr).
template <typename Fn>
static bool stops_with_safeguard(Fn fn) {
    std::cout.flush();
    const pid_t pid = fork();
    if (pid == 0) {
        // keep the expected "SAFEGUARD FAILED" messages out of the test report
        if (!std::freopen("/dev/null", "w", stdout) || !std::freopen("/dev/null", "w", stderr)) std::_Exit(1);
        fn();
        std::_Exit(0); // didn't stop
    }
    int status = 0;
    if (pid < 0 || waitpid(pid, &status, 0) != pid) return false;
    return WIFEXITED(status) && WEXITSTATUS(status) == safeguard::EXIT_CODE;
}

void test_safeguards(void) {
    // in range: the plain result
    TEST_CHECK(safeguard::add<uint8_t>(254, 1, "t") == 255);
    TEST_CHECK(safeguard::sub<uint16_t>(5, 5, "t") == 0);
    TEST_CHECK(safeguard::mul<uint32_t>(65536, 65535, "t") == 4294901760u);
    TEST_CHECK(safeguard::narrow<uint16_t>((uint64_t)65535, "t") == 65535);

    // out of range: the program stops instead of wrapping around
    TEST_CHECK(stops_with_safeguard([] { safeguard::add<uint8_t>(255, 1, "test add"); }));
    TEST_CHECK(stops_with_safeguard([] { safeguard::sub<uint16_t>(0, 1, "test sub"); }));
    TEST_CHECK(stops_with_safeguard([] { safeguard::mul<uint16_t>(300, 300, "test mul"); }));
    TEST_CHECK(stops_with_safeguard([] { safeguard::narrow<uint16_t>((uint64_t)65536, "test narrow"); }));
    TEST_CHECK(stops_with_safeguard([] { safeguard::check(false, "test check"); }));
    TEST_CHECK(!stops_with_safeguard([] { safeguard::check(true, "test check"); }));

    // record parsing: strict, no silent wrap-around
    TEST_CHECK(strtou8("255") == 255);
    TEST_CHECK(strtou16("65535") == 65535);
    TEST_CHECK(stops_with_safeguard([] { strtou8("256"); }));
    TEST_CHECK(stops_with_safeguard([] { strtou16("65536"); }));
    TEST_CHECK(stops_with_safeguard([] { strtou32("4294967296"); }));
    TEST_CHECK(stops_with_safeguard([] { strtou16("12a"); }));
    TEST_CHECK(stops_with_safeguard([] { strtou16(""); }));

    // number theory past 16 bits
    TEST_CHECK(nt_funcs::is_3_pow(59049)); // 3^10
    TEST_CHECK(!nt_funcs::is_3_pow(65535)); // used to wrap past 3^10 and never stop
    TEST_CHECK(nth_prime(6542) == 65521);
    TEST_CHECK(stops_with_safeguard([] { nth_prime(6543); })); // the next prime needs 17 bits
    TEST_CHECK(stops_with_safeguard([] { nt_funcs::f(2); })); // 2 has no order mod 2

    // a term_count past 32 bits saturates (and is then over every limit) instead of wrapping
    TEST_CHECK(term_count_calc({1999, 2003}) == (uint32_t)1999 * 2003);
    TEST_CHECK(term_count_calc({1999, 2003, 2011}) == TERM_COUNT_SATURATED);
    TEST_CHECK(algebra_memory_estimate({1999, 2003, 2011, 2017, 2027, 2029}) == UINT64_MAX);

    // finite nimbers and ordinals: overflow stops instead of wrapping
    TEST_CHECK(stops_with_safeguard([] { ww a(40000); ww b = a + a; (void)b; }));
    TEST_CHECK(stops_with_safeguard([] {
        try { uint256_t x = ((uint256_t)1) << 255; x = x + x; } // the uint256_t of www.hpp is checked
        catch (const std::overflow_error&) { safeguard::fail("test: uint256 overflow"); }
    }));
}

TEST_LIST = {
    { "test miscelaneous", test_miscelaneous },
    { "test safeguards", test_safeguards },
    { "test prime generator", test_prime_generator },
    { "test number theoretic functions", test_nt_funcs },
    { "test finite nimbers", test_fin_nim },
    { "test kappa components", test_kappa_component },
    { "test ordinals below w^w", test_ww },
    { "test ordinals below w^(w^w)", test_www },
    { "test nimbers below w^(w^w)", test_www_nim },
    { "test important functions", test_important_funcs },
    { "test impartial term algebra", test_impartial_term_algebra },
    { "test sparse apply pool", test_sparse_apply_pool },
    { "test excess power", test_excess_power },
    { "test degree", test_degree },
    { "test parallel construction", test_parallel_construction },
    { "test excess power checkpoint", test_excess_power_checkpoint },
    { "test memory limit", test_memory_limit },
    { "test kummer lift", test_kummer_lift },
    { NULL, NULL }     /* zeroed record marking the end of the list */
};