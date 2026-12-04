#include "acutest.h"
#include "../src/alpha_calc/calculation_logger.hpp"
#include "../src/alpha_calc/constants.hpp"
#include "../src/alpha_calc/impartial_term_algebra.hpp"
#include "../src/alpha_calc/important_funcs.hpp"
#include "../src/alpha_calc/ring_buffer_queue.hpp"
#include "../src/number_theory/nt_funcs.hpp"
#include "../src/number_theory/prime_generator.hpp"
#include "../src/www_nim_calc/fin_nim.hpp"
#include "../src/www_nim_calc/kappa_component.hpp"
#include "../src/www_nim_calc/ww.hpp"
#include "../src/www_nim_calc/www.hpp"
#include "../src/www_nim_calc/www_nim.hpp"
#include "../src/misc.hpp"

#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <utility>
#include <vector>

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

// should we constants.hpp, calculation_logger.hpp, ring_buffer_queue.hpp?

TEST_LIST = {
    { "test miscelaneous", test_miscelaneous },
    { "test prime generator", test_prime_generator },
    { "test number theoretic functions", test_nt_funcs },
    { "test finite nimbers", test_fin_nim },
    { "test kappa components", test_kappa_component },
    { "test ordinals below w^w", test_ww },
    { "test ordinals below w^(w^w)", test_www },
    { "test nimbers below w^(w^w)", test_www_nim },
    { "test important functions", test_important_funcs },
    { "test impartial term algebra", test_impartial_term_algebra },
    { NULL, NULL }     /* zeroed record marking the end of the list */
};