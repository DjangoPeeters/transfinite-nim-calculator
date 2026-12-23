#include "nt_funcs.hpp"
#include "prime_generator.hpp"
#include "../safeguard.hpp"

#include <cstdint>
#include <utility>
#include <iostream>

using std::cout;

namespace nt_funcs {
    uint16_t f(uint16_t p) {
        // 2 has no order modulo an even p (the loop below would never end)
        safeguard::check((p & 1) != 0 && p > 1, "f(" + std::to_string(p) + "): the order of 2 is only defined modulo an odd p > 1");
        uint16_t h = 1;
        uint16_t v = 2 % p;
        while (v != 1) {
            h++;
            v = (v << 1) % p;
        }
        return h;
    }

    // the same `uint32_t` as the one from `impartial_term_algebra::term_count`
    bool div_2_pow_min_1(uint16_t p, uint32_t pow2) {
        safeguard::check(p != 0, "div_2_pow_min_1: p = 0");
        uint16_t v = 1;
        for (uint32_t i = 0; i < pow2; i++) v = (v << 1) % p;
        return v == 1;
    }

    std::pair<uint16_t, uint16_t> max_pow_min_prime_div(uint16_t n) {
        if (n == 0) {cout << "Error: 0 is divisible by every prime power"; fflush(stdout); while(1);}
        if (n == 1) return {2, 1};

        uint16_t p = 1;
        // n + 1 as uint16_t would wrap to 0 for n = 65535 (and find no prime at all)
        safeguard::check(n != UINT16_MAX, "max_pow_min_prime_div(65535): primes beyond 16 bits aren't supported");
        for (const auto p1 : prime_generator::primes(2, n + 1)) {
            if (n % p1 == 0) {
                p = p1;
                break;
            }
        }

        uint16_t q = p;
        while (n % (q * p) == 0) q *= p;
        return {p, q};
    }

    // q should be a non-trivial prime power
    std::pair<uint16_t, uint16_t> prime_pow(uint16_t q) {
        uint16_t p = 1;
        safeguard::check(q != UINT16_MAX, "prime_pow(65535): primes beyond 16 bits aren't supported");
        for (const auto p1 : prime_generator::primes(2, q + 1)) {
            if (q % p1 == 0) {
                p = p1;
                break;
            }
        }
        if (p == 1) {cout << "Error: q is not a non-trivial prime power"; fflush(stdout); while(1);}

        uint16_t e = 1;
        uint32_t pe = p; // 32 bits: the last multiplication can pass 65535 when q isn't a power of p
        while (pe < q) {
            e++;
            pe *= p;
        }
        if (pe != q) {cout << "Error: q is not a non-trivial prime power"; fflush(stdout); while(1);}
        return {p, e};
    }

    bool is_3_pow(uint16_t n) {
        if (n == 0) return false;
        uint32_t curpow = 1; // 32 bits: 3^11 > 65535, so a 16-bit power wraps for n > 3^10 and may never reach n
        while (curpow < n) curpow *= 3;
        return curpow == n;
    }
};