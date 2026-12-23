#ifndef KUMMER_LIFT_HPP
#define KUMMER_LIFT_HPP

// Fast p-th power test for Lenstra's excess candidates, used by important_funcs::excess().
//
// Theorem A (lean/TransfiniteNim/Sharpness): kappa_f + m is not a p-th power iff its norm down to
// GF(2^f) is not a p-th power there. Let q = l^a be the largest odd prime power in Q(f). When the
// rest of the candidate and alpha_l lie in K = GF(2^k) with l not dividing k (so the candidate's
// field has degree d = q*k), only K is built as an ordinary finite field (NTL). The big field is
// handled as L = K[Y]/(Y^q - alpha_l), with the candidate equal to Y + c:
// - Frob^f acts on L by Y -> c_1 * Y^(2^f mod q), so the norm to GF(2^f) takes O(log(d/f))
//   multiplications in L.
// - The final test N^((2^f-1)/p) != 1 then costs about f/5 multiplications instead of d/5.
// Lenstra's generators are built inside K from their relations (kappa_l^l = alpha_l,
// kappa_{l^i}^l = kappa_{l^(i-1)}, F_j^2 + F_j = prod_{i<j} F_i). Any root works, since every
// step is an irreducible extension.
//
// When K itself would still be large (degree over NIM_LIFT_TWO_K, default 2000), a second level
// is peeled off the same way: alpha_l = kappa_{q1} + a with a in a smaller K, so the candidate
// lives in K[Y][Z] with Y^q1 = alpha_{l1} and Z^q = Y + a. K shrinks by the factor q1, and since
// Frobenius on a coefficient costs O(deg K^2) bit operations, that is the step the second level
// pays for; the Kronecker-packed products are the same size either way.
//
// Two knobs on top of the limits NIM_LIFT_MAX_K and NIM_LIFT_MAX_D: NIM_LIFT_TWO_K is the degree
// above which a second level is used when one exists, and NIM_LIFT_MUL_DEPTH (default 2) is how
// many Karatsuba levels of the big polynomial products run on their own threads.
//
// test() returns -1 if the lift does not apply (or a needed value is unavailable), 0 if the
// candidate kappa_f + m is a p-th power, and 1 if it is not.

#include <cstdint>
#include <functional>
#include <string>
#include <vector>

namespace kummer_lift {
    struct providers {
        // Q-set of the prime r, i.e. kappa_set(f(r)); false if unavailable
        std::function<bool(uint16_t, std::vector<uint16_t>&)> q_set;
        // excess of the prime r; false if unavailable
        std::function<bool(uint16_t, uint8_t&)> excess;
        // folder for checkpoints of long two-level lifts (see NIM_LIFT_CHECKPOINT_MIN); empty: none
        std::string checkpoint_dir;
    };
    bool enabled(); // false when the environment variable NIM_NO_LIFT is set
    // true when NIM_LIFT_ONLY is set: excess() then gives up on a prime the lift does not cover
    // instead of falling back to the term algebra (for sweeps of the primes the lift reaches)
    bool only();
    int test(uint16_t p, uint8_t m, const providers& pr, std::string* info = nullptr);
}

#endif
