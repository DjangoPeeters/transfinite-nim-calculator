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
    };
    bool enabled(); // false when the environment variable NIM_NO_LIFT is set
    int test(uint16_t p, uint8_t m, const providers& pr, std::string* info = nullptr);
}

#endif
