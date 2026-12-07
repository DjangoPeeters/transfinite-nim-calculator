#ifndef IMPORTANT_FUNCS_HPP
#define IMPORTANT_FUNCS_HPP

#include <cstdint>
#include <utility>
#include <vector>
#include <map>

extern uint32_t MAX_TERM_COUNT;
// Memory budget in bytes for one algebra (0 = no limit). An algebra whose
// algebra_memory_estimate() exceeds it fails like one over MAX_TERM_COUNT, so a sweep skips that
// prime instead of being killed. main() sets it from the MAX_MEMORY_GB environment variable.
extern uint64_t MAX_MEMORY_BYTES;

// The calculator only supports primes below this one. q_set(12289) = {2048, 3}, which makes a
// finite summand that doesn't fit in a uint256_t.
constexpr uint16_t FIRST_UNSUPPORTED_PRIME = 12289;

typedef struct {
    bool failed;
    union {
        uint8_t result;
        uint32_t term_count;
    };
    bool used_cache;
} excess_return;

namespace important_funcs {
    void init();

    const std::map<uint16_t, std::vector<uint16_t>> get_q_set_cache();
    std::pair<uint32_t, std::vector<uint16_t>> q_set(uint16_t p);

    const std::map<uint16_t, uint8_t> get_excess_cache();
    excess_return excess(uint16_t p); // every excess for primes p <= 257 is at most 4
}

#endif