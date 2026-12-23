#include "misc.hpp"
#include "safeguard.hpp"

#include <cstdlib>
#include <cstdint>
#include <string>
#include <sys/stat.h>

namespace {
    // A decimal integer of at most `max`. Anything else (empty, a non-digit, too large) stops the
    // program: these read the records in logs_dir, and a wrapped or misread value there would
    // quietly feed a wrong Q-set, excess or degree into later calculations.
    uint64_t parse_decimal(const char* str, uint64_t max, const char* type) {
        uint64_t r = 0;
        bool ok = str[0] != '\0';
        for (size_t i = 0; ok && str[i] != '\0'; i++) {
            const char c = str[i];
            ok = '0' <= c && c <= '9' && r <= (max - (uint64_t)(c - '0')) / 10;
            if (ok) r = 10 * r + (uint64_t)(c - '0');
        }
        if (!ok) safeguard::fail(std::string("\"") + str + "\" is not a " + type + " (a decimal integer from 0 to " + std::to_string(max) + ")");
        return r;
    }
}

uint8_t strtou8(const char* str) {
    return (uint8_t)parse_decimal(str, UINT8_MAX, "uint8_t");
}

uint16_t strtou16(const char* str) {
    return (uint16_t)parse_decimal(str, UINT16_MAX, "uint16_t");
}

uint32_t strtou32(const char* str) {
    return (uint32_t)parse_decimal(str, UINT32_MAX, "uint32_t");
}

size_t strtosize(const char* str) {
    return (size_t)parse_decimal(str, SIZE_MAX, "size_t");
}

void ensure_dir_exists(const std::string& dir) {
    if (dir.empty()) return;
    size_t pos = 0;
    while (pos != std::string::npos) {
        pos = dir.find('/', pos + 1);
        mkdir(dir.substr(0, pos).c_str(), 0755); // ignore result: EEXIST is fine, other errors surface at file-open time
    }
}
