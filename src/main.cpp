/*
 * This file is part of transfinite-nim-calculator.
 *
 * It began as a C++ translation of part of the original program cgsuite,
 * written in Scala by Aaron Siegel, licensed under the GNU GPL v3.0.
 * To be specific, this program is based on "GeneralizedOrdinal.scala",
 * "ImpartialTermAlgebra.scala", "NimFieldConstants.scala" and
 * "NimFieldCalculator.scala".
 *
 * This file is licensed under the GNU General Public License v3.0.
 * See the LICENSE file for more information.
 */

#include "alpha_calc/calculation_logger.hpp"
#include "alpha_calc/important_funcs.hpp"
#include "misc.hpp"
#include "safeguard.hpp"
#include "number_theory/prime_generator.hpp"
#include "www_nim_calc/expr_parser.hpp"
#include "www_nim_calc/ww.hpp"
#include "www_nim_calc/www.hpp"
#include "www_nim_calc/www_nim.hpp"

#include <cstdlib>
#include <cstdint>
#include <string>
#include <iomanip>
#include <iostream>
#include <fstream>
#include <map>
#include <stdexcept>
#include <ctime>

using std::cout;
using std::ios;
using std::ofstream;
using namespace prime_generator;
using namespace important_funcs;
using namespace www_nim;

/*
record times:
test 1: 4282 seconds for alpha(47) :(
test 2: 3400 seconds for alpha(47) :/       (use more pointers)
test 3: 3350 seconds for alpha(47) :/       (use uint64_t* instead of vector<bool>)
test 4: 3300 seconds for alpha(47) :/       (use index instead of moving i and store msb(n))
test 5: 3185 seconds for alpha(47) :/       (use more pointers)
test 6:  601 seconds for alpha(47) :|       (use more pointers and nullptr instead of initial {0, 0} in table)
test 7:  493 seconds for alpha(47) :|       (use custom struct instead of std::vector so there's less overhead)
passed Aaron Siegel's java program with 415 seconds
test 8:  195 seconds for alpha(47) :)       (use custom struct more)
test 9:  110 seconds for alpha(47) :)       (use another custom struct only for transferring instead of creation)
test 10:  85 seconds for alpha(47) :))      (use separate threads for calculating and logging)
test 11:  35 seconds for alpha(47) :))      (tweak push interval from calculating to logging)
test 12:   3 seconds for alpha(47) :)))     (only square result and keep multiplier small)
*/

// most important file for the calculation: important_funcs.cpp (init() loads the excess/q_set/
// degree_kappa caches from logs_dir's *_records.txt files — point logs_dir at a fresh, empty
// directory to benchmark from a blank slate instead of benefiting from already-known values)

/*
To calculate alpha(719), the next unknown alpha at the time of writing this, we'd need at least about 200 GB in memory.
I don't know how long this will take, but my best guess says it'll take at least 3 years and 3 months...
unless we find a way to go about doing this calculation in a smarter way.
*/

void compute_and_report_alpha(uint16_t p) {
    time_t checkpoint_time = time(nullptr);
    cout << "===== Calculating alpha(" << p << "). =====\n";
    alpha_return ar = alpha(p);
    time_t t = time(nullptr) - checkpoint_time;
    if (ar.failed) {
        cout << "calculating alpha(" << p << ") failed\n\n";
    } else {
        cout << ar.result << '\n';
        cout << "===== Time is " << t << " seconds. =====\n\n";
    }
}

//TODO optimize
//TODO split calculating into more threads
// p_min lets a run be resumed/chunked (e.g. across separate jobs on a server with a wall-time cap)
void alphas_upto(uint16_t p_max, uint16_t p_min = 3) {
    alpha(2); // `alpha(nth_prime(1))` (a.k.a. `alpha(2)`) is a dummy value
    unsigned n = 2;
    uint16_t p = nth_prime(n);
    while (p < p_min) {
        n++;
        p = nth_prime(n);
    }
    while (p <= p_max) {
        if (p >= FIRST_UNSUPPORTED_PRIME) {
            cout << "stopping before alpha(" << p << "): primes from " << FIRST_UNSUPPORTED_PRIME
                 << " on aren't supported\n";
            return;
        }
        compute_and_report_alpha(p);
        n++;
        p = nth_prime(n);
    }
}

void alphas(uint16_t p_min = 3) {
    alphas_upto(UINT16_MAX, p_min);
}

void excess_to_afile() {
    size_t n = 2;
    uint16_t p = 0;
    size_t found = 0;
    const auto cache = get_excess_cache();
    const size_t total = cache.size() - 1; // ignore excess(2)
    ofstream file;
    file.open(logs_dir + "/excess_afile.txt", ios::ate);
    while (found < total) {
        p = nth_prime(n);
        if (cache.find(p) != cache.end()) {
            file << (n-1) << ' ' << (unsigned)cache.at(p) << '\n';
            found++;
        } else {
            file << (n-1) << " ?\n";
        }
        n++;
    }
    file.close();
}

void excess_to_bfile() {
    size_t n = 2;
    uint16_t p = 3;
    const auto cache = get_excess_cache();
    ofstream file;
    file.open(logs_dir + "/excess_bfile.txt", ios::ate);
    while (cache.find(p) != cache.end()) {
        file << (n-1) << ' ' << (unsigned)cache.at(p) << '\n';
        n++;
        p = nth_prime(n);
    }
    file.close();
}

namespace {

// A non-negative decimal integer of at most `max`; anything else (including an empty string or
// trailing garbage) is a usage error. The strtou* helpers in misc.cpp don't check, so e.g.
// `alpha 2100000` used to wrap around to alpha(2848).
uint64_t parse_uint_arg(const char* str, uint64_t max, const char* what) {
    uint64_t r = 0;
    bool ok = *str != '\0';
    for (const char* c = str; ok && *c; c++) {
        ok = '0' <= *c && *c <= '9' && r <= (max - (*c - '0')) / 10;
        if (ok) r = 10 * r + (*c - '0');
    }
    if (!ok) {
        cout << "invalid " << what << ": " << str << " (expected an integer from 0 to " << max << ")\n";
        exit(1);
    }
    return r;
}

// a prime given either directly (e.g. "127") or as "nth_prime N"; *consumed is set to the
// number of arguments used (1 or 2)
uint16_t parse_prime_arg(int argc, char* argv[], int index, int* consumed = nullptr) {
    if (argv[index] == string("nth_prime") && index + 1 < argc) {
        if (consumed) *consumed = 2;
        // 6542 = pi(65535): nth_prime's results are uint16_t (prime_pi near 65535 would loop forever)
        return nth_prime(parse_uint_arg(argv[index + 1], 6542, "prime index"));
    }
    if (consumed) *consumed = 1;
    return (uint16_t)parse_uint_arg(argv[index], UINT16_MAX, "prime");
}

// the smallest prime for which either excess or q_set hasn't been computed yet
uint16_t next_unknown_prime() {
    unsigned n = 2;
    uint16_t p = 3;
    const auto excess_cache = get_excess_cache();
    const auto q_set_cache = get_q_set_cache();
    while (excess_cache.find(p) != excess_cache.end()
        && q_set_cache.find(p) != q_set_cache.end()) {
        n++;
        p = nth_prime(n);
    }
    return p;
}

void cmd_alphas(int argc, char* argv[]) {
    init();
    if (3 < argc) MAX_TERM_COUNT = (uint32_t)parse_uint_arg(argv[3], UINT32_MAX, "MAX_TERM_COUNT");
    cout << "setting MAX_TERM_COUNT to " << MAX_TERM_COUNT << "\n";
    if (4 < argc) {
        alphas(parse_prime_arg(argc, argv, 4));
    } else {
        alphas();
    }
}

// alpha [PRIME | nth_prime N | next] [MAX_TERM_COUNT]
void cmd_alpha(int argc, char* argv[]) {
    init();
    uint16_t p;
    int next_arg = 3;
    if (argc <= 3 || argv[3] == string("next")) {
        p = next_unknown_prime();
        next_arg = 4;
    } else {
        int consumed = 1;
        p = parse_prime_arg(argc, argv, 3, &consumed);
        next_arg = 3 + consumed;
        // (the supported-range check comes first: prime_pi doesn't terminate above 65521)
        if (p < FIRST_UNSUPPORTED_PRIME && (p < 3 || nth_prime(prime_pi(p)) != p)) {
            cout << p << " isn't an odd prime\n";
            exit(1);
        }
    }
    if (next_arg < argc) {
        MAX_TERM_COUNT = (uint32_t)parse_uint_arg(argv[next_arg], UINT32_MAX, "MAX_TERM_COUNT");
        if (next_arg + 1 < argc) {
            cout << "usage: alpha [PRIME | nth_prime N | next] [MAX_TERM_COUNT]\n";
            exit(1);
        }
    }
    cout << "setting MAX_TERM_COUNT to " << MAX_TERM_COUNT << "\n";
    if (p >= FIRST_UNSUPPORTED_PRIME) {
        cout << "alpha(" << p << ") isn't supported: primes from " << FIRST_UNSUPPORTED_PRIME
             << " on aren't (see README)\n";
        exit(1);
    }
    compute_and_report_alpha(p);
}

void cmd_afile(int argc, char* argv[]) {
    (void)argc; (void)argv;
    init();
    excess_to_afile();
}

void cmd_bfile(int argc, char* argv[]) {
    (void)argc; (void)argv;
    init();
    excess_to_bfile();
}

void cmd_calc(int argc, char* argv[]) {
    init();
    if (argc <= 3) {
        cout << "usage: calc EXPRESSION\n";
        cout << "  ordinal arithmetic: + * and w^E (Cantor normal form), e.g. \"w^3 + w*2 + 1\"\n";
        cout << "  nim (field) arithmetic: +. *. ^. , e.g. \"w +. w\", \"w *. w\", \"w ^. 5\"\n";
        return;
    }
    try {
        www result = expr_parser::parse_and_evaluate(argv[3]);
        cout << result.to_string() << '\n';
    } catch (const expr_parser::parse_error& e) {
        cout << "parse error: " << e.what() << '\n';
    }
}

} // namespace

int main(int argc, char* argv[]) {
    cout << "argc == " << argc << '\n';
    for (int ndx{}; ndx != argc; ++ndx) {
        cout << "argv[" << ndx << "] == " << argv[ndx] << '\n';
    }
    cout << "argv[" << argc << "] == " << static_cast<void*>(argv[argc]) << "\n\n";

    if (argc <= 2) {
        cout << "usage: " << argv[0] << " LOGS_DIR COMMAND [args...]\n";
        cout << "  commands: alphas, alpha, afile, bfile, calc\n";
        return 0;
    }

    // logs_dir isn't specific to any command, so it comes first, before COMMAND — unlike the
    // command-specific args below, which every cmd_* function still reads starting at argv[3]
    // (that didn't shift: the old, optional "COMMAND [logs_dir] ..." shape also left the first
    // command-specific arg at argv[3]).
    logs_dir = argv[1];
    cout << "logs will be kept in directory " << logs_dir << " (relative path)\n";

    // Memory budget per algebra, for batch jobs with a memory limit: a prime whose algebra would
    // need more is skipped (like one over MAX_TERM_COUNT) instead of the job being killed.
    if (const char* env = std::getenv("MAX_MEMORY_GB")) {
        char* end = nullptr;
        const double gb = std::strtod(env, &end);
        if (end == env || *end != '\0' || !(gb > 0) || gb > 1e9) {
            cout << "invalid MAX_MEMORY_GB: " << env << " (expected a positive number of GB, e.g. 64 or 69.5)\n";
            return 1;
        }
        MAX_MEMORY_BYTES = (uint64_t)(gb * 1e9);
        cout << "MAX_MEMORY_GB is " << env << ": algebras estimated to need more are skipped\n";
    }

    const string command = argv[2];
    // Boost's checked_uint256_t (used for finite nimbers and the coefficients of ordinals) throws
    // these instead of wrapping around; on this thread they end the run with a safeguard message.
    try {
        if (command == "alphas") {
            cmd_alphas(argc, argv);
        } else if (command == "alpha") {
            cmd_alpha(argc, argv);
        } else if (command == "afile") {
            cmd_afile(argc, argv);
        } else if (command == "bfile") {
            cmd_bfile(argc, argv);
        } else if (command == "calc") {
            cmd_calc(argc, argv);
        } else {
            cout << "unknown command: " << command << "\n";
        }
    } catch (const std::overflow_error& e) {
        safeguard::fail(string("overflow: ") + e.what());
    } catch (const std::range_error& e) {
        safeguard::fail(string("out of range: ") + e.what());
    }

    return 0;
}
