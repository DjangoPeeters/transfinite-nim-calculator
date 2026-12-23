#include "safeguard.hpp"

#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <mutex>

namespace safeguard {
    void fail(const std::string& what) {
        static std::mutex fail_mutex;
        fail_mutex.lock(); // never unlocked: a second failing thread waits here until the exit below
        const std::string msg = "SAFEGUARD FAILED: " + what + " -- stopping (exit code " + std::to_string(EXIT_CODE) + ")\n";
        std::cout << std::flush;
        std::fputs(msg.c_str(), stdout);
        std::fflush(stdout);
        std::fputs(msg.c_str(), stderr);
        std::fflush(stderr);
        std::_Exit(EXIT_CODE);
    }
}
