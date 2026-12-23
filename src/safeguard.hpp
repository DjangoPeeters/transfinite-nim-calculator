#ifndef SAFEGUARD_HPP
#define SAFEGUARD_HPP

// Safeguards against silent overflow (issue #20). A calculation that would wrap around, or would
// otherwise go on with a value it can't represent, stops the program with a message instead of
// recording a wrong result. Use these wherever a fixed-width value is computed from data rather
// than being bounded by construction.

#include <cstdint>
#include <limits>
#include <string>
#include <type_traits>

namespace safeguard {
    // Exit code of a run stopped by a safeguard, so batch jobs can tell it from other failures.
    constexpr int EXIT_CODE = 3;

    // Prints "SAFEGUARD FAILED: <what>" on stdout and stderr and exits with EXIT_CODE, without
    // running destructors (other threads may still be using shared state). Safe from any thread.
    [[noreturn]] void fail(const std::string& what);

    namespace detail {
        template <typename T>
        std::string str(T v) { return std::to_string(+v); } // `+` prints uint8_t as a number
    }

    // a + b, a - b and a * b in T, stopping with a message naming `what` when the result doesn't
    // fit in T.
    template <typename T>
    T add(T a, T b, const char* what) {
        static_assert(std::is_integral<T>::value, "safeguard::add needs an integer type");
        T r;
        if (__builtin_add_overflow(a, b, &r)) fail(std::string(what) + ": " + detail::str(a) + " + " + detail::str(b) + " overflows");
        return r;
    }

    template <typename T>
    T sub(T a, T b, const char* what) {
        static_assert(std::is_integral<T>::value, "safeguard::sub needs an integer type");
        T r;
        if (__builtin_sub_overflow(a, b, &r)) fail(std::string(what) + ": " + detail::str(a) + " - " + detail::str(b) + " overflows");
        return r;
    }

    template <typename T>
    T mul(T a, T b, const char* what) {
        static_assert(std::is_integral<T>::value, "safeguard::mul needs an integer type");
        T r;
        if (__builtin_mul_overflow(a, b, &r)) fail(std::string(what) + ": " + detail::str(a) + " * " + detail::str(b) + " overflows");
        return r;
    }

    // v converted to To, stopping with a message when it is out of To's range.
    template <typename To, typename From>
    To narrow(From v, const char* what) {
        static_assert(std::is_integral<To>::value && std::is_integral<From>::value, "safeguard::narrow needs integer types");
        To r;
        if (__builtin_add_overflow(v, (From)0, &r)) fail(std::string(what) + ": " + detail::str(v) + " doesn't fit");
        return r;
    }

    // Stops with `what` unless `condition` holds. Unlike assert(), this also runs in release
    // builds (-DNDEBUG), so keep it out of hot loops.
    inline void check(bool condition, const char* what) {
        if (!condition) fail(what);
    }
    inline void check(bool condition, const std::string& what) {
        if (!condition) fail(what);
    }
}

#endif
