#ifndef CALC_TRACE_HPP
#define CALC_TRACE_HPP

#include <cstdint>
#include <mutex>
#include <string>

// A lightweight, synchronous console trace for the recursive q_set/excess/kappa_set/
// primitive_components/finite_components/finite_summand/alpha dependency-resolution chain —
// distinct from calculation_logger's queue-based progress logging (the "[hh:mm:ss] X/Y bits
// complete" lines), which covers the heavy per-prime combinatorial search, not this chain.
//
// Every line printed via log()/log_entering()/log_propagated_failure()/log_own_limit_failure()/
// log_cached() is prefixed by a "[p=N]" tag for whichever prime is currently innermost, plus
// indentation proportional to call depth — e.g. "[p=5]      excess(5): ..." six levels into
// resolving alpha(719), not the full "[p=719][p=359]...[p=5]" ancestor chain (that chain is
// still tracked internally, just not all rendered — see scope below). That makes two things
// visible that plain, untagged cout lines couldn't show: which prime a given line is actually
// about (so e.g. a failure while resolving some smaller prime three levels down doesn't look
// identical to this prime's own construction being too big), and how deep that subprocess is
// nested inside the original request (via indentation).
//
// Set the CALC_TRACE_QUIET environment variable (to anything) to drop the routine
// log_entering()/log_cached() chatter — the lines that mostly matter for watching a single,
// not-yet-cached computation happen in real time, and mostly don't for a bulk `alphas` sweep
// where most primes' dependencies are already cached several levels deep. log()'s own
// informational lines (actual progress/results, not "about to call X") and both failure
// functions always print regardless.
//
// The tag stack/depth/last-failure state is only ever touched synchronously from the single
// thread walking this resolution chain (never from the calc_thread/log_thread pairs spawned for
// the heavy exponentiation search, which don't recurse back into this chain), so plain
// thread_local variables — no locking — are enough for that part. cout itself is a different
// story: calculation_logger's write_to_console runs on log_thread, concurrently with whatever
// the calc_thread it's paired with is doing, and nothing previously serialized access to cout
// between them. cout_mutex (below) closes that gap — every function here holds it for the
// duration of a print, and any other code writing to cout from a background thread during a
// calculation (currently just impartial_term_algebra's one "Precomputed values done." line)
// should too.
namespace calc_trace {
    // Guards all console output that can plausibly overlap across threads during a calculation:
    // this trace's own prints, calculation_logger::write_to_console (log_thread), and any other
    // single cout write from a calc_thread that runs concurrently with those. Take it with
    // std::lock_guard for the full duration of a multi-part write, not just the final `<<`, so
    // two writers' output can't interleave mid-line.
    extern std::mutex cout_mutex;


    // RAII: enters one level of the trace. Pushes a new tag onto the (internally tracked, not
    // fully rendered — see the file comment above) ancestor chain only if `value` differs from
    // the current innermost one (so a chain of calls all working on the same prime, e.g.
    // excess(p) calling q_set(p), doesn't repeat the tag) — but always increases the
    // indentation depth, regardless of whether a new tag was pushed, so real call nesting still
    // shows even when the tag doesn't change.
    class scope {
        public:
            explicit scope(uint32_t value);
            ~scope();
            scope(const scope&) = delete;
            scope& operator=(const scope&) = delete;
        private:
            bool pushed_tag_;
    };

    // Prints `message`, prefixed by the innermost active tag and indented by call depth. Always
    // printed, regardless of CALC_TRACE_QUIET.
    void log(const std::string& message);

    // `what` is about to compute via `child_what` — e.g.
    // log_entering("excess(719)", "q_set(719)"). Dropped under CALC_TRACE_QUIET, since the
    // child's own outcome (a cached value, a further log_entering(), or a failure) already
    // conveys that this call happened.
    void log_entering(const std::string& what, const std::string& child_what);

    // `what` failed because it needed `child_what`, which itself failed — e.g.
    // log_propagated_failure("q_set(47)", "kappa_set(12)"). Use this (rather than a bare log())
    // for every failure that isn't a direct term_count check, so a reader can trace a failure
    // down to wherever it actually originated. Always printed, regardless of CALC_TRACE_QUIET.
    void log_propagated_failure(const std::string& what, const std::string& child_what);

    // `what`'s own algebra construction directly exceeded the term_count limit — the "own
    // limit" case, as opposed to a propagated failure from some other prime's resolution.
    // Always printed, regardless of CALC_TRACE_QUIET. Also records this as the current thread's
    // last_own_limit_failure() — see reset_own_limit_failure() below.
    void log_own_limit_failure(const std::string& what, uint32_t term_count_needed, uint32_t max_term_count);

    // Same, for the memory limit: `what`'s algebra would need about `bytes_needed` bytes, more than
    // MAX_MEMORY_GB allows. Recorded as last_own_limit_failure() too.
    void log_memory_limit_failure(const std::string& what, uint64_t bytes_needed, uint64_t max_bytes);

    // NIM_LIFT_ONLY is set and the Kummer lift does not cover `what` (`reason` says why), so the
    // term-algebra search was not started. Recorded as last_own_limit_failure() too, so the prime
    // gets a "Skipping" line that names the cause.
    void log_lift_only_failure(const std::string& what, const std::string& reason);

    // `what`'s value was already known — read from a cache instead of (re)computed. Dropped
    // under CALC_TRACE_QUIET.
    void log_cached(const std::string& what, const std::string& value);

    // Clears this thread's recorded last_own_limit_failure(). Call at the start of each
    // independent top-level computation (currently just alpha(p) in www_nim.cpp) so a stale
    // record from an earlier, unrelated call can't leak into this one's failure report.
    void reset_own_limit_failure();

    // Describes whichever log_own_limit_failure() call was the most recent since the last
    // reset_own_limit_failure() on this thread — e.g. "kappa_set(69) needs exponent 5060" or
    // "excess(7027) needs 52.3 GB" —
    // or an empty string if none was recorded (this computation hasn't failed that way, e.g.
    // it's still running or hasn't hit the size limit anywhere in its dependency chain).
    std::string last_own_limit_failure();
}

#endif
