#ifndef CALC_TRACE_HPP
#define CALC_TRACE_HPP

#include <cstdint>
#include <string>

// A lightweight, synchronous console trace for the recursive q_set/excess/kappa_set/
// primitive_components/finite_components/finite_summand/alpha dependency-resolution chain —
// distinct from calculation_logger's queue-based progress logging (the "[hh:mm:ss] X/Y bits
// complete" lines), which covers the heavy per-prime combinatorial search, not this chain.
//
// Every line printed via log()/log_propagated_failure()/log_own_limit_failure()/log_cached() is
// prefixed by every currently active "[p=N]" tag (outermost first) plus indentation proportional
// to call depth. That makes two things visible that plain, untagged cout lines couldn't show:
// which prime a given line is actually about (so e.g. a failure while resolving some smaller
// prime three levels down doesn't look identical to this prime's own construction being too
// big), and how deep that subprocess is nested inside the original request.
//
// Only ever touched synchronously from the single thread walking this resolution chain (never
// from the calc_thread/log_thread pairs spawned for the heavy exponentiation search, which don't
// recurse back into this chain), so a plain thread_local stack — no locking — is enough.
namespace calc_trace {
    // RAII: enters one level of the trace. Pushes a new "[p=value]" tag only if `value` differs
    // from the current innermost tag (so a chain of calls all working on the same prime, e.g.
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

    // Prints `message`, prefixed by the active tag stack and indented by call depth.
    void log(const std::string& message);

    // `what` failed because it needed `child_what`, which itself failed — e.g.
    // log_propagated_failure("q_set(47)", "kappa_set(12)"). Use this (rather than a bare log())
    // for every failure that isn't a direct term_count check, so a reader can trace a failure
    // down to wherever it actually originated.
    void log_propagated_failure(const std::string& what, const std::string& child_what);

    // `what`'s own algebra construction directly exceeded the term_count limit — the "own
    // limit" case, as opposed to a propagated failure from some other prime's resolution.
    void log_own_limit_failure(const std::string& what, uint32_t term_count_needed, uint32_t max_term_count);

    // `what`'s value was already known — read from a cache instead of (re)computed.
    void log_cached(const std::string& what, const std::string& value);
}

#endif
