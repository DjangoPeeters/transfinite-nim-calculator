#include "calc_trace.hpp"

#include <cstdlib>
#include <iostream>
#include <vector>

using std::cout;
using std::lock_guard;
using std::mutex;
using std::string;
using std::to_string;
using std::vector;

namespace calc_trace {
    mutex cout_mutex;

    namespace {
        thread_local vector<uint32_t> tag_stack;
        thread_local int depth = 0;

        // "what"/exponent for the most recent log_own_limit_failure() since the last
        // reset_own_limit_failure() — empty `what` means none recorded.
        thread_local string last_own_limit_description;

        string gigabytes(uint64_t bytes) {
            const uint64_t tenths = (bytes + 50000000) / 100000000; // rounded to 0.1 GB (10^9 bytes)
            return to_string(tenths / 10) + "." + to_string(tenths % 10) + " GB";
        }

        // Prints only the innermost tag, not the full ancestor chain (tag_stack still tracks the
        // whole chain internally — scope needs it to correctly restore the parent's tag on
        // exit — this just doesn't render all of it). For a deeply nested chain that's the
        // difference between "[p=719][p=359][p=179][p=89][p=11][p=5]" and "[p=5]": which prime
        // the current line is actually about is almost always what matters, and indentation
        // already conveys depth on its own, so spelling out every ancestor in the prefix too
        // was mostly just width without more signal.
        void print_prefix() {
            if (!tag_stack.empty()) {
                cout << "[p=" << tag_stack.back() << "]";
            }
            for (int i = 0; i < depth; i++) cout << "  ";
            cout << ' ';
        }

        // Checked once per process (an environment variable set for the whole run, not
        // something that changes mid-run), so a function-local static is enough — no need to
        // re-read the environment on every call.
        bool is_quiet() {
            static const bool quiet = (std::getenv("CALC_TRACE_QUIET") != nullptr);
            return quiet;
        }
    }

    scope::scope(uint32_t value) : pushed_tag_(tag_stack.empty() || tag_stack.back() != value) {
        if (pushed_tag_) tag_stack.push_back(value);
        depth++;
    }

    scope::~scope() {
        depth--;
        if (pushed_tag_) tag_stack.pop_back();
    }

    void log(const string& message) {
        lock_guard<mutex> lock(cout_mutex);
        print_prefix();
        cout << message << '\n';
    }

    void log_entering(const string& what, const string& child_what) {
        if (is_quiet()) return;
        lock_guard<mutex> lock(cout_mutex);
        print_prefix();
        cout << what << ": computing via " << child_what << '\n';
    }

    void log_propagated_failure(const string& what, const string& child_what) {
        lock_guard<mutex> lock(cout_mutex);
        print_prefix();
        cout << what << ": FAILED (" << child_what << " failed)\n";
    }

    void log_own_limit_failure(const string& what, uint32_t term_count_needed, uint32_t max_term_count) {
        {
            lock_guard<mutex> lock(cout_mutex);
            print_prefix();
            cout << what << ": constructing algebra needs term_count=" << term_count_needed
                 << ", exceeds MAX_TERM_COUNT=" << max_term_count << " -- FAILED (own limit)\n";
        }
        last_own_limit_description = what + " needs exponent " + to_string(term_count_needed);
    }

    void log_memory_limit_failure(const string& what, uint64_t bytes_needed, uint64_t max_bytes) {
        {
            lock_guard<mutex> lock(cout_mutex);
            print_prefix();
            cout << what << ": constructing algebra needs about " << gigabytes(bytes_needed)
                 << ", over the MAX_MEMORY_GB limit of " << gigabytes(max_bytes) << " -- FAILED (own limit)\n";
        }
        last_own_limit_description = what + " needs " + gigabytes(bytes_needed);
    }

    void log_lift_only_failure(const string& what, const string& reason) {
        {
            lock_guard<mutex> lock(cout_mutex);
            print_prefix();
            cout << what << ": " << reason << ", and NIM_LIFT_ONLY is set -- FAILED (own limit)\n";
        }
        last_own_limit_description = what + " needs the term algebra";
    }

    void log_cached(const string& what, const string& value) {
        if (is_quiet()) return;
        lock_guard<mutex> lock(cout_mutex);
        print_prefix();
        cout << what << ": using cached value " << value << '\n';
    }

    void reset_own_limit_failure() {
        last_own_limit_description.clear();
    }

    string last_own_limit_failure() {
        return last_own_limit_description;
    }
}
