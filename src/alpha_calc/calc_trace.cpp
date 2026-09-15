#include "calc_trace.hpp"

#include <iostream>
#include <vector>

using std::cout;
using std::string;
using std::vector;

namespace calc_trace {
    namespace {
        thread_local vector<uint32_t> tag_stack;
        thread_local int depth = 0;

        void print_prefix() {
            for (uint32_t v : tag_stack) {
                cout << "[p=" << v << "]";
            }
            for (int i = 0; i < depth; i++) cout << "  ";
            cout << ' ';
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
        print_prefix();
        cout << message << '\n';
    }

    void log_propagated_failure(const string& what, const string& child_what) {
        print_prefix();
        cout << what << ": FAILED (" << child_what << " failed)\n";
    }

    void log_own_limit_failure(const string& what, uint32_t term_count_needed, uint32_t max_term_count) {
        print_prefix();
        cout << what << ": constructing algebra needs term_count=" << term_count_needed
             << ", exceeds MAX_TERM_COUNT=" << max_term_count << " -- FAILED (own limit)\n";
    }

    void log_cached(const string& what, const string& value) {
        print_prefix();
        cout << what << ": using cached value " << value << '\n';
    }
}
