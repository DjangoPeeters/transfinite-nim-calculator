#include "sparse_apply_pool.hpp"

#include <cstdlib>
#include <cstring>
#include <sched.h> // sched_getaffinity, CPU_COUNT

unsigned EXCESS_POWER_THREADS = 0;
uint32_t PARALLEL_MIN_WORDS = 128;
uint32_t PARALLEL_MIN_BITS = 4096;
uint32_t PARALLEL_MIN_ROWS = 20000;

namespace {
    // Words of x per work unit handed out in the scatter phase.
    constexpr uint32_t BLOCK_WORDS = 8;

    inline void cpu_relax() {
#if defined(__x86_64__) || defined(__i386__)
        __builtin_ia32_pause();
#endif
    }

    unsigned available_cpus() {
        cpu_set_t set;
        CPU_ZERO(&set);
        if (sched_getaffinity(0, sizeof(set), &set) == 0) {
            const int n = CPU_COUNT(&set);
            if (n > 0) return (unsigned)n;
        }
        const unsigned hc = std::thread::hardware_concurrency();
        return hc ? hc : 1;
    }
}

unsigned excess_power_thread_count(uint32_t word_count) {
    unsigned threads = EXCESS_POWER_THREADS;
    if (const char* env = std::getenv("EXCESS_POWER_THREADS")) {
        const long v = std::strtol(env, nullptr, 10);
        if (v > 0) threads = (unsigned)v;
    }
    if (threads == 0) threads = available_cpus();
    if (word_count < PARALLEL_MIN_WORDS) return 1;
    // Never more threads than scatter blocks.
    const unsigned blocks = (word_count + BLOCK_WORDS - 1) / BLOCK_WORDS;
    return threads < blocks ? threads : blocks;
}

namespace {
    // How long a waiting thread busy-waits before yielding its CPU, and how many yields before a
    // worker goes to sleep until the next application. Spinning covers the microsecond gaps
    // between back-to-back applications; yielding lets a preempted thread run; sleeping frees the
    // core entirely during long serial stretches.
    constexpr unsigned SPIN_ITERATIONS = 2000;
    constexpr unsigned YIELD_ITERATIONS = 2000;
    constexpr uint64_t CLOSED = uint64_t(1) << 31;
    constexpr uint64_t COUNT_MASK = CLOSED - 1;

    inline void back_off(unsigned i) {
        if (i < SPIN_ITERATIONS) cpu_relax();
        else std::this_thread::yield();
    }
}

sparse_apply_pool::sparse_apply_pool(unsigned threads, uint32_t capacity_bits)
    : threads_(threads ? threads : 1),
      word_count_(term_array::words_for(capacity_bits)),
      job_(nullptr), x_words_(nullptr),
      next_block_(0), done_(0), state_(CLOSED), generation_(0), stop_(false), sleepers_(0) {
    acc_.resize(threads_);
    slot_acc_.resize(threads_);
    for (unsigned w = 0; w < threads_; w++) acc_[w] = new uint64_t[word_count_ ? word_count_ : 1]();
    for (unsigned w = 1; w < threads_; w++) workers_.emplace_back(&sparse_apply_pool::worker_loop, this, w);
}

sparse_apply_pool::~sparse_apply_pool() {
    stop_.store(true, std::memory_order_seq_cst);
    generation_.fetch_add(1, std::memory_order_seq_cst);
    {
        std::lock_guard<std::mutex> lock(sleep_mutex_);
        wake_.notify_all();
    }
    for (std::thread& t : workers_) t.join();
    for (uint64_t* a : acc_) delete[] a;
}

void sparse_apply_pool::run(const job_base& job, const term_array& x, term_array& out) {
    // Few set bits: not worth waking the workers.
    uint32_t bits = 0;
    for (uint32_t i = 0; i < word_count_ && bits < PARALLEL_MIN_BITS; i++) bits += __builtin_popcountll(x.words[i]);
    if (bits < PARALLEL_MIN_BITS || threads_ == 1) {
        std::memset(out.words, 0, word_count_ * sizeof(uint64_t));
        for (uint32_t i = 0; i < word_count_; i++) {
            if (x.words[i]) job.scatter_word(x.words[i], i * 64u, out.words);
        }
        return;
    }

    // Publish the application, then open registration (with the caller as participant 0) for
    // the new generation, then wake the workers.
    job_ = &job;
    x_words_ = x.words;
    next_block_.store(0, std::memory_order_relaxed);
    done_.store(0, std::memory_order_relaxed);
    slot_acc_[0] = acc_[0];
    const uint64_t gen = generation_.load(std::memory_order_relaxed) + 1;
    state_.store(((gen & 0xffffffffu) << 32) | 1, std::memory_order_release);
    generation_.store(gen, std::memory_order_seq_cst);
    if (sleepers_.load(std::memory_order_seq_cst) > 0) {
        std::lock_guard<std::mutex> lock(sleep_mutex_);
        wake_.notify_all();
    }

    scatter(acc_[0]);

    // No blocks left: close registration and wait for whoever joined to finish their blocks.
    const uint32_t participants = (uint32_t)(state_.fetch_or(CLOSED, std::memory_order_acq_rel) & COUNT_MASK);
    for (unsigned i = 0; done_.load(std::memory_order_acquire) != participants - 1; i++) back_off(i);

    uint64_t* o = out.words;
    for (uint32_t i = 0; i < word_count_; i++) {
        uint64_t v = slot_acc_[0][i];
        for (uint32_t k = 1; k < participants; k++) v ^= slot_acc_[k][i];
        o[i] = v;
    }
}

void sparse_apply_pool::scatter(uint64_t* acc) {
    std::memset(acc, 0, word_count_ * sizeof(uint64_t));
    const uint64_t* x = x_words_;
    const job_base* job = job_;
    const uint32_t blocks = (word_count_ + BLOCK_WORDS - 1) / BLOCK_WORDS;
    for (;;) {
        const uint32_t b = next_block_.fetch_add(1, std::memory_order_relaxed);
        if (b >= blocks) break;
        const uint32_t lo = b * BLOCK_WORDS;
        const uint32_t hi = lo + BLOCK_WORDS < word_count_ ? lo + BLOCK_WORDS : word_count_;
        for (uint32_t i = lo; i < hi; i++) {
            if (x[i]) job->scatter_word(x[i], i * 64u, acc);
        }
    }
}

uint64_t sparse_apply_pool::wait_for_generation(uint64_t seen) {
    for (unsigned i = 0;; i++) {
        uint64_t g = generation_.load(std::memory_order_acquire);
        if (g != seen) return g;
        if (i < SPIN_ITERATIONS + YIELD_ITERATIONS) {
            back_off(i);
            continue;
        }
        // Sleep. sleepers_ is raised before re-checking generation_ (both seq_cst), and run()
        // bumps generation_ before checking sleepers_, so one of the two always sees the other:
        // no lost wake-up.
        std::unique_lock<std::mutex> lock(sleep_mutex_);
        sleepers_.fetch_add(1, std::memory_order_seq_cst);
        while ((g = generation_.load(std::memory_order_seq_cst)) == seen) wake_.wait(lock);
        sleepers_.fetch_sub(1, std::memory_order_seq_cst);
        return g;
    }
}

void sparse_apply_pool::worker_loop(unsigned w) {
    uint64_t seen = 0;
    for (;;) {
        const uint64_t g = wait_for_generation(seen);
        seen = g;
        if (stop_.load(std::memory_order_acquire)) return;

        // Register for generation g if its scatter phase is still open.
        uint64_t s = state_.load(std::memory_order_acquire);
        bool joined = false;
        while ((s >> 32) == (g & 0xffffffffu) && !(s & CLOSED)) {
            if (state_.compare_exchange_weak(s, s + 1, std::memory_order_acq_rel, std::memory_order_acquire)) {
                joined = true;
                break;
            }
        }
        if (!joined) continue; // too late (or woke for an older generation): skip it

        slot_acc_[s & COUNT_MASK] = acc_[w];
        scatter(acc_[w]);
        done_.fetch_add(1, std::memory_order_release);
    }
}
