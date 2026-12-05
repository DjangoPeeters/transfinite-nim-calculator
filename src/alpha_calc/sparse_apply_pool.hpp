#ifndef SPARSE_APPLY_POOL_HPP
#define SPARSE_APPLY_POOL_HPP

#include "impartial_term_algebra.hpp" // term_array, flat_term_table_base

#include <atomic>
#include <cstdint>
#include <thread>
#include <vector>

// Thread count for sparse_apply_pool: 0 (the default) means "every CPU this process may run on"
// (sched_getaffinity, so a batch job limited to N cores gets N, not the node's total); the
// EXCESS_POWER_THREADS environment variable overrides it. 1 disables threading.
extern unsigned EXCESS_POWER_THREADS;
// Below this many 64-bit words per term_array, excess_power stays single-threaded: each
// application is then too short for the barrier round trips to pay off.
extern uint32_t PARALLEL_MIN_WORDS;

// An application whose input has fewer set bits than this runs serially on the calling thread:
// its work (about 25 ns per set bit for square_term_table) is then smaller than the barrier
// round trips, which measured 25-50 us per application on a 6-core laptop under WSL. Matters for
// degree(kappa(g)), whose powers stay a handful of terms wide; excess_power's are about T/2.
extern uint32_t PARALLEL_MIN_BITS;

// Table builds (q_power_times_term_table's levels, excess_power's fused table) with fewer rows
// than this run on the calling thread: below it, spawning and joining threads isn't worth it.
extern uint32_t PARALLEL_MIN_ROWS;

// How many threads excess_power would use for an algebra whose term_arrays have `word_count`
// words (1 = stay serial).
unsigned excess_power_thread_count(uint32_t word_count);

// Applies an F_2-linear map given by a sparse table — out = XOR over the set bits i of x of
// table row i — with `threads` threads (the calling thread is one of them). This is exactly what
// square_with_table and excess_power's multiply-by-a step do, and nearly all of an excess(p)
// computation's time.
//
// Each application runs in two phases separated by spin barriers:
//   1. scatter: the words of x are handed out in small blocks from a shared counter (so threads
//      that hit long rows don't hold the others up); each thread XORs its blocks' rows into its
//      own private accumulator;
//   2. reduce: each thread XORs a fixed slice of words across all accumulators into `out`.
// The worker threads spin (they don't sleep) for the pool's whole lifetime, which is meant to be
// one excess_power call: the applications follow each other back to back, and a sleep/wake per
// application would cost about as much as the work.
class sparse_apply_pool {
public:
    sparse_apply_pool(unsigned threads, uint32_t capacity_bits);
    ~sparse_apply_pool();
    sparse_apply_pool(const sparse_apply_pool&) = delete;
    sparse_apply_pool& operator=(const sparse_apply_pool&) = delete;

    unsigned thread_count() const { return threads_; }

    // out must not alias x and must have x's capacity. out.bit_count is left stale; recompute it
    // if needed. Runs serially when x has fewer than PARALLEL_MIN_BITS set bits.
    template <typename Offset>
    void apply(const term_array& x, const flat_term_table_base<Offset>& table, term_array& out) {
        table_job<Offset> job(table);
        run(job, x, out);
    }

private:
    struct job_base {
        virtual ~job_base() {}
        virtual void scatter_word(uint64_t word, uint32_t base, uint64_t* acc) const = 0;
    };
    template <typename Offset>
    struct table_job : job_base {
        const flat_term_table_base<Offset>& table;
        explicit table_job(const flat_term_table_base<Offset>& t) : table(t) {}
        void scatter_word(uint64_t word, uint32_t base, uint64_t* acc) const override {
            const Offset* offsets = table.row_offsets.data();
            const uint32_t* data = table.index_data.data();
            while (word) {
                const uint32_t i = base + (uint32_t)__builtin_ctzll(word);
                word &= word - 1;
                for (Offset k = offsets[i], end = offsets[i + 1]; k < end; k++) {
                    const uint32_t idx = data[k];
                    acc[idx >> 6] ^= uint64_t(1) << (idx & 63);
                }
            }
        }
    };

    void run(const job_base& job, const term_array& x, term_array& out);
    void work(unsigned w);           // one thread's share of the current application
    void barrier();                  // all threads_ threads
    void worker_loop(unsigned w);

    unsigned threads_;
    uint32_t word_count_;
    std::vector<uint64_t*> acc_;     // one private accumulator per thread
    std::vector<std::thread> workers_;

    // Current application, published by run() before bumping generation_.
    const job_base* job_;
    const uint64_t* x_words_;
    uint64_t* out_words_;

    std::atomic<uint32_t> next_block_;
    std::atomic<uint64_t> generation_;
    std::atomic<bool> stop_;
    // Sense-reversing barrier.
    std::atomic<unsigned> arrived_;
    std::atomic<unsigned> barrier_sense_;
};

#endif
