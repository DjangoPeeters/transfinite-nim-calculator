#ifndef SPARSE_APPLY_POOL_HPP
#define SPARSE_APPLY_POOL_HPP

#include "impartial_term_algebra.hpp" // term_array, flat_term_table_base

#include <atomic>
#include <condition_variable>
#include <mutex>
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
// table row i — with up to `threads` threads (the calling thread is one of them). This is exactly
// what square_with_table and excess_power's multiply-by-a step do, and nearly all of an excess(p)
// computation's time.
//
// One application:
//   1. scatter: the words of x are handed out in small blocks from a shared counter; each
//      participating thread XORs its blocks' rows into its own private accumulator;
//   2. reduce: the calling thread XORs the participants' accumulators into `out`.
// Workers *join* an application only while its scatter phase is open: once the calling thread
// finds no blocks left, it closes registration and waits only for the threads that registered.
// So a worker that the OS has preempted (or that is asleep) never holds the others up — it just
// misses that application. A fixed-membership barrier made every application wait for the
// slowest thread; with 3 busy processes on a 6-core machine that turned a 10 s alpha(269) into
// more than 150 s.
//
// Waiting threads spin briefly (applications follow each other within microseconds in
// excess_power), then yield, then sleep on a condition variable — so idle workers (e.g. during a
// serial stretch like degree()'s sparse squarings) stop taking CPU from everything else.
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
    void scatter(uint64_t* acc);     // clear acc, then take blocks until none are left
    uint64_t wait_for_generation(uint64_t seen);
    void worker_loop(unsigned w);

    unsigned threads_;
    uint32_t word_count_;
    std::vector<uint64_t*> acc_;      // one private accumulator per thread
    std::vector<uint64_t*> slot_acc_; // accumulators of this application's participants, by slot
    std::vector<std::thread> workers_;

    // Current application, published by run() before it opens registration.
    const job_base* job_;
    const uint64_t* x_words_;

    std::atomic<uint32_t> next_block_;
    std::atomic<uint32_t> done_;      // participants (other than the caller) finished scattering
    // Registration: bits 0-30 count participants (= next free slot), bit 31 = closed, bits 32-63
    // the generation it belongs to, so a worker that wakes up late can't register for a later
    // application than the one it was woken for (or twice for the same one).
    std::atomic<uint64_t> state_;
    std::atomic<uint64_t> generation_;
    std::atomic<bool> stop_;
    std::atomic<unsigned> sleepers_;
    std::mutex sleep_mutex_;
    std::condition_variable wake_;
};

#endif
