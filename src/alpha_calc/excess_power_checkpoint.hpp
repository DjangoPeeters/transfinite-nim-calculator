#ifndef EXCESS_POWER_CHECKPOINT_HPP
#define EXCESS_POWER_CHECKPOINT_HPP

#include "impartial_term_algebra.hpp"

#include <cstdint>
#include <string>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>

using boost::multiprecision::cpp_int;

// A checkpoint of one impartial_term_algebra::excess_power(...) call's progress, for a single
// (p, excess) trial inside excess(p) — everything needed to resume its bit-by-bit
// square-and-multiply loop without redoing already-completed iterations. That loop is the one
// part of a calculation that can genuinely run for hours, unlike the rest of excess(p)/alpha(p)'s
// resolution chain (see calc_trace) or the console trace itself, which are cheap to redo.
//
// excess_power() never "fails" partway through for a given trial — it always runs the loop to
// completion and the caller only checks the result afterward — so resuming mid-loop just
// continues the same deterministic computation; there's no risk of resuming a trial that would
// have turned out wrong anyway.
//
// One file per prime in logs_dir (only one excess(p) computation is ever in flight at a time),
// overwritten every time a checkpoint is saved. Loading always validates every field against the
// trial actually being attempted (see excess_power's use of try_load) before trusting it — a
// checkpoint that doesn't match exactly (different excess value, different q_components,
// different testpow, ...) is silently ignored in favor of starting fresh, never partially used.
struct excess_power_checkpoint {
    uint16_t p;
    uint8_t excess_trying;
    std::vector<uint16_t> q_components;
    uint32_t term_count;
    cpp_int testpow;
    std::vector<uint32_t> alpha_terms; // a's set-bit indices
    size_t ip1;                        // loop position: bits of testpow left to process
    term_array result;                 // accumulated power so far

    // Where this prime's checkpoint file lives under logs_dir.
    static std::string file_path(uint16_t p);

    // Overwrites this prime's checkpoint file with the current contents. Best-effort: a failure
    // to write is not fatal to the calculation, just means this save is lost (logged, not
    // thrown).
    void save() const;

    // Reads this prime's checkpoint file into `out` if one exists and is well-formed. Returns
    // false (and leaves `out` unspecified) if there's no file, it's truncated/corrupt, or it was
    // written by a different version of this format — callers should treat that exactly like
    // "no checkpoint", not an error.
    static bool try_load(uint16_t p, excess_power_checkpoint& out);

    // Deletes this prime's checkpoint file, if any. Call once excess_power finishes (successfully
    // or not) so a stale checkpoint from a finished trial can never be mistaken for one to resume.
    static void remove(uint16_t p);
};

#endif
