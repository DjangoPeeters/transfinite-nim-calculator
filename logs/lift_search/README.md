# Excess values from the standalone Kummer-lift search

These files came from a standalone NTL engine plus Python drivers. That code is now folded into
`src/kummer_lift` and called from `important_funcs::excess()`; the original scripts are in the
Git history (commit fcc5fdc, folder `search/`). Each value tests excess(p) = guess(p) through
Theorem A: the candidate's norm down to GF(2^f) must not be a p-th power.

- `new_excess.txt`: 1241 primes from 12289 to 10^7 with field degree <= 30000, all with
  excess = guess. These are above the C++ range (p < 12289), so they are not in
  `excess_records.txt`.
- `gap_excess.txt`: 41 primes below 12289 that the term algebra had not reached yet, with fields
  up to 5.8*10^6. All have excess = guess. The 13 of them that the `cpp-speed` cluster runs also
  computed agree.
- `run30k.jsonl`, `liftgap.jsonl`, `liftrec.jsonl`: raw run logs. `liftrec.jsonl` records that
  the lift reproduced the recorded excess for 880 primes, including the checks below the guess.
