# doduo: `alphas logs 3000000`

Push as far as possible: sweep every prime with MAX_TERM_COUNT raised to 3,000,000, starting from
the repository's `logs/`.

- **Batch script:** `nim_release.pbs` (6 cores; the walltime in the file is as found, not
  necessarily what the jobs ran with).
- **Command:** `./bin/main alphas logs 3000000` (old command shape, so built from a commit before
  0d1141a, 2026-09-06). Its excess_power loop (nearly all of the run time) ran on one thread.
- **Dates:** no reliable dates. The run was resubmitted as a chain of jobs over days to weeks,
  with cluster outages in between, so file times don't say when anything was computed.
- **Result:** `alpha_records.txt` covers every supported prime up to 12281 (1468 lines, 432 still
  skipped). `excess_records.txt`, `q_set_records.txt` and `degree_kappa_records.txt` are the
  run's other records, as they were at the end.

## Comparison with `logs/` (2026-12-05)

All 1023 primes computed in both agree. 13 primes were computed only here, and were merged into
`logs/` on 2026-12-05:

| p | Q-set | excess | alpha(p) | time (s) |
|---|---|---|---|---|
| 2767 | [461] | 1 | w^(w^87) + 1 | 56786 |
| 3853 | [9, 107] | 0 | w^(w^26) + w^3 | 77070 |
| 4231 | [9, 47] | 0 | w^(w^13) + w^3 | 37718 |
| 4567 | [761] | 1 | w^(w^133) + 1 | 79532 |
| 4583 | [29, 79] | 0 | w^(w^20) + w^(w^8) | 62885 |
| 4937 | [617] | 1 | w^(w^111) + 1 | 96136 |
| 5147 | [31, 83] | 0 | w^(w^21) + w^(w^9) | 37326 |
| 5449 | [227] | 1 | w^(w^47) + 1 | 57488 |
| 5479 | [3, 11, 83] | 0 | w^(w^21) + w^(w^3) + w | 38909 |
| 5557 | [463] | 1 | w^(w^88) + 1 | 65461 |
| 5573 | [7, 199] | 0 | w^(w^44) + w^(w^2) | 78362 |
| 6089 | [761] | 1 | w^(w^133) + 1 | 78931 |
| 6113 | [16, 191] | 0 | w^(w^41) + 256 | 98814 |

Also merged on 2026-12-05, from the other records:

- the Q-sets of 5903 ({13, 227}) and 6619 ({1103}), and the kappa degrees of 227, 463, 617, 963,
  1103, 1389, 1393, 2573 and 3309 (2.1 to 2.9 million). `lean/scripts/check_conjectures.py`
  (the degree formula proved in `lean/`) reproduces all of them;
- the "Skipping" lines of 5839, 5903 and 6203, whose exponents here (14770140, 28010892 and
  16447704) are the ones they really need. `logs/` still had the smaller exponent each one hit
  first, before its Q-set was known (2110020, 2154684 and 2349672).

Not merged: the entry `{2,3}` in `degree_kappa_records.txt`. It is an old hand-placed seed (from
commit ad76e0b) that the old records writer prefixed to the file, and it is wrong: the degree
formula gives 2. It was removed from `logs/` in commit d798eb8.

All excess and other Q-set and degree entries agree with `logs/`.

These times (10–27 h each, excess_power on one thread) are a baseline for the multithreaded code on
branch `cpp-speed`.
