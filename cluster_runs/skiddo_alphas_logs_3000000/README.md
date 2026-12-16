# skiddo: `alphas logs 3000000`

First cluster run of the multithreaded code: a sweep from p=3 with MAX_TERM_COUNT 3,000,000,
starting from the repository's `logs/`.

- **Batch script:** `nim_release.pbs` (8 cores). The job was given 50 GB of memory and a 20 h
  walltime; the resource lines in the file are as found.
- **Command:** `CALC_TRACE_QUIET=1 ./bin/main logs alphas 3000000`, built from branch `cpp-speed`
  at commit 19284a0 (clean build, GCC 13.2.0, Boost 1.83.0).
- **Output:** `nim_release.pbs.o48303534`, the job's stdout (one progress line per minute while
  an excess_power loop runs).
- **Dates:** the job ended on 2026-12-07 or shortly before.
- **Result:** 3 new alphas, then the job was killed for running out of memory while building the
  algebra for 7027.

| p | Q-set | excess | alpha(p) | term_count | components | time (s) |
|---|---|---|---|---|---|---|
| 6619 | [1103] | 1 | w^(w^183) + 1 | 2686908 | {2, 4, 3, 7, 29, 1103} | 7560 |
| 6947 | [23, 151] | 0 | w^(w^34) + w^(w^7) | 2292180 | {2, 4, 3, 5, 11, 23, 151} | 5058 |
| 6991 | [5, 233] | 0 | w^(w^49) + w^w | 2837940 | {2, 4, 3, 5, 7, 29, 233} | 7796 |

That is 1.4 to 2.2 h each, against 10 to 27 h for algebras of about the same size in the doduo
run (excess_power on one thread).

## Memory

Peak memory is about 16 bytes × term_count × the sum of (l − 1) over the components (l the prime
of each component), almost all of it the q_power_times_term_table. That predicts:

- 6619: about 49 GB, which just fit in 50 GB;
- 7027 (Q-set {1171}, components {2, 4, 3, 9, 5, 13, 1171}, term_count 2740140): about 52 GB,
  where the job was killed. The output ends during "constructing algebra" for 7027.

So a sweep that should get past 7027 needs more than 52 GB, or a start prime after it. Since
then, `MAX_MEMORY_GB` (set to the job's memory) makes a sweep skip such primes instead of being
killed.

## Merged into `logs/` (2026-12-07)

The run's `alpha_records.txt`, `excess_records.txt` and `q_set_records.txt` extend those in
`logs/` without conflicts, so they replaced them:

- the 3 alphas above, with their excess values;
- 123 new Q-sets. Every skipped prime up to 7027 now has one, except 4283, 6317, 6653 and 6827,
  which stop earlier at a smaller prime's excess. All 1280 Q-sets are reproduced by
  `lean/scripts/check_conjectures.py`;
- the "Skipping" lines up to 7013 now name the computation that is too big and the exponent it
  really needs, which is often far above the old one (e.g. 2339: 11366020 → 238686420; 6673:
  2110020 → 4220040).

The run's `degree_kappa_records.txt` was not part of the copy.
