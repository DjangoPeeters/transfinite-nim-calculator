# skiddo: `alphas logs 3000000`

Two cluster runs of the multithreaded code, each a sweep from p=3 with MAX_TERM_COUNT 3,000,000,
starting from the repository's `logs/`. The record files in this folder hold both runs' results.

- **Batch script:** `nim_release.pbs` (8 cores). The first job was given 50 GB of memory and a
  20 h walltime; the resource lines in the file are as found.
- **Command:** `CALC_TRACE_QUIET=1 ./bin/main logs alphas 3000000`, built from branch `cpp-speed`
  at commit 19284a0 (clean build, GCC 13.2.0, Boost 1.83.0).
- **First job:** `nim_release.pbs.o48303534`, which ended on 2026-12-07 or shortly before. It
  found 3 new alphas and was then killed for running out of memory while building the algebra
  for 7027.

  | p | Q-set | excess | alpha(p) | term_count | components | time (s) |
  |---|---|---|---|---|---|---|
  | 6619 | [1103] | 1 | w^(w^183) + 1 | 2686908 | {2, 4, 3, 7, 29, 1103} | 7560 |
  | 6947 | [23, 151] | 0 | w^(w^34) + w^(w^7) | 2292180 | {2, 4, 3, 5, 11, 23, 151} | 5058 |
  | 6991 | [5, 233] | 0 | w^(w^49) + w^w | 2837940 | {2, 4, 3, 5, 7, 29, 233} | 7796 |

- **Second job:** `nim_release.pbs.o48355218`, the job's stdout (one progress line per minute
  while an excess_power loop runs). It ran from 02:14:42 to 21:51:56, 19 h 37 min, and stopped
  at the walltime in the middle of `excess(9371)`. It found 11 new alphas, 7027 among them, so
  this job had enough memory for the algebra that killed the first one.

  | p | Q-set | excess | alpha(p) | term_count | components | time (s) |
  |---|---|---|---|---|---|---|
  | 7027 | [1171] | 1 | w^(w^191) + 1 | 2740140 | {2, 4, 3, 9, 5, 13, 1171} | 9039 |
  | 7109 | [1777] | 1 | w^(w^273) + 1 | 2366964 | {2, 4, 3, 9, 37, 1777} | 5293 |
  | 7331 | [733] | 1 | w^(w^128) + 1 | 2682780 | {2, 4, 3, 5, 61, 733} | 6614 |
  | 7457 | [16, 233] | 0 | w^(w^49) + 256 | 2270352 | {2, 4, 8, 16, 3, 7, 29, 233} | 11443 |
  | 7639 | [19, 67] | 0 | w^(w^17) + w^(w^6) | 2520540 | {2, 4, 3, 9, 5, 11, 19, 67} | 6915 |
  | 7759 | [9, 431] | 0 | w^(w^81) + w^3 | 2335158 | {2, 3, 9, 7, 43, 431} | 4228 |
  | 7829 | [19, 103] | 0 | w^(w^25) + w^(w^6) | 2395368 | {2, 4, 8, 3, 9, 17, 19, 103} | 6017 |
  | 8461 | [9, 47] | 0 | w^(w^13) + w^3 | 2140380 | {2, 4, 3, 9, 5, 11, 23, 47} | 4008 |
  | 9133 | [761] | 1 | w^(w^133) + 1 | 2602620 | {2, 4, 3, 9, 5, 19, 761} | 5121 |
  | 9221 | [461] | 1 | w^(w^87) + 1 | 2332660 | {2, 4, 5, 11, 23, 461} | 4778 |
  | 9293 | [23, 101] | 0 | w^(w^24) + w^(w^7) | 2555300 | {2, 4, 5, 25, 11, 23, 101} | 5769 |

  That is 1.1 to 3.2 h each, against 10 to 27 h for algebras of about the same size in the doduo
  run (excess_power on one thread).

## The records in this folder

`alpha_records.txt`, `excess_records.txt` and `q_set_records.txt` extend the ones in `logs/` with
both jobs' results, without conflicts:

- the 14 alphas above, with their excess values (1,051 excess records in all);
- 1,352 Q-sets, 71 of them new in the second job. Every skipped prime up to 9,371 now has one,
  except those that stop earlier at a smaller prime's excess. All 1,351 odd-prime entries are
  reproduced by `lean/scripts/check_conjectures.py`;
- 418 "Skipping" lines, each naming the computation that is too big and the exponent it really
  needs. 17 of those exponents grew in the second job, e.g. 7043: 12625300 → 265131300 and
  8627: 2154684 → 122816988. The largest is 4,250,143,124.

## Merged into `logs/`

The first job's records were merged into `logs/` on 2026-12-07 (3 alphas, 123 Q-sets, and the
rewritten "Skipping" lines up to 7013), the second job's on 2026-12-18 (11 alphas, 71 Q-sets,
and the "Skipping" lines up to 9,371). Both merges replaced the three files in `logs/` outright,
since the run's copies extend them without conflicts, and `lean/scripts/check_conjectures.py`
passes on the result. `degree_kappa_records.txt` was not part of either copy.

## Memory

Peak memory is about 16 bytes × term_count × the sum of (l − 1) over the components (l the prime
of each component), almost all of it the q_power_times_term_table. That predicts:

- 6619: about 49 GB, which just fit in the first job's 50 GB;
- 7027 (Q-set {1171}, components {2, 4, 3, 9, 5, 13, 1171}, term_count 2740140): about 52 GB,
  where the first job was killed. The second job got through it in 2.5 h.

Since the first job, `MAX_MEMORY_GB` (set to the job's memory) makes a sweep skip such primes
instead of being killed. No prime was skipped for memory in the second job.
