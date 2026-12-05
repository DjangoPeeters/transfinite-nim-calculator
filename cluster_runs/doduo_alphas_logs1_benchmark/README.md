# doduo: `alphas logs1` (benchmark)

Speed benchmark: sweep from p=3 in a fresh logs directory (`logs1`), so every value is computed
from scratch and the time column measures the code, not the cache. Default MAX_TERM_COUNT
(1,000,000).

- **Batch script:** `nim_benchmark.pbs` (6 cores; walltime in the file as found).
- **Command:** `./bin/main alphas logs1` (old command shape, before commit 0d1141a). Built with
  the then build-time `TEST_MODE` flag on, which made the run ignore the repository's records;
  that flag has since been replaced by simply pointing `LOGS_DIR` at a fresh directory.
  Its excess_power loop ran on one thread.
- **Dates:** finished before 2026-09-17. No reliable dates otherwise: the run was resubmitted as
  a chain of jobs over days to weeks, with cluster outages in between.
- **Result:** reached p=11119 (1347 lines, 449 skipped). `excess_records.txt`,
  `q_set_records.txt` and `degree_kappa_records.txt` are the run's other records, as they were at
  the end.

## Comparison with `logs/` (2026-12-05)

All 898 primes computed here agree with `logs/`, and none are new, so nothing was merged. The
same holds for the other records: every excess and Q-set entry is already in `logs/` with the
same value. `degree_kappa_records.txt` has 263 kappa degrees that `logs/` lacks; the code that
filled `logs/` never needed them. `lean/scripts/check_conjectures.py` reproduces all 517 of this
run's degrees and 1018 Q-sets. Kept
as the single-threaded baseline: to benchmark newer code, rerun the same sweep into another fresh
directory and compare the time column prime by prime.
