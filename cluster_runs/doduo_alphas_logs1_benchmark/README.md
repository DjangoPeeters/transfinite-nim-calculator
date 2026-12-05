# doduo: `alphas logs1` (benchmark)

Speed benchmark: sweep from p=3 in a fresh logs directory (`logs1`), so every value is computed
from scratch and the time column measures the code, not the cache. Default MAX_TERM_COUNT
(1,000,000).

- **Batch script:** `nim_benchmark.pbs` (6 cores; walltime in the file as found).
- **Command:** `./bin/main alphas logs1` (old command shape, before commit 0d1141a). Built with
  the then build-time `TEST_MODE` flag on, which made the run ignore the repository's records;
  that flag has since been replaced by simply pointing `LOGS_DIR` at a fresh directory.
  Its excess_power loop ran on one thread.
- **Dates:** finished before 2026-09-17; not otherwise recorded.
- **Result:** reached p=11119 (1347 lines, 449 skipped).

## Comparison with `logs/` (2026-12-05)

All 898 primes computed here agree with `logs/`, and none are new, so nothing was merged. Kept
as the single-threaded baseline: to benchmark newer code, rerun the same sweep into another fresh
directory and compare the time column prime by prime.
