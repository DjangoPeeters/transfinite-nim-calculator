# doduo: perf profile of `alpha logs 347`

Hardware-counter profile (`perf stat`, then `perf record` with call graphs) of alpha(347), using
a `bin/main_perf` build, because `perf` doesn't work on the WSL development machine.

- **Batch script:** `nim_perf.pbs` (3 cores; walltime in the file as found).
- **Command:** `./bin/main_perf alpha logs 347` (old command shape, before commit 0d1141a).
- **Dates:** not recorded.
- **Output:** `perf_stat_347.txt` and `perf_347.data` were not kept here (perf recordings can
  run into gigabytes; both patterns are gitignored).
