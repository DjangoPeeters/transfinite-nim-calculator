# Cluster runs

Records of long calculations run on a cluster, one folder per job (or chain of resubmitted
jobs). They are kept for provenance: `logs/` holds the merged, current values, and these folders
say where values came from, with which command, and how long they took on which machine.

Each folder holds:

- the batch script(s) exactly as submitted (`*.pbs`);
- the run's `alpha_records.txt` as it was when the job ended (other `*_records.txt` files too,
  when they were kept);
- a `README.md` with the command, the code version, dates, and what was merged into `logs/`.

Folders are named `HOST_COMMAND_LOGSDIR[_PURPOSE]`, e.g. `doduo_alphas_logs_3000000`.

Bulky or transient output is not kept: perf recordings, `excess_power_checkpoint_*.bin`,
`calculation.log` (see `.gitignore`). If a job's stdout/stderr (`*.o<jobid>`, `*.e<jobid>`) is
small, it can be kept alongside.

## Adding a run

1. Copy the batch script and the run's records into a new folder.
2. Compare its `alpha_records.txt` against `logs/alpha_records.txt`: every prime computed in
   both must agree (all columns except the trailing time), and any prime computed only in the run
   can be merged. Merging a prime means replacing its line in `logs/alpha_records.txt` (the file
   is line-indexed: line i is the i-th odd prime) and adding its entries to
   `logs/excess_records.txt` and `logs/q_set_records.txt`, whose values are the line's Q-set and
   excess columns. Then regenerate the OEIS files with `./bin/main logs afile` and
   `./bin/main logs bfile`.
3. Write the folder's README, including which primes were merged.

## Command-line note

The runs here before September 2026 used the old command shape `./bin/main COMMAND LOGS_DIR ...`.
Since commit 0d1141a it is `./bin/main LOGS_DIR COMMAND ...`; e.g. the release job is now
`./bin/main logs alphas 3000000`.
