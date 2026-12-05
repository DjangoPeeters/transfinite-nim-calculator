#!/usr/bin/env python3
"""Interleaved A/B timing of `alpha P` for two calculator binaries.

    scripts/bench_ab.py BIN_A BIN_B PRIME [--rounds N] [--logs DIR] [--keep]

Each run gets a fresh copy of a logs directory in which only PRIME's own results are forgotten,
so it recomputes excess(PRIME) (the excess_power loop) and alpha(PRIME) and nothing else:

  * excess_records.txt: PRIME's entry is removed (the file is keyed by prime, order is free).
  * alpha_records.txt:  PRIME's line is replaced by a same-length "Skipping PRIME" line. This file
    is indexed by line number (line i is the i-th odd prime), so deleting the line would shift
    every later prime and make the run abort with "calculated alphas were inconsistent".
  * every excess_power_checkpoint_*.bin is dropped, so nothing resumes.

Runs alternate A,B / B,A each round (machine noise drifts; interleaving keeps it from favouring
one side), and every run's new alpha(PRIME) line is checked against the original record, so a
faster but wrong binary is reported, not timed.
"""

import argparse
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

TIME_COLUMN = 6  # alpha_records.txt lines end in a 6-character seconds column


def find_alpha_line(lines, prime):
    for i, line in enumerate(lines):
        fields = line.split()
        if fields and fields[0] == str(prime):
            return i
    sys.exit(f"no alpha_records.txt line for {prime}")


def make_template(src, dst, prime):
    shutil.copytree(src, dst)
    for name in os.listdir(dst):
        if name.startswith("excess_power_checkpoint_"):
            os.remove(os.path.join(dst, name))

    path = os.path.join(dst, "excess_records.txt")
    with open(path) as f:
        entries = re.findall(r"\{\d+,\d+\}", f.read())
    kept = [e for e in entries if not e.startswith("{%d," % prime)]
    if len(kept) != len(entries) - 1:
        sys.exit(f"expected exactly one excess_records.txt entry for {prime}, found {len(entries) - len(kept)}")
    with open(path, "w") as f:
        f.write(",\n".join(kept))

    path = os.path.join(dst, "alpha_records.txt")
    with open(path) as f:
        lines = f.read().split("\n")
    i = find_alpha_line(lines, prime)
    original = lines[i]
    lines[i] = ("Skipping %d" % prime).ljust(len(original))
    with open(path, "w") as f:
        f.write("\n".join(lines))
    return i, original


def run_once(binary, template, workdir, prime, line_index, original):
    logs = os.path.join(workdir, "logs")
    shutil.rmtree(logs, ignore_errors=True)
    shutil.copytree(template, logs)
    start = time.perf_counter()
    proc = subprocess.run([binary, logs, "alpha", str(prime)], stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, universal_newlines=True)
    elapsed = time.perf_counter() - start
    if proc.returncode != 0:
        sys.exit(f"{binary} exited with {proc.returncode}:\n{proc.stdout[-2000:]}")
    with open(os.path.join(logs, "alpha_records.txt")) as f:
        new = f.read().split("\n")[line_index]
    if new[:-TIME_COLUMN] != original[:-TIME_COLUMN]:
        sys.exit(f"{binary} computed a different alpha({prime}):\n  record: {original}\n  got:    {new}")
    return elapsed


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("bin_a")
    ap.add_argument("bin_b")
    ap.add_argument("prime", type=int)
    ap.add_argument("--rounds", type=int, default=3, help="A/B pairs to run (default 3)")
    ap.add_argument("--logs", default="logs", help="logs directory to start from (default logs)")
    ap.add_argument("--keep", action="store_true", help="keep the scratch directory")
    args = ap.parse_args()

    bins = {"A": os.path.abspath(args.bin_a), "B": os.path.abspath(args.bin_b)}
    for b in bins.values():
        if not os.access(b, os.X_OK):
            sys.exit(f"not executable: {b}")

    workdir = tempfile.mkdtemp(prefix="bench_ab_")
    try:
        template = os.path.join(workdir, "template")
        line_index, original = make_template(args.logs, template, args.prime)
        times = {"A": [], "B": []}
        for r in range(args.rounds):
            order = ["A", "B"] if r % 2 == 0 else ["B", "A"]
            for side in order:
                t = run_once(bins[side], template, workdir, args.prime, line_index, original)
                times[side].append(t)
                print(f"round {r + 1}  {side}  {t:8.2f} s", flush=True)

        print()
        for side in ("A", "B"):
            ts = times[side]
            print(f"{side}: median {statistics.median(ts):8.2f} s  min {min(ts):8.2f} s  "
                  f"max {max(ts):8.2f} s  ({bins[side]})")
        ratio = statistics.median(times["B"]) / statistics.median(times["A"])
        print(f"B/A median ratio: {ratio:.3f}  (B is {(1 - ratio) * 100:+.1f}% faster than A)")
    finally:
        if args.keep:
            print(f"scratch kept in {workdir}")
        else:
            shutil.rmtree(workdir, ignore_errors=True)


if __name__ == "__main__":
    main()
