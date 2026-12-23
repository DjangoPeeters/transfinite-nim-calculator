#!/usr/bin/env python3
"""Compute excess(p) with the Kummer lift for primes still marked "Skipping" in a logs folder.

    scripts/lift_sweep.py BIN LOGS [--primes P ...] [--jobs N] [--timeout SECONDS]
                          [--limit TERM_COUNT] [--results FILE] [--check FILE] [--max-d D]
                          [--env NAME=VALUE ...] [--no-merge]

Each prime runs as its own `BIN <copy of LOGS> alpha P LIMIT` with NIM_LIFT_ONLY=1, so a prime the
lift does not cover fails in seconds instead of starting a term-algebra search. The runs are
independent (each works on a private copy of LOGS), so --jobs of them run at once.

A run's result is the excess value it appends to its copy's excess_records.txt. Results go to
--results (JSON lines; default LOGS/lift_search/sweep.jsonl) and are reused when the script is
started again, so an interrupted sweep resumes where it stopped.

Merging (unless --no-merge): the new excess, Q-set and kappa-degree records each run wrote are
appended to LOGS, and the run's alpha line replaces the prime's "Skipping" line. Then another
round starts, because a newly known excess can unlock primes whose Q-set needed it. The sweep stops
when a round finds nothing new.

--recheck recomputes primes that LOGS already has, for regression tests of the lift: each run
forgets only its own prime, and every result is compared with the recorded excess.

--check FILE compares every result with known {p,excess} values (e.g.
LOGS/lift_search/gap_excess.txt) and refuses to merge anything if one disagrees.

Threads: each lift uses NIM_LIFT_MUL_DEPTH (default 2) levels of parallel Karatsuba, about 4 busy
cores. On a 256-core node, --jobs 48 is a reasonable start; pass --env NIM_LIFT_MUL_DEPTH=1 for
more, smaller jobs.
"""

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

RECORD_FILES = ("excess_records.txt", "q_set_records.txt", "degree_kappa_records.txt")


def read_records(path):
    """{key: entry text} of a records file: one "{key,...}" entry per line, comma-separated."""
    out = {}
    with open(path) as f:
        for line in f:
            entry = line.strip().rstrip(",")
            if entry.startswith("{"):
                out[int(entry[1:].split(",", 1)[0])] = entry
    return out


def read_excess(path):
    return {k: int(v[1:-1].split(",")[1]) for k, v in read_records(path).items()}


def append_records(path, entries):
    with open(path) as f:
        text = f.read().rstrip()
    sep = "," if text and not text.endswith(",") else ""
    with open(path, "w") as f:
        f.write(text + sep + "\n" + ",\n".join(entries))


def skipped_primes(logs):
    out = []
    with open(os.path.join(logs, "alpha_records.txt")) as f:
        for line in f:
            if line.startswith("Skipping"):
                out.append(int(line.split()[1]))
    return out


def copy_logs(src, dst):
    os.makedirs(dst)
    for name in os.listdir(src):
        if name.endswith(".txt"):
            shutil.copy(os.path.join(src, name), dst)


def forget(work, prime):
    """Drops prime's excess record and turns its alpha line into "Skipping", in a logs copy."""
    path = os.path.join(work, "excess_records.txt")
    entries = [e for k, e in read_records(path).items() if k != prime]
    with open(path, "w") as f:
        f.write(",\n".join(entries))
    path = os.path.join(work, "alpha_records.txt")
    with open(path) as f:
        lines = f.read().split("\n")
    for i, line in enumerate(lines):
        fields = line.split()
        if fields and fields[0] == str(prime):
            lines[i] = ("Skipping %d" % prime).ljust(len(line))
    with open(path, "w") as f:
        f.write("\n".join(lines))


def run_one(binary, logs, prime, limit, timeout, env, recheck=False):
    with tempfile.TemporaryDirectory(prefix="lift_sweep_%d_" % prime) as tmp:
        work = os.path.join(tmp, "logs")
        copy_logs(logs, work)
        if recheck:
            forget(work, prime)
        before = {n: read_records(os.path.join(work, n)) for n in RECORD_FILES}
        start = time.time()
        try:
            proc = subprocess.run([binary, work, "alpha", str(prime), str(limit)],
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  universal_newlines=True, env=env, timeout=timeout)
            output, code = proc.stdout, proc.returncode
        except subprocess.TimeoutExpired as e:
            output = e.stdout or ""
            if isinstance(output, bytes):
                output = output.decode(errors="replace")
            code = "timeout"
        secs = round(time.time() - start, 1)
        records = {n: [v for k, v in read_records(os.path.join(work, n)).items() if k not in before[n]]
                   for n in RECORD_FILES}
        alpha_line = None
        with open(os.path.join(work, "alpha_records.txt")) as f:
            for line in f:
                fields = line.split()
                if fields and fields[0] == str(prime):
                    alpha_line = line.rstrip("\n")
        new = {k: int(v[1:-1].split(",")[1]) for k, v in
               ((int(e[1:].split(",", 1)[0]), e) for e in records["excess_records.txt"])}
    reason = ""
    for line in output.splitlines():
        if "FAILED (own limit)" in line or "Kummer lift not used" in line:
            reason = line.split("]", 1)[-1].strip()
    return {"p": prime, "excess": new.get(prime), "also": {str(k): v for k, v in new.items() if k != prime},
            "records": records, "alpha_line": alpha_line, "secs": secs, "rc": code, "reason": reason[:300]}


def merge(logs, results):
    """Appends the runs' new records to LOGS and copies each new alpha line into its place."""
    fresh = []
    for name in RECORD_FILES:
        path = os.path.join(logs, name)
        have = read_records(path)
        add = {}
        for r in results:
            for e in r.get("records", {}).get(name, []):
                k = int(e[1:].split(",", 1)[0])
                if k in have or k in add:
                    if (have.get(k) or add.get(k)) != e:
                        sys.exit("%s: conflicting entries %s and %s -- stopping" % (name, have.get(k) or add.get(k), e))
                    continue
                add[k] = e
        if add:
            append_records(path, [add[k] for k in sorted(add)])
        if name == "excess_records.txt":
            fresh = sorted(add)
    # alpha_records.txt is indexed by line (line i is the i-th odd prime), so each new line replaces
    # that prime's "Skipping" line, padded to the same width.
    path = os.path.join(logs, "alpha_records.txt")
    with open(path) as f:
        lines = f.read().split("\n")
    for r in results:
        if not r.get("alpha_line"):
            continue
        for i, line in enumerate(lines):
            fields = line.split()
            if len(fields) > 1 and fields[0] == "Skipping" and fields[1] == str(r["p"]):
                lines[i] = r["alpha_line"].ljust(len(line))
    with open(path, "w") as f:
        f.write("\n".join(lines))
    return fresh


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("binary")
    ap.add_argument("logs")
    ap.add_argument("--primes", type=int, nargs="*", help="default: every Skipping prime in LOGS")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--timeout", type=float, default=None, help="seconds per prime (default: none)")
    ap.add_argument("--limit", type=int, default=4294967295, help="MAX_TERM_COUNT for each run")
    ap.add_argument("--results", default=None)
    ap.add_argument("--check", default=None)
    ap.add_argument("--env", action="append", default=[])
    ap.add_argument("--no-merge", action="store_true")
    ap.add_argument("--recheck", action="store_true",
                    help="recompute the --primes that LOGS already has (each run forgets only its own "
                         "prime) and compare with the recorded excess; merges nothing")
    a = ap.parse_args()
    if a.recheck:
        if not a.primes:
            sys.exit("--recheck needs --primes")
        a.no_merge = True

    binary = os.path.abspath(a.binary)
    logs = os.path.abspath(a.logs)
    results_path = a.results or os.path.join(logs, "lift_search", "recheck.jsonl" if a.recheck else "sweep.jsonl")
    os.makedirs(os.path.dirname(results_path), exist_ok=True)
    env = dict(os.environ, NIM_LIFT_ONLY="1")
    for kv in a.env:
        k, v = kv.split("=", 1)
        env[k] = v
    check = read_excess(a.check) if a.check else {}

    done = {}
    if os.path.exists(results_path):
        with open(results_path) as f:
            for line in f:
                if line.strip():
                    r = json.loads(line)
                    done[(r["p"], r.get("round", 0))] = r

    rnd = 0
    while True:
        todo = a.primes if a.primes else skipped_primes(logs)
        known = read_excess(os.path.join(logs, "excess_records.txt"))
        if a.recheck:
            check.update({p: known[p] for p in todo if p in known})
        else:
            todo = [p for p in todo if p not in known]
        results = [done[(p, rnd)] for p in todo if (p, rnd) in done]
        todo = [p for p in todo if (p, rnd) not in done]
        print("round %d: %d primes to run, %d already done" % (rnd, len(todo), len(results)), flush=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool, open(results_path, "a") as out:
            futs = {pool.submit(run_one, binary, logs, p, a.limit, a.timeout, env, a.recheck): p for p in todo}
            for fut in concurrent.futures.as_completed(futs):
                r = fut.result()
                r["round"] = rnd
                out.write(json.dumps(r) + "\n")
                out.flush()
                results.append(r)
                status = ("excess %d" % r["excess"]) if r["excess"] is not None else ("no result: %s" % (r["reason"] or r["rc"]))
                print("  p = %d: %s (%.0f s)" % (r["p"], status, r["secs"]), flush=True)

        bad = [(r["p"], r["excess"], check[r["p"]]) for r in results
               if r["excess"] is not None and r["p"] in check and check[r["p"]] != r["excess"]]
        if a.recheck:
            got = [r for r in results if r["excess"] is not None]
            print("recheck: %d of %d primes recomputed, %d mismatches" % (len(got), len(results), len(bad)), flush=True)
        if bad:
            sys.exit("MISMATCH with %s (p, computed, expected): %s -- nothing merged" % (a.check, bad))
        if a.no_merge:
            break
        merged = merge(logs, results)
        print("round %d: merged %d new excess values: %s" % (rnd, len(merged), merged), flush=True)
        if not merged or a.primes:
            break
        rnd += 1


if __name__ == "__main__":
    main()
