# transfinite-nim-calculator

transfinite-nim-calculator computes with transfinite nimbers, chiefly Lenstra's excess and the nimbers alpha(p). It began as a C++ port of the nim-field code in Aaron Siegel's cgsuite (Scala, GNU GPL v3.0). Since then it has gained its own algorithms: a Kummer-lift excess test built on NTL, a multithreaded term algebra with checkpointing, and shortcuts justified by the Lean proofs in `lean/`.

## License

This project is licensed under the GNU General Public License v3.0. See the [LICENSE](LICENSE) file for details.

## Author

Django Peeters

## Building

Needs a C++11 compiler, Boost (header-only multiprecision) and NTL with gf2x and GMP, e.g. on Debian/Ubuntu `apt install libboost-dev libntl-dev libgf2x-dev libgmp-dev`. Then run `make`.

The Makefile doesn't track header dependencies, so run `make clean` before `make` after a header changes.

Arithmetic that could overflow is checked (`src/safeguard.hpp`): instead of wrapping around and recording a wrong value, the program prints `SAFEGUARD FAILED: ...` on stdout and stderr and exits with code 3. This covers term counts and table offsets of the term algebra, the 256-bit finite nimbers and ordinal coefficients (Boost's `checked_uint256_t`), 16-bit ordinal exponents and coefficients, primes past 16 bits, excess candidates past 255, and the records read from the logs directory.

## Usage

Currently, there is support for nim-addition, nim-multiplication and nim-powers. This also (necessarily) includes calculating Lenstra excess and converting the results to an a-file and a b-file for the [OEIS](https://oeis.org/A380496), needing the most time and space in the calculation and the programming itself. When calculating Lenstra excess, some other values are calculated as well (Q-sets, the nimbers alpha(p), degree of kappa(p)). Following are some examples of these features.

Every invocation has the same shape:
```
./bin/main LOGS_DIR COMMAND [args...]
```
`LOGS_DIR` is the relative path to the folder where log/cache files are kept (created automatically if it doesn't exist yet) — it comes first since it isn't specific to any one command. `COMMAND` is one of `alphas`, `alpha`, `afile`, `bfile`, `calc` (below).

First and foremost, you can just let the program calculate the nimbers alpha(p) in order, starting from p=3:
```
./bin/main logs alphas
```
If you let this run for long enough, you will encounter an Out Of Memory error because the calculations need more space. This is normal behavior. To this end, you can specify how big a calculation may go depending on the exponent of the impartial term algebras (fields of order 2^n). The default value is 1000000 (a million, for practical purposes). For example:
```
./bin/main logs alphas 3000000
```
If you're running this on a server with a wall-time cap (e.g. a 72-hour job limit), you can chunk a sweep across multiple jobs by giving a starting prime as a second argument to `alphas`, either directly or by index (same `nth_prime` convention as below):
```
./bin/main logs alphas 3000000 173
```
```
./bin/main logs alphas 3000000 nth_prime 40
```

For large algebras, the squaring loop at the heart of the excess calculation runs on all CPU cores the process may use (for a batch job: the cores it was given). Set `EXCESS_POWER_THREADS` to use fewer, e.g. `EXCESS_POWER_THREADS=4 ./bin/main logs alpha 269`; `EXCESS_POWER_THREADS=1` runs single-threaded.

Memory, not the exponent, is often what limits a batch job: an algebra needs about 16 bytes × its exponent × the sum of (l − 1) over its components (l the prime of each component), so one large component makes it explode (alpha(7027) needs about 52 GB at exponent 2.7 million, alpha(10883) about 259 GB at 3 million). Set `MAX_MEMORY_GB` to the job's memory so primes that won't fit are skipped (`Skipping 10883 (excess(10883) needs 258.8 GB)`) instead of the job being killed, e.g. `MAX_MEMORY_GB=70 ./bin/main logs alphas 3000000`. The estimate is slightly conservative, about 3–9% above measured peaks.

Excess has a fast path, the Kummer lift (`src/kummer_lift`). Let q be the largest odd prime power in the Q-set. When the rest of the candidate splits off from q (the lift applies to about a third of the hardest primes), each candidate is tested through its norm down to GF(2^f(p)). Only a field of degree d/q is built, as an ordinary finite field (NTL), instead of the term algebra of degree d. This is typically hundreds of times faster on large fields: for example, excess(983) at degree 1.4 million takes about 20 s. When the lift does not apply, or when a field exceeds `NIM_LIFT_MAX_K` (default 60000) or `NIM_LIFT_MAX_D` (default 10^8), the term-algebra search runs as before. Set `NIM_NO_LIFT=1` to always use the term algebra, for example to cross-check results.

The lift's work is a few hundred very large GF(2)[x] products, done by gf2x through NTL, plus coefficient-wise work around them that runs on `NIM_LIFT_THREADS` threads (default: all cores). `NIM_LIFT_MUL_DEPTH` (default 2) is how many Karatsuba levels of each big product run in parallel. Set `NIM_LIFT_PROGRESS_D=1` to see the lift's progress lines for every field size, not only from degree 10^8 on. A two-level lift saves its state to `LOGS_DIR/lift_checkpoint_P_M.bin` every `NIM_LIFT_CHECKPOINT_MIN` minutes (default 30, 0 turns it off) and resumes from it when the same trial is started again, so a job killed at its walltime loses at most that much work. The file is removed when the trial finishes.

### Fast gf2x

How fast the lift runs depends mostly on whether gf2x uses the CPU's carry-less multiply instruction (pclmul). The gf2x packaged by Debian and Ubuntu does not: there a product of the size the lift uses for excess(1663) takes 0.35 s instead of 0.02 s, and the whole lift runs 10 to 15 times slower (excess(1663): 260 s against 19 s). `make gf2x-check` times one such product and says which kind of gf2x the build links to. If it reports "slow", build gf2x yourself and point the build at it:
```
curl -LO http://archive.ubuntu.com/ubuntu/pool/universe/g/gf2x/gf2x_1.3.0.orig.tar.gz
tar xzf gf2x_1.3.0.orig.tar.gz && cd gf2x-1.3.0
./configure --prefix=$HOME/gf2x CFLAGS="-O3 -march=native" && make -j && make install
cd -   # back to the repository
make clean && make GF2X_DIR=$HOME/gf2x && make gf2x-check GF2X_DIR=$HOME/gf2x
```
`GF2X_DIR` puts that library ahead of the system's, also for NTL's own calls into gf2x. If your NTL has gf2x built into `libntl.so`, as some cluster modules do, `GF2X_DIR` cannot replace it; check it with `objdump -d $EBROOTNTL/lib/libntl.so | grep -c pclmul` instead (a count above 0 means it is already fast).

### Sweeping the primes the lift reaches

`NIM_LIFT_ONLY=1` makes `excess()` give up on a prime the lift does not cover (the prime gets a `Skipping p (excess(p) needs the term algebra)` line) instead of starting a term-algebra search that can take days. `scripts/lift_sweep.py` uses it to compute every prime still marked `Skipping`, each in its own copy of the logs folder, several at a time, and merges the results back:
```
scripts/lift_sweep.py bin/main logs --jobs 8 --env NIM_LIFT_THREADS=4 --check logs/lift_search/gap_excess.txt
```
It repeats until a round finds nothing new, since a newly known excess can unlock other primes' Q-sets, and it resumes from `logs/lift_search/sweep.jsonl` if interrupted. `--recheck --primes P ...` recomputes primes that are already recorded and compares, as a regression test.

You can also let the program calculate a specific alpha(p), for example:
```
./bin/main logs alpha 47
```
For convenience, you can also specify which prime using their index (nth_prime(2) = 3, nth_prime(3) = 5, etc.):
```
./bin/main logs alpha nth_prime 15
```
There's also the option to just leave this information out. In this case, the program will calculate the first unknown alpha(p) (unknown to your copy of the program, to update this information you can just pull from this repository). For example:
```
./bin/main logs alpha
```
`alpha` uses the same default size limit (1000000) as `alphas`. To raise it, put the limit after the prime (write `next` for the first unknown prime):
```
./bin/main logs alpha 11909 2100000
```
```
./bin/main logs alpha next 2100000
```
IMPORTANT NOTE: the current implementation only works for primes smaller than 12289, the 1470-th prime. (This is because the Q-set of 12289 would be {2048, 3}, and this leads to a finite summand not fitting in a `uint256_t`.) `alphas` stops before 12289, and `alpha` refuses primes from 12289 on.

Last but not least, you can convert the stored Lenstra excess (inside `logs/excess_records.txt`) to an a-file for OEIS:
```
./bin/main logs afile
```
and analogously to a b-file:
```
./bin/main logs bfile
```

## Calculating with nimbers

Beyond computing individual alpha(p) values, you can evaluate ordinal/nimber arithmetic expressions directly:
```
./bin/main logs calc "w^3 + w*2 + 1"
```
`+`, `*` and `w^E` are ordinal (Cantor normal form) arithmetic — the same non-commutative sum/product used to write ordinals below w^(w^w) in normal form (so e.g. `2 * w` gives `w`, not `w*2`, and `(w+1) * 2` gives `w*2 + 1`).

`+.`, `*.` and `^.` are nim (field) arithmetic instead — nim-addition, nim-multiplication, and nim-exponentiation (with a plain non-negative integer exponent), the operations alpha(p) exists to support. For example:
```
./bin/main logs calc "w +. w"     # nim-add: always 0 for any value +. itself
./bin/main logs calc "w *. w"     # nim-multiply: w^2
./bin/main logs calc "w ^. 5"     # nim-power
```
Large enough nim-multiplications/-powers will compute alpha(p) values on demand behind the scenes, same as the `alpha`/`alphas` commands, and are subject to the same prime-size limitation noted above.

A bare (unparenthesized) exponent after `w^` can only be `w` itself or a plain integer, since exponentiation binds tighter than `+`/`*` — anything more needs explicit parentheses, e.g. `w^(w*2)` or `w^(w^2 + 3)`.

## Testing and benchmarking

The unit tests (`test/test.cpp`) build and run with:
```
make test && ./bin/main_test
```
Each test works in a fresh directory under `test_logs/`, so nothing is read from your `logs/` cache.

To compare the speed of two builds (e.g. `main` against a change), `scripts/bench_ab.py` times `alpha P` for both, interleaving the runs, on a copy of `logs/` in which only P's own results are forgotten. It also checks that each run reproduces the recorded alpha(P):
```
scripts/bench_ab.py old_main bin/main 269 --rounds 3
```
Timings on a laptop or VM vary by several percent between identical runs, so trust a difference only if it holds across rounds.

That's it!
