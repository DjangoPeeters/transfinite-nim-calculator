# Excess search outside the C++ range (NTL engine)

Independent checker for excess(p) = guess(p), based on Theorem A: excess(p) = guess(p) iff the
norm of beta_f = kappa_f + guess down to GF(2^f) is not a p-th power. It does not use the
nimber term algebra. Instead it builds Lenstra's generators inside an ordinary finite field
(NTL `GF2E`), using the relations kappa_l^l = alpha_l, kappa_{l^k}^l = kappa_{l^(k-1)}, and
F_j^2 + F_j = prod_{i<j} F_i. Any root of each relation works, since every step is an
irreducible extension. Excess values for smaller primes come from `../logs/excess_records.txt`;
where a value is missing, guess is assumed, and that prime is tested in the same run.

## Build

Needs `libntl-dev libgf2x-dev libgmp-dev`.

    g++ -O2 -o engine engine.cpp -lntl -lgf2x -lgmp -lpthread

## Method 1: flat field (`hubrun.py`)

Builds GF(2^d) with d = lcm(cl(f), deg *guess) and groups primes whose degree divides a shared
field. Practical up to d of about 30,000 (most of the time goes into finding a sparse
irreducible polynomial).

    python3 hubrun.py 30000 10000000 results/run30k.jsonl   # max degree, max prime, output

## Method 2: Kummer lift (`liftrun.py`)

Let q = l^a be the largest odd prime power in Q(f). When the rest of beta and alpha_l lie in
K = GF(2^k) with l not dividing k and d = q*k, the engine builds only K as a flat field. It then
works in L = K[Y]/(Y^q - alpha_l), with beta = Y + c:

- **Frobenius.** phi = Frob^f acts as phi^i(Y) = c_i * Y^(r_i), where r_i = 2^(f i) mod q.
  The c_i compose in closed form.
- **Norm.** N = prod_{i < d/f} phi^i(beta) takes O(log(d/f)) multiplications
  (Kronecker-packed).
- **Test.** N^((2^f-1)/p) != 1, which costs about f/5 multiplications instead of d/5.
- **Sanity check.** phi(N) = N confirms that N lies in GF(2^f).

Usage:

    python3 liftrun.py rec 40000 6000000 results/liftrec.jsonl   # validate on recorded primes
    python3 liftrun.py gap 40000 30000000 results/liftgap.jsonl  # untested primes < 12289
    python3 liftrun.py new 40000 30000000 out.jsonl 1000000      # primes 12289..10^6

The arguments are: mode, max k, max d, output file, and (mode `new` only) the upper prime bound.
Runs resume by skipping primes already in the output file. Every run also checks the guess
from below: for m < guess, kappa_f + m must come out as a p-th power.

`model.py` prints the heuristic (each prime fails with chance 1/p).

## Results (`results/`)

- `new_excess.txt`: 1241 primes from 12289 to 10^7 with d <= 30000 (method 1). All have
  excess = guess.
- `gap_excess.txt`: 41 primes below 12289 that the C++ had not yet done, with fields up to
  5.8*10^6 (method 2). All have excess = guess. The 13 of them that the `cpp-speed` cluster runs
  also computed agree.
- `liftrec.jsonl`: method 2 reproduces the recorded excess for 880 primes, with fields up to
  2.3*10^6.
