# Lean formalization (`lean/`)

Lean 4 + Mathlib proofs about the quantities the C++ calculator computes (Lenstra's α_p, κ_q,
excess m_p). The project builds on vihdzp's
[CombinatorialGames](https://github.com/vihdzp/combinatorial-games) (`Nimber` field, simplest
extension theorem), pinned to a fixed commit in `lakefile.toml`.

Lean is only needed on a dev machine. The C++ build, `make`, and the doduo jobs don't use it.

## Setup

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake update                 # resolves the pinned commit; also downloads the Mathlib cache
lake exe cache get          # only needed if the cache wasn't downloaded above
lake build                  # first run also compiles CombinatorialGames (a few minutes)
lake env lean scripts/Axioms.lean   # every theorem should list only propext/choice/Quot.sound
```

`lean/.lake/` (several GB of oleans) is git-ignored.

## Theorems and the C++ code they cover

| Lean theorem | Statement | C++ site |
|---|---|---|
| `Basic.ordTwo` | `orderOf (2 : ZMod p)` | `nt_funcs::f` |
| `two_pow_ordTwo`, `two_pow_ne_one_of_lt`, `ordTwo_pos` | `ordTwo p` is the least `h ≥ 1` with `2^h ≡ 1` | the `f` loop |
| `ordTwo_dvd_sub_one` | `ordTwo p ∣ p − 1` | — |
| `dvd_two_pow_sub_one_iff` | `p ∣ 2^T − 1 ↔ ordTwo p ∣ T` | `nt_funcs::div_2_pow_min_1` |
| `maxPowMinPrimeDiv_dvd`, `coprime_maxPowMinPrimeDiv` | `q ∣ h` and `gcd(q, h/q) = 1` | `max_pow_min_prime_div` in `kappa_set` |
| `PthPower.isPthPower_iff_pow_eq_one` | finite field `K`, `d ∣ \|K\|−1`, `x ≠ 0`: `x` is a `d`-th power ↔ `x^((\|K\|−1)/d) = 1` | the `respow != one` test in `important_funcs::excess` / `excess_power` |
| `PthPower.isPthPower_of_coprime` | `gcd(d, \|K\|−1) = 1` ⇒ every `x` is a `d`-th power | the `div_2_pow_min_1 failed, stopping search` branch of `excess` (see caveat 2) |
| `Degree.deg` | least `m ≥ 1` with `a^(2^m) = a` | `impartial_term_algebra::degree` / `q_set_degree` |
| `Degree.deg_add_dvd_lcm`, `deg_dvd_lcm_deg_add` | `deg(a+b) ∣ lcm(deg a, deg b)`, `deg a ∣ lcm(deg(a+b), deg b)` (char 2) | — |
| `Degree.deg_add_eq_lcm` | if `deg a` and `deg b` have different ℓ-adic valuations at every prime ℓ that divides either of them, then `deg(a+b) = lcm` | basis for replacing `degree()` in `kappa_set` |
| `Degree.deg_ne_zero`, `deg_add_eq_lcm_of_finite` | in a finite field of char 2, `deg a ≠ 0`, so `deg_add_eq_lcm` needs only the valuation condition | — |
| `Degree.not_dvd_deg_add`, `not_dvd_deg_sum` | a prime dividing no summand's degree doesn't divide the sum's degree | inductive step for "ℓ ∤ deg α_ℓ" |
| `KappaSet.kappaSet` | `kappa_set` with `degree(κ(g))` abstracted as a function `D` | `important_funcs::kappa_set` |
| `KappaSet.mem_kappaSet` | every element of `kappa_set(h)` divides `h`, and is a prime power for `h ≥ 2`, whatever `D` returns | Q-set shape assumed by `excess`/`finite_summand` |
| `KappaSet.two_le_ordTwo` | `f(p) ≥ 2` for odd primes `p` | — |
| `Kappa.kappa`, `kappa_two_pow`, `kappa_odd_prime_pow` | κ_{2^n} = 2^(2^(n−1)); κ_{p^n} = ω^(ω^(k−1)·p^(n−1)) for the k-th odd prime p | `www_nim::kappa`, `finite_summand` (`1 << (q >> 1)`) |
| `kappa_three/four/five/nine/eleven` | sanity values (ω, 4, ω^ω, ω³, ω^(ω³)) | match `alpha_records.txt` |
| `Excess.isPthPower_of_root` | `κ^(ℓ^n) = a ≠ 0`, `a^(2^d) = a`, primes `p ≠ ℓ`, `p ∤ 2^d − 1` ⇒ `κ = (κ^k)^p` for some `k` | — |
| `Excess.kappa_isPthPower` | same conclusion from `ℓ ∣ f(p)` and `ℓ ∤ d`: with Lenstra's `κ_q^q = α_ℓ` and `d = deg α_ℓ`, κ_q is a p-th power in every field containing it | the starting guess `excess1 = 1` in `important_funcs::excess` (the code comment cites this theorem) |
| `Excess.excess_guess_one_sound` | for any `q ∈ kappa_set(f(p))`: if `κ ≠ 0`, `κ^q = α` and `ℓ ∤ deg α`, then κ is a p-th power of one of its own powers. `ℓ ∣ f(p)`, `α ≠ 0` and `α^(2^d) = α` are now proven rather than assumed | the starting guess `excess1 = 1` in `important_funcs::excess` |

## Phase 1: checking the records (`scripts/check_conjectures.py`)

```bash
python3 lean/scripts/check_conjectures.py [LOGS_DIR]   # default: logs/
```

Results on the current `logs/` (1023 odd primes with excess and Q-set recorded):

1. **Excess starting guess** (4 if f(p) = 2·3^k, 1 if Q(p) is one odd prime power, else 0):
   it matches the recorded excess for all 1023 primes. Excess 4 occurs only at p = 19, 163,
   1459. **Caveat:** this agreement is partly built in. `excess()` starts at the guess and only
   counts *up*, so an over-guess would never show up as a mismatch. The guess is therefore
   something the C++ relies on for correctness, not just a speed-up. Phase 3 now covers the
   guess-1 case (see section 4 below).
2. **Degree closed form (lcm model):**
   `deg κ_q = q · deg α_p` (with α_2 := 1),
   `deg α_p = lcm(deg(finite part), deg κ_q for odd q ∈ Q(p))`, and
   `deg κ(g) = lcm(deg κ_q, q ∈ kappa_set(g))`.
   This agrees with all 332 entries of `degree_kappa_records.txt`. (A former first entry,
   `{2,3}`, was a hand-placed seed from commit `ad76e0b`. The writer used to always prefix
   `",\n{"`, so the file needed a first entry. `kappa_set` never looks up g = 2 because g is
   always odd, so the seed was deleted.)
   `deg_add_eq_lcm` covers most of the lcm steps, but not all:
   - **κ(g) level:** in 237 of the 332 records every lcm step meets its condition. The other 95
     have at least one tied valuation.
   - **α_p level:** 96 of the 103 α_p degrees used meet it. The 7 with a tie are p = 131, 191,
     379, 547, 761, 883, 1093.

   The tied cases still agree with the data, but proving them needs a stronger lemma.
3. **Q-set reconstruction:** recomputing `kappa_set(f(p))` with lcm-model degrees in place of the
   brute-force `degree()` reproduces all 1149 recorded Q-sets.
4. **Hypotheses of `kappa_isPthPower`:** ℓ ∣ f(p) and ℓ ∤ deg α_ℓ hold in all 344 cases they
   are needed for: the 341 guess-1 primes, plus m = 0 for the 3 guess-4 primes. Every prime
   factor of deg α_ℓ is also < ℓ in all these cases, which suggests a general proof by
   induction.
5. **term_count vs. degree:** for all 1023 primes, the term_count T of the algebra `excess()`
   builds equals deg α_p under the lcm model. So testing in the smaller field F₂(α) would save
   nothing, and caveat 3 never comes up in the records.

## Caveats found while formalizing

1. `deg κ_q = q · deg α_p` (Lenstra: κ_{p^{n+1}}^p = κ_{p^n}, κ_p^p = α_p, and each is not a
   p-th power) is **not yet proven here**. It is the remaining hypothesis behind the lcm model.
   CombinatorialGames doesn't yet prove that `∗(2^2^n)` is a field (it is a `proof_wanted`
   there), so κ facts beyond the definitions still need groundwork.
2. By `isPthPower_of_coprime`: if `div_2_pow_min_1(p, T)` ever failed, *every* element of
   GF(2^T) would be a p-th power, so accepting the candidate there (`done = true`) would be
   wrong. By `dvd_two_pow_sub_one_iff` that branch is unreachable exactly when `f(p) ∣ T`.
3. `excess()` tests p-th powers in GF(2^T) with T = term_count, which may be larger than F₂(α).
   That gives the same answer as Lenstra's definition only when p ∤ T / deg α (to be formalized
   in Phase 4). In the records T / deg α = 1 always (Phase 1, item 5).
4. `excess_guess_one_sound` still assumes two things: Lenstra's relation κ_q^q = α_ℓ, and
   ℓ ∤ deg α_ℓ. Its other hypotheses (ℓ ∣ f(p), α ≠ 0, α^(2^d) = α) are now proven.
   `not_dvd_deg_sum` reduces ℓ ∤ deg α_ℓ to the same fact for each summand of α_ℓ: the
   finite part (degree a power of 2, so this needs `IsField (2^2^n)`) and each κ_{q'}
   (needs the κ-degree formula).

## Non-p-th-power side: investigated, no shortcut found

The goal was to prove that the final candidate S + guess is *not* a p-th power, so that the last
`excess_power` run could be skipped. What we found:

- **No general structural argument.** Take the guess-1 case, x = κ_q + 1 with κ_q^q = α_ℓ ∈ L
  (deg L = d). Writing the test as a norm down to a subfield E only works when p divides
  |E*|, i.e. f(p) divides deg E. But q is the whole ℓ-part of f(p), and ℓ ∤ d, so no proper
  subfield of F = L(κ_q) qualifies. Reducing via Hilbert 90 leaves the question of whether
  (ζκ_q + 1)/(κ_q + 1) is a p-th power (ζ = κ_q^(2^d−1), an ℓ-th root of unity). That is a
  discrete-log question with no closed form we know of.
- **Exponent factorization doesn't speed things up.** The test exponent always factors as
  `(2^T−1)/p = B · (1 + 2^f + … + 2^{(r−1)f})`, with B = (2^f−1)/p and r = T/f(p) (r is 84 to
  ~20,000 for every T ≥ 20000). This would replace the ~T/2 table multiplications by α with
  popcount(B) of them plus ~2·log₂ r *general* multiplications (Itoh–Tsujii). But a general
  multiplication of two dense elements costs popcount·popcount term products. That is about
  as much as all T/2 sparse multiplications by α together, so the result would be ~26× slower
  for p = 659. The current loop is fast only because α is sparse.
- **Proper subfields do exist when T has extra prime factors** (e.g. p = 659: T/f = 7590 = 2·3·5·11·23).
  But the norm down to such a subfield involves Frobenius images of deeply nested κ
  components, with no known symbolic form. Computing it numerically means dense
  multiplications again.

Conclusion: `excess_power` stays the source of truth for the "not a p-th power" side. The
formalization's speed contribution has to come from skipping `degree()` (the κ-degree formula)
and from proving guesses, not from this side.

## Roadmap

- Phase 3 (in progress):
  - Done: the excess lower bound for guess 1 (`Excess.kappa_isPthPower`).
  - Open: m = 1, 2, 3 for guess 4 (p = 19, 163, 1459); the κ-degree formula (it would let
    `kappa_set` skip `degree()`); a general proof that ℓ ∤ deg α_ℓ.
  - The lower bound justifies *where* the search starts. Skipping the final `excess_power` run
    would need the other direction, which is not available (see the section above).
  - Next speed target: the κ-degree formula, which would let `kappa_set` skip
    `degree()`/`q_set_degree()`. Any skip should come with a flag that forces the old path.
- Phase 4: Lenstra's definition of α_p over `Nimber`, and correctness of the
  `kappa_set` / `primitive_components` / `finite_components` construction.
