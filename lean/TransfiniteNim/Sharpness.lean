import TransfiniteNim.Sharpness.Gaps
import TransfiniteNim.Sharpness.Cyclotomic
import TransfiniteNim.Sharpness.Constraints
import TransfiniteNim.Sharpness.OrderBound
import TransfiniteNim.Sharpness.OrbitGap
import TransfiniteNim.Sharpness.OrbitGapFive
import TransfiniteNim.Sharpness.OrbitGapFourFive
import TransfiniteNim.Sharpness.OrbitGapEight
import TransfiniteNim.Sharpness.OrbitGapFermat
import TransfiniteNim.Sharpness.Residues

/-!
# Sharpness of the excess lower bound: reduction to one element of `GF(2^f)`

`ExcessSearch.guess_le` proves the C++ starting guess (`0`, `1` by (4.3), `4` by (4.4)) is a
lower bound for Lenstra's excess. *Sharpness* is the statement that the excess equals the guess,
i.e. that the candidate `[κ_{f(p)} + guess]` is **not** a `p`-th power below `κ_p`.

`TransfiniteNim.Sharpness.Basic` reduces sharpness at `p` to a power test in `GF(2^f)`, `f = f(p)`, applied to the norm
of the candidate. The candidate only depends on `f`, so the conjecture "excess = guess for every
`p`" becomes one primitivity statement per order `f`.

* `notPthPower_iff_pow_test`: (3.6) run in any `GF(2^D) ⊇ 2(β)` with `p ∤ D/d(β)` and
  `p ∣ 2^D - 1` (the argument of `ExcessSearch.cppTest_iff`, with `D` free).
* `pow_test_norm`: norm descent, `x^((2^D-1)/p) = (x^((2^D-1)/(2^e-1)))^((2^e-1)/p)` for
  `f ∣ e ∣ D`.
* **`excess_eq_guess_iff`** (Theorem A): if `α_p = [κ_{f(p)} + e]`, then `e = guess p` iff the
  norm of the candidate down to `GF(2^e')` is not a `p`-th power there, for any admissible `D, e'`.

Families with a closed form for the norm:

* **`excess_eq_zero_iff_of_two_pow`** (Theorem B, `f(p) = 2^(m+1)`, i.e. `p ∣ F_m`): the excess
  is `0` iff `u = (F + 1)/F` (`F = ∗(2^(2^m))`) satisfies `u^(F_m/p) ≠ 1`. So excess `0` for every
  prime factor of `F_m` iff `u` generates the norm-one torus of `GF(2^(2^(m+1)))`. Key step:
  `fermat_pow_self`, `F^(2^(2^m)) = F + 1`. Fermat primes follow unconditionally
  (`excess_eq_zero_of_fermat_prime`).
* **`excess_eq_four_iff`** (Theorem C, `f(p) = 2·3^k`): the excess is `4` iff
  `κ² + κ + ∗2` (`κ = κ_{3^k}`) is not a `p`-th power in `GF(2^(2·3^k))`. Key step:
  `four_pow_four_pow_odd`, the Frobenius sends `∗4` to `∗4 + 1 = ∗5`.
* `excess_eq_guess_iff_norm_ne_one`: for Mersenne primes `p = 2^f - 1` the test is `ν ≠ 1`.

`TransfiniteNim.Sharpness.Basic` also has the degree bound (`excess_eq_zero_of_small_cofactor`)
and Theorem D (`excess_eq_one_iff_prod`, guess `1`).

`TransfiniteNim.Sharpness.Towers`: one element decides a whole tower of levels.

* **`excess_eq_one_all_iff_orderOf`** (Theorem H): for an odd prime `ℓ`, the norm of `κ_{ℓ^(n+1)} + 1`
  one level down is `κ_{ℓ^n} + 1`, so `ν_n` decides every `f(p) = ℓ^i`, `i ≤ n`.
* **`excess_eq_zero_iff_fermatTest_level`** (cube theorem): `∗2^(2^m)` decides every
  `f(p) = 2^(i+1)`, `1 ≤ i ≤ m`; `fermat_cube`: it is a cube for `m ≥ 2`.

`TransfiniteNim.Sharpness.ThreeAdic`: the 3-adic towers.

* **`excess_eq_four_iff_all`** (Theorem F): for `f(p) = 2·3^k`, the twelve tests of `κ + ∗4^j`
  (`5 ∤ j`) agree.
* **`excess_eq_four_iff_cyclotomic`** (Theorem G): the test is that of the cyclotomic unit
  `1 + ζ_M`, `M = 5·3^(k+1)`.
* **`excess_eq_four_iff_top`, `excess_eq_zero_iff_top`** (Theorem I, via `kummer_norm`): one
  element `1 + ζ_{5·3^(b+1)}` decides every `f(p) ∈ {2·3^j, 4·3^j}`, `j ≤ b`.
* **`excess_eq_one_iff_torus3`, `nuH_three_torus`** (`ℓ = 3`): for `f(p) = 3^n` the test is that of
  `w_n = ω (1 + η^(1 + 2·3^n)) / (1 + η)` (`η = κ_{3^n}²`, `ω = ∗2`) in the torus of order
  `Φ_{3^n}(2)`, the reduction behind Conjecture T₃.

`TransfiniteNim.Sharpness.ThreeAdic` (end) and `TransfiniteNim.Sharpness.Cyclotomic`: sharpness at
cyclotomic primes, unconditionally ((3.1) is `Lenstra.exists_excess`, now proved).

* **`excess_eq_one_of_cyclotomic_three`** (Theorem W₃): if `p = Φ_{3^n}(2)` is prime, the excess
  is `1` (`7, 73, 262657`).
* **`excess_eq_four_of_cyclotomic_six`** (Theorem W₆): if `3p = Φ_{2·3^k}(2)` with `k ≥ 2`, the
  excess is `4` (`19, 87211`). Key step: `kappa_not_root_low`.

`TransfiniteNim.Sharpness.Bounds`: the general picture and upper bounds.

* **`excess_eq_guess_iff_torus`**: `p ∣ Φ_f(2)` and the test is that of the projection of the norm
  to the torus of order `Φ_f(2)`, the reduction behind Conjecture U.
* **`excess_lt_of_katz`**: assuming Katz's character-sum estimate (the hypothesis `KatzBound`,
  not in Mathlib), the excess is `< m + 2^(2^k)` once `n − 1 < √(2^(2^k))`,
  `n = lcm(d(cand p m), 2^k)/2^k`.
* **`cand_status_frob`**: the candidate statuses are invariant under the Frobenius that fixes the
  odd part of `κ_f`.

`TransfiniteNim.Sharpness.Gaps`: values the excess cannot take, unconditionally.

* **`excess_gap_two_mul_three_pow`**: for `f(p) = 2·3^k`, the excess is `4` or at least `16`.
* **`excess_gap_four_mul_three_pow`**: for `f(p) = 4·3^k`, the excess is `0` or at least `12`.
* **`excess_even_fermat`**: for `f(p) = 2^(m+1)`, an excess below `2^(2^m)` is even.

`TransfiniteNim.Sharpness.Constraints`: what a counterexample (`e ≠ guess p`) must look like.

* **`orderOf_torusElt_dvd`**: the torus element `w = torusElt p` has order dividing `Φ_f(2)/p`;
  two counterexamples at one `f` give `orderOf w · p₁ · p₂ ∣ Φ_f(2)` (`orderOf_torusElt_dvd_two`).
* **`counterexample_dichotomy`**: either every prime factor of `orderOf w` divides `f` (the
  degenerate case, which contains `w` in a proper subfield, `prime_dvd_ordTwo_of_deg_lt`), or
  `Φ_f(2)/p` has a second primitive prime factor `q`, with `f < q ≤ Φ_f(2)/p`.
* **`excess_eq_guess_iff_dvd_orderOf`**: for `p² ∤ Φ_f(2)`, `p` is sharp iff `p ∣ orderOf w`.
* **`two_mul_lt_of_counterexample_odd`**: for odd `f`, a non-degenerate counterexample has
  `2f < Φ_f(2)/p`; `excess_eq_guess_of_dvd_orderOf`: the second prime `q` is sharp.
* **`excess_eq_guess_iff_of_cofactor_gcd`**: the general form of Theorems W₃, W₆ and the
  Fermat-prime case: if `p` is the only primitive prime divisor of `2^f − 1`, the excess is the
  guess iff `w^r ≠ 1`, `r = gcd(f, Φ_f(2))`. By lifting the exponent, `r` is `1` or the largest
  prime of `f` and divides `Φ_f(2)` once (`gcd_phiTwo_eq_one_or_prime`, `not_sq_dvd_phiTwo`).

* **`excess_gap_three_pow`**: for `f(p) = 3^k`, the excess is `1`, `4`, or at least `16`.

`TransfiniteNim.Sharpness.OrbitGapFive`: `α_5 = ∗4` (`alpha_five`), and for `f(p) = 5^n` the
Frobenius `x ↦ x^(16^(5^(n-1)))` sends `κ` to `∗4^3·κ` (lifting the exponent at `5`), so the status
of `κ + ∗4^e` depends only on `e mod 3`.

* **`excess_gap_five_pow`**: for `f(p) = 5^n`, the excess is `1`, `2`, `3`, or at least `16`.

`TransfiniteNim.Sharpness.OrbitGapFourFive`: for `f(p) = 4·5^n`, `Q(f) = {5^n}` and the candidates
are the same as for `5^n`; the Frobenius `x ↦ x^(4^(5^n))` inverts the `p`-th power test, which
forces one class mod 3 and links the other two.

* **`excess_gap_four_mul_five_pow`**: for `f(p) = 4·5^n`, the excess is `1` or at least `16`.

`TransfiniteNim.Sharpness.OrbitGapEight`: for `f(p) = 8·3^k`, `Q(f) = {8, 3^k}` and the candidates
are `κ_{3^k} + ∗(16 + m)`. The Frobenius `x ↦ x^(2^(3^(k-1)))` links `κ + y` with `κ + g_r(y)`,
`g_r(y) = ∗2·(y⁻¹)^(2^r)`, and the orbits of `g_r` on `GF(256)` are checked by `decide` with the
verified nim multiplication of `TransfiniteNim.NimMul`.

* **`excess_gap_eight_mul_three_pow`**: for `f(p) = 8·3^k`, the excess is `0, 2, 8, 10` or `≥ 48`.

`TransfiniteNim.Sharpness.OrbitGapFermat`: for `f(p) = ℓ^n` with `ℓ = q + 1 = 2^(2^k) + 1` a Fermat
prime (`k ≥ 1`), the Frobenius `x ↦ x^(Q^(ℓ^(n-1)))`, `Q = q²`, sends `κ` to `β·κ` with `β` a
primitive `ℓ`-th root of unity in `GF(Q)`, so `κ + β·y` and `κ + y` share their status. As
`GF(Q)* = GF(q)* × μ_ℓ`, every candidate below `Q` shares its status with one below `q`.

* **`excess_gap_fermat_pow`**: for `f(p) = ℓ^n`, the excess is `< q` or `≥ q²`; so `≤ 15` or
  `≥ 256` for `ℓ = 17`, `≤ 255` or `≥ 65536` for `ℓ = 257`, `≤ 65535` or `≥ 2^32` for `ℓ = 65537`.

`TransfiniteNim.Sharpness.Residues`: a residue constraint valid for every prime, and a sharper
upper bound.

* **`excess_frob_bit`**: let `t = d(O)` (`O` the odd part of `κ_f`) and `M = 2^(2^j)` with
  `2^(j+1) ∤ t`. If `h + e = M a + b`, `1 ≤ a < M`, `b < M`, then `b < a xor b`: bit `log₂ a` of
  `b` is `0` (the Frobenius `y ↦ y^M` sends `∗(M a + b)` to `∗(M a + (a xor b))`,
  `natCast_fermat_frob`). Generalizes `excess_even_fermat` (`a = 1`).
* **`excess_lt_of_weil`**: with `MixedWeilBound` (Weil's bound `n√q` for `Σ χ(β + x) ψ(x)`,
  `ψ` a nontrivial additive character of `GF(q)`) on top of `KatzBound`, the excess is below
  `c + 2^j` as soon as `n√q < 2^j (1 + 1/√q)`, for any `j ≤ 2^k`. The sign characters
  `x ↦ (-1)^(x·c)` cut the first `2^j` candidates out of `GF(q)` (`indicator_lt_two_pow`).

Apart from `excess_lt_of_katz` and `excess_lt_of_weil`, which take `KatzBound` (and
`MixedWeilBound`) as hypotheses, nothing here assumes
anything beyond (3.1) (`he`), which is how `ExcessSearch` states its results too. (3.1) itself is
now proved (`Lenstra.exists_excess`, via Lemma (3.4) and Kornblum's theorem in `Kornblum/`), so
for every odd prime `p` an `e` satisfying `he` exists and these results are unconditional. What stays open
is the primitivity of the named elements, an Artin-type question.
-/
