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
| `Kappa.kappa_lt_kappa_of_prime_lt`, `kappa_lt_omega_opow_omega_opow_omega` | κ_{ℓ^n} < κ_p for primes ℓ < p; every κ_q < ω^(ω^ω) | — |
| `FiniteNimber.pow_eq_self_of_isField` | if `∗N` is a field, `y^N = y` for `y < ∗N` | — |
| `FiniteNimber.deg_natCast_of_isField` | if every `∗(2^2^n)` is a field, `2^(2^(j−1)) ≤ x < 2^(2^j)` ⇒ `deg ∗x = 2^j` | `nim_finite_degree`, used by the `kappa_set` shortcut |
| `FiniteNimber.isField_two_two_pow` | Conway: `∗(2^2^n)` is a field (CGT `proof_wanted IsField.two_two_pow`); `enumField n = ∗(2^2^n)`. Key step: `natDegree_leastNoRoots_of_finite`. Upstreaming notes in the section docstring | — |
| `FiniteNimber.deg_natCast` | `deg_natCast_of_isField` without the hypothesis | `nim_finite_degree` |
| `KummerRoot.pow_eq_of_least` | if `X^p + a` has no root below the field `κ`, but every `X^p + c` (`c < a`) and every polynomial of degree `< p` does, then `κ^p = a` (CGT's simplest-extension theorem) | — |
| `KummerRoot.exists_root_lt_of_natDegree_lt` | if `a < κ` ⇔ (1.8)-style degree condition, polynomials of degree `< p` over `κ` have roots below `κ` (Frobenius permutes roots: `deg r ∣ D·m`, `m ≤ deg q`) | — |
| `KappaField.lt_kappa_iff_goodDeg` | **L1977 (1.8)**: `a < κ_{p^n}` ⇔ `d(a) ≠ 0`, every prime of `d(a)` is `≤ p`, `p^n ∤ d(a)`. One induction over prime powers in κ order: `p = 2` by counting roots of `X^(2^M) − X`; limit `κ_ℓ = sup κ_{P^n}`; successor via CGT's simplest extension (`leastNoRoots = X^p + β`, β the least non-p-th power) | the degree bookkeeping behind `kappa_set`, `excess` |
| `KappaField.isField_kappa_of_prime_pow`, `deg_ne_zero_iff_lt` | every κ_q is a field; algebraic ⇔ below `ω^(ω^ω)` (CGT `proof_wanted algClosure_zero`, up to stating it with `algClosure`) | — |
| `KappaField.mem_of_deg_dvd_lcm` | a subfield containing `x, w` contains every `y` with `d(y) ∣ lcm(d(x), d(w))` (finite subfields are `{y \| y^(2^t) = y}`) | — |
| `FermatSquare.fermat_sq`, `prod_fermat` | `F² = F + ∗(2^(2^m−1))` for `F = ∗(2^(2^m))` (Conway's `F² = 3F/2`), and `∗(2^(2^m−1)) = ∏_{i<m} F_i` | the finite multiplication rule behind `nim_finite` arithmetic |
| `FieldSize.pow_test_eq_of_not_dvd` | `x^(2^d) = x ≠ 0`, `p ∣ 2^d − 1`, `p ∤ r`: `x^((2^(dr)−1)/p) = 1 ↔ x^((2^d−1)/p) = 1` | the C++ test in GF(2^T) answers the same as Lenstra's (3.6) in 2(β), T = d·r |
| `FieldSize.pow_test_eq_one_of_not_dvd` | `p ∤ 2^d − 1`, `p ∣ 2^(dr) − 1`: `x^((2^(dr)−1)/p) = 1` | same, in the case where β is trivially a p-th power |
| `Components.ExcessComp.minFac_lt` | every component of `excess(p)`'s algebra is a prime power ≥ 2 whose prime is < p | `q_set`, `primitive_components`, `finite_components` |
| `Components.not_dvd_termCount`, `excess_test_eq_lenstra_test` | `p ∤ term_count`, so the GF(2^T) test equals Lenstra's (3.6) test in GF(2^d) for every `d ∣ T` with `p ∣ 2^d − 1` | `term_count_calc`, the `respow != one` test |
| `Components.primComp_finite` | `primitive_components(q)` is finite (the recursion terminates: the prime drops along `q_set`) | `primitive_components` |
| `Components.dvd_termCount_kappaSet` | `h ∣ term_count` of the algebra for `kappa_set(h)`, if each `degree(κ(g))` divides its algebra's term count | `kappa_set` + `term_count_calc` |
| `Components.ordTwo_dvd_termCount_excess`, `dvd_two_pow_termCount_sub_one` | `f(p) ∣ T`, so `div_2_pow_min_1(p, T)` succeeds (same assumption, discharged by `TermAlgebra.hD_true`) | the `exit(1)` branch of `excess` is unreachable |
| `Components.deg_dvd_of_card` | in a field with 2^T elements, `deg x ∣ T` | why the assumption holds for `impartial_term_algebra::degree` |
| `DegreeShortcut.combine_sound`, `decide_in`, `decide_out` | `combine_deg_vals` of sound parts is sound for the sum's degree; both settled decisions agree with `q ∣ degree()` | the `kappa_set` shortcut |
| `DegreeShortcut.kappaQ_sound`, `valLoop_eq`, `finJ_spec`, `deg_finite_summand` | the `kappa_q_deg_val` step, the `valuation` loop, and the finite-summand `j` loop | `kappa_q_deg_val`, `valuation`, `alpha_deg_val` |
| `Excess.isPthPower_of_root` | `κ^(ℓ^n) = a ≠ 0`, `a^(2^d) = a`, primes `p ≠ ℓ`, `p ∤ 2^d − 1` ⇒ `κ = (κ^k)^p` for some `k` | — |
| `Excess.kappa_isPthPower` | same conclusion from `ℓ ∣ f(p)` and `ℓ ∤ d`: with Lenstra's `κ_q^q = α_ℓ` and `d = deg α_ℓ`, κ_q is a p-th power in every field containing it | the starting guess `excess1 = 1` in `important_funcs::excess` (the code comment cites this theorem) |
| `KappaDegree.deg_kappa_eq` | ℓ odd prime, `κ^(ℓ^n) = a ≠ 0`, and `a` not an ℓ-th power in GF(2^D) (`a^(2^D) = a`, `ℓ ∣ 2^D − 1`, `a^((2^D−1)/ℓ) ≠ 1`) ⇒ `deg κ = ℓ^n · deg a` | the shortcut in `kappa_set`: deg κ_q = q · deg α_ℓ, using what `excess(ℓ)` verified |
| `KappaDegree.pow_mul_dvd_two_pow_sub_one_iff` | number-theory core of the above (lifting the exponent) | — |
| `Degree.factorization_deg_add_le`, `factorization_deg_sum_of_unique_max` | `v_ℓ(deg(a+b)) ≤ max`; with a unique maximum among the terms, equality | the shortcut in `kappa_set`: v_ℓ0(deg κ(g)) one prime at a time |
| `Excess.excess_guess_one_sound` | for any `q ∈ kappa_set(f(p))`: if `κ ≠ 0`, `κ^q = α` and `ℓ ∤ deg α`, then κ is a p-th power of one of its own powers. `ℓ ∣ f(p)`, `α ≠ 0` and `α^(2^d) = α` are now proven rather than assumed | the starting guess `excess1 = 1` in `important_funcs::excess` |
| `AlphaDegree.prime_dvd_deg_alpha_lt`, `not_dvd_deg_alpha` | with α_ℓ = F_ℓ + Σ_{odd q ∈ q_set(ℓ)} κ_q, deg F_ℓ = 2^j, κ_q^q = α_ℓ': every prime of deg α_ℓ is < ℓ, so ℓ ∤ deg α_ℓ | the last open hypothesis of guess 1 besides κ_q^q = α_ℓ |
| `AlphaDegree.deg_dvd_of_pow_eq` | κ^(ℓ^n) = a ⇒ deg κ ∣ ℓ^n · deg a · (ℓ − 1) | — |
| `KummerSum.pow_two_pow_add_kummer`, `deg_add_kummer` | z ∈ E, y^r ∈ E, 1, …, y^(r−1) independent over E: Frobenius^m fixes z + y only if it fixes both, so `deg(z + y) = lcm(deg z, deg y)` | ties in `combine_deg_vals` |
| `KummerSum.combine2_sound` | `combine_deg_vals` without the unique-maximum condition is sound for sums built by Kummer steps | the default tie rule (`NIM_STRICT_TIES` restores the old one) |
| `TermAlgebra.combine2_sound_kappaH`, `combine2_sound_alpha` | the sums κ(g) = Σ κ_q and α_p = F + Σ κ_q *are* Kummer-step sums (`towerSteps_kappaSet`, `towerSteps_alpha`), so the tie rule is sound with no assumption | the default tie rule |
| `TermAlgebra.hD_true`, `ordTwo_dvd_termCount_excess_true` | with true degrees and excesses, `deg κ(g) ∣ T_g`, so `f(p) ∣ T` unconditionally | caveat 2 |
| `ExcessSearch.cppTest_iff` | the C++ stopping test `cand^((2^T−1)/p) ≠ 1` in the trial algebra holds iff `cand = [κ_{f(p)} + m]` (`cand_eq`) is not a p-th power below κ_p | each iteration of the `excess` loop |
| `ExcessSearch.guess_le`, `isSearchResult_iff` | the starting guess is at most the excess, and the first m ≥ guess passing the test is exactly Lenstra's excess (given the true excesses of smaller primes) | `important_funcs::excess` |
| `ExcessSearch.cpp_excess_correct` | by strong induction over primes: every excess the C++ returns is Lenstra's, assuming only (3.1) (existence, which makes the search terminate) | `excess_records.txt` |
| `TermAlgebra.termBasis`, `excess_algebra_termBasis`, `kappaSet_algebra_termBasis` | the C++ terms (mixed-radix monomials ∏ κ_c^(e_c), components sorted by (prime, exponent)) are an 𝔽₂-basis of GF(2^T); the components are the prime-power divisors of T | `impartial_term_algebra` is a field, with the `kappa_table` reductions |
| `Sharpness.notPthPower_iff_pow_test`, `pow_test_norm` | (3.6) in any `GF(2^D) ⊇ 2(β)` with `p ∤ D/d(β)`; norm descent `x^((2^D−1)/p) = N(x)^((2^e−1)/p)` for `f ∣ e ∣ D` | — |
| `Sharpness.excess_eq_guess_iff`, `excess_eq_guess_iff_norm` | **Theorem A**: excess = guess iff the norm ν of `[κ_{f(p)} + guess]` down to `GF(2^f)` has `ν^((2^f−1)/p) ≠ 1` (ν depends only on f) | the starting guess `excess1` is the final answer |
| `Sharpness.fermat_pow_self`, `excess_eq_zero_iff_of_two_pow`, `excess_eq_zero_of_fermat_prime` | **Theorem B**: `F^N = F + 1` (`F = ∗N`, `N = 2^(2^m)`); for `f(p) = 2^(m+1)`, excess 0 iff `((F+1)/F)^(F_m/p) ≠ 1`; Fermat primes unconditionally | — |
| `Sharpness.deg_lt_of_pow_eq_one`, `excess_eq_zero_of_small_cofactor` | **Degree bound** (Theorem B corollary): if `a ≠ 1` and `a^n = 1` then `deg a < n`; so for `f(p) = 2^(m+1)`, excess 0 when `(2^(2^m)+1)/p ≤ 2^(m+1)`. The cofactor is `1 mod 2^(m+1)`, so this only reaches Fermat primes | guess 0 |
| `Sharpness.fermatTest_eq`, `fermat_test_iff`, `fermat_cube`, `excess_eq_zero_iff_fermatTest_level` | **Cube theorem**: for `f(p) = 2^(i+1)`, the p-th power test of `F_m = ∗2^(2^m)` in `GF(2^(2^(m+1)))` is that of `F_i` raised to `3^(m−i−1)`; so for `i ≥ 1` one element `F_m` decides sharpness at every factor of `2^(2^i)+1`, `i ≤ m`, and `F_m` is a cube for `m ≥ 2` | — |
| `Sharpness.four_pow_four_pow_odd`, `excess_eq_four_iff` | **Theorem C**: for `f(p) = 2·3^k`, excess 4 iff `κ_{3^k}² + κ_{3^k} + ∗2` is not a p-th power in `GF(2^(2·3^k))` | guess 4 |
| `Sharpness.kappa_pow_frob`, `chiTest_frob`, `PT_iff_PT_one`, `excess_eq_four_iff_all` | **Theorem F (all or nothing)**: for `f(p) = 2·3^k`, `σ = x ↦ x^(2^(3^(k−1)))` sends `κ_{3^k}` to `∗2·κ⁻¹`, so the p-th power tests of the twelve `κ_{3^k} + ∗4^j` (`5 ∤ j`) in `GF(2^(4·3^k))` are equivalent; excess 4 iff any one of them fails | guess 4 |
| `Sharpness.orderOf_kappa_three_pow`, `orderOf_zeta`, `excess_eq_four_iff_cyclotomic` | **Theorem G**: `κ_{3^k}` has order `3^(k+1)`, `ζ = κ_{3^k}/∗4` has order `M = 5·3^(k+1)`, and `κ + ∗4 = ∗4·(1 + ζ)`; so for `f(p) = 2·3^k`, excess 4 iff the cyclotomic unit `1 + ζ_M` is not a p-th power in `GF(2^(4·3^k))` | guess 4 |
| `Sharpness.kummer_norm`, `kappa_four_level_norm`, `chi_descent` | **Kummer norm**: if `κ^ℓ = c₀ ∈ GF(2^D)` and `κ ∉ GF(2^D)`, the norm of `κ + c` from `GF(2^(Dℓ))` is `c^ℓ + c₀`; for the 3-power tower over `GF(16)`, `N(κ_{3^(n+1)} + ∗4^e) = κ_{3^n} + ∗4^(3e)`, so the p-th power test descends level by level | tool |
| `Sharpness.PT_iff_PT_one'`, `PT_level`, `PT_iff_cyclotomic`, `excess_eq_zero_iff_four_mul`, `excess_eq_four_iff_top`, `excess_eq_zero_iff_top` | **Theorem I**: for `f(p) = 4·3^k` the guess is 0 with candidate `κ_{3^k} + ∗4`; for any `p ∣ 2^(4·3^k) − 1` (`p ≠ 3, 5`) the twelve tests `κ + ∗4^j` (`5 ∤ j`) agree, and they agree with the test one level up. So the single element `1 + ζ_{5·3^(b+1)}` decides sharpness at every prime with `f(p) ∈ {2·3^j, 4·3^j}`, `j ≤ b` | guess 4 and 0 |
| `Sharpness.excess_eq_one_iff`, `coprime_deg_alpha`, `tau_kappa_pow`, `norm_eq_prod_tau`, `excess_eq_one_iff_prod` | **Theorem D**: for `Q(f) = {ℓ^n}` (`ℓ` odd) with guess 1, excess 1 iff the norm of `κ_{ℓ^n} + 1` from `GF(2^(ℓ^n·d₀))` (`d₀ = d(α_ℓ)`, coprime to `ℓ`) to `GF(2^f)` is not a p-th power. For `f = ℓ^n`, with `τ = x ↦ x^(2^(q t))`, `q t ≡ 1 mod d₀`: `τ(κ)^q = (κ²)^q` and the norm is `∏_{j<d₀} (τ^j(κ) + 1)` | guess 1 |
| `Sharpness.kappa_level_norm`, `kappa_norm_down`, `nuH_test_eq`, `excess_eq_one_iff_nuH`, `excess_eq_one_all_iff_orderOf` | **Theorem H (Mersenne tower)**: for an odd prime `ℓ`, the norm of `κ_{ℓ^(n+1)} + 1` down one level is `κ_{ℓ^n} + 1` (its minimal polynomial is `X^ℓ − κ_{ℓ^n}`). So with `ν_n = N(κ_{ℓ^n} + 1) ∈ GF(2^(ℓ^n))`, the p-th power tests at all levels `f(p) = ℓ^i ≤ ℓ^n` are read off `ν_n`, and (given (3.1)) the excess is 1 at every prime factor of `2^(ℓ^n) − 1` iff `ν_n` generates `GF(2^(ℓ^n))^×` | guess 1 |
| `Sharpness.nuH_three`, `nuH_three_frob`, `nuH_three_torus`, `excess_eq_one_iff_torus3` | **`ℓ = 3` tower**: `ν_n = κ_{3^n} + κ_{3^n}⁻¹`, its Frobenius `σ(ν_n) = ∗2κ⁻¹ + (∗2+1)κ`, the closed form `w_n = ω(1 + η^(1+2·3^n))/(1 + η)` (`η = κ²`, `ω = ∗2`), and for `f(p) = 3^n` the excess is 1 iff `w_n = σ(ν_n)/ν_n` is not a p-th power in the torus of order `Φ_{3^n}(2)` (the reduction behind Conjecture T₃) | guess 1 |
| `Sharpness.nuH_three_torus_ne_one`, `excess_eq_one_of_cyclotomic_three` | **Theorem W₃** (unconditional given (3.1)): `w_n ≠ 1` for every `n ≥ 1` (else `κ_{3^n}² = ∗2`, so `κ⁶ = 1`, contradicting order `3^(n+1)`). Hence if `p = Φ_{3^n}(2) = 4^(3^(n−1)) + 2^(3^(n−1)) + 1` is prime, the excess of `p` is 1. Covers 7, 73, 262657; the 3-adic analogue of the Fermat-prime case | guess 1 |
| `Sharpness.kappa_not_root_low`, `excess_eq_four_of_cyclotomic_six` | **Theorem W₆** (given (3.1)): for `k ≥ 2`, `κ_{3^k}` is not a root of a nonzero polynomial of degree ≤ 4 over GF(4) (its conjugates `κ^(4^i)`, `i ≤ 4`, are distinct). Hence if `f(p) = 2·3^k` and `3p = Φ_{2·3^k}(2) = 2^(2t) − 2^t + 1` (`t = 3^(k−1)`), the excess of `p` is 4: `w³ = 1` would give `X³ = Y³` with `X = ∗2 + κ + κ⁴`, `Y = 1 + κ³ + ∗2²κ⁴`. Covers 19 and 87211 | guess 4 |
| `Sharpness.excess_eq_guess_iff_norm_ne_one` | Mersenne primes `p = 2^f − 1`: excess = guess iff ν ≠ 1 | — |
| `Sharpness.dvd_phiTwo`, `excess_eq_guess_iff_torus` | **Theorem A, torus form**: `p ∣ Φ_f(2)`, so sharpness at `p` is the test of `w_f = ν_f^((2^f−1)/Φ_f(2))` in the torus of order `Φ_f(2)` (the reduction behind Conjecture U) | all |
| `Sharpness.KatzBound`, `excess_lt_of_katz` | **Upper bound, assuming Katz's estimate** (`KatzBound`, the instance of Katz, JAMS 1989, for `GF(2^(2^k)) ⊆ GF(2^D)`; a hypothesis, not in Mathlib): if `q = 2^(2^k)` divides `h + m`, `f` divides `D = lcm(d(cand p m), 2^k)`, and `D/2^k − 1 < √q`, then the excess is `< m + q` | upper bound |
| `Sharpness.MixedWeilBound`, `excess_lt_of_weil` | **Sharper upper bound, assuming Katz and Weil** (`MixedWeilBound`: `\|Σ_{x∈GF(q)} χ(β+x)ψ(x)\| ≤ n√q` for nontrivial `χ`, `ψ`, `n = D/2^k`; Weil's bound for the Hecke character of conductor `P·∞²`, cf. Wan, Math. Comp. 1997; a hypothesis, not in Mathlib): for any `j ≤ 2^k` with `2^j ∣ h + c`, `f ∣ D = lcm(d(cand p c), 2^k)` and `n√q < 2^j(1 + 1/√q)`, the excess is `< c + 2^j`. The sign characters `(-1)^(x·c)` of `GF(q) = 𝔽₂^(2^k)` cut the first `2^j` candidates out of `GF(q)` (`sum_sign_bitDot`, `indicator_lt_two_pow`), so the bound no longer jumps by whole subfields: worst case `≈ 8n³` instead of `≈ n⁴`, median 32× better on the 1468 primes below 12289 | upper bound |
| `Sharpness.natCast_fermat_frob`, `excess_frob_bit` | **Forbidden bit** (every prime): for `M = 2^(2^j)`, `(∗(Ma+b))^M = ∗(Ma + (a xor b))`. If `2^(j+1) ∤ d(O)` and `h + e = Ma + b` (`1 ≤ a < M`, `b < M`), then `b < a xor b`, i.e. bit `log₂ a` of `b` is 0; in each dyadic block `[2^s, 2^(s+1)) ⊆ [M, M²)` this excludes half the residues mod `2^(s − 2^j + 1)` | structure |
| `Sharpness.isPthPower_frob_shift`, `cand_status_frob` | **Frobenius invariance**: with `cand p m = O + ∗(h + m)`, the candidates `O + z` and `O + z^(2^(d(O)))` are p-th powers together, so the excess `e` has `h + e` least in its orbit | structure |
| `Sharpness.exists_four_pow`, `excess_gap_two_mul_three_pow`, `excess_gap_four_mul_three_pow`, `excess_ne_one_fermat`, `excess_even_fermat` | **Gaps** (unconditional): `GF(16) ∖ GF(4) = {∗4^j : 5 ∤ j}`, so by Theorems F and I the candidates `∗4, …, ∗15` share one status. Hence for `f(p) = 2·3^k` the excess is 4 or ≥ 16, and for `f(p) = 4·3^k` it is 0 or ≥ 12. For `f(p) = 2^(m+1)` the Frobenius pairs `F + 2t` with `F + 2t + 1`, so an excess below `2^(2^m)` is even (in particular ≠ 1) | structure |
| `Sharpness.orderOf_torusElt_dvd`, `orderOf_torusElt_dvd_two`, `counterexample_dichotomy`, `excess_ne_guess_of_degenerate`, `deg_torusElt_eq_of_nondegenerate`, `excess_eq_guess_of_dvd_orderOf`, `excess_eq_guess_iff_dvd_orderOf`, `two_mul_lt_of_counterexample_odd`, `excess_eq_guess_of_cofactor`, `excess_eq_guess_iff_of_cofactor_gcd`, `gcd_phiTwo_eq_one_or_prime`, `not_sq_dvd_phiTwo` | **Counterexample constraints**: with `w = torusElt p` the torus projection of the candidate's norm, a counterexample has `orderOf w ∣ Φ_f(2)/p` (two at one `f`: `orderOf w · p₁p₂ ∣ Φ_f(2)`); for `p² ∤ Φ_f(2)`, `p` is sharp iff `p ∣ orderOf w`. Either `w` is degenerate (every prime of `orderOf w` divides `f`, equivalently `w^r = 1` with `r = gcd(f, Φ_f(2))`, which is 1 or the largest prime of `f`), and then *every* prime of order `f` fails, or `Φ_f(2)/p` has a second primitive prime `q` (`f < q ≤ Φ_f(2)/p`, and `2f < q` for odd `f`), `w` generates `GF(2^f)`, and `q` is sharp unless Wieferich. If `p` is the only primitive prime of `2^f − 1`, sharpness is the single equation `w^r ≠ 1` (common shape of W₃, W₆, Fermat and Mersenne primes) | structure |
| `Sharpness.prod_pow_injective`, `card_le_of_pow_eq_one`, `excess_eq_one_of_lt_card` (and the subset version `two_pow_card_le_of_pow_eq_one`) | **Order bound for `f(p) = 3^n`** (given (3.1)): the torus element `w = ∗2(1 + ∗2η)/(1 + η)`, `η = κ_{3^n}²`, has order at least the number of exponent vectors `a` on integers prime to 6 with `2Σ j·a_j < 3^n`, i.e. partitions of integers `< 3^n/2` into parts `≡ ±1 (mod 6)`, about `2^(1.5·√(3^n))`; by a Gao-style count of products of Frobenius conjugates. So every prime `p` of order `3^n` with `Φ_{3^n}(2)/p` below that count is sharp. No known prime is covered yet: for `n ≤ 7` the known small factors of `Φ_{3^n}(2)` already exceed the bound | structure |
| `Sharpness.PT_zero_five_ten`, `excess_gap_three_pow` | **Orbit gap for `f(p) = 3^k`** (unconditional): the Frobenius `x ↦ x^(2^(3^(k−1)))` (`κ ↦ ∗2·κ⁻¹`) links `κ + 1, κ + ∗2, κ + ∗3`, and Theorem F's orbit links `κ + ∗4, …, κ + ∗15`, so the excess is 1, 4 or ≥ 16 | structure |
| `Sharpness.alpha_five`, `PF_iff_mod_three`, `excess_gap_five_pow` | **`α_5 = ∗4`**, and the **orbit gap for `f(p) = 5^n`** (unconditional): `16^(5^(n−1)) = 1 + 5^n·u` with `u ≡ 3 (mod 15)`, so the Frobenius `x ↦ x^(16^(5^(n−1)))` sends `κ + ∗4^e` to `∗4^3·(κ + ∗4^(e+12))`; the status of `κ + ∗m` (`0 < m < 16`) depends only on the class of `∗m` in `GF(16)^*/(GF(16)^*)^3`, represented by `1, ∗2, ∗3`, so the excess is 1, 2, 3 or ≥ 16 | structure |
| `Sharpness.kappaSet_four_mul_five_pow`, `chiFive_mul_chiFive_eq_one`, `excess_gap_four_mul_five_pow` | **Orbit gap for `f(p) = 4·5^n`** (unconditional): `Q(4·5^n) = {5^n}`, the guess is 1, and the candidates `κ_{5^n} + ∗m` live in the same field as for `5^n`, so their status depends only on the class of `∗m = ∗4^e` mod 3. The Frobenius `x ↦ x^(4^(5^n))` inverts the `p`-th power test (`2^(2·5^n) ≡ −1 mod p`) and sends `κ + ∗4^e` to `κ⁻¹·∗4^(4e)·(κ + ∗4^(a+11e))` with `a = 5s`, `3 ∤ s` (from `4^(5^n) + 1 = 5^(n+1)·s`); so one class is a forced `p`-th power and the other two are linked, and the excess is 1 or ≥ 16 | structure |
| `nmul_spec` (`NimMul.lean`), `Sharpness.orbOk_one`, `orbOk_three`, `chiE_iff_gmap`, `excess_gap_eight_mul_three_pow` | **Verified nim multiplication** on `ℕ` (`nmul t x y`, Fermat-power recursion with `F² = F + F/2`), proved equal to nimber multiplication below `2^(2^t)`, so small-field facts can be checked by `decide +kernel`. **Orbit gap for `f(p) = 8·3^k`** (unconditional): `Q = {8, 3^k}`, the guess is 0, the candidates are `κ_{3^k} + ∗(16 + m)`; the Frobenius `x ↦ x^(2^(3^(k−1)))` (`κ ↦ ∗2·κ⁻¹`) links `κ + y` and `κ + ∗2·(y⁻¹)^(2^r)`, `r = 3^(k−1) mod 8 ∈ {1, 3}`, and the `GF(256)` orbits (checked by `decide`) give excess 0, 2, 8, 10 or ≥ 48 | structure |
| `Sharpness.exists_frob_root`, `exists_root_mul_of_fix`, `chiD_root_mul_iff`, `excess_gap_fermat_pow`, `excess_gap_seventeen_pow`, `excess_gap_two_five_seven_pow`, `excess_gap_six_five_five_three_seven_pow` | **Orbit gap for `f(p) = ℓ^n`, `ℓ = q + 1 = 2^(2^k) + 1` a Fermat prime** (unconditional, every `k ≥ 1` at once): `α_ℓ = ∗q` (4.2), and lifting the exponent gives `Q^(ℓ^(n−1)) ≡ 1 (mod ℓ^n)`, `Q = q²`, so the Frobenius `x ↦ x^(Q^(ℓ^(n−1)))` fixes `GF(Q)` and sends `κ` to `β·κ` with `β` a primitive `ℓ`-th root of unity; hence `κ + β·y` and `κ + y` share their status. Since `GF(Q)* = GF(q)* × μ_ℓ`, every candidate `κ + ∗m` with `m < Q` shares its status with one below `q`: the excess is `< q` or `≥ q²`. So `≤ 15` or `≥ 256` for `f = 17^n`, `≤ 255` or `≥ 65536` for `257^n`, `≤ 65535` or `≥ 2^32` for `65537^n` (and `≤ 3` or `≥ 16` for `5^n`) | structure |
| `QSet.degKappaH_dvd_of_alphaClosed`, `mem_kappaSet_of_not_dvd` | **Q-sets**: `d(κ_h)` divides every `α`-closed multiple of `h`; so if `q` (the full power of the smallest prime of `h`) does not divide some `α`-closed multiple of `g = h/q`, then `q ∈ Q(h)` | `kappa_set` |
| `QSet.alphaClosed_deg_alpha`, `alphaClosed_degKappaH`, `degKappaH_eq_alphaClosure`, `mem_kappaSet_iff` | **Theorem Q** (given (3.1) for every odd prime, the hypothesis `ExcessForm`): `d(α_p)` and `d(κ_h)` are `α`-closed (tower sums have `lcm` degrees, `deg_add_kummer`), so `d(κ_h)` is the least `α`-closed multiple of `h`, and `q ∈ Q(qg)` iff `q` does not divide the least `α`-closed multiple of `g` | `kappa_set` |
| `QSet.degKappaH_eq_alphaHull`, `deg_alpha_dvd_iff`, `degKappaH_dvd_iff` | **The 2-order tree** (given (3.1) and `SmallTail`, which holds when the excess is the guess): `d(κ_h) = lcm(h, d(α_ℓ) : ℓ ∣ h odd)` and `d(α_ℓ) = lcm(d(κ_{f(ℓ)}), d(∗e_ℓ))`, so `d(κ_h)` is the lcm of the tree `h, f(ℓ), f(ℓ'), …` and of `d(∗e_ℓ)` at its nodes (`4` for guess-4 primes) | `kappa_set` |

## Skeleton of Lenstra's paper (`TransfiniteNim/Lenstra.lean`)

Sources:
- **L1977:** H. W. Lenstra, Jr., "On the algebraic closure of two", Indag. Math. 39 (1977),
  389–396 ([pdf](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1977e/art.pdf)).
- **L1978:** H. W. Lenstra, Jr., "Nim multiplication", IHES/M/78/211
  ([hdl:1887/2125](https://hdl.handle.net/1887/2125)). Its §4 covers the finite nimbers
  (eq. (4.1), the fields `2^(2^n)`) and §5 Conway's simplest-extension theorems. For α_p it
  refers back to L1977.

The skeleton states the hard facts under L1977's numbering and proves them. It started with
`sorry`s; **all of them are now gone**, the last being Lemma (3.4), which is proved via Kornblum's
theorem (see "Kornblum's theorem" below). `lake env lean scripts/SkeletonAxioms.lean` confirms
that no result depends on `sorryAx`.

| Statement | L1977 | Status |
|---|---|---|
| `deg_ne_zero_iff_lt_closure` | Conway: `[ω^ω^ω]` = algebraic nimbers | **proved** (`KappaField.deg_ne_zero_iff_lt`, from (1.8)) |
| `isField_two_two_pow` | Conway / L1978 (4.1): `∗(2^2^n)` is a field (CGT `proof_wanted IsField.two_two_pow`) | **proved** (`FiniteNimber`): over a finite field the least root-free polynomial is some `X² + X + c` |
| `isField_kappa_odd` | p. 391: κ_{p^n} is a field, p odd | **proved** (`KappaField`, together with (1.8)) |
| `isField_kappa` | p. 391 | **proved** from the two above |
| `kappa_lt_closure`, `kappa_lt_kappa_of_lt` | after (1.3) | **proved outright** (ordinal arithmetic in `Kappa`) |
| `kappa_two_pow_sq` | (1.5) Artin–Schreier | **proved**, `sorry`-free (`FermatSquare`: least value missed by `r ↦ r² + r` is `∗(2^(2^m−1))`, by induction on `F = G²`) |
| `kappa_pow_prime`, `kappa_prime_pow_self` | (1.6), (1.7) Kummer | **proved** from (1.8), the field property and the definition of α_p (`KummerRoot.pow_eq_of_least`: `X^p + α_p`, resp. `X^p + κ_{p^n}`, is the least root-free polynomial; for (1.6) a root would have `p^(n+1) ∣` degree by `deg_kappa_eq`) |
| `exists_non_pthPower` | proof of (3.1): α_p exists | **proved** from (1.8) and (3.6): a primitive (2^f(p) − 1)-th root of unity g has d(g) = f(p), so g < κ_p, and g fails the (3.6) test |
| `lt_kappa_iff` | (1.8) | **proved** (`KappaField.lt_kappa_iff_goodDeg`): the successor step finds `κ_{p^n}^p = β` from scratch (a primitive (2^D−1)-th root of unity is a non-p-th power), so it does not use (1.6)/(1.7) |
| `kappaH_prime_pow` | start of §2: κ_q is the least nimber with q ∣ d | **proved** from (1.8), `deg_kappa_two_pow`, `deg_kappa_odd`, `deg_ne_zero_iff_lt_closure` |
| `kappaH_eq` | (2.1) | **proved** (`kappaH_mul_eq`, Lenstra's proof): κ_g is an ordinal multiple of the field κ_r (r = least prime of g), so κ_g + α = [κ_g + α] for α < κ_q (2.4); then (2.5) and (1.8) |
| `kappaH_eq_sum` | (2.2): κ_h = Σ_{q∈Q(h)} κ_q, with Q(h) = our `kappaSet` | **proved** from (2.1) |
| `lemma_2_5` | (2.5) | **proved outright** (no sorry) |
| `alpha_spec`, `alpha_ne_zero`, `kappa_pow_self` | — | **proved** from the above |
| `lemma_3_4` | (3.4) ω(κ)^× is generated by the κ + m, m ∈ ω | **proved** (`Kornblum/NimberSplit.lean`, `lemma_3_4_proof`), following Lenstra, from Kornblum's theorem for F_q[X], which is formalized from scratch in `Kornblum/` |
| `exists_excess` | (3.1) α_p = [κ_{f(p)} + m] | **proved**, from (3.4), following Lenstra: α_p ≥ κ_{f(p)} (3.2), a primitive (2^D−1)-th root of unity in 2(κ_{f(p)}) is a non-p-th power, so by (3.4) some κ_{f(p)} + m₀ is one (3.3), then ordinal arithmetic |
| `isPthPower_iff` | (3.6) the p-th power test | **proved** from (1.8) and `deg_ne_zero_iff_lt_closure` (`Nimber` is algebraically closed; a p-th root γ of β has γ^(q−1) = 1, and ζ = γ^(q−1) ≠ 1 would force p ∣ d(γ)) |
| `alpha_fermat` | (4.2) α_p = ∗(p−1) for Fermat primes | **proved** from (3.6) and `isField_two_two_pow` |
| `rule_4_3` | (4.3) excess ≥ 1: soundness of guess 1 | **proved** from (1.6)–(1.8), (2.1) + `Excess.excess_guess_one_sound` |
| `alpha_three`, `kappaSet_two_mul_three_pow` | α_3 = ∗2; Q(2·3^k) = {3^k} | **proved** from (3.6), `deg_natCast`, `deg_kappa_odd` |
| `rule_4_4_zero` | (4.4), m = 0 | **proved** from `rule_4_3` |
| `rule_4_4_pos` | (4.4), m = 1, 2, 3 | **proved** from `rule_4_4_zero`: `x ↦ x^(2^(3^k))` maps `κ_{3^k} + m` to `(κ_{3^k} + m)·m²/κ_{3^k}`, and `p ∤ 2^(3^k) - 1` |
| `rule_4_4` | (4.4) excess ≥ 4: soundness of guess 4 | **proved** from the two cases above |
| `deg_natCast`, `deg_kappa_two_pow` | not in the paper: finite degrees 2^j (C++ `nim_finite_degree`) | **proved** from `isField_two_two_pow` via `FiniteNimber.deg_natCast_of_isField` (Frobenius + root count) |
| `dvd_two_pow_deg_alpha_sub_one` | `p ∣ 2^(d(α_p)) − 1`, i.e. f(p) ∣ d(α_p) | **proved** from the definition of α_p and `isField_kappa` |
| `deg_kappa_odd` | not in the paper: d(κ_{p^n}) = p^n · d(α_p) (lcm model) | **proved** from (1.6), (1.7), (3.6) and `KappaDegree.deg_kappa_eq` |

Notes:
- (4.3) and (4.4) are exactly the C++ starting guesses. Lenstra states them as rules
  illustrated by his table for p ≤ 43, and writes "We leave the reader the pleasure of finding
  the proofs".
- L1977 (3.6) tests p-th powers in 2(β), with exponent d(β). The C++ uses term_count T, and in
  the records T = d(β) always (Phase 1, item 5).
- `deg_kappa_odd` is the skeleton version of the C++ `kappa_set` shortcut's main fact. Here its
  inputs come from the paper's (1.6), (1.7), (3.6); in the C++ they are values `excess(p)` verified.
- (1.8) reads "every prime dividing d(α) is ≤ p". In the scan `≤` looks like `<`; it was
  checked against the paper.

## Phase 1: checking the records (`scripts/check_conjectures.py`)

```bash
python3 lean/scripts/check_conjectures.py [LOGS_DIR]   # default: logs/
```

Results on the current `logs/` (1023 odd primes with excess and Q-set recorded):

1. **Excess starting guess** (4 if f(p) = 2·3^k, 1 if Q(p) is one odd prime power, else 0):
   it matches the recorded excess for all 1023 primes. Excess 4 occurs only at p = 19, 163,
   1459. **Caveat:** this agreement is partly built in. `excess()` starts at the guess and only
   counts *up*, so an over-guess would never show up as a mismatch. The guess is therefore
   something the C++ relies on for correctness, not just a speed-up. **Both guesses are now
   proved sound** (`ExcessSearch.guess_le`, from `Lenstra.rule_4_3` and `rule_4_4`).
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

   The tied cases still agree with the data. **The whole model is now proved**, ties included:
   `deg_kappa_two_pow` / `deg_kappa_odd`, and the lcm steps through `KummerSum.deg_add_kummer`
   with `TermAlgebra.towerSteps_kappaSet` / `towerSteps_alpha`.
3. **Q-set reconstruction:** recomputing `kappa_set(f(p))` with lcm-model degrees in place of the
   brute-force `degree()` reproduces all 1149 recorded Q-sets.
4. **Hypotheses of `kappa_isPthPower`:** ℓ ∣ f(p) and ℓ ∤ deg α_ℓ hold in all 344 cases they
   are needed for: the 341 guess-1 primes, plus m = 0 for the 3 guess-4 primes. Every prime
   factor of deg α_ℓ is also < ℓ in all these cases, which suggests a general proof by
   induction.
5. **term_count vs. degree:** for all 1023 primes, the term_count T of the algebra `excess()`
   builds equals deg α_p under the lcm model. So testing in the smaller field F₂(α) would save
   nothing.
6. **Field-size facts the C++ relies on** (script section 5, all 1023/1023):
   - f(p) ∣ T, so the hard-error branch is unreachable;
   - every prime factor of T is < p;
   - p ∤ T/d, so the C++ test is Lenstra's (3.6).

   Here d is the lcm-model degree. These are record checks; all three facts are now proved in
   general (`ExcessSearch.dvd_two_pow_trialT_sub_one`, `not_dvd_trialT`, `cppTest_iff`).

## Caveats found while formalizing

1. `deg κ_q = q · deg α_p` for odd q is proven as `KappaDegree.deg_kappa_eq` from explicit
   hypotheses, and as `Lenstra.deg_kappa_odd` from the skeleton's (1.6), (1.7), (3.6). Those
   are now proved, so `deg_kappa_odd` is `sorry`-free. The 2-power case `deg_kappa_two_pow` and the finite degrees
   `deg_natCast` are proven from the fact that `∗(2^2^n)` is a field (a `proof_wanted` in
   CombinatorialGames), which is now proven too (`FiniteNimber.isField_two_two_pow`), so both
   are `sorry`-free.
2. By `isPthPower_of_coprime`: if `div_2_pow_min_1(p, T)` ever failed, *every* element of
   GF(2^T) would be a p-th power, so accepting the candidate there (as the old `done = true`
   did) would be wrong. By `dvd_two_pow_sub_one_iff` the branch is unreachable exactly when
   `f(p) ∣ T`. **The branch is now a hard error** (`exit(1)`). **Now proved unreachable**
   (`Components.ordTwo_dvd_termCount_excess`, `dvd_two_pow_termCount_sub_one`), given one
   assumption about the algebra: each `degree(κ(g))` divides the term count T_g of the algebra
   it is computed in. That holds whenever `impartial_term_algebra` really is GF(2^T_g)
   (`deg_dvd_of_card`), a Phase 4 correctness property. **Now proved** for the true degrees
   (`TermAlgebra.hD_true`, `ordTwo_dvd_termCount_excess_true`, given the true excesses). Degrees from the shortcut and from
   `degree_kappa_records.txt` are the same numbers, so they satisfy it too. The proof follows
   `kappa_set`: the prime-power part q of h either stays in the Q-set (its chain ℓ, …, q gives
   q ∣ T) or is dropped because q ∣ deg κ(h/q) ∣ T_{h/q} ∣ T. Item 6 still checks it on the
   records.
3. `excess()` tests p-th powers in GF(2^T) with T = term_count, while Lenstra tests in
   2(β) = GF(2^d), d = d(β). **Proved** (`FieldSize`): the two tests agree whenever p ∤ T/d.
   **Now also proved** (`Components`): p ∤ T, hence p ∤ T/d. `Components` models
   `q_set` / `primitive_components` / `finite_components` / `term_count_calc` (the component
   relation is the least set closed under `primitive_components`' three clauses, and
   `degree()` stays abstract). Every component prime of `excess(p)` is < p, by induction:
   Q-set primes divide f(p) ∣ p − 1, and finite components are powers of 2.
   `excess_test_eq_lenstra_test` combines this with `FieldSize`. (Item 6 still checks it
   against the records.)
4. `excess_guess_one_sound` (stated for any field) still takes Lenstra's relation κ_q^q = α_ℓ
   as a hypothesis. In `Nimber` it is proved (`Lenstra.kappa_pow_self`), and so is guess 1
   (`Lenstra.rule_4_3`, `ExcessSearch.guess_le`). Its other
   hypotheses are now proven: ℓ ∣ f(p), α ≠ 0, α^(2^d) = α, and **ℓ ∤ deg α_ℓ**
   (`AlphaDegree.not_dvd_deg_alpha`). The latter holds for α, κ assembled the way the C++ does
   it (α_ℓ = finite summand of degree 2^j + Σ κ_q over odd q ∈ q_set(ℓ), and κ_q^q = α_ℓ'),
   in any field of characteristic 2. The proof shows every prime of deg α_ℓ is < ℓ, by strong
   induction on ℓ, using deg κ ∣ ℓ'^n · deg α_ℓ' · (ℓ' − 1) whenever κ^(ℓ'^n) = α_ℓ'
   (`deg_dvd_of_pow_eq`). This bound needs no "not an ℓ'-th power" hypothesis. The degree of
   the finite summand being 2^j is `DegreeShortcut.deg_finite_summand` (from the finite-nimber
   field fact).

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

## Skipping `degree()` in `kappa_set`

`kappa_set(h)` (h = q·g, q = ℓ0^e) only needs to know whether q ∣ deg κ(g). That depends only
on v_ℓ0(deg κ(g)), which the C++ now reads off without computing deg κ(g)
(`deg_val` / `combine_deg_vals` in `important_funcs.cpp`):

- deg κ_q = q · deg α_ℓ for odd q (`KappaDegree.deg_kappa_eq`; in `Nimber` unconditionally
  `Lenstra.deg_kappa_odd`). Its hypotheses are:
  - κ_q^q = α_ℓ, which is how `impartial_term_algebra` builds its κ table;
  - α_ℓ is not an ℓ-th power in GF(2^T) with ℓ ∣ 2^T − 1, which `excess(ℓ)` verified (the
    shortcut re-checks `div_2_pow_min_1(ℓ, T)`).
- v_ℓ0 of the degree of a sum is the maximum over the terms, **even with ties**
  (`KummerSum.deg_add_kummer`). The sums involved, κ(g) = κ_{q1} + κ_{q2} + … and
  α_ℓ = finite summand + Σ κ_q (ascending primes), are built by Kummer steps of the algebra's
  monomial basis: 1, κ_q, …, κ_q^(q−1) are independent over the subfield E of smaller-prime
  components, and κ_q^q = α ∈ E. If Frobenius^m fixes z + y (z ∈ E, y = κ_q), comparing
  coefficients of y^(2^m) = b^k · y^s forces s = 1, so it fixes both. **Proved** for these
  sums (`TermAlgebra.towerSteps_kappaSet`, `towerSteps_alpha`): over E = GF(2^d),
  d = lcm(deg z, deg α_ℓ), κ_q^q = α_ℓ ∈ E and ℓ ∤ d, so degree counting gives [E(κ_q) : E] = q.
  `NIM_STRICT_TIES=1` falls back to trusting only a unique maximum
  (`Degree.factorization_deg_sum_of_unique_max`). Either way this is applied recursively through α_ℓ.
- A finite nimber F ≥ 2 has degree 2^j, with j minimal such that F < 2^(2^j). This is Conway's
  field structure of the finite nimbers. Proved as `DegreeShortcut.deg_finite_summand`
  (including the C++ `j` loop, `finJ_spec`) *from* that field structure, which is now **proved**
  (`FiniteNimber.isField_two_two_pow`; CombinatorialGames lists it as `proof_wanted`).

**The bookkeeping is proved sound** (`DegreeShortcut`). `DegVal.Sound ℓ x n` says a `deg_val`
is correct for the degree n: if `ok`, then `v ≥ v_ℓ(n)`, and `v = v_ℓ(n)` when `exact`.
- `combine_sound`: `combine_deg_vals` (modeled loop for loop: running max, how many parts
  attain it, whether all of those are exact) of sound parts is sound for the degree of the sum.
  The proof is a loop invariant on the partial sum.
- `kappaQ_sound` + `valLoop_eq`: the `kappa_q_deg_val` step (the `valuation` loop is v_ℓ).
- `finite_part_sound`, `deg_finite_summand`: the finite-summand part.
- `decide_in`, `decide_out`: both settled outcomes agree with `q ∣ degree()`.

So the shortcut could only disagree with `degree()` through a domain fact: κ_q^q = α_ℓ, the
summand decompositions of κ(g) and α_ℓ, or the finite-nimber field structure. All of these are
now proved in `Nimber` (`kappa_pow_self`, `kappaH_eq_sum`, `alpha_eq_oddSum_add_finiteSummand`,
`isField_two_two_pow`). `termBasis` shows the C++ algebra computes them faithfully.

There are two outcomes:
- **Settled:** if the upper bound is below e, q ∉ the set. If the bound is exact and at least e,
  q is in the set. Either way `degree()` is skipped.
- **Not settled:** a needed value is missing (e.g. a prime over `MAX_TERM_COUNT`), or, with
  `NIM_STRICT_TIES=1`, a tie at the maximum. The old brute-force path runs. Setting `NIM_NO_DEGREE_SHORTCUT=1` forces
  the old path everywhere.

Results:

- **Coverage** (`check_conjectures.py` section 5): over the call trees reached from the
  records, 447 of 595 κ(g) degrees never need `degree()`. That is ~75% of the `degree()` cost,
  weighting each g by deg².
- **Agreement:** recomputing from empty logs directories (`alphas 20000 300`, which ran from
  p = 307 up to the existing FATAL at p = 12289):
  - Q-sets: every one computed with the shortcut both on and off agrees.
  - α values: all 389 agree, and the excess records are identical.
  - Against `logs/`: all 1032 of the shortcut run's Q-sets that also appear there agree.
  - Extra results: with the shortcut on, 519 more Q-sets were computed, for primes where the
    old path gives up because `degree()` would need an algebra over `MAX_TERM_COUNT`.
- **Speed** (interleaved A/B, 3 rounds, idle machine, 25 primes whose `kappa_set` chain needs
  `degree()` up to deg 30000, excess records seeded):
  - Shortcut on: 428–546 ms. Off: 3749–4264 ms. That is ~8.5× faster.
  - 27 of the 29 `degree()` runs were skipped, and the Q-sets were identical in every round.
  - End-to-end runs are dominated by `excess_power`, which this doesn't touch.
- `make test` passes with and without `NIM_NO_DEGREE_SHORTCUT`, and an ASan
  (`make debug`) from-scratch run is clean.

Ties (`KummerSum`, default since the tie rule; compared against `NIM_STRICT_TIES=1`):

- **Coverage** (`check_conjectures.py` section 6): on the record call trees, all 595 κ(g)
  decisions are settled without `degree()` (strict rule: 447). Every undecided case under the
  strict rule was a tie: 92% of the cost at ℓ0 = 2, the rest at ℓ0 = 3.
- **Agreement** (from empty logs directories, `alphas 20000 300`, up to the FATAL at p = 12289),
  default vs strict vs `NIM_NO_DEGREE_SHORTCUT=1`:
  - Q-sets: all shared ones agree (1148 with strict, 629 with brute force), and all 1149 that
    also appear in `logs/` agree. The default computed 1316 Q-sets (strict 1148, brute force 629).
  - excess: all 446 agree; α values: all 389 agree.
  - The same 1079 primes are skipped by all three, but for 192 of them (832 vs brute force) the
    reason moves from `kappa_set(…) needs exponent …` to `excess(…) needs exponent …`: the
    Q-set is now settled and only the excess search is out of reach.
  - `degree()` calls: default 0, strict 35, brute force 202 (`degree_kappa_records.txt` sizes).
- **Speed** (interleaved A/B, 3 rounds, idle machine, the 25 primes whose `kappa_set` chain hits
  the largest strict-rule ties up to deg 30000, excess records seeded, `alpha p` each):
  default 172–214 ms, strict 6291–6527 ms, i.e. ~35× faster. Same Q-sets.



## Sharpness of the starting guess (`TransfiniteNim/Sharpness/`)

`guess_le` makes the C++ starting guess a lower bound. In every recorded case it is also the
answer. `Sharpness` (split into `Basic`, `Towers`, `ThreeAdic` and `Bounds` under `TransfiniteNim/Sharpness/`) reduces "excess = guess" to one element per order f. The candidate
β_f = [κ_f + guess(f)] depends only on f = f(p). **Theorem A** (`excess_eq_guess_iff`) says the
excess equals the guess iff the norm ν_f of β_f down to `GF(2^f)` is not a p-th power there. So
the conjecture "excess = guess for every p" is equivalent to: for every f, ν_f has full p-part of
order for each prime p with ord_p(2) = f. This is an Artin-type primitivity statement.

| Family | Lean | Element that must not be a p-th power | Proved unconditionally |
|---|---|---|---|
| f = 2^(m+1) (p ∣ F_m) | `excess_eq_zero_iff_of_two_pow`, `excess_eq_zero_iff_fermatTest_level` | u = (F+1)/F in the norm-one torus (order F_m), F = ∗2^(2^m) | Fermat primes (`excess_eq_zero_of_fermat_prime`) |
| f = 2·3^k | `excess_eq_four_iff` | κ_{3^k}² + κ_{3^k} + ∗2 in GF(2^(2·3^k)) | — |
| guess 1, Q(f) = {ℓ^n} | `excess_eq_one_iff`, `excess_eq_one_iff_prod` (f = ℓ^n) | ν = N(κ_{ℓ^n} + 1) = ∏_{j<d₀} (τ^j(κ) + 1) in GF(2^f) | — |
| p = 2^f − 1 Mersenne | `excess_eq_guess_iff_norm_ne_one` | ν itself must be ≠ 1 | — |

**Cube theorem** (`fermatTest_eq`): the norm of F_m = ∗2^(2^m) down a level is ∏_{j<m} F_j. So the
p-th power tests satisfy t_(i+1) = t_i and t_(n+1) = t_n^3 above the level i of p. For i ≥ 1,
F_m alone decides sharpness at every prime factor of 2^(2^i) + 1 with i ≤ m
(`excess_eq_zero_iff_fermatTest_level`). For p = 3, F_m is a cube for m ≥ 2 (`fermat_cube`), so
∗2^(2^m) is never a generator there. The Fermat-family conjecture for all levels up to m is
therefore: ∗2^(2^m) has order (2^(2^(m+1)) − 1)/3.

**Theorem H** (`excess_eq_one_all_iff_orderOf`): for an odd prime ℓ, the minimal polynomial of
κ_{ℓ^(n+1)} over GF(2^(ℓ^n·d(α_ℓ))) is X^ℓ − κ_{ℓ^n}, so the norm of κ_{ℓ^(n+1)} + 1 one level
down is κ_{ℓ^n} + 1 (`kappa_level_norm`). With ν_n the norm of κ_{ℓ^n} + 1 to GF(2^(ℓ^n)), the
excess is 1 at every prime factor of 2^(ℓ^n) − 1 iff ν_n is a primitive element. For ℓ = 3,
ν_n = ζ + ζ⁻¹ with ζ a primitive 3^(n+1)-th root of unity. Numerically ν_n is primitive for ℓ = 3,
n ≤ 5 and ℓ = 5, n ≤ 3.

**Theorem F** (`excess_eq_four_iff_all`): for f = 2·3^k, the Frobenius σ = x ↦ x^(2^(3^(k−1)))
sends κ = κ_{3^k} to ∗2·κ⁻¹ (`kappa_pow_frob`, by lifting the exponent:
2^(3^(k−1)) + 1 = 3^k(3w + 1)). So σ(κ + ζ) = κ⁻¹ζ'(κ + ∗2ζ'⁻¹), and the p-th power test χ in
GF(2^(4·3^k)) satisfies χ(κ + ζ)^(2^(3^(k−1))) = χ(κ + ∗2·σ(ζ)⁻¹) (`chiTest_frob`). Writing
ζ = ∗4^e, this together with ζ ↦ ζ⁴ gives P(e) ↔ P(5 + 13e) and P(e) ↔ P(4e) mod 15, which
link all twelve e with 5 ∤ e (`PT_iff_PT_one`). Hence the excess is 4 iff κ + ∗4^j is not a p-th
power, for any one j with 5 ∤ j.

**Theorem I** (`excess_eq_four_iff_top`, `excess_eq_zero_iff_top`): the Kummer norm
`N(κ_{3^(n+1)} + ∗4^e) = κ_{3^n} + ∗4^(3e)` (`kummer_norm`) carries the test down the 3-adic tower
over GF(16), so one cyclotomic unit 1 + ζ_{5·3^(b+1)} decides every f(p) ∈ {2·3^j, 4·3^j}, j ≤ b.
For f = 3^n, `nuH_three_torus` gives the torus element in closed form,
w_n = ω(1 + η^(1+2·3^n))/(1 + η) with η = κ_{3^n}² and ω = ∗2, and `excess_eq_one_iff_torus3`
makes the family equivalent to w_n generating the torus of order Φ_{3^n}(2) (Conjecture T₃). In
general `excess_eq_guess_iff_torus` moves Theorem A into the torus of order Φ_f(2) (Conjecture U).

**Counterexample constraints** (`Sharpness/Constraints.lean`). Write `w = torusElt p` for the
projection of the candidate's norm to the torus of order Φ_f(2); Theorem A says `p` fails iff
`w^(Φ_f(2)/p) = 1`. So `orderOf w ∣ Φ_f(2)/p` at a counterexample, and for non-Wieferich `p` the
failing primes of order `f` are exactly the primitive primes missing from `orderOf w`
(`excess_eq_guess_iff_dvd_orderOf`). `counterexample_dichotomy` splits a failure in two. Either `w`
is *degenerate* (every prime of `orderOf w` divides `f`; this is the single equation
`w^r = 1` with `r = gcd(f, Φ_f(2))`, `degenerate_iff_pow_gcd`), and then every prime of order `f` fails
(`excess_ne_guess_of_degenerate`). Or `Φ_f(2)/p` has a second primitive prime `q`: then `w`
generates `GF(2^f)`, `q` is sharp unless it is a Wieferich prime, and `p ≤ Φ_f(2)/(f + 1)`
(`p < Φ_f(2)/(2f)` for odd `f`). At orders where `p` is the only primitive prime of `2^f − 1`
(Mersenne, Wagstaff, Fermat primes, the W₃ and W₆ primes) sharpness is exactly
`w^r ≠ 1` with `r = gcd(f, Φ_f(2))` (`excess_eq_guess_iff_of_cofactor_gcd`). Here `r` is 1 or the
largest prime of `f` (`gcd_phiTwo_eq_one_or_prime`, `lt_of_dvd_ordTwo_of_dvd_phiTwo`), and by lifting the
exponent `r ∥ Φ_f(2)` (`not_sq_dvd_phiTwo`), so degenerate means exactly `w^r = 1`
(`degenerate_iff_pow_gcd`).

Numerically (2026-12-21, merging the per-order runs with the excess records), every prime of order
`f ≤ 400` is sharp except possibly at `f ∈ {47, 59, 141, 282, 295, 347, 353, 359, 383, 391}`, and the
smallest prime not yet checked is 719 (`f = 359`).

**Upper bounds.** `excess_lt_of_katz` bounds the excess by m + 2^(2^k) once
lcm(d, 2^k)/2^k − 1 < √(2^(2^k)), d the candidate's degree, taking Katz's character-sum estimate as
the hypothesis `KatzBound` (it is not in Mathlib). `cand_status_frob` shows the candidates' statuses
are invariant under the Frobenius that fixes the odd part of κ_f. `excess_lt_of_weil` adds Weil's
bound for mixed sums (`MixedWeilBound`) and works with any block of `2^j` candidates instead of a
whole subfield, which gives `e < c + 2^j` once `n√q < 2^j(1 + 1/√q)`. `excess_frob_bit` turns the
Frobenius invariance into a residue condition: in the range where `y ↦ y^(2^(2^j))` is in the
Frobenius group, writing `h + e = 2^(2^j) a + b`, bit `log₂ a` of `b` must be 0.

All of these are `sorry`-free, with (3.1) as an explicit hypothesis, as in `ExcessSearch`, and
`KatzBound` as a second one for `excess_lt_of_katz`. (3.1) itself is now proved
(`Lenstra.exists_excess`), so for every odd prime the hypothesis `he` is satisfied by the excess
and only `KatzBound` remains a genuine assumption.
Outside Lean, quick numerical checks confirm the criteria for all prime factors of F_0…F_10, for
p = 87211, 135433, 272010961 and 139483 (f = 2·3^k), and for p = 131071 (Mersenne, ℓ = 17).
None of those primes is in `logs/`. A random model (each ν_f "random") predicts rare
counterexamples, the first expected near p ≈ 10^11. So a proof for all p would need structure that
model ignores.

## Kornblum's theorem (`Kornblum/`)

Lenstra's Lemma (3.4) needs an analogue of Dirichlet's theorem for `F_q[X]` (Kornblum 1919,
Artin). Mathlib has Dirichlet's theorem for `ℤ` but not for polynomials, so `Kornblum/` proves the
version Lenstra uses from scratch: **if `P` is irreducible over a finite field `F` and
`(F[X]/P)ˣ` has odd order (e.g. `F` has characteristic 2), then `(F[X]/P)ˣ` is generated, as a
monoid, by the residues of the monic irreducible polynomials of 2-power degree**
(`Kornblum.mem_closure_twoPowSet`). Only the standard axioms are used.

| File | Content |
|---|---|
| `Basic.lean` | `a n f = ∑_{deg G = n} f G` vanishes for `n ≥ deg P` when `f = χ ∘ mk P`, `χ ≠ 1` (`sum_monics_eq_zero`); the explicit formula `n·a n = ∑ S k · a (n−k)`, `S n = ∑_{j·deg H = n} deg H · f(H)^j` (`explicit_formula`); `S 1 n = qⁿ` (`S_one`) |
| `Newton.lean` | Newton's identity for `∏ (1 − αX)` and uniqueness of the recursion |
| `Analytic.lean` | `∑ psum(n) uⁿ = ∑ (1 − (1 − αu)⁻¹)`, `Re (1 − z)⁻¹ > 1/2`, and the growth bound: `|psum n| ≤ C Rⁿ ⇒ |α| ≤ R` |
| `Roots.lean` | the L-polynomial of `χ ≠ 1` has `< deg P` inverse roots `α`, all with `|α| ≤ q`, and `S(χ, n) = −∑ αⁿ` (`exists_roots`) |
| `ZeroFree.lean` | no `|α| = q` (`norm_lt_of_roots`), by the 3-4-1 argument `3 + 4 Re z + Re z² ≥ 0`; `χ² ≠ 1` because the unit group has odd order |
| `Generation.lean` | if a character is trivial on all 2-power-degree irreducibles then `Re S(χ, 2ᴺ) ≥ q^(2ᴺ) − deg P`, contradicting `S(χ, n) = o(qⁿ)` (`closure_twoPowSet`) |
| `NimberSplit.lean` | Lemma (3.4): `β ∈ F⟮x⟯ ≅ F[X]/(minpoly)` for `F = {y | y^(2^(2^k)) = y}`; 2-power-degree irreducibles over `F` split over the finite nimbers (`lemma_3_4_proof`) |

## Roadmap

- Phase 3 (done):
  - Done: the excess lower bound for guess 1 (`Excess.kappa_isPthPower`).
  - Done: `kappa_set` skips `degree()` when the per-prime valuation argument settles the
    decision (see "Skipping degree() in kappa_set" below).
  - Done: `p ∤ T` and `f(p) ∣ T` for the algebra `excess(p)` builds (`Components`; caveats 2, 3).
  - Done: ℓ ∤ deg α_ℓ in general (`AlphaDegree`).
  - Done: ties at the maximum valuation (`KummerSum`); `degree()` is now only needed when a
    value is missing.
  - Done: m = 1, 2, 3 for guess 4 (`rule_4_4_pos`), so guess 4 is sound for every
    f(p) = 2·3^k (p = 19, 163, 1459, …), with no remaining assumptions (`rule_4_3`, `rule_4_4*` are sorry-free).
  - The lower bound justifies *where* the search starts. Skipping the final `excess_power` run
    would need the other direction, which is not available (see the section above).
- Skeleton (`Lenstra.lean`): done, no `sorry` left. The last one, Lenstra's Lemma (3.4)
  `lemma_3_4`, is proved from Kornblum's theorem for F_q[X] (`Kornblum/`). So (3.1)
  `exists_excess` and the termination of the `excess()` search
  (`ExcessSearch.cpp_excess_correct_of_3_4`) are unconditional.
- Upstreaming `isField_two_two_pow` to CombinatorialGames (answers `proof_wanted
  IsField.two_two_pow`; key step `FiniteNimber.natDegree_leastNoRoots_of_finite`). Clean-ups first:
  - state `exists_ne_sq_add_self` / `natDegree_leastNoRoots_of_finite` for any `IsField x` with
    `Finite (Iio x)` (or `x < ∗ω`) instead of `x = ∗N`, dropping `natCard_Iio_natCast`;
  - `enumField_natCast` makes CGT's private `enumField_natCast_lt_omega0` (`Omega.lean`) a
    corollary, matching its TODO about quadratic extensions;
  - CGT spells the statement `IsField (∗(2 ^ 2 ^ n))` with the power in `Ordinal`, so a
    `Nat.cast_pow` rewrite is needed at the end.
  Full notes: the section docstring "`∗(2^(2^n))` is a field" in `FiniteNimber.lean`.
- Also upstreamable: `FermatSquare` (`F² = F + F/2` and `F/2 = ∏_{i<m} F_i`), the formula CGT's
  `Nimber/Nat.lean` multiplication algorithm uses (its "TODO: prove correctness"). Same
  generalization as above applies (`exists_sq_eq`, `sq_eq_add_of_asData` for any finite field).
- Phase 5 (done): `excess()` returns Lenstra's excess (`ExcessSearch`). In the trial algebra for
  candidate m, the C++ test is Lenstra's (3.6) test (`cppTest_iff`: `p ∤ T`, `f(p) ∣ T`, d ∣ T).
  The candidate is [κ_{f(p)} + m] (`cand_eq`). Every candidate below the excess is a p-th
  power by the definition of α_p, and the starting guesses are sound ((4.3), (4.4)). So the
  loop returns exactly the excess (`isSearchResult_iff`). Strong induction over primes gives
  `cpp_excess_correct`: the recorded excesses are Lenstra's, and `ExcessTrue` (the hypothesis of
  `TermAlgebra`) holds for them. The only remaining input is (3.1), the existence of the excess,
  which makes the search terminate. `cpp_excess_correct_of_3_4` supplies it from
  `exists_excess`, which is now proved, so the statement is unconditional.
- Phase 4 (done): Lenstra's definition of α_p over `Nimber`, and correctness of the
  `kappa_set` / `primitive_components` / `finite_components` construction.
  - Done: `impartial_term_algebra`'s term basis is a basis of a field (`TermAlgebra`). The tower
    `towerList T` adds the components in C++ order. Each step adds κ_{ℓ^n} by its `kappa_table`
    rule over E = GF(2^(T/ℓ)), and `d(κ_{ℓ^n}) = ℓ^n d(α_ℓ)` forces `[E(κ) : E] = ℓ`
    (`linearIndependent_pow_of_dvd`, plain degree counting). So the T terms have distinct
    subset sums, and those sums are all of GF(2^T) (`termBasis`). The C++ algebras for
    `excess(p)` and `kappa_set(g)` have this form (`algSet_spec`): their components are the
    prime-power divisors of T, and T is α-closed. This discharges the hypotheses of
    `Components` (caveat 2: `hD_true`) and `KummerSum` (ties: `combine2_sound_kappaH`,
    `combine2_sound_alpha`). The only inputs are that `degree()` and `excess()` returned the
    true values for smaller arguments, which is the induction the C++ runs.
  - Done: `Lenstra.alpha_eq_oddSum_add_finiteSummand` (sorry-free, given the excess m): the
    α_p that `excess()` tests, i.e. the sum of the odd κ_q (q ∈ Q(f(p))) plus the bits of
    `finite_summand(p, m) = 2^(q₀/2) + m`, is α_p = [κ_{f(p)} + m]. Key lemma
    `kappaH_eq_oddSum_add`: κ_h is that odd part (an ordinal multiple of ω) plus `headFin`.
  - Finding: the `impartial_term_algebra` constructor encodes α_ℓ for a prime component ℓ
    differently, as all κ_q (q ∈ Q(f(ℓ))) plus the single term `msb(excess)`. That equals the
    above only when the excess is 0 or a power of two 2^t ≠ κ_{q₀}. It holds for every recorded
    prime (excess ∈ {0, 1, 4}, and excess 4 only with Q = {3^k}), but an excess like 3, or 4
    with 4 ∈ Q(f(ℓ)), would have given a wrong κ_ℓ^ℓ table. **Fixed:** the constructor now
    builds `kappa_table` from the odd q terms plus the bits of `finite_summand`, as `excess()`
    does (identical tables for all recorded primes).
