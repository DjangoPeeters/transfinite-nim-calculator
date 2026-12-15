import TransfiniteNim.ExcessSearch
import TransfiniteNim.FermatSquare
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Sharpness of the excess lower bound: reduction to one element of `GF(2^f)`

`ExcessSearch.guess_le` proves the C++ starting guess (`0`, `1` by (4.3), `4` by (4.4)) is a
lower bound for Lenstra's excess. *Sharpness* is the statement that the excess equals the guess,
i.e. that the candidate `[κ_{f(p)} + guess]` is **not** a `p`-th power below `κ_p`.

This file reduces sharpness at `p` to a power test in `GF(2^f)`, `f = f(p)`, applied to the norm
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

None of these assume anything beyond (3.1) (`he`), which is how `ExcessSearch` states its results
too. What stays open is the primitivity of the named element, an Artin-type question.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-! ## The power test in a field of any admissible size -/

/-- **(3.6) in `GF(2^D)`.** For `0 ≠ β < κ_p` with `d(β) · r = D`, `p ∤ r` and `p ∣ 2^D - 1`:
`β` is not a `p`-th power below `κ_p` iff `β^((2^D - 1)/p) ≠ 1`. -/
theorem notPthPower_iff_pow_test {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {β : Nimber.{0}}
    (hβ0 : β ≠ 0) (hβlt : β < kappa p) {r D : ℕ} (hr : D = deg β * r) (hpr : ¬ p ∣ r)
    (hpD : p ∣ 2 ^ D - 1) :
    (¬ ∃ γ < kappa p, γ ^ p = β) ↔ β ^ ((2 ^ D - 1) / p) ≠ 1 := by
  have hβd : β ^ 2 ^ deg β = β := (pow_two_pow_eq_self_iff _ _).mpr dvd_rfl
  subst hr
  by_cases hpd : p ∣ 2 ^ deg β - 1
  · rw [ne_eq, pow_test_eq_of_not_dvd hp hβ0 hβd hpd hpr, isPthPower_iff hp hp2 hβlt hβ0 hpd]
  · rw [pow_test_eq_one_of_not_dvd hp hβ0 hβd hpd hpD]
    simp only [ne_eq, not_true_eq_false, iff_false, not_not]
    obtain ⟨j, hj⟩ := exists_pow_pow_eq_of_pow_eq_one (pow_two_pow_sub_one_eq_one hβ0 hβd)
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
    exact ⟨β ^ j, (isField_kappa hp.isPrimePow).toIsRing.pow_lt hβlt, hj⟩

/-- `2^e - 1 ∣ 2^D - 1` when `e ∣ D`. -/
theorem two_pow_sub_one_dvd {e D : ℕ} (h : e ∣ D) : 2 ^ e - 1 ∣ 2 ^ D - 1 := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨_, (two_pow_sub_one_mul_geom e r).symm⟩

/-- **Norm descent.** For `e ∣ D` and `p ∣ 2^e - 1`, the `p`-th power test in `GF(2^D)` is the
test in `GF(2^e)` applied to the norm `x^((2^D - 1)/(2^e - 1))`. Pure exponent arithmetic, in
any monoid. -/
theorem pow_test_norm {M : Type*} [Monoid M] (x : M) {p e D : ℕ} (hp : 0 < p) (heD : e ∣ D)
    (hpe : p ∣ 2 ^ e - 1) :
    x ^ ((2 ^ D - 1) / p) = (x ^ ((2 ^ D - 1) / (2 ^ e - 1))) ^ ((2 ^ e - 1) / p) := by
  obtain ⟨a, ha⟩ := two_pow_sub_one_dvd heD
  obtain ⟨b, hb⟩ := hpe
  rw [ha, hb]
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · simp
  rw [mul_assoc, Nat.mul_div_cancel_left _ hp, ← mul_assoc,
    Nat.mul_div_cancel_left _ (Nat.mul_pos hp hb0), Nat.mul_div_cancel_left _ hp, ← pow_mul,
    mul_comm]

/-! ## Theorem A -/

/-- **Theorem A (sharpness reduces to one element of `GF(2^e')`).** Suppose `α_p =
[κ_{f(p)} + e]` (Lenstra's (3.1); here a hypothesis, as in `ExcessSearch.cpp_excess_correct`).
Let `β = [κ_{f(p)} + guess p]` be the candidate and `D = d(β) · r` with `p ∤ r`, and take `e'`
with `f(p) ∣ e' ∣ D`. Then the excess equals the guess iff the norm
`ν = β^((2^D - 1)/(2^e' - 1))` of `β` down to `GF(2^e')` satisfies `ν^((2^e' - 1)/p) ≠ 1`. -/
theorem excess_eq_guess_iff {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) {r D e' : ℕ}
    (hr : D = deg (cand p (guess p)) * r) (hpr : ¬ p ∣ r) (hfe : ordTwo p ∣ e') (heD : e' ∣ D) :
    e = guess p ↔
      (cand p (guess p) ^ ((2 ^ D - 1) / (2 ^ e' - 1))) ^ ((2 ^ e' - 1) / p) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpe : p ∣ 2 ^ e' - 1 := (dvd_two_pow_sub_one_iff _).mpr hfe
  have hpD : p ∣ 2 ^ D - 1 := hpe.trans (two_pow_sub_one_dvd heD)
  rw [← pow_test_norm _ hp.pos heD hpe,
    ← notPthPower_iff_pow_test hp hp2 (cand_ne_zero hp hp2 _) (cand_lt_kappa hp hp2 _) hr hpr hpD,
    isPthPower_cand_iff hp hp2 he (guess_le hp hp2 he), eq_comm]

/-- The candidate's degree is a valid field size whenever `f(p) ∣ d(β)` (take `r = 1`,
`e' = f(p)`): the excess equals the guess iff `ν^((2^f - 1)/p) ≠ 1`, with `ν` the norm of the
candidate from `2(β)` down to `GF(2^f)`. -/
theorem excess_eq_guess_iff_norm {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p))) :
    e = guess p ↔
      (cand p (guess p) ^ ((2 ^ deg (cand p (guess p)) - 1) / (2 ^ ordTwo p - 1))) ^
        ((2 ^ ordTwo p - 1) / p) ≠ 1 :=
  excess_eq_guess_iff hp hp2 he (r := 1) (by rw [mul_one]) hp.not_dvd_one dvd_rfl hfd

/-- The candidate depends on `p` only through `f(p)`. -/
theorem cand_congr {p p' : ℕ} (h : ordTwo p = ordTwo p') (m : ℕ) : cand p m = cand p' m := by
  simp [cand, h]

theorem guess_congr {p p' : ℕ} (h : ordTwo p = ordTwo p') : guess p = guess p' := by
  unfold guess; rw [h]

/-! ## Theorem B: `f(p) = 2^(m+1)`, the prime factors of Fermat numbers

Here `Q(f) = {f}`, the guess is `0`, and the candidate is `F = ∗(2^(2^m)) = κ_{2^(m+1)}` itself,
which generates `GF(2^(2^(m+1)))` over `K = GF(N)`, `N = 2^(2^m)`. Since `F^N = F + 1`
(`fermat_pow_self`: the Frobenius of `L/K` swaps the roots of `X² + X + F/2`), the test reduces
to the element `u = (F + 1)/F` of the norm-one torus, of order `N + 1 = F_m`. -/

theorem kappaSet_prime_pow (D : ℕ → ℕ) {q : ℕ} (hq : IsPrimePow q) : kappaSet D q = [q] := by
  have hq2 : 2 ≤ q := hq.two_le
  have hmax : maxPowMinPrimeDiv q = q := by
    obtain ⟨ℓ, n, hℓ, hn, rfl⟩ := hq
    have hℓ' := hℓ.nat_prime
    rw [maxPowMinPrimeDiv, hℓ'.pow_minFac hn.ne', hℓ'.factorization_pow]
    simp
  rw [kappaSet, dite_eq_right (by rintro ⟨-, h'⟩; exact h' hmax)]

theorem guess_of_two_pow {p m : ℕ} (hf : ordTwo p = 2 ^ (m + 1)) : guess p = 0 := by
  have hpp : IsPrimePow (2 ^ (m + 1)) := Nat.prime_two.isPrimePow.pow (by omega)
  unfold guess
  split_ifs with h4 h1
  · exfalso
    obtain ⟨hf2, -, j, hj⟩ := h4
    rw [hf, pow_succ, Nat.mul_div_cancel _ two_pos] at hj
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hf2 (by simpa using hf)
    · have h1 : Even (2 ^ m) := (Nat.even_pow' hm.ne').mpr even_two
      have h2 : Odd (3 ^ j) := Odd.pow (by decide)
      rw [hj] at h1
      exact (Nat.not_even_iff_odd.mpr h2) h1
  · exfalso
    obtain ⟨q, hQ, hq⟩ := h1
    rw [hf, kappaSet_prime_pow _ hpp] at hQ
    obtain rfl := (List.singleton_inj.mp hQ).symm
    exact (Nat.not_odd_iff_even.mpr ((Nat.even_pow' (by omega)).mpr even_two)) hq
  · rfl

theorem cand_of_two_pow {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : ordTwo p = 2 ^ (m + 1)) :
    cand p (guess p) = fermat m := by
  have hpp : IsPrimePow (2 ^ (m + 1)) := Nat.prime_two.isPrimePow.pow (by omega)
  rw [guess_of_two_pow hf, cand_eq hp hp2, hf, kappaH_prime_pow hpp, kappa_two_pow (by omega)]
  simp

theorem deg_fermat (m : ℕ) : deg (fermat.{0} m) = 2 ^ (m + 1) := by
  have := deg_kappa_two_pow (n := m + 1) (by omega)
  rwa [kappa_two_pow (by omega)] at this

/-- **`F^N = F + 1`** for `F = ∗(2^(2^m))`, `N = 2^(2^m)`: the Frobenius of `GF(N²)/GF(N)` sends
`F` to the other root of `X² + X + F/2` (`fermat_sq`). -/
theorem fermat_pow_self (m : ℕ) : fermat.{0} m ^ (2 ^ 2 ^ m) = fermat m + 1 := by
  set F := fermat.{0} m
  set c := fermatHalf.{0} m
  set y := F ^ (2 ^ 2 ^ m)
  have hc : c ^ (2 ^ 2 ^ m) = c := pow_eq_self_of_isField (isField_two_two_pow m) (fermatHalf_lt m)
  have hF2 : F ^ 2 + F = c := by
    rw [show F ^ 2 = F + c from fermat_sq m, add_comm F c, add_assoc, add_self, add_zero]
  have hy2 : y ^ 2 + y = c := by
    have : (F ^ 2 + F) ^ 2 ^ 2 ^ m = y ^ 2 + y := by
      rw [pow_two_pow_add, ← pow_mul, mul_comm, pow_mul]
    rw [← this, hF2, hc]
  have hprod : (y + F) * (y + F + 1) = 0 := by
    have : (y + F) * (y + F + 1) = (y ^ 2 + y) + (F ^ 2 + F) + (y * F + y * F) := by ring
    rw [this, hy2, hF2, add_self, add_self, add_zero]
  rcases mul_eq_zero.mp hprod with h | h
  · exfalso
    have hyF : y = F := by rw [← add_add_cancel y F, h, zero_add]
    have := (pow_two_pow_eq_self_iff _ _).mp hyF
    rw [deg_fermat] at this
    exact absurd (Nat.le_of_dvd (by positivity) this)
      (not_le.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)))
  · have hy : y = y + (F + 1) + (F + 1) := (add_add_cancel _ _).symm
    rw [hy, show y + (F + 1) = y + F + 1 from (add_assoc _ _ _).symm, h, zero_add]

theorem fermat_ne_zero (m : ℕ) : fermat.{0} m ≠ 0 := by
  intro h
  have := deg_fermat m
  rw [h, deg_zero] at this
  exact absurd this (by have := Nat.one_lt_two_pow (n := m + 1) (by omega); omega)

/-- `u = F^(N - 1) = (F + 1)/F`. -/
theorem fermat_pow_pred (m : ℕ) : fermat.{0} m ^ (2 ^ 2 ^ m - 1) = (fermat m + 1) / fermat m := by
  rw [eq_div_iff (fermat_ne_zero m), ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow,
    fermat_pow_self]

theorem two_pow_two_pow_succ_sub_one (m : ℕ) :
    2 ^ 2 ^ (m + 1) - 1 = (2 ^ 2 ^ m - 1) * (2 ^ 2 ^ m + 1) := by
  rw [pow_succ, pow_mul]
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ 2 ^ m = N + 1 := ⟨2 ^ 2 ^ m - 1, by
    have := Nat.one_le_two_pow (n := 2 ^ m); omega⟩
  rw [hN, Nat.add_sub_cancel]
  ring_nf
  omega

/-- `f(p) = 2^(m+1)` iff `p ∣ F_m = 2^(2^m) + 1` (for odd primes). Only `→` is needed. -/
theorem dvd_fermatNumber {p m : ℕ} (hp : p.Prime) (hf : ordTwo p = 2 ^ (m + 1)) :
    p ∣ 2 ^ 2 ^ m + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : p ∣ 2 ^ 2 ^ (m + 1) - 1 := (dvd_two_pow_sub_one_iff _).mpr hf.dvd
  have h2 : ¬ p ∣ 2 ^ 2 ^ m - 1 := by
    rw [dvd_two_pow_sub_one_iff, hf]
    intro h
    exact absurd (Nat.le_of_dvd (by positivity) h)
      (not_le.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)))
  have hsplit := two_pow_two_pow_succ_sub_one m
  rw [hsplit] at h1
  exact (hp.dvd_mul.mp h1).resolve_left h2

/-- **Theorem B.** Let `f(p) = 2^(m+1)` (so `p ∣ F_m = 2^(2^m) + 1`), `F = ∗(2^(2^m))` and
`u = (F + 1)/F`. If `α_p = [κ_{f(p)} + e]`, then `e = 0` iff `u^(F_m/p) ≠ 1`, i.e. iff `u` is not a
`p`-th power in the norm-one torus of `GF(2^(2^(m+1)))`, which is cyclic of order `F_m`. So the
excess is `0` for **every** prime factor of `F_m` iff `u` generates that torus. -/
theorem excess_eq_zero_iff_of_two_pow {p e m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hf : ordTwo p = 2 ^ (m + 1)) :
    e = 0 ↔ ((fermat.{0} m + 1) / fermat m) ^ ((2 ^ 2 ^ m + 1) / p) ≠ 1 := by
  have hc := cand_of_two_pow hp hp2 hf
  have hfd : ordTwo p ∣ deg (cand p (guess p)) := by rw [hc, deg_fermat, hf]
  have hA := excess_eq_guess_iff_norm hp hp2 he hfd
  rw [hc] at hA
  rw [guess_of_two_pow hf] at hA
  have hpos : 0 < 2 ^ 2 ^ (m + 1) - 1 := by
    have := Nat.one_lt_two_pow (n := 2 ^ (m + 1)) (by positivity); omega
  rw [hA, deg_fermat, hf, Nat.div_self hpos, pow_one, ← fermat_pow_pred m, ← pow_mul]
  obtain ⟨t, ht⟩ := dvd_fermatNumber hp hf
  have hsplit := two_pow_two_pow_succ_sub_one m
  rw [hsplit, ht, Nat.mul_div_cancel_left _ hp.pos, mul_left_comm,
    Nat.mul_div_cancel_left _ hp.pos]

/-- **Fermat primes** (`F_m` prime, `p = F_m`): `u ≠ 1`, so the excess is `0` unconditionally
(the excess part of (4.2)). -/
theorem excess_eq_zero_of_fermat_prime {e m : ℕ} (hp : (2 ^ 2 ^ m + 1).Prime)
    (he : alpha (2 ^ 2 ^ m + 1) = ∗((kappaH (ordTwo (2 ^ 2 ^ m + 1))).val + e))
    (hf : ordTwo (2 ^ 2 ^ m + 1) = 2 ^ (m + 1)) : e = 0 := by
  have hp2 : 2 ^ 2 ^ m + 1 ≠ 2 := by have := Nat.one_lt_two_pow (n := 2 ^ m) (by positivity); omega
  rw [excess_eq_zero_iff_of_two_pow hp hp2 he hf, Nat.div_self hp.pos, pow_one, ne_eq,
    div_eq_one_iff_eq (fermat_ne_zero m)]
  intro h
  have : (1 : Nimber) = 0 := by rw [← add_add_cancel 1 (fermat m), add_comm 1, h, add_self]
  exact one_ne_zero this

/-! ### The degree bound

If `a ≠ 1` and `a^n = 1`, the conjugates `a, a^2, …, a^(2^(deg a - 1))` are `deg a` distinct
`n`-th roots of unity other than `1`, so `deg a < n`. Applied to `u = (F+1)/F`, whose degree is
that of `F`, this gives excess `0` whenever `(2^(2^m) + 1)/p ≤ 2^(m+1)`. -/

/-- In characteristic `2`, `a^(2^n) = b` gives `a = 1 ↔ b = 1`. -/
theorem eq_one_iff_of_pow_two_pow {a b : Nimber.{0}} {n : ℕ} (h : a ^ 2 ^ n = b) :
    a = 1 ↔ b = 1 := by
  subst h
  constructor
  · rintro rfl; simp
  · intro h
    have h0 : (a + 1) ^ 2 ^ n = 0 := by rw [pow_two_pow_add, one_pow, h, add_self]
    have h1 : a + 1 = 0 := pow_eq_zero_iff (by positivity) |>.mp h0
    rw [← add_add_cancel a 1, h1, zero_add]

theorem deg_lt_of_pow_eq_one {a : Nimber.{0}} {n : ℕ} (hn : 0 < n) (ha1 : a ≠ 1) (ha : a ^ n = 1) :
    deg a < n := by
  classical
  set S : Finset Nimber.{0} := insert 1 ((Finset.range (deg a)).image fun i => a ^ 2 ^ i)
  have hconj_ne : ∀ i, a ^ 2 ^ i ≠ 1 := fun i h =>
    ha1 ((eq_one_iff_of_pow_two_pow (n := i) rfl).mpr h)
  have hinj : Set.InjOn (fun i => a ^ 2 ^ i) (Finset.range (deg a)) := by
    intro i hi j hj hij
    have := (Function.iterate_injOn_Iio_minimalPeriod (f := sq (K := Nimber.{0})) (x := a))
      (show i ∈ Set.Iio (deg a) by simpa using hi) (show j ∈ Set.Iio (deg a) by simpa using hj)
    apply this
    simp only [sq_iterate]
    exact hij
  have hcard : S.card = deg a + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj, Finset.card_range]
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    exact fun i _ h => hconj_ne i h
  have hsub : S ⊆ Polynomial.nthRootsFinset n (1 : Nimber.{0}) := by
    intro x hx
    rw [Polynomial.mem_nthRootsFinset hn]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_pow n
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [← pow_mul, mul_comm, pow_mul, ha, one_pow]
  have hle : (Polynomial.nthRootsFinset n (1 : Nimber.{0})).card ≤ n := by
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n 1)
  have := (Finset.card_le_card hsub).trans hle
  omega

theorem deg_fermat_div (m : ℕ) : deg ((fermat.{0} m + 1) / fermat m) = 2 ^ (m + 1) := by
  rw [← deg_fermat m]
  have hF := fermat_ne_zero m
  have key : ∀ j, ((fermat.{0} m + 1) / fermat m) ^ 2 ^ j = (fermat m + 1) / fermat m ↔
      fermat.{0} m ^ 2 ^ j = fermat m := by
    intro j
    have hFj : fermat.{0} m ^ 2 ^ j ≠ 0 := pow_ne_zero _ hF
    rw [div_pow, pow_two_pow_add, one_pow, div_eq_div_iff hFj hF]
    constructor
    · intro h
      have h' : fermat.{0} m ^ 2 ^ j * fermat m + fermat m =
          fermat m ^ 2 ^ j * fermat m + fermat m ^ 2 ^ j := by linear_combination h
      exact (add_left_cancel h').symm
    · intro h; rw [h]
  apply Nat.dvd_antisymm
  · rw [← pow_two_pow_eq_self_iff, key, pow_two_pow_eq_self_iff]
  · rw [← pow_two_pow_eq_self_iff, ← key, pow_two_pow_eq_self_iff]

/-- **Degree-bound corollary of Theorem B.** If `f(p) = 2^(m+1)` and the cofactor
`(2^(2^m) + 1)/p` is at most `2^(m+1)`, the excess is `0`, unconditionally.

Since both `2^(2^m) + 1` and `p` are `1 mod 2^(m+1)`, so is the cofactor; the hypothesis therefore
forces cofactor `1`, i.e. `p` a Fermat prime (`excess_eq_zero_of_fermat_prime`). -/
theorem excess_eq_zero_of_small_cofactor {p e m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hf : ordTwo p = 2 ^ (m + 1))
    (hsmall : (2 ^ 2 ^ m + 1) / p ≤ 2 ^ (m + 1)) : e = 0 := by
  rw [excess_eq_zero_iff_of_two_pow hp hp2 he hf]
  intro h
  obtain ⟨t, ht⟩ := dvd_fermatNumber hp hf
  have hpos : 0 < (2 ^ 2 ^ m + 1) / p := by
    rw [ht, Nat.mul_div_cancel_left _ hp.pos]
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · simp at ht
    · exact h0
  have hu1 : (fermat.{0} m + 1) / fermat m ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq (fermat_ne_zero m)]
    intro h
    have : (1 : Nimber) = 0 := by rw [← add_add_cancel 1 (fermat m), add_comm 1, h, add_self]
    exact one_ne_zero this
  have := deg_lt_of_pow_eq_one hpos hu1 h
  rw [deg_fermat_div] at this
  omega

/-! ## Theorem C: `f(p) = 2·3^k`, the guess-4 primes

Here `Q(f) = {3^k}`, the guess is `4` and the candidate is `κ + ∗4`, `κ = κ_{3^k}`. It lies in
`GF(2^(4s))`, `s = 3^k`. The Frobenius `x ↦ x^(2^(2s))` fixes `κ` and sends `∗4` to `∗4 + 1 = ∗5`
(`s` is odd), so the norm down to `GF(2^(2s))` is `(κ + ∗4)(κ + ∗5) = κ² + κ + ∗2`. -/

theorem two_pow_two_mul_sub_one (n : ℕ) : 2 ^ (2 * n) - 1 = (2 ^ n - 1) * (2 ^ n + 1) := by
  rw [pow_mul']
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ n = N + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  rw [hN, Nat.add_sub_cancel]
  ring_nf
  omega

theorem guess_of_two_mul_three_pow {p k : ℕ} (hk : 1 ≤ k) (hf : ordTwo p = 2 * 3 ^ k) :
    guess p = 4 := by
  have : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hc : ordTwo p ≠ 2 ∧ Even (ordTwo p) ∧ ∃ j, ordTwo p / 2 = 3 ^ j :=
    ⟨by omega, ⟨3 ^ k, by omega⟩, k, by omega⟩
  unfold guess
  split_ifs
  rfl

/-- `∗4 = F_1`, `∗4² = ∗4 + ∗2` and `∗4^4 = ∗4 + 1`. -/
theorem four_sq : (∗4 : Nimber.{0}) ^ 2 = ∗4 + ∗2 := by
  have := fermat_sq.{0} 1
  simpa [fermat, fermatHalf] using this

theorem two_sq : (∗2 : Nimber.{0}) ^ 2 = ∗2 + 1 := by
  simp

theorem four_pow_four : (∗4 : Nimber.{0}) ^ 4 = ∗4 + 1 := by
  have h4 : (∗4 : Nimber.{0}) ^ 4 = ((∗4) ^ 2) ^ 2 := by rw [← pow_mul]
  have hadd := pow_two_pow_add 1 (∗4 : Nimber.{0}) (∗2)
  simp only [pow_one] at hadd
  rw [h4, four_sq, hadd, four_sq, two_sq]
  rw [show (∗4 : Nimber.{0}) + ∗2 + (∗2 + 1) = ∗4 + 1 + (∗2 + ∗2) by ring, add_self, add_zero]

theorem isGroup_sixteen : IsGroup (∗16 : Nimber.{0}) := by
  have := (isField_two_two_pow.{0} 2).toIsRing.toIsGroup
  simpa using this

theorem pow_sixteen_pow_of_lt {y : Nimber.{0}} (hy : y < ∗16) (j : ℕ) : y ^ (16 ^ j) = y := by
  have hF := isField_two_two_pow.{0} 2
  have h16 : y ^ 16 = y := by
    have := pow_eq_self_of_isField hF (y := y) (by simpa using hy)
    simpa using this
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, h16]

/-- For odd `s`, the Frobenius `x ↦ x^(2^(2s)) = x^(4^s)` sends `∗4` to `∗4 + 1`. -/
theorem four_pow_four_pow_odd {s : ℕ} (hs : Odd s) : (∗4 : Nimber.{0}) ^ (2 ^ (2 * s)) = ∗4 + 1 := by
  obtain ⟨j, rfl⟩ := hs
  have hlt : (∗4 : Nimber.{0}) + 1 < ∗16 :=
    isGroup_sixteen.add_lt (by rw [OrderIso.lt_iff_lt]; norm_num)
      (by rw [← Nimber.of_one, OrderIso.lt_iff_lt]; norm_num)
  rw [show 2 * (2 * j + 1) = 2 + 4 * j by ring, pow_add, pow_mul, pow_mul,
    show (2 : ℕ) ^ 2 = 4 by norm_num, show (2 : ℕ) ^ 4 = 16 by norm_num, four_pow_four,
    pow_sixteen_pow_of_lt hlt]

theorem deg_kappa_three_pow {k : ℕ} (hk : 1 ≤ k) : deg (kappa (3 ^ k) : Nimber.{0}) = 2 * 3 ^ k := by
  rw [deg_kappa_odd Nat.prime_three (by norm_num) hk, deg_alpha_three, mul_comm]

theorem deg_four : deg (∗4 : Nimber.{0}) = 4 := by
  have := deg_natCast (x := 4) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  simpa using this

theorem cand_of_two_mul_three_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hf : ordTwo p = 2 * 3 ^ k) : cand p (guess p) = kappa (3 ^ k) + ∗4 := by
  have hk0 : k ≠ 0 := by omega
  have hK : kappaH (ordTwo p) = kappa (3 ^ k) := by
    rw [kappaH_eq_sum (by rw [hf]; have := Nat.one_le_pow k 3 (by norm_num); omega), hf,
      kappaSet_two_mul_three_pow hk]
    simp
  rw [guess_of_two_mul_three_pow hk hf, cand_eq hp hp2, hK,
    kappa_odd_prime_pow Nat.prime_three (by norm_num) hk0]
  simp only [val_of]
  refine of_omega0_opow_add ?_
  refine lt_of_lt_of_le (natCast_lt_omega0 4) (left_le_opow _ ?_)
  exact mul_pos (pow_pos omega0_pos _) (by exact_mod_cast pow_pos (by norm_num) _)

/-- **Theorem C.** Let `f(p) = 2·3^k` (`k ≥ 1`), `κ = κ_{3^k}` and `γ = κ² + κ + ∗2`, an element of
`GF(2^(2·3^k)) = GF(4)(κ)`. If `α_p = [κ_{f(p)} + e]`, then `e = 4` (the guess) iff `γ` is not a
`p`-th power there: `γ^((2^(2·3^k) - 1)/p) ≠ 1`. -/
theorem excess_eq_four_iff {p e k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hf : ordTwo p = 2 * 3 ^ k) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 4 ↔ ((kappa (3 ^ k) : Nimber.{0}) ^ 2 + kappa (3 ^ k) + ∗2) ^
      ((2 ^ (2 * 3 ^ k) - 1) / p) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set κ : Nimber.{0} := kappa (3 ^ k) with hκdef
  set s := 3 ^ k with hs
  have hs1 : 3 ≤ s := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hp3 : 3 < p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) (hf ▸ ordTwo_dvd_sub_one hp2)
    omega
  have hc := cand_of_two_mul_three_pow hp hp2 hk hf
  -- the candidate lives in `GF(2^(4s))`
  have hκd : deg κ = 2 * s := deg_kappa_three_pow hk
  have hdvd : deg (cand p (guess p)) ∣ 4 * s := by
    rw [hc, ← pow_two_pow_eq_self_iff, pow_two_pow_add,
      (pow_two_pow_eq_self_iff _ _).mpr (by rw [hκd]; exact ⟨2, by ring⟩),
      (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_four]; exact dvd_mul_right 4 s)]
  have hr : 4 * s = deg (cand p (guess p)) * (4 * s / deg (cand p (guess p))) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hpr : ¬ p ∣ 4 * s / deg (cand p (guess p)) := by
    intro h
    have h4s := h.trans (Nat.div_dvd_of_dvd hdvd)
    rcases (Nat.Prime.dvd_mul hp).mp h4s with h4 | h3
    · have := Nat.le_of_dvd (by norm_num) h4
      have hp4 : p = 4 := by omega
      subst hp4
      norm_num at hp
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
      omega
  have hA := excess_eq_guess_iff hp hp2 he hr hpr (e' := 2 * s) (by rw [hf])
    ⟨2, by ring⟩
  rw [hc, guess_of_two_mul_three_pow hk hf] at hA
  rw [hA]
  -- the norm from `GF(2^(4s))` to `GF(2^(2s))`
  have hexp : (2 ^ (4 * s) - 1) / (2 ^ (2 * s) - 1) = 2 ^ (2 * s) + 1 := by
    have hpos : 0 < 2 ^ (2 * s) - 1 := by
      have := Nat.one_lt_two_pow (n := 2 * s) (by omega); omega
    rw [show 4 * s = 2 * (2 * s) by ring, two_pow_two_mul_sub_one,
      Nat.mul_div_cancel_left _ hpos]
  have hκN : κ ^ 2 ^ (2 * s) = κ := (pow_two_pow_eq_self_iff _ _).mpr (by rw [hκd])
  have h4N : (∗4 : Nimber.{0}) ^ 2 ^ (2 * s) = ∗4 + 1 :=
    four_pow_four_pow_odd (Odd.pow (by decide))
  have hnorm : (κ + ∗4) ^ (2 ^ (2 * s) + 1) = κ ^ 2 + κ + ∗2 := by
    rw [pow_succ, pow_two_pow_add, hκN, h4N]
    have : (κ + (∗4 + 1)) * (κ + ∗4) =
        κ ^ 2 + κ + ((∗4 : Nimber.{0}) ^ 2 + ∗4) + (κ * ∗4 + κ * ∗4) := by ring
    rw [this, four_sq, add_self, add_zero,
      show (∗4 : Nimber.{0}) + ∗2 + ∗4 = ∗2 + (∗4 + ∗4) by ring, add_self, add_zero]
  rw [hexp, hnorm]

/-! ## Mersenne primes: the norm itself must not be `1`

If `p = 2^(f(p)) - 1` (a Mersenne prime), `GF(2^f)^×` has prime order `p`, so the test of
Theorem A is just `ν ≠ 1`. For `f(p) = ℓ` an odd prime, `Q(ℓ) = {ℓ}`, the guess is `1` and `ν` is
the norm of `κ_ℓ + 1` (Theorem D of the write-up). -/

theorem excess_eq_guess_iff_norm_ne_one {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hM : 2 ^ ordTwo p - 1 = p)
    (hfd : ordTwo p ∣ deg (cand p (guess p))) :
    e = guess p ↔
      cand p (guess p) ^ ((2 ^ deg (cand p (guess p)) - 1) / (2 ^ ordTwo p - 1)) ≠ 1 := by
  rw [excess_eq_guess_iff_norm hp hp2 he hfd, hM, Nat.div_self hp.pos, pow_one]

/-! ## Theorem D: guess `1`

Let `Q(f) = {q}` with `q = ℓ^n` odd, `κ = κ_q` and `d₀ = d(α_ℓ)`. The candidate is `κ + 1`, of degree
`q·d₀` (`deg_kappa_odd`), so `excess = 1` iff the norm of `κ + 1` down to `GF(2^f)` is not a
`p`-th power (`excess_eq_one_iff`). Every prime factor of `d₀` is `< ℓ`, so `gcd(q, d₀) = 1`
(`coprime_deg_alpha`). When `f = q`, pick `t` with `q t ≡ 1 mod d₀` and let `τ = x ↦ x^(2^(q t))`,
a generator of `Gal(L/E)` (`E = GF(2^q)`, `L = GF(2^(q d₀))`) restricting to the Frobenius of
`M = GF(2^d₀)`. Then `τ(κ) = η κ²` with `η^q = 1` (`tau_kappa_pow`), and the norm is
`∏_{j<d₀} (τ^j(κ) + 1)` (`norm_eq_prod_tau`, `excess_eq_one_iff_prod`). -/

theorem deg_add_one (x : Nimber.{0}) : deg (x + 1) = deg x := by
  have key : ∀ j, (x + 1) ^ 2 ^ j = x + 1 ↔ x ^ 2 ^ j = x := by
    intro j
    rw [pow_two_pow_add, one_pow, add_left_inj]
  apply Nat.dvd_antisymm
  · rw [← pow_two_pow_eq_self_iff, key, pow_two_pow_eq_self_iff]
  · rw [← pow_two_pow_eq_self_iff, ← key, pow_two_pow_eq_self_iff]

theorem cand_of_single {p ℓ n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hn : 1 ≤ n) (hQ : kappaSet degKappaH (ordTwo p) = [ℓ ^ n]) (hg : guess p = 1) :
    cand p (guess p) = kappa (ℓ ^ n) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hK : kappaH (ordTwo p) = kappa (ℓ ^ n) := by
    rw [kappaH_eq_sum (two_le_ordTwo hp2), hQ]
    simp
  rw [hg, cand_eq hp hp2, hK, kappa_odd_prime_pow hℓ hℓ2 (by omega)]
  simp only [val_of]
  rw [show (1 : Nimber.{0}) = ∗((1 : ℕ) : Ordinal) by simp]
  refine of_omega0_opow_add ?_
  refine lt_of_lt_of_le (natCast_lt_omega0 1) (left_le_opow _ ?_)
  exact mul_pos (pow_pos omega0_pos _) (by exact_mod_cast pow_pos hℓ.pos _)

/-- `gcd(ℓ^n, d(α_ℓ)) = 1`: every prime of `d(α_ℓ)` is `< ℓ`. -/
theorem coprime_deg_alpha {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) :
    Nat.Coprime (ℓ ^ n) (deg (alpha ℓ)) := by
  apply Nat.Coprime.pow_left
  rw [Nat.Prime.coprime_iff_not_dvd hℓ]
  intro h
  exact absurd (lt_of_dvd_deg_alpha hℓ hℓ2 hℓ h) (lt_irrefl ℓ)

/-- **Theorem D.** If `Q(f) = {ℓ^n}` (`ℓ` odd) and the guess is `1`, then `excess = 1` iff the norm
of `κ_{ℓ^n} + 1` from `GF(2^(ℓ^n d₀))` to `GF(2^f)` is not a `p`-th power. -/
theorem excess_eq_one_iff {p e ℓ n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hn : 1 ≤ n) (hQ : kappaSet degKappaH (ordTwo p) = [ℓ ^ n]) (hg : guess p = 1)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 1 ↔ (((kappa (ℓ ^ n) : Nimber.{0}) + 1) ^
      ((2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1) / (2 ^ ordTwo p - 1))) ^ ((2 ^ ordTwo p - 1) / p) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hc := cand_of_single hp hp2 hℓ hℓ2 hn hQ hg
  have hdeg : deg (cand p (guess p)) = ℓ ^ n * deg (alpha ℓ) := by
    rw [hc, deg_add_one, deg_kappa_odd hℓ hℓ2 hn]
  have hfd : ordTwo p ∣ deg (cand p (guess p)) := by
    have hK : kappaH (ordTwo p) = kappa (ℓ ^ n) := by
      rw [kappaH_eq_sum (two_le_ordTwo hp2), hQ]
      simp
    rw [hc, deg_add_one, ← hK]
    exact (kappaH_spec (by have := two_le_ordTwo (p := p) hp2; omega)).2
  have h := excess_eq_guess_iff_norm hp hp2 he hfd
  rw [hdeg, hc, hg] at h
  exact h

theorem guess_of_odd_prime_pow {p ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hn : 1 ≤ n)
    (hf : ordTwo p = ℓ ^ n) : guess p = 1 := by
  have hpp : IsPrimePow (ℓ ^ n) := hℓ.isPrimePow.pow (by omega)
  have hodd : Odd (ℓ ^ n) := (hℓ.odd_of_ne_two hℓ2).pow
  unfold guess
  split_ifs with h4 h1
  · exfalso
    obtain ⟨-, hev, -⟩ := h4
    rw [hf] at hev
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  · rfl
  · exact absurd ⟨ℓ ^ n, by rw [hf, kappaSet_prime_pow _ hpp], hodd⟩ h1

section TheoremD

variable {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hn : 1 ≤ n)
include hℓ hℓ2 hn

/-- `τ(κ) = η κ²` with `η^q = 1`: both sides have `q`-th power `α_ℓ^2`. -/
theorem tau_kappa_pow {t : ℕ} (ht : ℓ ^ n * t % deg (alpha ℓ) = 1 % deg (alpha ℓ)) :
    ((kappa (ℓ ^ n) : Nimber.{0}) ^ 2 ^ (ℓ ^ n * t)) ^ ℓ ^ n =
      ((kappa (ℓ ^ n) : Nimber.{0}) ^ 2) ^ ℓ ^ n := by
  have hα : alpha ℓ ^ 2 ^ deg (alpha ℓ) = alpha ℓ := (pow_two_pow_eq_self_iff _ _).mpr dvd_rfl
  have hαj : ∀ j, alpha ℓ ^ 2 ^ (deg (alpha ℓ) * j) = alpha ℓ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hα]
  rw [← pow_mul, ← pow_mul, show 2 ^ (ℓ ^ n * t) * ℓ ^ n = ℓ ^ n * 2 ^ (ℓ ^ n * t) by ring,
    show 2 * ℓ ^ n = ℓ ^ n * 2 by ring, pow_mul (kappa (ℓ ^ n) : Nimber.{0}) (ℓ ^ n),
    pow_mul (kappa (ℓ ^ n) : Nimber.{0}) (ℓ ^ n) 2, kappa_pow_self hℓ hℓ2 hn]
  have hd := Nat.div_add_mod (ℓ ^ n * t) (deg (alpha ℓ))
  have hd1 : deg (alpha ℓ) ≠ 0 := deg_alpha_ne_zero hℓ hℓ2
  rcases Nat.lt_or_ge 1 (deg (alpha ℓ)) with h1 | h1
  · rw [ht, Nat.mod_eq_of_lt h1] at hd
    rw [← hd, pow_add, pow_mul, hαj, pow_one]
  · have : deg (alpha ℓ) = 1 := by omega
    have hα1 : alpha ℓ ^ 2 = alpha ℓ := by simpa [this] using hα
    have hall : ∀ j, alpha ℓ ^ 2 ^ j = alpha ℓ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, pow_mul, ih, hα1]
    rw [hall, hα1]

omit hℓ hℓ2 hn in
/-- For `x ∈ GF(2^(q d₀))`, `x^(2^(q a))` depends only on `a mod d₀`. -/
theorem pow_two_pow_mod {x : Nimber.{0}} (hx : x ^ 2 ^ (ℓ ^ n * deg (alpha ℓ)) = x) (a : ℕ) :
    x ^ 2 ^ (ℓ ^ n * a) = x ^ 2 ^ (ℓ ^ n * (a % deg (alpha ℓ))) := by
  have hxj : ∀ j, x ^ 2 ^ (ℓ ^ n * deg (alpha ℓ) * j) = x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]
  conv_lhs => rw [← Nat.div_add_mod a (deg (alpha ℓ)), mul_add, ← mul_assoc, pow_add, pow_mul,
    hxj]

omit hn in
/-- **The norm as a product over `Gal(L/E)`** (`f = q`): `N(x) = ∏_{j<d₀} τ^j(x)`, where
`τ^j(x) = x^(2^(q t j))` and `q t ≡ 1 mod d₀`. -/
theorem norm_eq_prod_tau {x : Nimber.{0}} (hx : x ^ 2 ^ (ℓ ^ n * deg (alpha ℓ)) = x) {t : ℕ}
    (ht : ℓ ^ n * t % deg (alpha ℓ) = 1 % deg (alpha ℓ)) :
    x ^ ((2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1) / (2 ^ ℓ ^ n - 1)) =
      ∏ j ∈ Finset.range (deg (alpha ℓ)), x ^ 2 ^ (ℓ ^ n * t * j) := by
  set d := deg (alpha ℓ) with hd
  set q := ℓ ^ n with hq
  have hd0 : 0 < d := Nat.pos_of_ne_zero (deg_alpha_ne_zero hℓ hℓ2)
  have hq0 : 0 < 2 ^ q - 1 := by
    have := Nat.one_lt_two_pow (n := q) (pow_ne_zero _ hℓ.ne_zero); omega
  rw [← two_pow_sub_one_mul_geom, Nat.mul_div_cancel_left _ hq0, ← Finset.prod_pow_eq_pow_sum]
  have hterm : ∀ i, x ^ (2 ^ q) ^ i = x ^ 2 ^ (q * i) := fun i => by rw [pow_mul]
  simp only [hterm]
  symm
  refine Finset.prod_nbij' (fun j => t * j % d) (fun i => q * i % d) ?_ ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hd0)
  · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hd0)
  · intro j hj
    have hj := Finset.mem_range.mp hj
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, ht, ← Nat.mul_mod,
      one_mul, Nat.mod_eq_of_lt hj]
  · intro i hi
    have hi := Finset.mem_range.mp hi
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm t q, Nat.mul_mod, ht,
      ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt hi]
  · intro j _
    rw [mul_assoc, pow_two_pow_mod hx]

/-- **Theorem D for `f = q`.** If `f(p) = ℓ^n` (`ℓ` odd) and `q t ≡ 1 mod d₀`, then
`excess = 1` iff `ν = ∏_{j<d₀} (τ^j(κ) + 1)` is not a `p`-th power in `GF(2^q)`. -/
theorem excess_eq_one_iff_prod {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : ordTwo p = ℓ ^ n)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) {t : ℕ}
    (ht : ℓ ^ n * t % deg (alpha ℓ) = 1 % deg (alpha ℓ)) :
    e = 1 ↔ (∏ j ∈ Finset.range (deg (alpha ℓ)),
      ((kappa (ℓ ^ n) : Nimber.{0}) ^ 2 ^ (ℓ ^ n * t * j) + 1)) ^ ((2 ^ ℓ ^ n - 1) / p) ≠ 1 := by
  have hpp : IsPrimePow (ℓ ^ n) := hℓ.isPrimePow.pow (by omega)
  have hQ : kappaSet degKappaH (ordTwo p) = [ℓ ^ n] := by rw [hf, kappaSet_prime_pow _ hpp]
  have hg := guess_of_odd_prime_pow hℓ hℓ2 hn hf
  rw [excess_eq_one_iff hp hp2 hℓ hℓ2 hn hQ hg he, hf]
  have hx : ((kappa (ℓ ^ n) : Nimber.{0}) + 1) ^ 2 ^ (ℓ ^ n * deg (alpha ℓ)) =
      kappa (ℓ ^ n) + 1 :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_add_one, deg_kappa_odd hℓ hℓ2 hn])
  rw [norm_eq_prod_tau hℓ hℓ2 hx ht]
  simp only [pow_two_pow_add, one_pow]

omit hn in
/-- A `t` with `q t ≡ 1 mod d₀` exists. -/
theorem exists_tau : ∃ t, ℓ ^ n * t % deg (alpha ℓ) = 1 % deg (alpha ℓ) := by
  rcases Nat.lt_or_ge 1 (deg (alpha ℓ)) with h1 | h1
  · obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (coprime_deg_alpha hℓ hℓ2 (n := n)) h1
    exact ⟨t, by rw [ht, Nat.mod_eq_of_lt h1]⟩
  · have : deg (alpha ℓ) = 1 := by have := deg_alpha_ne_zero hℓ hℓ2; omega
    exact ⟨0, by rw [this]; simp⟩

end TheoremD

/-! ## Theorem H: the Mersenne tower

Fix an odd prime `ℓ`, `d = d(α_ℓ)`, `κ_n = κ_{ℓ^n}`, `L_n = GF(2^(ℓ^n d))`, `E_n = GF(2^(ℓ^n))`.
The minimal polynomial of `κ_(n+1)` over `L_n` is `X^ℓ - κ_n`, so the norm `L_(n+1) → L_n` of
`κ_(n+1) + 1` is `κ_n + 1` (`kappa_level_norm`). With `ν_n = N_{L_n/E_n}(κ_n + 1)` (`nuH`), the
`p`-th power tests of `ν_n` and `ν_i` agree whenever `f(p) = ℓ^i`, `i ≤ n` (`nuH_test_eq`). So the
excess is `1` at every prime factor of `2^(ℓ^n) - 1` iff `ν_n` generates `E_n^×`
(`excess_eq_one_all_iff_orderOf`). -/

theorem norm_eq_prod_pow {M : Type*} [CommMonoid M] (x : M) {D : ℕ} (hD : 0 < D) (r : ℕ) :
    x ^ ((2 ^ (D * r) - 1) / (2 ^ D - 1)) = ∏ j ∈ Finset.range r, x ^ 2 ^ (D * j) := by
  have hpos : 0 < 2 ^ D - 1 := by have := Nat.one_lt_two_pow hD.ne'; omega
  rw [← two_pow_sub_one_mul_geom, Nat.mul_div_cancel_left _ hpos, ← Finset.prod_pow_eq_pow_sum]
  simp only [← pow_mul]

section TheoremH

variable {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
include hℓ hℓ2

theorem kappa_ne_zero_odd {n : ℕ} (hn : 1 ≤ n) : (kappa (ℓ ^ n) : Nimber.{0}) ≠ 0 := by
  have := omega_le_kappa_odd hℓ hℓ2 (show n ≠ 0 by omega)
  intro h; rw [h] at this; exact absurd this (by simp)

/-- **One level of the tower.** `N_{L_(n+1)/L_n}(κ_(n+1) + 1) = κ_n + 1`. -/
theorem kappa_level_norm {n : ℕ} (hn : 1 ≤ n) :
    ((kappa (ℓ ^ (n + 1)) : Nimber.{0}) + 1) ^
      ((2 ^ (ℓ ^ (n + 1) * deg (alpha ℓ)) - 1) / (2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1)) =
      kappa (ℓ ^ n) + 1 := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set D := ℓ ^ n * deg (alpha ℓ) with hD
  set κ : Nimber.{0} := kappa (ℓ ^ (n + 1)) with hκ
  set c : Nimber.{0} := kappa (ℓ ^ n) with hc
  have hd0 := deg_alpha_ne_zero hℓ hℓ2
  have hD0 : 0 < D := Nat.mul_pos (pow_pos hℓ.pos _) (Nat.pos_of_ne_zero hd0)
  have hκc : κ ^ ℓ = c := kappa_pow_prime hℓ hℓ2 hn
  have hκ0 : κ ≠ 0 := kappa_ne_zero_odd hℓ hℓ2 (by omega)
  have hc0 : c ≠ 0 := kappa_ne_zero_odd hℓ hℓ2 hn
  have hdegκ : deg κ = D * ℓ := by rw [hκ, deg_kappa_odd hℓ hℓ2 (by omega), hD]; ring
  have hcD : c ^ 2 ^ D = c := (pow_two_pow_eq_self_iff _ _).mpr (by rw [hc, deg_kappa_odd hℓ hℓ2 hn])
  rw [show ℓ ^ (n + 1) * deg (alpha ℓ) = D * ℓ by rw [hD]; ring, norm_eq_prod_pow _ hD0]
  simp only [pow_two_pow_add, one_pow]
  -- the primitive `ℓ`-th root of unity `ζ = κ^(2^D) / κ`
  set ζ := κ ^ 2 ^ D * κ⁻¹ with hζ
  have hcj : ∀ j, c ^ 2 ^ (D * j) = c := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hcD]
  have hconjℓ : ∀ j, (κ ^ 2 ^ (D * j)) ^ ℓ = c := fun j => by
    rw [← pow_mul, mul_comm, pow_mul, hκc, hcj]
  have hζℓ : ζ ^ ℓ = 1 := by
    have := hconjℓ 1
    rw [mul_one] at this
    rw [hζ, mul_pow, inv_pow, this, hκc, mul_inv_cancel₀ hc0]
  have hζ1 : ζ ≠ 1 := by
    intro h
    rw [hζ, mul_inv_eq_one₀ hκ0, pow_two_pow_eq_self_iff, hdegκ] at h
    have := Nat.le_of_dvd hD0 h
    have : D * ℓ ≤ D * 1 := by simpa using this
    have := Nat.le_of_mul_le_mul_left this hD0
    exact absurd hℓ.two_le (by omega)
  have hprim : IsPrimitiveRoot ζ ℓ := by
    have := IsPrimitiveRoot.orderOf ζ
    rwa [orderOf_eq_prime hζℓ hζ1] at this
  -- `∏_{i<ℓ} (ζ^i κ + 1) = c + 1`
  have hP : ∏ i ∈ Finset.range ℓ, (ζ ^ i * κ + 1) = c + 1 := by
    have h := X_pow_sub_C_eq_prod hprim hℓ.pos hκc
    have h1 := congrArg (Polynomial.eval 1) h
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      one_pow, Polynomial.eval_prod] at h1
    simp only [CharTwo.sub_eq_add] at h1
    rw [add_comm c 1, h1]
    exact Finset.prod_congr rfl (fun i _ => add_comm _ _)
  rw [← hP]
  -- reindex: the conjugates `κ^(2^(D j))` are exactly the `ζ^i κ`
  have hfinj : Set.InjOn (fun j => κ ^ 2 ^ (D * j)) (Finset.range ℓ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hlt : ∀ m, m < ℓ → D * m < deg κ := fun m hm => by
      rw [hdegκ]; exact Nat.mul_lt_mul_of_pos_left hm hD0
    have := (Function.iterate_injOn_Iio_minimalPeriod (f := sq (K := Nimber.{0})) (x := κ))
      (show D * i ∈ Set.Iio (deg κ) from hlt i hi') (show D * j ∈ Set.Iio (deg κ) from hlt j hj')
      (by simp only [sq_iterate]; exact hij)
    exact Nat.eq_of_mul_eq_mul_left hD0 this
  have hginj : Set.InjOn (fun i => ζ ^ i * κ) (Finset.range ℓ) := by
    intro i hi j hj hij
    exact hprim.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (mul_right_cancel₀ hκ0 hij)
  have hsub : (Finset.range ℓ).image (fun j => κ ^ 2 ^ (D * j)) ⊆
      (Finset.range ℓ).image (fun i => ζ ^ i * κ) := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hyℓ : (κ ^ 2 ^ (D * j) * κ⁻¹) ^ ℓ = 1 := by
      rw [mul_pow, inv_pow, hconjℓ, hκc, mul_inv_cancel₀ hc0]
    obtain ⟨i, hi, hζi⟩ := hprim.eq_pow_of_pow_eq_one hyℓ
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    rw [hζi, mul_assoc, inv_mul_cancel₀ hκ0, mul_one]
  have heq : (Finset.range ℓ).image (fun j => κ ^ 2 ^ (D * j)) =
      (Finset.range ℓ).image (fun i => ζ ^ i * κ) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hfinj, Finset.card_image_of_injOn hginj]
  have h1 := Finset.prod_image (f := fun y => y + 1) hfinj
  have h2 := Finset.prod_image (f := fun y => y + 1) hginj
  rw [← h1, heq, h2]

/-- `ν_n = N_{L_n/E_n}(κ_n + 1)`. -/
noncomputable def nuH (ℓ n : ℕ) : Nimber.{0} :=
  ((kappa (ℓ ^ n) : Nimber.{0}) + 1) ^ ((2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1) / (2 ^ ℓ ^ n - 1))

/-- The norm from `L_n` down to `L_i` (`1 ≤ i ≤ n`) of `κ_n + 1` is `κ_i + 1`. -/
theorem kappa_norm_down {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ((kappa (ℓ ^ n) : Nimber.{0}) + 1) ^
      ((2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1) / (2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1)) =
      kappa (ℓ ^ i) + 1 := by
  induction n, hin using Nat.le_induction with
  | base =>
    have hpos : 0 < 2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1 := by
      have := Nat.one_lt_two_pow (n := ℓ ^ i * deg (alpha ℓ))
        (Nat.mul_ne_zero (pow_ne_zero _ hℓ.ne_zero) (deg_alpha_ne_zero hℓ hℓ2)); omega
    rw [Nat.div_self hpos, pow_one]
  | succ n hin ih =>
    obtain ⟨u, hu⟩ := two_pow_sub_one_dvd (e := ℓ ^ n * deg (alpha ℓ))
      (D := ℓ ^ (n + 1) * deg (alpha ℓ)) ⟨ℓ, by ring⟩
    obtain ⟨v, hv⟩ := two_pow_sub_one_dvd (e := ℓ ^ i * deg (alpha ℓ))
      (D := ℓ ^ n * deg (alpha ℓ)) (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow ℓ hin) _)
    have hpos : 0 < 2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1 := by
      have := Nat.one_lt_two_pow (n := ℓ ^ i * deg (alpha ℓ))
        (Nat.mul_ne_zero (pow_ne_zero _ hℓ.ne_zero) (deg_alpha_ne_zero hℓ hℓ2)); omega
    have hpos' : 0 < 2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1 := by
      have := Nat.one_lt_two_pow (n := ℓ ^ n * deg (alpha ℓ))
        (Nat.mul_ne_zero (pow_ne_zero _ hℓ.ne_zero) (deg_alpha_ne_zero hℓ hℓ2)); omega
    have hexp : (2 ^ (ℓ ^ (n + 1) * deg (alpha ℓ)) - 1) / (2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1) =
        u * v := by
      rw [hu, hv, mul_assoc, Nat.mul_div_cancel_left _ hpos]; ring
    have hu' : (2 ^ (ℓ ^ (n + 1) * deg (alpha ℓ)) - 1) / (2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1) = u := by
      rw [hu, Nat.mul_div_cancel_left _ hpos']
    have hv' : (2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1) / (2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1) = v := by
      rw [hv, Nat.mul_div_cancel_left _ hpos]
    have hlev := kappa_level_norm hℓ hℓ2 (n := n) (by omega)
    rw [hu'] at hlev
    rw [hv'] at ih
    rw [hexp, pow_mul, hlev, ih]

/-- **Level coherence.** If `p ∣ 2^(ℓ^i) - 1` and `1 ≤ i ≤ n`, the `p`-th power tests of `ν_n` in
`E_n` and of `ν_i` in `E_i` agree. -/
theorem nuH_test_eq {p i n : ℕ} (hp : 0 < p) (hi : 1 ≤ i) (hin : i ≤ n)
    (hpi : p ∣ 2 ^ ℓ ^ i - 1) :
    nuH ℓ n ^ ((2 ^ ℓ ^ n - 1) / p) = nuH ℓ i ^ ((2 ^ ℓ ^ i - 1) / p) := by
  have hpn : p ∣ 2 ^ ℓ ^ n - 1 := hpi.trans (two_pow_sub_one_dvd (Nat.pow_dvd_pow ℓ hin))
  have hpDi : p ∣ 2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1 :=
    hpi.trans (two_pow_sub_one_dvd (dvd_mul_right _ _))
  rw [nuH, nuH, ← pow_test_norm _ hp (dvd_mul_right _ _) hpn,
    ← pow_test_norm _ hp (dvd_mul_right _ _) hpi,
    pow_test_norm _ hp (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow ℓ hin) _) hpDi,
    kappa_norm_down hℓ hℓ2 hi hin]

/-- **Theorem H, one prime.** If `f(p) = ℓ^i` with `1 ≤ i ≤ n`, the excess is `1` iff `ν_n` fails
the `p`-th power test in `E_n = GF(2^(ℓ^n))`. -/
theorem excess_eq_one_iff_nuH {p e i n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i)
    (hin : i ≤ n) (hf : ordTwo p = ℓ ^ i) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 1 ↔ nuH ℓ n ^ ((2 ^ ℓ ^ n - 1) / p) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpp : IsPrimePow (ℓ ^ i) := hℓ.isPrimePow.pow (by omega)
  have hQ : kappaSet degKappaH (ordTwo p) = [ℓ ^ i] := by rw [hf, kappaSet_prime_pow _ hpp]
  have hg := guess_of_odd_prime_pow hℓ hℓ2 hi hf
  have hpi : p ∣ 2 ^ ℓ ^ i - 1 := by rw [dvd_two_pow_sub_one_iff, hf]
  rw [excess_eq_one_iff hp hp2 hℓ hℓ2 hi hQ hg he, nuH_test_eq hℓ hℓ2 hp.pos hi hin hpi, hf, nuH]

theorem nuH_pow_eq_one {n : ℕ} (hn : 1 ≤ n) : nuH ℓ n ^ (2 ^ ℓ ^ n - 1) = 1 := by
  have hy0 : (kappa (ℓ ^ n) : Nimber.{0}) + 1 ≠ 0 := by
    intro h
    have : (kappa (ℓ ^ n) : Nimber.{0}) = 1 := by rw [← add_add_cancel (kappa (ℓ ^ n)) 1, h, zero_add]
    have h2 := omega_le_kappa_odd hℓ hℓ2 (show n ≠ 0 by omega)
    rw [this] at h2
    exact absurd h2 (by rw [← Nimber.of_one, OrderIso.le_iff_le, not_le]; exact_mod_cast
      Ordinal.one_lt_omega0)
  have hy : ((kappa (ℓ ^ n) : Nimber.{0}) + 1) ^ 2 ^ (ℓ ^ n * deg (alpha ℓ)) =
      kappa (ℓ ^ n) + 1 :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_add_one, deg_kappa_odd hℓ hℓ2 hn])
  rw [nuH, ← pow_mul, Nat.div_mul_cancel (two_pow_sub_one_dvd (dvd_mul_right _ _))]
  exact pow_two_pow_sub_one_eq_one hy0 hy

/-- **Theorem H.** Assuming (3.1) (`ExcessTrue m`), the excess is `1` at every prime factor of
`2^(ℓ^n) - 1` iff `ν_n` generates `GF(2^(ℓ^n))^×`. -/
theorem excess_eq_one_all_iff_orderOf {m : ℕ → ℕ} (hE : ExcessTrue m) {n : ℕ} (hn : 1 ≤ n) :
    (∀ p, p.Prime → p ∣ 2 ^ ℓ ^ n - 1 → m p = 1) ↔ orderOf (nuH ℓ n) = 2 ^ ℓ ^ n - 1 := by
  -- every prime factor `p` has `f(p) = ℓ^i`, `1 ≤ i ≤ n`
  have hlevel : ∀ p, p.Prime → p ∣ 2 ^ ℓ ^ n - 1 →
      p ≠ 2 ∧ ∃ i, 1 ≤ i ∧ i ≤ n ∧ ordTwo p = ℓ ^ i := by
    intro p hp hpd
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hodd : Odd (2 ^ ℓ ^ n - 1) := by
        have := Nat.one_le_two_pow (n := ℓ ^ n)
        have h2 : Even (2 ^ ℓ ^ n) := (Nat.even_pow' (pow_ne_zero _ hℓ.ne_zero)).mpr even_two
        obtain ⟨r, hr⟩ := h2
        exact ⟨r - 1, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
    refine ⟨hp2, ?_⟩
    obtain ⟨i, hi, hfi⟩ := (Nat.dvd_prime_pow hℓ).mp ((dvd_two_pow_sub_one_iff _).mp hpd)
    refine ⟨i, ?_, hi, hfi⟩
    rcases Nat.eq_zero_or_pos i with rfl | h
    · have := two_le_ordTwo (p := p) hp2; rw [hfi] at this; simp at this
    · exact h
  have hN : 0 < 2 ^ ℓ ^ n - 1 := by
    have := Nat.one_lt_two_pow (n := ℓ ^ n) (pow_ne_zero _ hℓ.ne_zero); omega
  constructor
  · intro hall
    apply orderOf_eq_of_pow_and_pow_div_prime (nuH_pow_eq_one hℓ hℓ2 hn)
    intro p hp hpd
    obtain ⟨hp2, i, hi, hin, hfi⟩ := hlevel p hp hpd
    exact (excess_eq_one_iff_nuH hℓ hℓ2 hp hp2 hi hin hfi (hE p hp hp2)).mp (hall p hp hpd)
  · intro hord p hp hpd
    obtain ⟨hp2, i, hi, hin, hfi⟩ := hlevel p hp hpd
    refine (excess_eq_one_iff_nuH hℓ hℓ2 hp hp2 hi hin hfi (hE p hp hp2)).mpr ?_
    apply pow_ne_one_of_lt_orderOf
    · exact (Nat.div_pos (Nat.le_of_dvd hN hpd) hp.pos).ne'
    · rw [hord]; exact Nat.div_lt_self hN hp.one_lt

end TheoremH

/-! ## The cube theorem: coherence of the Fermat family across levels

Write `L_j = GF(2^(2^(j+1)))`, `F_j = ∗2^(2^j) = fermat j ∈ L_j`, and for a prime `p` with
`f(p) = 2^(i+1)` (i.e. `p ∣ 2^(2^i) + 1`) let `t_j = F_j^((|L_j| - 1)/p)` (`fermatTest p j`), the
`p`-th power test of `F_j` in `L_j`. The norm `L_(n+1) → L_n` of `F_(n+1)` is `F_(n+1)(F_(n+1) + 1) =
∏_{j ≤ n} F_j`, and the `F_j` with `j < i` lie in fields of order prime to `p`. This gives
`t_(i+1) = t_i` and `t_(n+1) = t_n^3` for `n > i` (`fermatTest_eq`), so `t_(i+1+k) = t_i^(3^k)`:

* **`fermat_test_iff`** (`i ≥ 1`): `F_m` is a `p`-th power in `L_m` iff `F_i` is one in `L_i`, for
  every `m ≥ i`. With Theorem B, the excess at every prime factor of `2^(2^i) + 1` (`1 ≤ i ≤ m`) is
  read off the single element `F_m` (`excess_eq_zero_iff_fermatTest_level`).
* **`fermat_cube`** (`p = 3`, `i = 0`): `F_m` is a cube in `L_m` for every `m ≥ 2`. So
  `∗2^(2^m)` never generates `L_m^×` for `m ≥ 2` (e.g. `∗16` has order `85 = 255/3`). -/

/-- The `p`-th power test of `F_j = ∗2^(2^j)` in its field `L_j = GF(2^(2^(j+1)))`. -/
noncomputable def fermatTest (p j : ℕ) : Nimber.{0} := fermat j ^ ((2 ^ 2 ^ (j + 1) - 1) / p)

/-- If `x^(2^d) = x` (`d ≥ 1`), the norm exponent `(2^(dr) - 1)/(2^d - 1)` acts on `x` as `r`. -/
theorem pow_norm_of_fixed {M : Type*} [CommMonoid M] {x : M} {d : ℕ} (hd : 0 < d)
    (hx : x ^ 2 ^ d = x) (r : ℕ) : x ^ ((2 ^ (d * r) - 1) / (2 ^ d - 1)) = x ^ r := by
  have hpos : 0 < 2 ^ d - 1 := by have := Nat.one_lt_two_pow hd.ne'; omega
  rw [← two_pow_sub_one_mul_geom, Nat.mul_div_cancel_left _ hpos, ← Finset.prod_pow_eq_pow_sum]
  have hfix : ∀ i, x ^ ((2 ^ d) ^ i) = x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, hx]
  simp [hfix]

theorem fermat_fixed (j : ℕ) : fermat.{0} j ^ 2 ^ 2 ^ (j + 1) = fermat j :=
  (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_fermat])

/-- The norm of `F_m` from `L_m` to `L_(m-1)`: `F_m^(N+1) = F_m (F_m + 1) = F_m / 2`. -/
theorem fermat_norm (m : ℕ) : fermat.{0} m ^ (2 ^ 2 ^ m + 1) = fermatHalf m := by
  have h : (fermat.{0} m + 1) * fermat m = fermat m ^ 2 + fermat m := by ring
  rw [pow_succ, fermat_pow_self, h, fermat_sq, add_right_comm, add_self, zero_add]

section CubeTheorem

variable {p i : ℕ} [hpf : Fact p.Prime] (hf : ordTwo p = 2 ^ (i + 1))
include hf

theorem dvd_level_iff (j : ℕ) : p ∣ 2 ^ 2 ^ (j + 1) - 1 ↔ i ≤ j := by
  rw [dvd_two_pow_sub_one_iff, hf, Nat.pow_dvd_pow_iff_le_right (by norm_num)]
  omega

theorem fermat_pow_test_low {j n : ℕ} (hji : j < i) (hin : i ≤ n) :
    fermat.{0} j ^ ((2 ^ 2 ^ (n + 1) - 1) / p) = 1 := by
  have hx1 : fermat.{0} j ^ (2 ^ 2 ^ (j + 1) - 1) = 1 :=
    pow_two_pow_sub_one_eq_one (fermat_ne_zero j) (fermat_fixed j)
  have hnp : ¬ p ∣ 2 ^ 2 ^ (j + 1) - 1 := by rw [dvd_level_iff hf]; omega
  have hpD : p ∣ 2 ^ 2 ^ (n + 1) - 1 := (dvd_level_iff hf n).mpr hin
  have hdD : 2 ^ 2 ^ (j + 1) - 1 ∣ 2 ^ 2 ^ (n + 1) - 1 :=
    two_pow_sub_one_dvd (Nat.pow_dvd_pow 2 (by omega))
  have hcop : Nat.Coprime (2 ^ 2 ^ (j + 1) - 1) p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpf.out).mpr hnp)
  obtain ⟨c, hc⟩ : 2 ^ 2 ^ (j + 1) - 1 ∣ (2 ^ 2 ^ (n + 1) - 1) / p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rwa [Nat.mul_div_cancel' hpD]
  rw [hc, pow_mul, hx1, one_pow]

theorem fermat_pow_test_high {j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    fermat.{0} j ^ ((2 ^ 2 ^ (n + 1) - 1) / p) = fermatTest p j ^ 2 ^ (n - j) := by
  have hpe : p ∣ 2 ^ 2 ^ (j + 1) - 1 := (dvd_level_iff hf j).mpr hij
  have hD : 2 ^ (n + 1) = 2 ^ (j + 1) * 2 ^ (n - j) := by
    rw [← pow_add]; congr 1; omega
  rw [pow_test_norm _ hpf.out.pos (e := 2 ^ (j + 1)) (Nat.pow_dvd_pow 2 (by omega)) hpe, hD,
    pow_norm_of_fixed (by positivity) (fermat_fixed j), fermatTest, ← pow_mul, ← pow_mul,
    mul_comm]

/-- `t_(n+1) = ∏_{j ≤ n} g_j^(2^(n-j))`, with `g_j = t_j` for `j ≥ i` and `1` below. -/
theorem fermatTest_succ {n : ℕ} (hin : i ≤ n) :
    fermatTest p (n + 1) = ∏ j ∈ Finset.range (n + 1),
      (if i ≤ j then fermatTest p j else 1) ^ 2 ^ (n - j) := by
  have hpe : p ∣ 2 ^ 2 ^ (n + 1) - 1 := (dvd_level_iff hf n).mpr hin
  have hexp : (2 ^ 2 ^ (n + 1 + 1) - 1) / (2 ^ 2 ^ (n + 1) - 1) = 2 ^ 2 ^ (n + 1) + 1 := by
    have hpos : 0 < 2 ^ 2 ^ (n + 1) - 1 := by
      have := Nat.one_lt_two_pow (n := 2 ^ (n + 1)) (by positivity); omega
    rw [show 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring, two_pow_two_mul_sub_one,
      Nat.mul_div_cancel_left _ hpos]
  rw [fermatTest, pow_test_norm _ hpf.out.pos (e := 2 ^ (n + 1))
      (Nat.pow_dvd_pow 2 (by omega)) hpe, hexp, fermat_norm, ← prod_fermat, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
  split_ifs with hij
  · exact fermat_pow_test_high hf hij hjn
  · rw [one_pow]; exact fermat_pow_test_low hf (by omega) hin

omit hf in
theorem prod_range_two_pow_succ {M : Type*} [CommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1 + 1), g j ^ 2 ^ (n + 1 - j) =
      (∏ j ∈ Finset.range (n + 1), g j ^ 2 ^ (n - j)) ^ 2 * g (n + 1) := by
  rw [Finset.prod_range_succ, Nat.sub_self, pow_zero, pow_one, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
  rw [← pow_mul, ← pow_succ, show n - j + 1 = n + 1 - j by omega]

/-- **Level coherence.** `t_(i+1+k) = t_i^(3^k)`. -/
theorem fermatTest_eq (k : ℕ) : fermatTest p (i + 1 + k) = fermatTest p i ^ 3 ^ k := by
  set g : ℕ → Nimber.{0} := fun j => if i ≤ j then fermatTest p j else 1 with hg
  have hS : ∀ n, i ≤ n → fermatTest p (n + 1) = ∏ j ∈ Finset.range (n + 1), g j ^ 2 ^ (n - j) :=
    fun n hn => fermatTest_succ hf hn
  induction k with
  | zero =>
    rw [add_zero, hS i le_rfl, Finset.prod_range_succ, Nat.sub_self, pow_zero, pow_one,
      Finset.prod_eq_one fun j hj => by
        simp [hg, show ¬ i ≤ j from by have := Finset.mem_range.mp hj; omega]]
    simp [hg]
  | succ k ih =>
    have e1 : i + 1 + (k + 1) = i + k + 1 + 1 := by ring
    have hg1 : g (i + k + 1) = fermatTest p (i + k + 1) := by simp [hg]; omega
    rw [e1, hS (i + k + 1) (by omega), prod_range_two_pow_succ, ← hS (i + k) (by omega), hg1,
      show i + k + 1 = i + 1 + k by ring, ih]
    ring

theorem fermatTest_pow_p : fermatTest p i ^ p = 1 := by
  have hpe : p ∣ 2 ^ 2 ^ (i + 1) - 1 := (dvd_level_iff hf i).mpr le_rfl
  rw [fermatTest, ← pow_mul, Nat.div_mul_cancel hpe]
  exact pow_two_pow_sub_one_eq_one (fermat_ne_zero i) (fermat_fixed i)

/-- **Cube theorem, coherence part.** For `i ≥ 1` and `m ≥ i`, `F_m` is a `p`-th power in `L_m`
iff `F_i` is one in `L_i`. -/
theorem fermat_test_iff (hi : 1 ≤ i) {m : ℕ} (him : i ≤ m) :
    fermatTest p m = 1 ↔ fermatTest p i = 1 := by
  obtain ⟨k, rfl⟩ | rfl : (∃ k, m = i + 1 + k) ∨ m = i := by
    rcases Nat.eq_or_lt_of_le him with h | h
    · exact Or.inr h.symm
    · exact Or.inl ⟨m - i - 1, by omega⟩
  · rw [fermatTest_eq hf]
    constructor
    · intro h
      have hp3 : p ≠ 3 := by
        rintro rfl
        have := Nat.le_of_dvd (by norm_num) (hf ▸ ordTwo_dvd_sub_one (p := 3) (by norm_num))
        have : 4 ≤ 2 ^ (i + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hcop : Nat.Coprime (3 ^ k) p :=
        Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_three hpf.out).mpr (Ne.symm hp3))
      have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h)
        (orderOf_dvd_of_pow_eq_one (fermatTest_pow_p hf))
      rw [hcop.gcd_eq_one] at hd
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
    · intro h; rw [h, one_pow]
  · exact Iff.rfl

end CubeTheorem

theorem ordTwo_three : ordTwo 3 = 2 ^ (0 + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [ordTwo] using orderOf_eq_prime (G := ZMod 3) (x := 2) (by decide) (by decide)

/-- **Cube theorem, `p = 3`.** `∗2^(2^m)` is a cube in `GF(2^(2^(m+1)))` for every `m ≥ 2`. -/
theorem fermat_cube {m : ℕ} (hm : 2 ≤ m) : fermat.{0} m ^ ((2 ^ 2 ^ (m + 1) - 1) / 3) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = 0 + 1 + (k + 1) := ⟨m - 2, by omega⟩
  have h := fermatTest_eq ordTwo_three (k + 1)
  rw [fermatTest] at h
  rw [h, pow_succ', pow_mul, fermatTest_pow_p ordTwo_three, one_pow]

/-- Theorem B in level form: for `f(p) = 2^(i+1)`, the excess is `0` iff `F_i` fails the `p`-th
power test in `L_i`. -/
theorem excess_eq_zero_iff_fermatTest {p e i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hf : ordTwo p = 2 ^ (i + 1)) :
    e = 0 ↔ fermatTest p i ≠ 1 := by
  have hc := cand_of_two_pow hp hp2 hf
  have hfd : ordTwo p ∣ deg (cand p (guess p)) := by rw [hc, deg_fermat, hf]
  have hA := excess_eq_guess_iff_norm hp hp2 he hfd
  rw [hc, guess_of_two_pow hf] at hA
  have hpos : 0 < 2 ^ 2 ^ (i + 1) - 1 := by
    have := Nat.one_lt_two_pow (n := 2 ^ (i + 1)) (by positivity); omega
  rw [hA, deg_fermat, hf, Nat.div_self hpos, pow_one, fermatTest]

/-- **One element per level.** If `f(p) = 2^(i+1)` with `i ≥ 1`, then for any `m ≥ i` the excess
at `p` is `0` iff `∗2^(2^m)` is not a `p`-th power in `GF(2^(2^(m+1)))`. So the single element
`∗2^(2^m)` decides sharpness at every prime factor of `2^(2^i) + 1`, `1 ≤ i ≤ m`. -/
theorem excess_eq_zero_iff_fermatTest_level {p e i m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hf : ordTwo p = 2 ^ (i + 1)) (hi : 1 ≤ i)
    (him : i ≤ m) : e = 0 ↔ fermatTest p m ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [excess_eq_zero_iff_fermatTest hp hp2 he hf, ne_eq, ne_eq, fermat_test_iff hf hi him]

/-! ## Theorem F: all or nothing for `f(p) = 2·3^k`

Let `s = 3^k`, `κ = κ_s` and `χ(x) = x^((2^(4s) - 1)/p)` (`chiTest`), the `p`-th power test in
`GF(2^(4s)) ⊇ GF(16)(κ)`. The Frobenius `σ = x ↦ x^(2^(3^(k-1)))` sends `κ` to `∗2·κ⁻¹`
(`kappa_pow_frob`, by lifting the exponent: `2^(3^(k-1)) + 1 = 3^k (3w + 1)`), so

  `σ(κ + ζ) = κ⁻¹ ζ' (κ + ∗2 ζ'⁻¹)`, `ζ' = σ(ζ)`,

and `χ(κ + ζ)^(2^(3^(k-1))) = χ(κ + ∗2 ζ'⁻¹)` (`chiTest_frob`). With the Frobenius
`x ↦ x^(2^(2s))` (`ζ ↦ ζ^4`) this links all twelve `κ + ∗4^j` (`5 ∤ j`), and
**`excess_eq_four_iff_all`**: the excess is `4` iff `κ + ∗4^j` is not a `p`-th power, for any one
(equivalently every) `j` with `5 ∤ j`. -/

/-- Lifting the exponent at `3`: `2^(3^j) + 1 = 3^(j+1) (3w + 1)`. -/
theorem two_pow_three_pow_add_one (j : ℕ) : ∃ w, 2 ^ 3 ^ j + 1 = 3 ^ (j + 1) * (3 * w + 1) := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    set c := 3 * w + 1 with hc
    have hle : 3 ^ j * c ^ 2 ≤ 3 ^ (2 * j) * c ^ 3 := by
      have h1 : 3 ^ j ≤ 3 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact Nat.mul_le_mul h1 h2
    refine ⟨3 ^ (2 * j) * c ^ 3 - 3 ^ j * c ^ 2 + w, ?_⟩
    have hx : (2 : ℤ) ^ 3 ^ j = 3 ^ (j + 1) * c - 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hw; push_cast at this; linarith
    zify [hle]
    rw [pow_succ 3 j, pow_mul, hx]
    push_cast [hc]
    ring

theorem four_pow_five : (∗4 : Nimber.{0}) ^ 5 = ∗2 := by
  have h : (∗4 + 1) * ∗4 = (∗4 : Nimber.{0}) ^ 2 + ∗4 := by ring
  rw [pow_succ, four_pow_four, h, four_sq, add_right_comm, add_self, zero_add]

theorem four_pow_fifteen : (∗4 : Nimber.{0}) ^ 15 = 1 := by
  rw [show 15 = 5 * 3 by norm_num, pow_mul, four_pow_five]; simp

theorem isField_sixteen : IsField (∗16 : Nimber.{0}) := by
  have := isField_two_two_pow.{0} 2
  simpa using this

theorem pow_fifteen_of_lt {y : Nimber.{0}} (hy0 : y ≠ 0) (hy : y < ∗16) : y ^ 15 = 1 := by
  have h16 : y ^ 16 = y := by simpa using pow_sixteen_pow_of_lt hy 1
  have : y ^ 15 * y = 1 * y := by rw [← pow_succ, h16, one_mul]
  exact mul_right_cancel₀ hy0 this

theorem lt_sixteen_lt_omega {y : Nimber.{0}} (hy : y < ∗16) : y < ∗ω :=
  hy.trans (by rw [OrderIso.lt_iff_lt]; exact_mod_cast natCast_lt_omega0 16)

/-- `σ(κ) = ∗2 · κ⁻¹` for `σ = x ↦ x^(2^(3^(k-1)))`, `κ = κ_{3^k}`. -/
theorem kappa_pow_frob {k : ℕ} (hk : 1 ≤ k) :
    (kappa (3 ^ k) : Nimber.{0}) ^ 2 ^ 3 ^ (k - 1) = ∗2 * (kappa (3 ^ k))⁻¹ := by
  have hκ3 : (kappa (3 ^ k) : Nimber.{0}) ^ 3 ^ k = ∗2 := by
    rw [kappa_pow_self Nat.prime_three (by norm_num) hk, alpha_three]
  have hκ0 : (kappa (3 ^ k) : Nimber.{0}) ≠ 0 := by
    intro h; rw [h, zero_pow (by positivity)] at hκ3; exact absurd hκ3.symm (by simp)
  obtain ⟨w, hw⟩ := two_pow_three_pow_add_one (k - 1)
  rw [show k - 1 + 1 = k by omega] at hw
  rw [eq_mul_inv_iff_mul_eq₀ hκ0, ← pow_succ, hw, pow_mul, hκ3, pow_succ, pow_mul]
  simp

section TheoremF

variable {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) (hf : ordTwo p = 2 * 3 ^ k)
include hp hp2 hk hf

/-- The `p`-th power test in `GF(2^(4·3^k))`. -/
noncomputable def chiTest (p k : ℕ) (x : Nimber.{0}) : Nimber.{0} :=
  x ^ ((2 ^ (4 * 3 ^ k) - 1) / p)

omit hp hp2 hk hf in
theorem chiTest_mul (x y : Nimber.{0}) : chiTest p k (x * y) = chiTest p k x * chiTest p k y :=
  mul_pow _ _ _

theorem three_lt_of_two_mul_three_pow : 3 < p := by
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have : Fact p.Prime := ⟨hp⟩
  have h := ordTwo_dvd_sub_one (p := p) hp2
  rw [hf] at h
  have := Nat.le_of_dvd (by have := hp.two_le; omega) h
  omega

omit hp2 hk in
theorem chiTest_pow_p {x : Nimber.{0}} (hx0 : x ≠ 0) (hx : x ^ 2 ^ (4 * 3 ^ k) = x) :
    chiTest p k x ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpD : p ∣ 2 ^ (4 * 3 ^ k) - 1 :=
    (dvd_two_pow_sub_one_iff _).mpr (by rw [hf]; exact ⟨2, by ring⟩)
  rw [chiTest, ← pow_mul, Nat.div_mul_cancel hpD]
  exact pow_two_pow_sub_one_eq_one hx0 hx

theorem chiTest_of_lt_sixteen {y : Nimber.{0}} (hy0 : y ≠ 0) (hy : y < ∗16) :
    chiTest p k y = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 := three_lt_of_two_mul_three_pow hp hp2 hk hf
  have hpD : p ∣ 2 ^ (4 * 3 ^ k) - 1 :=
    (dvd_two_pow_sub_one_iff _).mpr (by rw [hf]; exact ⟨2, by ring⟩)
  have h15 : 15 ∣ 2 ^ (4 * 3 ^ k) - 1 := by
    have := two_pow_sub_one_dvd (e := 4) (D := 4 * 3 ^ k) (dvd_mul_right 4 _)
    simpa using this
  have hp5 : p ≠ 5 := by
    rintro rfl
    have h4 : ordTwo 5 ∣ 4 := by
      rw [← dvd_two_pow_sub_one_iff]; norm_num
    rw [hf] at h4
    have := Nat.le_of_dvd (by norm_num) h4
    have : 6 ≤ 2 * 3 ^ k := by
      have : 3 ≤ 3 ^ k := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    omega
  have hcop : Nat.Coprime 15 p := by
    rw [show 15 = 3 * 5 by norm_num]
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
    · exact (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    · exact (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp5)
  obtain ⟨c, hc⟩ : 15 ∣ (2 ^ (4 * 3 ^ k) - 1) / p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rwa [Nat.mul_div_cancel' hpD]
  rw [chiTest, hc, pow_mul, pow_fifteen_of_lt hy0 hy, one_pow]

theorem kappa_lt_kappa_p : (kappa (3 ^ k) : Nimber.{0}) < kappa p :=
  kappa_lt_kappa_of_lt Nat.prime_three hp (by omega) (three_lt_of_two_mul_three_pow hp hp2 hk hf)

theorem chiTest_kappa : chiTest p k (kappa (3 ^ k)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : k ≠ 0 := by omega
  have hK : kappaH (ordTwo p) = kappa (3 ^ k) := by
    rw [kappaH_eq_sum (by rw [hf]; have := Nat.one_le_pow k 3 (by norm_num); omega), hf,
      kappaSet_two_mul_three_pow hk]
    simp
  obtain ⟨b, hb, hbp⟩ := rule_4_4_zero hp hp2 hk hf
  rw [hK] at hbp
  have hκ0 : (kappa (3 ^ k) : Nimber.{0}) ≠ 0 := by
    have := omega_le_kappa_odd Nat.prime_three (by norm_num) hk0
    intro h; rw [h] at this; exact absurd this (by simp)
  have hpd : p ∣ 2 ^ deg (kappa (3 ^ k) : Nimber.{0}) - 1 := by
    rw [deg_kappa_three_pow hk, dvd_two_pow_sub_one_iff, hf]
  have h1 := (isPthPower_iff hp hp2 (kappa_lt_kappa_p hp hp2 hk hf) hκ0 hpd).mp ⟨b, hb, hbp⟩
  rw [deg_kappa_three_pow hk] at h1 hpd
  rw [chiTest, pow_test_norm _ hp.pos (e := 2 * 3 ^ k) ⟨2, by ring⟩ hpd, ← pow_mul, mul_comm,
    pow_mul, h1, one_pow]

/-- **The Frobenius relation.** For `0 ≠ ζ < ∗16`, with `σ = x ↦ x^(2^(3^(k-1)))`:
`χ(κ + ζ)^(2^(3^(k-1))) = χ(κ + ∗2 · σ(ζ)⁻¹)`. -/
theorem chiTest_frob {ζ : Nimber.{0}} (hζ0 : ζ ≠ 0) (hζ : ζ < ∗16) :
    chiTest p k (kappa (3 ^ k) + ζ) ^ 2 ^ 3 ^ (k - 1) =
      chiTest p k (kappa (3 ^ k) + ∗2 * (ζ ^ 2 ^ 3 ^ (k - 1))⁻¹) := by
  have hκ0 : (kappa (3 ^ k) : Nimber.{0}) ≠ 0 := by
    have := omega_le_kappa_odd Nat.prime_three (by norm_num) (show k ≠ 0 by omega)
    intro h; rw [h] at this; exact absurd this (by simp)
  have hκE := kappa_pow_frob hk
  set κ : Nimber.{0} := kappa (3 ^ k) with hκdef
  set E := 2 ^ 3 ^ (k - 1)
  have hζ'0 : ζ ^ E ≠ 0 := pow_ne_zero _ hζ0
  have hζ'lt : ζ ^ E < ∗16 := isField_sixteen.toIsRing.pow_lt hζ
  have hsplit : (κ + ζ) ^ E = κ⁻¹ * ζ ^ E * (κ + ∗2 * (ζ ^ E)⁻¹) := by
    rw [pow_two_pow_add, hκE]
    field_simp
    ring
  rw [chiTest, ← pow_mul, mul_comm, pow_mul, ← chiTest, hsplit, chiTest_mul, chiTest_mul,
    chiTest_of_lt_sixteen hp hp2 hk hf hζ'0 hζ'lt, mul_one]
  have hinv : chiTest p k κ⁻¹ = 1 := by
    rw [chiTest, inv_pow, ← chiTest, chiTest_kappa hp hp2 hk hf, inv_one]
  rw [hinv, one_mul]

omit hp hp2 hk hf in
theorem chiTest_pow_comm (x : Nimber.{0}) (n : ℕ) :
    chiTest p k x ^ n = chiTest p k (x ^ n) := by
  rw [chiTest, chiTest, ← pow_mul, ← pow_mul, mul_comm]

omit hp hp2 hk hf in
theorem four_pow_lt (e : ℕ) : (∗4 : Nimber.{0}) ^ e < ∗16 ∧ (∗4 : Nimber.{0}) ^ e ≠ 0 :=
  ⟨isField_sixteen.toIsRing.pow_lt (by rw [OrderIso.lt_iff_lt]; norm_num),
    pow_ne_zero _ (by simp)⟩

omit hp hp2 hk hf in
/-- `∗2 · (∗4^m)⁻¹ = ∗4^(5 + 14m)`. -/
theorem two_mul_inv_four_pow (m : ℕ) :
    ∗2 * ((∗4 : Nimber.{0}) ^ m)⁻¹ = (∗4 : Nimber.{0}) ^ (5 + 14 * m) := by
  rw [eq_comm, eq_mul_inv_iff_mul_eq₀ (four_pow_lt m).2, ← pow_add,
    show 5 + 14 * m + m = 5 + 15 * m by ring, pow_add, pow_mul, four_pow_five, four_pow_fifteen,
    one_pow, mul_one]

omit hp hp2 hk hf in
theorem two_pow_odd_mod_fifteen (m : ℕ) : 2 ^ (2 * m + 1) % 15 = 2 ∨ 2 ^ (2 * m + 1) % 15 = 8 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- `P(e)`: `κ + ∗4^e` passes the `p`-th power test. -/
def PT (p k e : ℕ) : Prop := chiTest p k (kappa (3 ^ k) + (∗4 : Nimber.{0}) ^ e) = 1

omit hp hp2 hk hf in
theorem PT_mod {e e' : ℕ} (h : e % 15 = e' % 15) : PT p k e ↔ PT p k e' := by
  rw [PT, PT, pow_eq_pow_mod e four_pow_fifteen, pow_eq_pow_mod e' four_pow_fifteen, h]

omit hp hp2 hf in
/-- The Frobenius `x ↦ x^(2^(2s))` fixes `κ` and sends `∗4` to `∗4^4`. -/
theorem PT_four_mul (e : ℕ) : PT p k e ↔ PT p k (4 * e) := by
  have hκN : (kappa (3 ^ k) : Nimber.{0}) ^ 2 ^ (2 * 3 ^ k) = kappa (3 ^ k) :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hk])
  have h4N : (∗4 : Nimber.{0}) ^ 2 ^ (2 * 3 ^ k) = (∗4 : Nimber.{0}) ^ 4 := by
    rw [four_pow_four_pow_odd (Odd.pow (by decide)), four_pow_four]
  apply eq_one_iff_of_pow_two_pow (n := 2 * 3 ^ k)
  rw [chiTest_pow_comm, pow_two_pow_add, hκN, ← pow_mul, mul_comm, pow_mul, h4N, ← pow_mul]

/-- The Frobenius `σ = x ↦ x^(2^(3^(k-1)))`: `P(e) ↔ P(5 + 13e)`. -/
theorem PT_pi (e : ℕ) : PT p k e ↔ PT p k (5 + 13 * e) := by
  set E := 2 ^ 3 ^ (k - 1) with hE
  have hfr := chiTest_frob hp hp2 hk hf (four_pow_lt e).2 (four_pow_lt e).1
  rw [← pow_mul, two_mul_inv_four_pow] at hfr
  have h1 : PT p k e ↔ PT p k (5 + 14 * (e * E)) := eq_one_iff_of_pow_two_pow hfr
  obtain ⟨m, hm⟩ : Odd (3 ^ (k - 1)) := Odd.pow (by decide)
  have hE15 := two_pow_odd_mod_fifteen m
  rw [← hm, ← hE] at hE15
  obtain ⟨q, r, hr, hEq⟩ : ∃ q r, (r = 2 ∨ r = 8) ∧ E = 15 * q + r :=
    ⟨E / 15, E % 15, hE15, (Nat.div_add_mod E 15).symm⟩
  have hexp : 5 + 14 * (e * E) = 15 * (14 * e * q) + (5 + 14 * r * e) := by rw [hEq]; ring
  rw [h1, hexp]
  rcases hr with rfl | rfl
  · exact PT_mod (by omega)
  · rw [PT_four_mul hk]
    exact PT_mod (by omega)

/-- All twelve `κ + ∗4^j` with `5 ∤ j` pass or fail the test together. -/
theorem PT_iff_PT_one {j : ℕ} (hj : ¬ 5 ∣ j) : PT p k j ↔ PT p k 1 := by
  have hπ := PT_pi hp hp2 hk hf
  have h4 := PT_four_mul (p := p) hk
  have q3 : PT p k 3 ↔ PT p k 1 := ((hπ 1).trans (PT_mod (by norm_num))).symm
  have q14 : PT p k 14 ↔ PT p k 1 := ((hπ 3).trans (PT_mod (by norm_num))).symm.trans q3
  have q7 : PT p k 7 ↔ PT p k 1 := ((hπ 14).trans (PT_mod (by norm_num))).symm.trans q14
  have q6 : PT p k 6 ↔ PT p k 1 := ((hπ 7).trans (PT_mod (by norm_num))).symm.trans q7
  have q8 : PT p k 8 ↔ PT p k 1 := ((hπ 6).trans (PT_mod (by norm_num))).symm.trans q6
  have q4 : PT p k 4 ↔ PT p k 1 := (h4 1).symm
  have q2 : PT p k 2 ↔ PT p k 1 := (h4 2).trans q8
  have q12 : PT p k 12 ↔ PT p k 1 := (h4 3).symm.trans q3
  have q9 : PT p k 9 ↔ PT p k 1 := ((h4 6).trans (PT_mod (by norm_num))).symm.trans q6
  have q13 : PT p k 13 ↔ PT p k 1 := ((h4 7).trans (PT_mod (by norm_num))).symm.trans q7
  have q11 : PT p k 11 ↔ PT p k 1 := ((h4 11).trans (PT_mod (by norm_num))).trans q14
  rw [PT_mod (e' := j % 15) (Nat.mod_mod j 15).symm]
  have hlt : j % 15 < 15 := Nat.mod_lt _ (by norm_num)
  interval_cases h : j % 15 <;> first | omega | exact Iff.rfl

theorem excess_eq_four_iff_chi {e : ℕ} (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 4 ↔ ¬ PT p k 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpd : p ∣ 2 ^ (2 * 3 ^ k) - 1 := by rw [dvd_two_pow_sub_one_iff, hf]
  have hs1 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hexp : (2 ^ (4 * 3 ^ k) - 1) / (2 ^ (2 * 3 ^ k) - 1) = 2 ^ (2 * 3 ^ k) + 1 := by
    have hpos : 0 < 2 ^ (2 * 3 ^ k) - 1 := by
      have := Nat.one_lt_two_pow (n := 2 * 3 ^ k) (by omega); omega
    rw [show 4 * 3 ^ k = 2 * (2 * 3 ^ k) by ring, two_pow_two_mul_sub_one,
      Nat.mul_div_cancel_left _ hpos]
  have hκN : (kappa (3 ^ k) : Nimber.{0}) ^ 2 ^ (2 * 3 ^ k) = kappa (3 ^ k) :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hk])
  have h4N : (∗4 : Nimber.{0}) ^ 2 ^ (2 * 3 ^ k) = ∗4 + 1 :=
    four_pow_four_pow_odd (Odd.pow (by decide))
  have hnorm : ((kappa (3 ^ k) : Nimber.{0}) + ∗4) ^ (2 ^ (2 * 3 ^ k) + 1) =
      (kappa (3 ^ k) : Nimber.{0}) ^ 2 + kappa (3 ^ k) + ∗2 := by
    rw [pow_succ, pow_two_pow_add, hκN, h4N]
    set κ : Nimber.{0} := kappa (3 ^ k)
    have : (κ + (∗4 + 1)) * (κ + ∗4) =
        κ ^ 2 + κ + ((∗4 : Nimber.{0}) ^ 2 + ∗4) + (κ * ∗4 + κ * ∗4) := by ring
    rw [this, four_sq, add_self, add_zero,
      show (∗4 : Nimber.{0}) + ∗2 + ∗4 = ∗2 + (∗4 + ∗4) by ring, add_self, add_zero]
  have key : ((kappa (3 ^ k) : Nimber.{0}) + ∗4) ^ ((2 ^ (4 * 3 ^ k) - 1) / p) =
      ((kappa (3 ^ k) : Nimber.{0}) ^ 2 + kappa (3 ^ k) + ∗2) ^ ((2 ^ (2 * 3 ^ k) - 1) / p) := by
    rw [pow_test_norm _ hp.pos (e := 2 * 3 ^ k) ⟨2, by ring⟩ hpd, hexp, hnorm]
  rw [excess_eq_four_iff hp hp2 hk hf he, PT, pow_one, chiTest, key]

/-- **Theorem F (all or nothing).** For `f(p) = 2·3^k` and any `j` with `5 ∤ j`, the excess is `4`
iff `κ_{3^k} + ∗4^j` is not a `p`-th power, i.e. fails the test in `GF(2^(4·3^k))`. -/
theorem excess_eq_four_iff_all {e j : ℕ} (hj : ¬ 5 ∣ j)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 4 ↔ chiTest p k (kappa (3 ^ k) + (∗4 : Nimber.{0}) ^ j) ≠ 1 := by
  rw [excess_eq_four_iff_chi hp hp2 hk hf he, ← PT_iff_PT_one hp hp2 hk hf hj, PT]

/-! ### Theorem G: a cyclotomic unit

`κ = κ_{3^k}` is a primitive `3^(k+1)`-th root of unity (`κ^(3^k) = ∗2` has order `3`), `∗4` a
primitive `15`-th one, so `ζ = κ·∗4⁻¹` has order `M = 5·3^(k+1)` (`orderOf_zeta`) and
`κ + ∗4 = ∗4·(1 + ζ)`. Hence the excess is `4` iff the cyclotomic unit `1 + ζ_M` is not a `p`-th
power (`excess_eq_four_iff_cyclotomic`). -/

omit hp hp2 hk hf in
theorem two_pow_three : (∗2 : Nimber.{0}) ^ 3 = 1 := by
  have h : (∗2 : Nimber.{0}) ^ 3 = (∗2 : Nimber.{0}) ^ 2 * ∗2 := by ring
  have h2 : ((∗2 : Nimber.{0}) + 1) * ∗2 = (∗2 : Nimber.{0}) ^ 2 + ∗2 := by ring
  rw [h, two_sq, h2, two_sq, add_right_comm, add_self, zero_add]

omit hp hp2 hf in
theorem kappa_pow_three_pow : (kappa (3 ^ k) : Nimber.{0}) ^ 3 ^ k = ∗2 := by
  rw [kappa_pow_self Nat.prime_three (by norm_num) hk, alpha_three]

omit hp hp2 hf in
theorem orderOf_kappa_three_pow : orderOf (kappa (3 ^ k) : Nimber.{0}) = 3 ^ (k + 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime_pow
  · rw [kappa_pow_three_pow hk]; simp
  · rw [pow_succ, pow_mul, kappa_pow_three_pow hk, two_pow_three]

/-- `ζ = κ / ∗4`. -/
noncomputable def zetaM (k : ℕ) : Nimber.{0} := kappa (3 ^ k) * (∗4)⁻¹

omit hp hp2 hk hf in
theorem four_ne_zero' : (∗4 : Nimber.{0}) ≠ 0 := by simp

omit hp hp2 hf in
theorem orderOf_zeta : orderOf (zetaM k) = 5 * 3 ^ (k + 1) := by
  have hκM : (kappa (3 ^ k) : Nimber.{0}) ^ (5 * 3 ^ (k + 1)) = 1 := by
    rw [mul_comm, pow_mul, ← orderOf_kappa_three_pow hk, pow_orderOf_eq_one, one_pow]
  have h4M : (∗4 : Nimber.{0}) ^ (5 * 3 ^ (k + 1)) = 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 5 * 3 ^ (j + 1 + 1) = 15 * 3 ^ (j + 1) by ring, pow_mul, four_pow_fifteen, one_pow]
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [zetaM, mul_pow, inv_pow, hκM, h4M, inv_one, mul_one]
  · intro r hr hrd
    have hr35 : r = 3 ∨ r = 5 := by
      rcases (Nat.Prime.dvd_mul hr).mp hrd with h | h
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h))
    rw [zetaM, mul_pow, inv_pow]
    rcases hr35 with rfl | rfl
    · -- `ζ^(5·3^k) = κ^(5·3^k) = ∗2^5 = ∗2^2 ≠ 1`
      rw [show 5 * 3 ^ (k + 1) / 3 = 3 ^ k * 5 by rw [pow_succ]; omega, pow_mul, pow_mul,
        kappa_pow_three_pow hk]
      have h4 : ((∗4 : Nimber.{0}) ^ 3 ^ k) ^ 5 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, four_pow_five]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ, pow_mul', two_pow_three, one_pow]
      rw [h4, inv_one, mul_one, show (5 : ℕ) = 3 + 2 by rfl, pow_add, two_pow_three, one_mul,
        two_sq]
      intro h
      have : (∗2 : Nimber.{0}) = 0 := by
        rw [← add_add_cancel (∗2 : Nimber.{0}) 1, h, add_self]
      simp at this
    · -- `ζ^(3^(k+1)) = ∗4^(-3^(k+1)) ≠ 1` since `5 ∤ 3^(k+1)`
      rw [show 5 * 3 ^ (k + 1) / 5 = 3 ^ (k + 1) by omega, ← orderOf_kappa_three_pow hk,
        pow_orderOf_eq_one, one_mul, orderOf_kappa_three_pow hk, inv_ne_one]
      intro h
      have hg : Nat.gcd (3 ^ (k + 1)) 15 = 3 := by
        rw [pow_succ, show 15 = 5 * 3 by rfl, Nat.gcd_mul_right,
          (Nat.Coprime.pow_left k ((Nat.coprime_primes Nat.prime_three Nat.prime_five).mpr
            (by norm_num))), one_mul]
      have h43' : (∗4 : Nimber.{0}) ^ 3 = 1 := by
        have := pow_gcd_eq_one.mpr ⟨h, four_pow_fifteen⟩; rwa [hg] at this
      have : (∗4 : Nimber.{0}) ^ 5 = (∗4 : Nimber.{0}) ^ 2 := by
        rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, h43', one_mul]
      rw [four_pow_five, four_sq] at this
      have h0 : (∗4 : Nimber.{0}) = 0 :=
        calc (∗4 : Nimber.{0}) = (∗4 + ∗2) + ∗2 := (add_add_cancel _ _).symm
          _ = ∗2 + ∗2 := by rw [← this]
          _ = 0 := add_self _
      exact four_ne_zero' h0

omit hp hp2 hk hf in
/-- `κ + ∗4 = ∗4 · (1 + ζ)`. -/
theorem kappa_add_four_eq : (kappa (3 ^ k) : Nimber.{0}) + ∗4 = ∗4 * (1 + zetaM k) := by
  rw [zetaM, mul_add, mul_one, mul_comm (kappa _), ← mul_assoc, mul_inv_cancel₀ four_ne_zero',
    one_mul, add_comm]

/-- **Theorem G.** For `f(p) = 2·3^k`, the excess is `4` iff the cyclotomic unit `1 + ζ`,
`ζ = κ_{3^k}/∗4` of order `5·3^(k+1)`, is not a `p`-th power in `GF(2^(4·3^k))`. -/
theorem excess_eq_four_iff_cyclotomic {e : ℕ}
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 4 ↔ chiTest p k (1 + zetaM k) ≠ 1 := by
  rw [excess_eq_four_iff_chi hp hp2 hk hf he, PT, pow_one, kappa_add_four_eq, chiTest_mul,
    chiTest_of_lt_sixteen hp hp2 hk hf four_ne_zero' (by rw [OrderIso.lt_iff_lt]; norm_num),
    one_mul]

end TheoremF

/-! ## Kummer norms and Theorem I

`kummer_norm`: if `κ^ℓ = c₀` generates a degree-`ℓ` step `GF(2^(Dℓ)) / GF(2^D)` and `c` lies in the
base, then `N(κ + c) = c^ℓ + c₀` (the minimal polynomial of `κ` is `X^ℓ - c₀`). With `ℓ = 3`,
`c = ∗4^e` and `κ = κ_{3^(n+1)}` this pushes the test of `κ_{3^b} + ∗4` down to every level
`j ≤ b`, for every prime `p ∣ 2^(4·3^j) - 1` (`chi_descent`). Together with the Theorem F relations,
which hold for every such `p ≠ 3, 5` (`PT_iff_PT_one'`), one element `1 + ζ_(5·3^(b+1))` decides all
primes with `f(p) ∈ {2·3^j, 4·3^j}`, `1 ≤ j ≤ b` (**Theorem I**: `excess_eq_four_iff_top`,
`excess_eq_zero_iff_top`, `PT_iff_cyclotomic`). -/

theorem frob_inj {a b : Nimber.{0}} {m : ℕ} (h : a ^ 2 ^ m = b ^ 2 ^ m) : a = b := by
  have h0 : (a + b) ^ 2 ^ m = 0 := by rw [pow_two_pow_add, h, add_self]
  have h1 : a + b = 0 := pow_eq_zero_iff (by positivity) |>.mp h0
  calc a = (a + b) + b := (add_add_cancel a b).symm
    _ = b := by rw [h1, zero_add]

theorem pow_two_pow_mul_fixed {c : Nimber.{0}} {D : ℕ} (hc : c ^ 2 ^ D = c) (j : ℕ) :
    c ^ 2 ^ (D * j) = c := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hc]

/-- **Kummer norm.** If `κ^ℓ = c₀ ≠ 0` with `c₀`, `c ∈ GF(2^D)`, `d(κ) ∣ Dℓ` and `d(κ) ∤ D`, then
the norm `GF(2^(Dℓ)) → GF(2^D)` of `κ + c` is `c^ℓ + c₀`. -/
theorem kummer_norm {κ c₀ c : Nimber.{0}} {ℓ D : ℕ} (hℓ : ℓ.Prime) (hD : 0 < D)
    (hκc : κ ^ ℓ = c₀) (hc0 : c₀ ≠ 0) (hc0D : c₀ ^ 2 ^ D = c₀) (hc : c ^ 2 ^ D = c)
    (hd1 : deg κ ∣ D * ℓ) (hd2 : ¬ deg κ ∣ D) :
    (κ + c) ^ ((2 ^ (D * ℓ) - 1) / (2 ^ D - 1)) = c ^ ℓ + c₀ := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hκ0 : κ ≠ 0 := by
    rintro rfl; rw [zero_pow hℓ.ne_zero] at hκc; exact hc0 hκc.symm
  rw [norm_eq_prod_pow _ hD]
  simp only [pow_two_pow_add, pow_two_pow_mul_fixed hc]
  have hcj := pow_two_pow_mul_fixed hc0D
  have hconjℓ : ∀ j, (κ ^ 2 ^ (D * j)) ^ ℓ = c₀ := fun j => by
    rw [← pow_mul, mul_comm, pow_mul, hκc, hcj]
  set ζ := κ ^ 2 ^ D * κ⁻¹ with hζ
  have hζℓ : ζ ^ ℓ = 1 := by
    have := hconjℓ 1
    rw [mul_one] at this
    rw [hζ, mul_pow, inv_pow, this, hκc, mul_inv_cancel₀ hc0]
  have hζ1 : ζ ≠ 1 := by
    intro h
    rw [hζ, mul_inv_eq_one₀ hκ0, pow_two_pow_eq_self_iff] at h
    exact hd2 h
  have hprim : IsPrimitiveRoot ζ ℓ := by
    have := IsPrimitiveRoot.orderOf ζ
    rwa [orderOf_eq_prime hζℓ hζ1] at this
  have hP : ∏ i ∈ Finset.range ℓ, (ζ ^ i * κ + c) = c ^ ℓ + c₀ := by
    have h := X_pow_sub_C_eq_prod hprim hℓ.pos hκc
    have h1 := congrArg (Polynomial.eval c) h
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at h1
    simp only [CharTwo.sub_eq_add] at h1
    rw [h1]
    exact Finset.prod_congr rfl (fun i _ => add_comm _ _)
  rw [← hP]
  have hfinj : Set.InjOn (fun j => κ ^ 2 ^ (D * j)) (Finset.range ℓ) := by
    have aux : ∀ i j, i < j → j < ℓ → κ ^ 2 ^ (D * i) = κ ^ 2 ^ (D * j) → False := by
      intro i j hij hj h
      have h' : (κ ^ 2 ^ (D * (j - i))) ^ 2 ^ (D * i) = κ ^ 2 ^ (D * i) := by
        rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hij.le]
        exact h.symm
      have hfix := frob_inj h'
      rw [pow_two_pow_eq_self_iff] at hfix
      have hcop : Nat.Coprime (j - i) ℓ := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ]
        intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      have := Nat.dvd_gcd hfix hd1
      rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hcop, mul_one] at this
      exact hd2 this
    intro i hi j hj h
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact aux i j hlt hj' h
    · exact aux j i hlt hi' h.symm
  have hginj : Set.InjOn (fun i => ζ ^ i * κ) (Finset.range ℓ) := by
    intro i hi j hj hij
    exact hprim.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (mul_right_cancel₀ hκ0 hij)
  have hsub : (Finset.range ℓ).image (fun j => κ ^ 2 ^ (D * j)) ⊆
      (Finset.range ℓ).image (fun i => ζ ^ i * κ) := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hyℓ : (κ ^ 2 ^ (D * j) * κ⁻¹) ^ ℓ = 1 := by
      rw [mul_pow, inv_pow, hconjℓ, hκc, mul_inv_cancel₀ hc0]
    obtain ⟨i, hi, hζi⟩ := hprim.eq_pow_of_pow_eq_one hyℓ
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    rw [hζi, mul_assoc, inv_mul_cancel₀ hκ0, mul_one]
  have heq : (Finset.range ℓ).image (fun j => κ ^ 2 ^ (D * j)) =
      (Finset.range ℓ).image (fun i => ζ ^ i * κ) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hfinj, Finset.card_image_of_injOn hginj]
  have h1 := Finset.prod_image (f := fun y => y + c) hfinj
  have h2 := Finset.prod_image (f := fun y => y + c) hginj
  rw [← h1, heq, h2]

/-- One level of the `3`-adic tower over `GF(16)`: `N(κ_{3^(n+1)} + ∗4^e) = κ_{3^n} + ∗4^(3e)`. -/
theorem kappa_four_level_norm {n : ℕ} (hn : 1 ≤ n) (e : ℕ) :
    ((kappa (3 ^ (n + 1)) : Nimber.{0}) + (∗4 : Nimber.{0}) ^ e) ^
      ((2 ^ (4 * 3 ^ (n + 1)) - 1) / (2 ^ (4 * 3 ^ n) - 1)) = kappa (3 ^ n) + (∗4 : Nimber.{0}) ^ (3 * e) := by
  have hD : 0 < 4 * 3 ^ n := by positivity
  have h16 : ∀ y : Nimber.{0}, y < ∗16 → y ^ 2 ^ (4 * 3 ^ n) = y := fun y hy => by
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num]; exact pow_sixteen_pow_of_lt hy _
  have hd1 : deg (kappa (3 ^ (n + 1)) : Nimber.{0}) ∣ 4 * 3 ^ n * 3 := by
    rw [deg_kappa_three_pow (by omega)]; exact ⟨2, by ring⟩
  have hd2 : ¬ deg (kappa (3 ^ (n + 1)) : Nimber.{0}) ∣ 4 * 3 ^ n := by
    rw [deg_kappa_three_pow (by omega)]
    intro h
    have h' : 2 * 3 ^ n * 3 ∣ 2 * 3 ^ n * 2 := by
      rw [show 2 * 3 ^ n * 3 = 2 * 3 ^ (n + 1) by ring, show 2 * 3 ^ n * 2 = 4 * 3 ^ n by ring]
      exact h
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity) h'
    omega
  have hc0D : (kappa (3 ^ n) : Nimber.{0}) ^ 2 ^ (4 * 3 ^ n) = kappa (3 ^ n) :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hn]; exact ⟨2, by ring⟩)
  have h := kummer_norm Nat.prime_three hD (kappa_pow_prime Nat.prime_three (by norm_num) hn)
    (kappa_ne_zero_odd Nat.prime_three (by norm_num) hn) hc0D (h16 _ (four_pow_lt e).1) hd1 hd2
  rw [show 4 * 3 ^ n * 3 = 4 * 3 ^ (n + 1) by ring] at h
  rw [h, ← pow_mul, mul_comm e 3, add_comm]

/-- **Descent.** For `1 ≤ j ≤ b` and `p ∣ 2^(4·3^j) - 1`, the test of `κ_{3^b} + ∗4^e` in
`GF(2^(4·3^b))` equals that of `κ_{3^j} + ∗4^(e·3^(b-j))` in `GF(2^(4·3^j))`. -/
theorem chi_descent {p j b : ℕ} (hp : 0 < p) (hj : 1 ≤ j) (hjb : j ≤ b)
    (hpj : p ∣ 2 ^ (4 * 3 ^ j) - 1) (e : ℕ) :
    chiTest p b (kappa (3 ^ b) + (∗4 : Nimber.{0}) ^ e) = chiTest p j (kappa (3 ^ j) + (∗4 : Nimber.{0}) ^ (e * 3 ^ (b - j))) := by
  induction b, hjb using Nat.le_induction generalizing e with
  | base => simp
  | succ b hjb ih =>
    have hpb : p ∣ 2 ^ (4 * 3 ^ b) - 1 :=
      hpj.trans (two_pow_sub_one_dvd (Nat.mul_dvd_mul_left 4 (Nat.pow_dvd_pow 3 hjb)))
    rw [chiTest, pow_test_norm _ hp (e := 4 * 3 ^ b) ⟨3, by ring⟩ hpb,
      kappa_four_level_norm (by omega) e, ← chiTest, ih (3 * e)]
    congr 3
    rw [show b + 1 - j = (b - j) + 1 by omega, pow_succ]
    ring

section TheoremI

variable {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hk : 1 ≤ k)
  (hpD : p ∣ 2 ^ (4 * 3 ^ k) - 1)
include hp hp3 hp5 hk hpD

omit hk in
theorem chiTest_of_lt_sixteen' {y : Nimber.{0}} (hy0 : y ≠ 0) (hy : y < ∗16) :
    chiTest p k y = 1 := by
  have hcop : Nat.Coprime 15 p := by
    rw [show 15 = 3 * 5 by norm_num]
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
    · exact (Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3)
    · exact (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp5)
  obtain ⟨c, hc⟩ : 15 ∣ (2 ^ (4 * 3 ^ k) - 1) / p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [Nat.mul_div_cancel' hpD]
    have := two_pow_sub_one_dvd (e := 4) (D := 4 * 3 ^ k) (dvd_mul_right 4 _)
    simpa using this
  rw [chiTest, hc, pow_mul, pow_fifteen_of_lt hy0 hy, one_pow]

omit hp5 in
/-- `κ_{3^k}` has order `3^(k+1)`, prime to `p`, so it passes the test. -/
theorem chiTest_kappa' : chiTest p k (kappa (3 ^ k)) = 1 := by
  have hκ := orderOf_kappa_three_pow hk
  have hκ0 : (kappa (3 ^ k) : Nimber.{0}) ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hk
  have hκN : (kappa (3 ^ k) : Nimber.{0}) ^ 2 ^ (4 * 3 ^ k) = kappa (3 ^ k) :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hk]; exact ⟨2, by ring⟩)
  have h1 := pow_two_pow_sub_one_eq_one hκ0 hκN
  have hdvd : 3 ^ (k + 1) ∣ 2 ^ (4 * 3 ^ k) - 1 := hκ ▸ orderOf_dvd_of_pow_eq_one h1
  have hcop : Nat.Coprime (3 ^ (k + 1)) p :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3))
  obtain ⟨c, hc⟩ : 3 ^ (k + 1) ∣ (2 ^ (4 * 3 ^ k) - 1) / p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rwa [Nat.mul_div_cancel' hpD]
  rw [chiTest, hc, pow_mul, ← hκ, pow_orderOf_eq_one, one_pow]

theorem chiTest_frob' {ζ : Nimber.{0}} (hζ0 : ζ ≠ 0) (hζ : ζ < ∗16) :
    chiTest p k (kappa (3 ^ k) + ζ) ^ 2 ^ 3 ^ (k - 1) =
      chiTest p k (kappa (3 ^ k) + ∗2 * (ζ ^ 2 ^ 3 ^ (k - 1))⁻¹) := by
  have hκ0 : (kappa (3 ^ k) : Nimber.{0}) ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hk
  have hκE := kappa_pow_frob hk
  set κ : Nimber.{0} := kappa (3 ^ k) with hκdef
  set E := 2 ^ 3 ^ (k - 1)
  have hζ'0 : ζ ^ E ≠ 0 := pow_ne_zero _ hζ0
  have hζ'lt : ζ ^ E < ∗16 := isField_sixteen.toIsRing.pow_lt hζ
  have hsplit : (κ + ζ) ^ E = κ⁻¹ * ζ ^ E * (κ + ∗2 * (ζ ^ E)⁻¹) := by
    rw [pow_two_pow_add, hκE]
    field_simp
    ring
  rw [chiTest, ← pow_mul, mul_comm, pow_mul, ← chiTest, hsplit, chiTest_mul, chiTest_mul,
    chiTest_of_lt_sixteen' hp hp3 hp5 hpD hζ'0 hζ'lt, mul_one]
  have hinv : chiTest p k κ⁻¹ = 1 := by
    rw [chiTest, inv_pow, ← chiTest, chiTest_kappa' hp hp3 hk hpD, inv_one]
  rw [hinv, one_mul]

theorem PT_pi' (e : ℕ) : PT p k e ↔ PT p k (5 + 13 * e) := by
  set E := 2 ^ 3 ^ (k - 1) with hE
  have hfr := chiTest_frob' hp hp3 hp5 hk hpD (four_pow_lt e).2 (four_pow_lt e).1
  rw [← pow_mul, two_mul_inv_four_pow] at hfr
  have h1 : PT p k e ↔ PT p k (5 + 14 * (e * E)) := eq_one_iff_of_pow_two_pow hfr
  obtain ⟨m, hm⟩ : Odd (3 ^ (k - 1)) := Odd.pow (by decide)
  have hE15 := two_pow_odd_mod_fifteen m
  rw [← hm, ← hE] at hE15
  obtain ⟨q, r, hr, hEq⟩ : ∃ q r, (r = 2 ∨ r = 8) ∧ E = 15 * q + r :=
    ⟨E / 15, E % 15, hE15, (Nat.div_add_mod E 15).symm⟩
  have hexp : 5 + 14 * (e * E) = 15 * (14 * e * q) + (5 + 14 * r * e) := by rw [hEq]; ring
  rw [h1, hexp]
  rcases hr with rfl | rfl
  · exact PT_mod (by omega)
  · rw [PT_four_mul hk]
    exact PT_mod (by omega)

/-- Theorem F's all-or-nothing, for every prime `p ≠ 3, 5` dividing `2^(4·3^k) - 1`. -/
theorem PT_iff_PT_one' {j : ℕ} (hj : ¬ 5 ∣ j) : PT p k j ↔ PT p k 1 := by
  have hπ := PT_pi' hp hp3 hp5 hk hpD
  have h4 := PT_four_mul (p := p) hk
  have q3 : PT p k 3 ↔ PT p k 1 := ((hπ 1).trans (PT_mod (by norm_num))).symm
  have q14 : PT p k 14 ↔ PT p k 1 := ((hπ 3).trans (PT_mod (by norm_num))).symm.trans q3
  have q7 : PT p k 7 ↔ PT p k 1 := ((hπ 14).trans (PT_mod (by norm_num))).symm.trans q14
  have q6 : PT p k 6 ↔ PT p k 1 := ((hπ 7).trans (PT_mod (by norm_num))).symm.trans q7
  have q8 : PT p k 8 ↔ PT p k 1 := ((hπ 6).trans (PT_mod (by norm_num))).symm.trans q6
  have q4 : PT p k 4 ↔ PT p k 1 := (h4 1).symm
  have q2 : PT p k 2 ↔ PT p k 1 := (h4 2).trans q8
  have q12 : PT p k 12 ↔ PT p k 1 := (h4 3).symm.trans q3
  have q9 : PT p k 9 ↔ PT p k 1 := ((h4 6).trans (PT_mod (by norm_num))).symm.trans q6
  have q13 : PT p k 13 ↔ PT p k 1 := ((h4 7).trans (PT_mod (by norm_num))).symm.trans q7
  have q11 : PT p k 11 ↔ PT p k 1 := ((h4 11).trans (PT_mod (by norm_num))).trans q14
  rw [PT_mod (e' := j % 15) (Nat.mod_mod j 15).symm]
  have hlt : j % 15 < 15 := Nat.mod_lt _ (by norm_num)
  interval_cases h : j % 15 <;> first | omega | exact Iff.rfl

/-- The test at any higher level `b ≥ k` agrees with the test at level `k`. -/
theorem PT_level {b : ℕ} (hkb : k ≤ b) : PT p b 1 ↔ PT p k 1 := by
  have h := chi_descent hp.pos hk hkb hpD 1
  rw [one_mul] at h
  rw [PT, h, ← PT]
  refine PT_iff_PT_one' hp hp3 hp5 hk hpD ?_
  intro h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_three).mp
    (Nat.prime_five.dvd_of_dvd_pow h)
  omega

omit hk in
/-- The level-`k` test in cyclotomic form: `κ + ∗4 = ∗4·(1 + ζ)`. -/
theorem PT_iff_cyclotomic : PT p k 1 ↔ chiTest p k (1 + zetaM k) = 1 := by
  rw [PT, pow_one, kappa_add_four_eq, chiTest_mul,
    chiTest_of_lt_sixteen' hp hp3 hp5 hpD four_ne_zero' (by rw [OrderIso.lt_iff_lt]; norm_num),
    one_mul]

end TheoremI

theorem ne_three_five_of_ordTwo {p f : ℕ} (hp : p.Prime) (hf : 6 ≤ ordTwo p) (hf' : ordTwo p = f) :
    p ≠ 3 ∧ p ≠ 5 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro rfl
    have h : ordTwo 3 ∣ 2 := by rw [← dvd_two_pow_sub_one_iff]; norm_num
    have := Nat.le_of_dvd (by norm_num) h
    omega
  · rintro rfl
    have h : ordTwo 5 ∣ 4 := by rw [← dvd_two_pow_sub_one_iff]; norm_num
    have := Nat.le_of_dvd (by norm_num) h
    omega

theorem kappaSet_four_mul_three_pow {k : ℕ} (hk : 1 ≤ k) :
    kappaSet degKappaH (4 * 3 ^ k) = [4, 3 ^ k] := by
  have hk0 : k ≠ 0 := by omega
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hmax : maxPowMinPrimeDiv (4 * 3 ^ k) = 4 := by
    have hmin : (4 * 3 ^ k).minFac = 2 :=
      Nat.minFac_eq_two_iff _ |>.mpr ⟨2 * 3 ^ k, by ring⟩
    rw [maxPowMinPrimeDiv, hmin, show 4 * 3 ^ k = 2 ^ 2 * 3 ^ k by ring,
      Nat.factorization_mul (by norm_num) (pow_ne_zero _ (by norm_num)),
      Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization,
      Nat.prime_three.factorization]
    simp
  have hdiv : 4 * 3 ^ k / 4 = 3 ^ k := by omega
  have hdeg : ¬ 4 ∣ degKappaH (3 ^ k) := by
    rw [degKappaH, kappaH_prime_pow (Nat.prime_three.isPrimePow.pow hk0),
      deg_kappa_odd Nat.prime_three (by norm_num) hk, deg_alpha_three]
    intro h
    obtain ⟨c, hc⟩ := h
    have : 2 ∣ 3 ^ k := ⟨c, by omega⟩
    exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
      (Nat.prime_two.dvd_of_dvd_pow this)) (by norm_num)
  rw [kappaSet, dite_eq_left ⟨by omega, by rw [hmax]; omega⟩]
  simp only [hmax, hdiv, if_neg hdeg]
  rw [kappaSet_prime_pow _ (Nat.prime_three.isPrimePow.pow hk0)]

theorem guess_of_four_mul_three_pow {p k : ℕ} (hk : 1 ≤ k) (hf : ordTwo p = 4 * 3 ^ k) :
    guess p = 0 := by
  unfold guess
  split_ifs with h4 h1
  · exfalso
    obtain ⟨-, -, j, hj⟩ := h4
    rw [hf, show 4 * 3 ^ k / 2 = 2 * 3 ^ k by omega] at hj
    have h2 : Even (2 * 3 ^ k) := even_two_mul _
    rw [hj] at h2
    exact (Nat.not_even_iff_odd.mpr (Odd.pow (by decide))) h2
  · exfalso
    obtain ⟨q, hQ, -⟩ := h1
    rw [hf, kappaSet_four_mul_three_pow hk] at hQ
    simp at hQ
  · rfl

/-- **The `f = 4·3^k` family.** Here `Q(f) = {4, 3^k}`, the guess is `0` and the candidate is
`κ_{3^k} + ∗4`, of degree dividing `f`; so the excess is `0` iff it fails the test in `GF(2^f)`. -/
theorem excess_eq_zero_iff_four_mul {p e k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hf : ordTwo p = 4 * 3 ^ k) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 0 ↔ ¬ PT p k 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : k ≠ 0 := by omega
  have hK : kappaH (ordTwo p) = kappa (3 ^ k) + ∗4 := by
    rw [kappaH_eq_sum (two_le_ordTwo hp2), hf, kappaSet_four_mul_three_pow hk]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, kappa_two_pow (by norm_num), add_comm]
    simp
  have hc : cand p (guess p) = kappa (3 ^ k) + ∗4 := by
    rw [guess_of_four_mul_three_pow hk hf, cand_eq hp hp2, hK]
    simp
  have hdvd : deg (cand p (guess p)) ∣ 4 * 3 ^ k := by
    rw [hc, ← pow_two_pow_eq_self_iff, pow_two_pow_add,
      (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hk]; exact ⟨2, by ring⟩),
      (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_four]; exact dvd_mul_right 4 _)]
  have hr : 4 * 3 ^ k = deg (cand p (guess p)) * (4 * 3 ^ k / deg (cand p (guess p))) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hp3 : p ≠ 3 := (ne_three_five_of_ordTwo hp (by
    have : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega) rfl).1
  have hpr : ¬ p ∣ 4 * 3 ^ k / deg (cand p (guess p)) := by
    intro h
    have h4s := h.trans (Nat.div_dvd_of_dvd hdvd)
    rcases (Nat.Prime.dvd_mul hp).mp h4s with h4 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4))
      exact hp2 this
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
  have hA := excess_eq_guess_iff hp hp2 he hr hpr (e' := 4 * 3 ^ k) (by rw [hf]) dvd_rfl
  have hpos : 0 < 2 ^ (4 * 3 ^ k) - 1 := by
    have := Nat.one_lt_two_pow (n := 4 * 3 ^ k) (by positivity); omega
  rw [hc, guess_of_four_mul_three_pow hk hf, Nat.div_self hpos, pow_one] at hA
  rw [hA, PT, pow_one, chiTest]

/-- **Theorem I (excess-4 side).** If `f(p) = 2·3^j` with `1 ≤ j ≤ b`, the excess is `4` iff
`κ_{3^b} + ∗4` (equivalently `1 + ζ_(5·3^(b+1))`) fails the `p`-th power test in `GF(2^(4·3^b))`. -/
theorem excess_eq_four_iff_top {p e j b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    (hjb : j ≤ b) (hf : ordTwo p = 2 * 3 ^ j) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 4 ↔ ¬ PT p b 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : 3 ≤ 3 ^ j := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  obtain ⟨hp3, hp5⟩ := ne_three_five_of_ordTwo hp (by omega) rfl
  have hpD : p ∣ 2 ^ (4 * 3 ^ j) - 1 := by
    rw [dvd_two_pow_sub_one_iff, hf]; exact ⟨2, by ring⟩
  rw [excess_eq_four_iff_chi hp hp2 hj hf he, PT_level hp hp3 hp5 hj hpD hjb]

/-- **Theorem I (excess-0 side).** If `f(p) = 4·3^j` with `1 ≤ j ≤ b`, the excess is `0` iff the
same element fails the `p`-th power test in `GF(2^(4·3^b))`. -/
theorem excess_eq_zero_iff_top {p e j b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    (hjb : j ≤ b) (hf : ordTwo p = 4 * 3 ^ j) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 0 ↔ ¬ PT p b 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : 3 ≤ 3 ^ j := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  obtain ⟨hp3, hp5⟩ := ne_three_five_of_ordTwo hp (by omega) rfl
  have hpD : p ∣ 2 ^ (4 * 3 ^ j) - 1 := by rw [dvd_two_pow_sub_one_iff, hf]
  rw [excess_eq_zero_iff_four_mul hp hp2 hj hf he, PT_level hp hp3 hp5 hj hpD hjb]

/-! ## The `ℓ = 3` tower in closed form, and the torus reduction behind Conjecture T₃

`ν_n = κ + κ⁻¹` (`nuH_three`), `σ(ν_n) = ∗2 κ⁻¹ + (∗2 + 1) κ` for `σ = x ↦ x^(2^(3^(n-1)))`
(`nuH_three_frob`), and for `f(p) = 3^n` the test of `ν_n` is the test of
`w_n = ν_n^(2^(3^(n-1)) - 1) = σ(ν_n)/ν_n` in the norm-one torus of order
`Φ = (2^(3^n) - 1)/(2^(3^(n-1)) - 1)` (`excess_eq_one_iff_torus3`). -/

theorem kappa_three_pow_frob_full {n : ℕ} (hn : 1 ≤ n) :
    (kappa (3 ^ n) : Nimber.{0}) ^ 2 ^ 3 ^ n = (kappa (3 ^ n))⁻¹ := by
  have hκ0 : (kappa (3 ^ n) : Nimber.{0}) ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hn
  obtain ⟨w, hw⟩ := two_pow_three_pow_add_one n
  apply eq_inv_of_mul_eq_one_left
  have h1 : (kappa (3 ^ n) : Nimber.{0}) ^ 3 ^ (n + 1) = 1 := by
    rw [← orderOf_kappa_three_pow hn]; exact pow_orderOf_eq_one _
  rw [← pow_succ, hw, pow_mul, h1, one_pow]

theorem nuH_three {n : ℕ} (hn : 1 ≤ n) :
    nuH 3 n = kappa (3 ^ n) + (kappa (3 ^ n) : Nimber.{0})⁻¹ := by
  have hκ0 : (kappa (3 ^ n) : Nimber.{0}) ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hn
  have hexp : (2 ^ (3 ^ n * deg (alpha 3)) - 1) / (2 ^ 3 ^ n - 1) = 2 ^ 3 ^ n + 1 := by
    have hpos : 0 < 2 ^ 3 ^ n - 1 := by
      have := Nat.one_lt_two_pow (n := 3 ^ n) (by positivity); omega
    rw [deg_alpha_three, mul_comm, two_pow_two_mul_sub_one, Nat.mul_div_cancel_left _ hpos]
  rw [nuH, hexp, pow_succ, pow_two_pow_add, one_pow, kappa_three_pow_frob_full hn]
  have h1 : (kappa (3 ^ n) : Nimber.{0})⁻¹ * kappa (3 ^ n) = 1 := inv_mul_cancel₀ hκ0
  linear_combination h1 + (add_self (1 : Nimber.{0}))

theorem two_inv : (∗2 : Nimber.{0})⁻¹ = ∗2 + 1 := by
  apply inv_eq_of_mul_eq_one_right
  have h : (∗2 : Nimber.{0}) * (∗2 + 1) = (∗2 : Nimber.{0}) ^ 2 + ∗2 := by ring
  rw [h, two_sq, add_right_comm, add_self, zero_add]

/-- `σ(ν_n) = ∗2 κ⁻¹ + (∗2 + 1) κ`, `σ = x ↦ x^(2^(3^(n-1)))`. -/
theorem nuH_three_frob {n : ℕ} (hn : 1 ≤ n) :
    nuH 3 n ^ 2 ^ 3 ^ (n - 1) =
      ∗2 * (kappa (3 ^ n) : Nimber.{0})⁻¹ + (∗2 + 1) * kappa (3 ^ n) := by
  rw [nuH_three hn, pow_two_pow_add, inv_pow, kappa_pow_frob hn, mul_inv, inv_inv, two_inv]

/-- **Torus reduction (ℓ = 3).** If `f(p) = 3^n`, the excess is `1` iff
`w_n = ν_n^(2^(3^(n-1)) - 1)` fails the `p`-th power test in the torus of order
`Φ = (2^(3^n) - 1)/(2^(3^(n-1)) - 1)`. -/
theorem excess_eq_one_iff_torus3 {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hf : ordTwo p = 3 ^ n) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 1 ↔ (nuH 3 n ^ (2 ^ 3 ^ (n - 1) - 1)) ^
      (((2 ^ 3 ^ n - 1) / (2 ^ 3 ^ (n - 1) - 1)) / p) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [excess_eq_one_iff_nuH Nat.prime_three (by norm_num) hp hp2 hn le_rfl hf he]
  obtain ⟨Φ, hΦ⟩ := two_pow_sub_one_dvd (e := 3 ^ (n - 1)) (D := 3 ^ n)
    (Nat.pow_dvd_pow 3 (by omega))
  have hA : 0 < 2 ^ 3 ^ (n - 1) - 1 := by
    have := Nat.one_lt_two_pow (n := 3 ^ (n - 1)) (by positivity); omega
  have hpN : p ∣ 2 ^ 3 ^ n - 1 := by rw [dvd_two_pow_sub_one_iff, hf]
  have hpA : ¬ p ∣ 2 ^ 3 ^ (n - 1) - 1 := by
    rw [dvd_two_pow_sub_one_iff, hf]
    intro h
    have := Nat.le_of_dvd (by positivity) h
    have : 3 ^ n ≤ 3 ^ (n - 1) := this
    have := Nat.pow_le_pow_iff_right (by norm_num : 1 < 3) |>.mp this
    omega
  have hpΦ : p ∣ Φ := by
    rw [hΦ] at hpN
    exact ((Nat.Prime.dvd_mul hp).mp hpN).resolve_left hpA
  rw [hΦ, Nat.mul_div_cancel_left _ hA, Nat.mul_div_assoc _ hpΦ, pow_mul]




/-! ## Theorem A in torus form (the reduction behind Conjecture U)

`p` divides `Φ_f(2)`, so the test of the norm `ν_f` is the test of its projection
`w_f = ν_f^((2^f - 1)/Φ_f(2))` to the torus of order `Φ_f(2)`. -/

/-- `Φ_f(2)`, as a natural number. -/
noncomputable def phiTwo (f : ℕ) : ℕ := ((Polynomial.cyclotomic f ℤ).eval 2).natAbs

theorem dvd_phiTwo {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p ∣ phiTwo (ordTwo p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hf0 : 0 < ordTwo p := ordTwo_pos hp2
  have hfp : ¬ p ∣ ordTwo p := fun h => by
    have h1 := Nat.le_of_dvd hf0 h
    have h2 := Nat.le_of_dvd (by have := hp.two_le; omega) (ordTwo_dvd_sub_one (p := p) hp2)
    omega
  have : NeZero (ordTwo p : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have hprim : IsPrimitiveRoot (2 : ZMod p) (ordTwo p) := IsPrimitiveRoot.orderOf 2
  have hroot := (Polynomial.isRoot_cyclotomic_iff (R := ZMod p)).mpr hprim
  rw [phiTwo, ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot, Polynomial.eval_map] at hroot
  have h2 : ((2 : ℤ) : ZMod p) = 2 := by norm_num
  have key : (Int.castRingHom (ZMod p)) ((Polynomial.cyclotomic (ordTwo p) ℤ).eval 2) = 0 := by
    rw [← Polynomial.eval₂_hom, ← hroot]; simp
  simpa using key

theorem phiTwo_dvd (f : ℕ) : phiTwo f ∣ 2 ^ f - 1 := by
  have h := Polynomial.eval_dvd (x := (2 : ℤ)) (Polynomial.cyclotomic.dvd_X_pow_sub_one f ℤ)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h
  have h' := Int.natAbs_dvd_natAbs.mpr h
  have : ((2 : ℤ) ^ f - 1).natAbs = 2 ^ f - 1 := by
    rw [show (2 : ℤ) ^ f - 1 = ((2 ^ f - 1 : ℕ) : ℤ) by
      push_cast [Nat.one_le_two_pow]; ring, Int.natAbs_natCast]
  rwa [this] at h'

/-- **Theorem A, torus form.** The test of the norm is the test of its projection to the torus
of order `Φ_f(2)`. -/
theorem excess_eq_guess_iff_torus {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p))) :
    e = guess p ↔
      ((cand p (guess p) ^ ((2 ^ deg (cand p (guess p)) - 1) / (2 ^ ordTwo p - 1))) ^
        ((2 ^ ordTwo p - 1) / phiTwo (ordTwo p))) ^ (phiTwo (ordTwo p) / p) ≠ 1 := by
  have key : (2 ^ ordTwo p - 1) / phiTwo (ordTwo p) * (phiTwo (ordTwo p) / p) =
      (2 ^ ordTwo p - 1) / p := by
    obtain ⟨a, ha⟩ := phiTwo_dvd (ordTwo p)
    obtain ⟨b, hb⟩ := dvd_phiTwo hp hp2
    have hp0 := hp.pos
    have hΦ0 : 0 < phiTwo (ordTwo p) := by
      rcases Nat.eq_zero_or_pos (phiTwo (ordTwo p)) with h | h
      · have h1 : 1 ≤ 2 ^ ordTwo p - 1 := by
          have := Nat.one_lt_two_pow (ordTwo_pos (p := p) (hp := ⟨hp⟩) hp2).ne'; omega
        rw [ha, h, zero_mul] at h1; omega
      · exact h
    rw [ha, Nat.mul_div_cancel_left _ hΦ0, hb, Nat.mul_div_cancel_left _ hp0, mul_assoc,
      Nat.mul_div_cancel_left _ hp0, mul_comm]
  rw [excess_eq_guess_iff_norm hp hp2 he hfd, ← pow_mul (cand p (guess p) ^ _), key]

/-! ## An upper bound for the excess, from Katz's character-sum estimate

The naturals below `q = 2^(2^k)` are the subfield `GF(q)`. If the excess is at least `m + q`
(with `q ∣ h + m`, `h` the finite tail of `κ_f`), then the `q` candidates `β + x`, `x ∈ GF(q)`,
`β = cand p m`, are all `p`-th powers, so a character `χ` of order `p` of `GF(2^D)`,
`D = d(β)`, is `1` on all of them and `|Σ_x χ(β + x)| = q`. Katz's bound
`|Σ_{x ∈ GF(q)} χ(β + x)| ≤ (n - 1)√q`, `n = [GF(2^D) : GF(q)] = D / 2^k`, then forces
`√q ≤ n - 1`. Katz's theorem is not in Mathlib; `KatzBound` states its instance for the
nimber model of `GF(q) ⊆ GF(2^D)` and is taken as a hypothesis. -/

open Classical in
/-- A character of `fixField D`, extended by `0` to all nimbers. -/
noncomputable def chiN {D : ℕ} (χ : MulChar (fixField D) ℂ) (y : Nimber.{0}) : ℂ :=
  if h : y ∈ fixField D then χ ⟨y, h⟩ else 0

/-- **Katz's estimate** (N. M. Katz, *An estimate for character sums*, J. AMS 2 (1989)) for
`GF(2^(2^k)) ⊆ GF(2^D) = fixField D` with `D = lcm(d(α), 2^k)`, so `α` generates `GF(2^D)` over
`GF(2^(2^k))`, of degree `D / 2^k`: for a nontrivial multiplicative character `χ`,
`|Σ_{x < 2^(2^k)} χ(α + x)| ≤ (D/2^k - 1) √(2^(2^k))`. -/
def KatzBound : Prop :=
  ∀ (D k : ℕ) (α : Nimber.{0}) (χ : MulChar (fixField D) ℂ), 0 < D → χ ≠ 1 →
    D = Nat.lcm (deg α) (2 ^ k) →
    ‖∑ x ∈ Finset.range (2 ^ 2 ^ k), chiN χ (α + ∗((x : ℕ) : Ordinal))‖ ≤
      (((D / 2 ^ k : ℕ) : ℝ) - 1) * Real.sqrt (2 ^ 2 ^ k)

theorem nat_xor_eq_add {a x i : ℕ} (ha : 2 ^ i ∣ a) (hx : x < 2 ^ i) : a ^^^ x = a + x := by
  obtain ⟨c, rfl⟩ := ha
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add c hx,
    show 2 ^ i * c = 2 ^ i * c + 0 by rfl, Nat.testBit_two_pow_mul_add c (Nat.two_pow_pos i)]
  split_ifs with hj
  · simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
      (not_lt.mp hj)))]
    simp

/-- In a finite field, a character with `χ^p = 1` is `1` on every `y` with `y^((#F-1)/p) = 1`
(such `y` are `p`-th powers, the unit group being cyclic). -/
theorem mulChar_eq_one_of_pow_test {F : Type*} [Field F] [Fintype F] {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ Fintype.card F - 1) (χ : MulChar F ℂ) (hχ : χ ^ p = 1) {y : F} (hy0 : y ≠ 0)
    (hy : y ^ ((Fintype.card F - 1) / p) = 1) : χ y = 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_powers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨a, ha⟩ := Submonoid.mem_powers_iff _ _ |>.mp (hg (Units.mk0 y hy0))
  obtain ⟨M, hM⟩ := hpN
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · have : 1 < Fintype.card F := Fintype.one_lt_card
      rw [h, mul_zero] at hM; omega
    · exact h
  have hu : (g ^ a) ^ M = 1 := by
    rw [ha]; ext; simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [hM, Nat.mul_div_cancel_left _ hp.pos] at hy; exact hy
  have hdvd : p * M ∣ a * M := by
    rw [← hM, ← hord, ← pow_mul] at *; exact orderOf_dvd_of_pow_eq_one hu
  obtain ⟨b, rfl⟩ : p ∣ a := (Nat.mul_dvd_mul_iff_right hM0).mp hdvd
  have hyb : y = ((g ^ b : Fˣ) : F) ^ p := by
    have := congrArg Units.val ha
    simp only [Units.val_mk0] at this
    rw [← this, pow_mul, ← pow_mul, mul_comm, pow_mul]; simp
  rw [hyb, map_pow, ← MulChar.pow_apply_coe, hχ, MulChar.one_apply_coe]

/-- **Upper bound for the excess, assuming Katz's estimate.** If `q = 2^(2^k)` divides
`h + m` (`h` the finite tail of `κ_f`, so the candidates `m, …, m + q - 1` form a coset of
`GF(q)`), `f` divides `D = lcm(d(cand p m), 2^k)`, and `D/2^k - 1 < √q`, then the excess is
`< m + q`. With `m = 0` when `q ∣ h`, this is `e < q`. -/
theorem excess_lt_of_katz (hK : KatzBound) {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) {k m : ℕ}
    (hq : 2 ^ 2 ^ k ∣ headFin (kappaSet degKappaH (ordTwo p)) + m)
    (hfD : ordTwo p ∣ Nat.lcm (deg (cand p m)) (2 ^ k))
    (hsmall : (((Nat.lcm (deg (cand p m)) (2 ^ k) / 2 ^ k : ℕ) : ℝ) - 1) < Real.sqrt (2 ^ 2 ^ k)) :
    e < m + 2 ^ 2 ^ k := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set β := cand p m with hβ
  set D := Nat.lcm (deg β) (2 ^ k) with hD
  set q := 2 ^ 2 ^ k with hqdef
  have hβ0 : deg β ≠ 0 := deg_ne_zero_of_lt_kappa hp (cand_lt_kappa hp hp2 m)
  have hD0 : D ≠ 0 := Nat.lcm_ne_zero hβ0 (by positivity)
  have hkD : 2 ^ k ∣ D := Nat.dvd_lcm_right _ _
  have hβD : deg β ∣ D := Nat.dvd_lcm_left _ _
  by_contra hlt
  push_neg at hlt
  -- the candidates `m + x` are `β + ∗x`
  have hcand : ∀ x < q, cand p (m + x) = β + ∗((x : ℕ) : Ordinal) := by
    intro x hx
    simp only [hβ, cand]
    rw [add_assoc, Nimber.add_nat, ← add_assoc, nat_xor_eq_add hq hx]
  -- `∗x ∈ GF(q)`
  have hxq : ∀ x < q, deg (∗((x : ℕ) : Ordinal) : Nimber.{0}) ∣ 2 ^ k := by
    intro x hx
    rw [← mem_fixField_iff_deg_dvd, mem_fixField]
    have hF := isField_two_two_pow.{0} k
    have := pow_eq_self_of_isField hF (y := ∗((x : ℕ) : Ordinal))
      (by rw [OrderIso.lt_iff_lt]; exact_mod_cast hx)
    simpa using this
  have hpD : p ∣ 2 ^ D - 1 := (dvd_two_pow_sub_one_iff _).mpr hfD
  -- each `β + ∗x` passes the test in `GF(2^D)`
  have htest : ∀ x < q, (β + ∗((x : ℕ) : Ordinal)) ^ ((2 ^ D - 1) / p) = 1 := by
    intro x hx
    set y := β + ∗((x : ℕ) : Ordinal) with hy
    have hyc : cand p (m + x) = y := hcand x hx
    have hpow : ∃ γ < kappa p, γ ^ p = y := by
      by_contra hn
      have := (isPthPower_cand_iff hp hp2 he (k := m + x) (by omega)).mp (hyc ▸ hn)
      omega
    have hy0 : y ≠ 0 := hyc ▸ cand_ne_zero hp hp2 _
    have hylt : y < kappa p := hyc ▸ cand_lt_kappa hp hp2 _
    have hdy : deg y ∣ D := by
      rw [← mem_fixField_iff_deg_dvd]
      exact add_mem ((mem_fixField_iff_deg_dvd).mpr hβD)
        ((mem_fixField_iff_deg_dvd).mpr ((hxq x hx).trans hkD))
    obtain ⟨r, hr⟩ := hdy
    have hβL : deg β ∣ Nat.lcm (deg y) (2 ^ k) := by
      rw [← mem_fixField_iff_deg_dvd]
      have : β = y + ∗((x : ℕ) : Ordinal) := by rw [hy, add_assoc, add_self, add_zero]
      rw [this]
      exact add_mem ((mem_fixField_iff_deg_dvd).mpr (Nat.dvd_lcm_left _ _))
        ((mem_fixField_iff_deg_dvd).mpr ((hxq x hx).trans (Nat.dvd_lcm_right _ _)))
    have hdy0 : deg y ≠ 0 := deg_ne_zero_of_lt_kappa hp hylt
    have hr2 : r ∣ 2 ^ k := by
      have h1 : deg y * r ∣ deg y * 2 ^ k := by
        rw [← hr]; exact (Nat.lcm_dvd hβL (Nat.dvd_lcm_right _ _)).trans (Nat.lcm_dvd_mul _ _)
      exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hdy0)).mp h1
    have hpr : ¬ p ∣ r := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (h.trans hr2)))
    have := (notPthPower_iff_pow_test hp hp2 hy0 hylt hr hpr hpD).not
    push_neg at this
    exact this.mp hpow
  -- a character of order `p` on `GF(2^D)`
  have : Finite (fixField D) := fixField_finite hD0
  let _ : Fintype (fixField D) := Fintype.ofFinite _
  have hcard : Fintype.card (fixField D) = 2 ^ D := card_fixField hD0
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (fixField D) (n := p) (by rw [hcard]; exact hpD) hζ
  have hχ1 : χ ≠ 1 := by
    intro h; rw [h, orderOf_one] at hχ; exact hp.one_lt.ne hχ
  have hχp : χ ^ p = 1 := hχ ▸ pow_orderOf_eq_one χ
  -- every term of the sum is `1`
  have hterm : ∀ x ∈ Finset.range q, chiN χ (β + ∗((x : ℕ) : Ordinal)) = 1 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hmem : β + ∗((x : ℕ) : Ordinal) ∈ fixField D :=
      add_mem ((mem_fixField_iff_deg_dvd).mpr hβD)
        ((mem_fixField_iff_deg_dvd).mpr ((hxq x hx').trans hkD))
    rw [chiN, dif_pos hmem]
    refine mulChar_eq_one_of_pow_test hp (by rw [hcard]; exact hpD) χ hχp ?_ ?_
    · intro h0
      have := congrArg Subtype.val h0
      exact (hcand x hx' ▸ cand_ne_zero hp hp2 (m + x)) this
    · rw [hcard]; ext; simpa using htest x hx'
  have hsum : ‖∑ x ∈ Finset.range q, chiN χ (β + ∗((x : ℕ) : Ordinal))‖ = q := by
    rw [Finset.sum_congr rfl hterm]; simp
  have hkatz := hK D k β χ (Nat.pos_of_ne_zero hD0) hχ1 rfl
  rw [hsum] at hkatz
  have hqR : ((q : ℕ) : ℝ) = (2 : ℝ) ^ 2 ^ k := by rw [hqdef]; push_cast; ring
  rw [hqR] at hkatz
  have hsq : Real.sqrt ((2 : ℝ) ^ 2 ^ k) * Real.sqrt ((2 : ℝ) ^ 2 ^ k) = (2 : ℝ) ^ 2 ^ k :=
    Real.mul_self_sqrt (by positivity)
  have hsq0 : 0 < Real.sqrt ((2 : ℝ) ^ 2 ^ k) := Real.sqrt_pos.mpr (by positivity)
  have := mul_lt_mul_of_pos_right hsmall hsq0
  linarith

/-! ## Frobenius invariance of the candidate statuses

Being a `p`-th power below `κ_p` is invariant under squaring (the Frobenius is an automorphism
of the perfect field below `κ_p`). Writing `cand p m = O + ∗(h + m)` with `O` the odd part of
`κ_f`, the Frobenius `Frob^(d(O))` fixes `O`, so the status of `O + z` only depends on the orbit
of the finite nimber `z = h + m` under `z ↦ z^(2^(d(O)))`. In particular the excess `e` has
`h + e` least in its orbit. -/

theorem isPthPower_sq_iff {p : ℕ} (hp : p.Prime) {y : Nimber.{0}} :
    (∃ γ < kappa p, γ ^ p = y ^ 2) ↔ (∃ γ < kappa p, γ ^ p = y) := by
  have hF := isField_kappa (q := p) hp.isPrimePow
  constructor
  · rintro ⟨δ, hδ, hδp⟩
    have hd : deg δ ≠ 0 := deg_ne_zero_of_lt_kappa hp hδ
    obtain ⟨d, hd'⟩ : ∃ d, deg δ = d + 1 := ⟨deg δ - 1, by omega⟩
    refine ⟨δ ^ 2 ^ d, hF.toIsRing.pow_lt hδ, ?_⟩
    apply frob_inj (m := 1)
    rw [pow_one, ← hδp, ← pow_mul, ← pow_mul,
      show 2 ^ d * (p * 2) = 2 ^ deg δ * p by rw [hd', pow_succ]; ring, pow_mul,
      (pow_two_pow_eq_self_iff _ _).mpr dvd_rfl]
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ ^ 2, hF.toIsRing.pow_lt hγ, by rw [← pow_mul, ← pow_mul, mul_comm]⟩

theorem isPthPower_pow_two_pow_iff {p : ℕ} (hp : p.Prime) {y : Nimber.{0}} (j : ℕ) :
    (∃ γ < kappa p, γ ^ p = y ^ 2 ^ j) ↔ (∃ γ < kappa p, γ ^ p = y) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, isPthPower_sq_iff hp, ih]

/-- **Frobenius invariance.** If `O^(2^t) = O` (e.g. `t = d(O)`), then `O + z` and
`O + z^(2^t)` are `p`-th powers below `κ_p` together. -/
theorem isPthPower_frob_shift {p : ℕ} (hp : p.Prime) {O z : Nimber.{0}} {t : ℕ}
    (hO : O ^ 2 ^ t = O) :
    (∃ γ < kappa p, γ ^ p = O + z ^ 2 ^ t) ↔ (∃ γ < kappa p, γ ^ p = O + z) := by
  rw [← isPthPower_pow_two_pow_iff hp (y := O + z) t, pow_two_pow_add, hO]

/-- The candidates `cand p m = O + ∗(h + m)`: their statuses are invariant under
`∗(h + m) ↦ ∗(h + m)^(2^(d(O)))`. So `cand p m` and `cand p m'` are `p`-th powers together
whenever `∗(h + m') = ∗(h + m)^(2^(d(O)))`. -/
theorem cand_status_frob {p m m' : ℕ} (hp : p.Prime)
    (h : (∗((headFin (kappaSet degKappaH (ordTwo p)) + m' : ℕ) : Ordinal) : Nimber.{0}) =
      (∗((headFin (kappaSet degKappaH (ordTwo p)) + m : ℕ) : Ordinal)) ^
        2 ^ deg (oddSum (kappaSet degKappaH (ordTwo p)))) :
    (∃ γ < kappa p, γ ^ p = cand p m') ↔ (∃ γ < kappa p, γ ^ p = cand p m) := by
  simp only [cand]
  rw [h]
  exact isPthPower_frob_shift hp ((pow_two_pow_eq_self_iff _ _).mpr dvd_rfl)

end TransfiniteNim
