import TransfiniteNim.ExcessSearch
import TransfiniteNim.FermatSquare

/-!
# Sharpness, part 1: the reduction to one element of `GF(2^f)` (Theorem A), the Fermat family (Theorem B) and the degree bound, the guess-4 family (Theorem C), Mersenne primes, and the guess-1 family (Theorem D).

See `TransfiniteNim.Sharpness` for an overview.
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

end TransfiniteNim
