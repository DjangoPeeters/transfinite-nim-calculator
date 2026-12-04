import TransfiniteNim.Excess

/-!
# Field size: Lenstra's test in `2(β)` vs. the C++ test in `GF(2^term_count)`

Lenstra (L1977 (3.6)) tests whether `β` is a `p`-th power using the exponent
`(2^d - 1) / p`, where `d = d(β)`. C++ `important_funcs::excess` uses `(2^T - 1) / p` with
`T = term_count`. Here `β ∈ GF(2^T)`, so `d ∣ T`; write `T = d * r`.

Proved here, for any field (the finite-field meaning of each side is
`PthPower.isPthPower_iff_pow_eq_one`):

* `pow_test_eq_of_not_dvd`: if `p ∣ 2^d - 1` and `p ∤ r`, then
  `β^((2^T - 1)/p) = 1 ↔ β^((2^d - 1)/p) = 1`. The two tests give the same answer.
* `pow_test_eq_one_of_not_dvd`: if `p ∤ 2^d - 1` (so `β` is a `p`-th power in `2(β)`) but
  `p ∣ 2^T - 1`, the C++ test also returns `1` ("is a `p`-th power"). Again the same answer.

The C++ side also relies on the two facts below. They were first only checked against the records
(`scripts/check_conjectures.py`, section 5). **Both are now proved**: `Components.not_dvd_termCount`
and `ExcessSearch.not_dvd_trialT` for `p ∤ r`, and `TermAlgebra.hD_true` with
`ExcessSearch.dvd_two_pow_trialT_sub_one` for `f(p) ∣ T`.

* `p ∤ r`. Argument: every prime factor of `T` is a component prime, and all component primes
  are `< p`. That depends on how `excess()` builds its component list.
* `f(p) ∣ T`, i.e. (by `Basic.dvd_two_pow_sub_one_iff`) `p ∣ 2^T - 1`. Argument: the algebra
  contains `κ_{f(p)}`, whose degree is divisible by `f(p)` by definition of `κ_h` (L1977 §2).
  This is what makes the C++ "p ∤ 2^T - 1" branch unreachable. The branch is now a hard error.
-/

namespace TransfiniteNim

open Finset

/-- `(2^d - 1) · Σ_{i<r} (2^d)^i = 2^(d·r) - 1`. -/
theorem two_pow_sub_one_mul_geom (d r : ℕ) :
    (2 ^ d - 1) * ∑ i ∈ range r, (2 ^ d) ^ i = 2 ^ (d * r) - 1 := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (d * r) := Nat.one_le_two_pow
  zify [h1, h2]
  rw [pow_mul]
  exact mul_geom_sum _ _

variable {K : Type*} [Field K]

/-- **Same answer when `p ∣ 2^d - 1` and `p ∤ T/d`.** For `x ≠ 0` with `x^(2^d) = x`:
`x^((2^(d·r) - 1)/p) = 1 ↔ x^((2^d - 1)/p) = 1`. -/
theorem pow_test_eq_of_not_dvd {x : K} {p d r : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hxd : x ^ 2 ^ d = x) (hpd : p ∣ 2 ^ d - 1) (hpr : ¬ p ∣ r) :
    x ^ ((2 ^ (d * r) - 1) / p) = 1 ↔ x ^ ((2 ^ d - 1) / p) = 1 := by
  obtain ⟨e, he⟩ := hpd
  have hp0 : 0 < p := hp.pos
  have hed : (2 ^ d - 1) / p = e := by rw [he, Nat.mul_div_cancel_left _ hp0]
  have hT : (2 ^ (d * r) - 1) / p = e * ∑ i ∈ range r, (2 ^ d) ^ i := by
    rw [← two_pow_sub_one_mul_geom, he, mul_assoc, Nat.mul_div_cancel_left _ hp0]
  -- y = x^e is a p-th root of unity
  have hy : (x ^ e) ^ p = 1 := by
    rw [← pow_mul, mul_comm, ← he]; exact pow_two_pow_sub_one_eq_one hx hxd
  have hy1 : (x ^ e) ^ 2 ^ d = x ^ e := by
    have h : (x ^ e) ^ (2 ^ d - 1) = 1 := by rw [he, pow_mul, hy, one_pow]
    calc (x ^ e) ^ 2 ^ d = (x ^ e) ^ (2 ^ d - 1) * x ^ e := by
          rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      _ = x ^ e := by rw [h, one_mul]
  have hy2 : ∀ i, (x ^ e) ^ ((2 ^ d) ^ i) = x ^ e := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, hy1]
  -- so the big-field exponent collapses to y^r
  have hyr : x ^ ((2 ^ (d * r) - 1) / p) = (x ^ e) ^ r := by
    rw [hT, pow_mul, ← Finset.prod_pow_eq_pow_sum]
    simp [hy2]
  rw [hyr, hed]
  constructor
  · intro h
    have hdvd : orderOf (x ^ e) ∣ Nat.gcd r p :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one hy)
    have hcop : Nat.Coprime r p :=
      Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hpr)
    rw [hcop.gcd_eq_one] at hdvd
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
  · intro h; rw [h, one_pow]

/-- **Same answer when `p ∤ 2^d - 1`.** Then `x` is a `p`-th power in `2(x)`
(`PthPower.isPthPower_of_coprime`), and the big-field test also returns `1`. -/
theorem pow_test_eq_one_of_not_dvd {x : K} {p d r : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hxd : x ^ 2 ^ d = x) (hpd : ¬ p ∣ 2 ^ d - 1) (hpT : p ∣ 2 ^ (d * r) - 1) :
    x ^ ((2 ^ (d * r) - 1) / p) = 1 := by
  obtain ⟨k, hk⟩ := hpT
  have hdiv : (2 ^ (d * r) - 1) / p = k := by rw [hk, Nat.mul_div_cancel_left _ hp.pos]
  have h1 : 2 ^ d - 1 ∣ p * k := hk ▸ ⟨_, (two_pow_sub_one_mul_geom d r).symm⟩
  have hcop : Nat.Coprime (2 ^ d - 1) p :=
    Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hpd)
  obtain ⟨j, hj⟩ := hcop.dvd_of_dvd_mul_left h1
  rw [hdiv, hj, pow_mul, pow_two_pow_sub_one_eq_one hx hxd, one_pow]

end TransfiniteNim
