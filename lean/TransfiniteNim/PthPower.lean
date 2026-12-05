import Mathlib

/-!
# The excess test is correct

C++ `important_funcs::excess` decides whether a candidate `α` is a `p`-th power in the field
`GF(2^T)` (`T = term_count`) by computing `α ^ ((2^T - 1) / p)` (`excess_power`) and comparing with
`1`. This file proves that test is exactly right in any finite field:

* `isPthPower_iff_pow_eq_one`: if `d ∣ |K| - 1` and `x ≠ 0`, then
  `x` is a `d`-th power ↔ `x ^ ((|K| - 1) / d) = 1`.
* `isPthPower_of_coprime`: if `gcd(d, |K| - 1) = 1`, *every* element is a `d`-th power. So when
  C++ `div_2_pow_min_1(p, T)` fails, the candidate is a `p`-th power in `GF(2^T)` — the
  "stopping search" branch must never be relied on to accept a candidate.
-/

namespace TransfiniteNim

section group

variable {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]

/-- In a finite cyclic group of order `N` with `d ∣ N`: `x` is a `d`-th power iff `x^(N/d) = 1`. -/
theorem exists_pow_eq_iff_pow_div_eq_one {d : ℕ} (hd : d ∣ Nat.card G) (x : G) :
    (∃ y : G, y ^ d = x) ↔ x ^ (Nat.card G / d) = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← pow_mul, Nat.mul_div_cancel' hd, pow_card_eq_one']
  · intro hx
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    have hgen : ∀ z : G, z ∈ Submonoid.powers g := by
      intro z
      have hz : z ∈ Subgroup.zpowers g := by
        have htop : Subgroup.zpowers g = ⊤ := by
          rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, hg]
        simp [htop]
      exact (mem_powers_iff_mem_zpowers).mpr hz
    obtain ⟨k, rfl⟩ := hgen x
    have hN : 0 < Nat.card G := Nat.card_pos
    obtain ⟨m, hm⟩ := hd
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at hm; omega
      · exact h
    have hdiv : Nat.card G / d = m := by
      rw [hm]; exact Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega))
    rw [hdiv, ← pow_mul] at hx
    have h1 : Nat.card G ∣ k * m := hg ▸ orderOf_dvd_of_pow_eq_one hx
    rw [hm] at h1
    have h2 : d ∣ k := Nat.dvd_of_mul_dvd_mul_right hm0 h1
    obtain ⟨j, rfl⟩ := h2
    exact ⟨g ^ j, by rw [← pow_mul, mul_comm]⟩

omit [Finite G] [IsCyclic G] in
/-- If `gcd(d, |G|) = 1`, every element is a `d`-th power. -/
theorem exists_pow_eq_of_coprime {d : ℕ} (hd : (Nat.card G).Coprime d) (x : G) :
    ∃ y : G, y ^ d = x :=
  ⟨(powCoprime hd).symm x, by simpa [powCoprime_apply] using (powCoprime hd).apply_symm_apply x⟩

end group

section field

variable {K : Type*} [Field K] [Finite K]

theorem natCard_units : Nat.card Kˣ = Nat.card K - 1 := by
  have := Fintype.ofFinite K
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]

/-- **Correctness of the excess test.** In a finite field `K`, for `d ∣ |K| - 1` and `x ≠ 0`:
`x` is a `d`-th power iff `x ^ ((|K| - 1) / d) = 1`. With `K = GF(2^T)`, `d = p`, this is the
check `respow != one` in `important_funcs::excess`. -/
theorem isPthPower_iff_pow_eq_one {d : ℕ} (hd : d ∣ Nat.card K - 1) {x : K} (hx : x ≠ 0) :
    (∃ y : K, y ^ d = x) ↔ x ^ ((Nat.card K - 1) / d) = 1 := by
  have hdu : d ∣ Nat.card Kˣ := natCard_units (K := K) ▸ hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    have : Nat.card Kˣ ≠ 0 := Nat.card_pos.ne'
    exact this (zero_dvd_iff.mp hdu)
  have key := exists_pow_eq_iff_pow_div_eq_one hdu (Units.mk0 x hx)
  rw [natCard_units] at key
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := by rintro rfl; exact hx (zero_pow hd0)
    have := key.mp ⟨Units.mk0 y hy, Units.ext (by simp)⟩
    simpa using congrArg Units.val this
  · intro h
    obtain ⟨u, hu⟩ := key.mpr (Units.ext (by simpa using h))
    exact ⟨u, by simpa using congrArg Units.val hu⟩

/-- When `gcd(d, |K| - 1) = 1` every element of `K` is a `d`-th power (so a candidate can never be
certified "not a `p`-th power" in that field). -/
theorem isPthPower_of_coprime {d : ℕ} (hd : (Nat.card K - 1).Coprime d) (hd0 : d ≠ 0) (x : K) :
    ∃ y : K, y ^ d = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, zero_pow hd0⟩
  obtain ⟨u, hu⟩ := exists_pow_eq_of_coprime (G := Kˣ) (natCard_units (K := K) ▸ hd) (Units.mk0 x hx)
  exact ⟨u, by simpa using congrArg Units.val hu⟩

end field

end TransfiniteNim
