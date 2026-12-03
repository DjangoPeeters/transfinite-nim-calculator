import TransfiniteNim.Degree
import CombinatorialGames.Nimber.SimplestExtension.Basic
import Mathlib.FieldTheory.Finite.Basic

open Nimber Ordinal

/-!
# Finite nimber fields

If `∗N` is a field (for finite `N`), then `y ^ N = y` for every `y < ∗N` (Frobenius, via
`FiniteField.pow_card` on `IsField.toSubfield`). If moreover every `∗(2^(2^n))` is a field
(CombinatorialGames' `proof_wanted IsField.two_two_pow`; Conway, ONAG ch. 6), counting roots of
`X^M - X` pins down the degree of a finite nimber: `2^(2^(j-1)) ≤ x < 2^(2^j)` gives
`deg (∗x) = 2^j`. That is C++ `nim_finite_degree`, used by the `kappa_set` degree shortcut.

The field fact is a *hypothesis* here, so this module stays `sorry`-free.
-/

universe u

namespace TransfiniteNim

/-- `k ↦ ∗k` is a bijection from `Fin N` onto `Iio (∗N)`. -/
theorem natCard_Iio_natCast (N : ℕ) : Nat.card (Set.Iio (∗(N : Ordinal))) = N := by
  have hb : Function.Bijective
      (fun k : Fin N => (⟨∗((k : ℕ) : Ordinal), by
        change ∗((k : ℕ) : Ordinal) < ∗(N : Ordinal)
        rw [OrderIso.lt_iff_lt]; exact_mod_cast k.2⟩ : Set.Iio (∗(N : Ordinal)))) := by
    constructor
    · intro a b h
      have := congrArg (fun y : Set.Iio (∗(N : Ordinal)) => Nimber.val y.1) h
      simp at this
      exact Fin.ext this
    · rintro ⟨y, hy⟩
      have hy' : Nimber.val y < (N : Ordinal) := by
        change y < ∗(N : Ordinal) at hy
        rwa [← OrderIso.lt_iff_lt Nimber.val, val_of] at hy
      obtain ⟨k, hk⟩ := lt_omega0.mp (hy'.trans (natCast_lt_omega0 N))
      refine ⟨⟨k, by rw [hk] at hy'; exact_mod_cast hy'⟩, ?_⟩
      apply Subtype.ext
      simp [← hk]
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Frobenius on a finite nimber field: if `∗N` is a field, `y^N = y` for `y < ∗N`. -/
theorem pow_eq_self_of_isField {N : ℕ} (h : IsField (∗(N : Ordinal.{u}))) {y : Nimber.{u}}
    (hy : y < ∗(N : Ordinal)) : y ^ N = y := by
  have hcard : Nat.card h.toSubfield = N := natCard_Iio_natCast N
  have hN : N ≠ 0 := by
    rintro rfl; simp at hy
  have : Finite h.toSubfield := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hN)
  have : Fintype h.toSubfield := Fintype.ofFinite _
  have hq : Fintype.card h.toSubfield = N := by rw [← Nat.card_eq_fintype_card, hcard]
  have := FiniteField.pow_card (⟨y, hy⟩ : h.toSubfield)
  rw [hq] at this
  exact congrArg Subtype.val this

open Polynomial in
/-- If all `∗(2^2^n)` are fields (CGT's `proof_wanted IsField.two_two_pow`), a finite nimber
`2^(2^(j-1)) ≤ x < 2^(2^j)` has degree `2^j`. -/
theorem deg_natCast_of_isField (hF : ∀ n : ℕ, IsField (∗((2 ^ 2 ^ n : ℕ) : Ordinal.{u})))
    {x j : ℕ} (hj : 1 ≤ j) (hlo : 2 ^ 2 ^ (j - 1) ≤ x) (hhi : x < 2 ^ 2 ^ j) :
    deg (∗(x : Ordinal.{u})) = 2 ^ j := by
  set a : Nimber.{u} := ∗(x : Ordinal.{u})
  have ha : a ^ 2 ^ 2 ^ j = a := by
    refine pow_eq_self_of_isField (hF j) ?_
    rw [OrderIso.lt_iff_lt]; exact_mod_cast hhi
  obtain ⟨i, hij, hdeg⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((pow_two_pow_eq_self_iff _ a).mp ha)
  rcases eq_or_lt_of_le hij with rfl | hij'
  · exact hdeg
  exfalso
  set M : ℕ := 2 ^ 2 ^ (j - 1) with hM
  have hM1 : 1 < M := Nat.one_lt_two_pow (pow_ne_zero _ two_ne_zero)
  have haM : a ^ M = a := by
    rw [pow_two_pow_eq_self_iff, hdeg]
    exact pow_dvd_pow 2 (by omega)
  have hP0 : (X ^ M - X : Nimber.{u}[X]) ≠ 0 := by
    intro h0
    have := natDegree_X_pow_sub_X (R := Nimber.{u}) hM1
    rw [h0, natDegree_zero] at this; omega
  let f : ℕ → Nimber.{u} := fun k => ∗(k : Ordinal.{u})
  have hf : Function.Injective f := by
    intro k l h
    have := congrArg Nimber.val h
    simpa [f] using this
  have hnot : a ∉ (Finset.range M).image f := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro k hk h
    have : k = x := hf h
    omega
  have hsub : (insert a ((Finset.range M).image f)).val ⊆ (X ^ M - X : Nimber.{u}[X]).roots := by
    intro z hz
    rw [Finset.mem_val, Finset.mem_insert, Finset.mem_image] at hz
    rw [mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases hz with rfl | ⟨k, hk, rfl⟩
    · exact haM
    · refine pow_eq_self_of_isField (hF (j - 1)) ?_
      rw [OrderIso.lt_iff_lt]; exact_mod_cast (Finset.mem_range.mp hk)
  have := card_le_degree_of_subset_roots hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hf, Finset.card_range,
    natDegree_X_pow_sub_X hM1] at this
  omega

end TransfiniteNim
