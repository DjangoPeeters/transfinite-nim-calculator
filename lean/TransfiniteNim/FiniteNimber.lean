import TransfiniteNim.Degree
import CombinatorialGames.Nimber.SimplestExtension.Algebraic
import Mathlib.FieldTheory.Finite.Basic

open Nimber Ordinal

/-!
# Finite nimber fields

If `∗N` is a field (for finite `N`), then `y ^ N = y` for every `y < ∗N` (Frobenius, via
`FiniteField.pow_card` on `IsField.toSubfield`). If moreover every `∗(2^(2^n))` is a field
(CombinatorialGames' `proof_wanted IsField.two_two_pow`; Conway, ONAG ch. 6), counting roots of
`X^M - X` pins down the degree of a finite nimber: `2^(2^(j-1)) ≤ x < 2^(2^j)` gives
`deg (∗x) = 2^j`. That is C++ `nim_finite_degree`, used by the `kappa_set` degree shortcut.

The field fact is **proved** at the end (`isField_two_two_pow`): CGT's `enumField (n + 1)` is
`∗(F^d)` with `F = enumField n` and `d` the degree of the least root-free polynomial over `F`.
Over a finite field `X² + X + c` is root-free for some `c` (`r ↦ r² + r` is 2-to-1), so `d = 2`
and `enumField n = ∗(2^(2^n))`. `deg_natCast` is the unconditional degree formula.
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

/-! ### `∗(2^(2^n))` is a field

**Upstreaming notes** (answers CombinatorialGames' `proof_wanted IsField.two_two_pow`, and hence
`IsRing.two_two_pow`, both in `Nimber/SimplestExtension/Basic.lean`).

The whole proof is the four declarations below; nothing else in this repository is needed except
`natCard_Iio_natCast` above, which is only used to get `Finite (Set.Iio (∗N))`.

* **The key step is `natDegree_leastNoRoots_of_finite`**: over a finite nimber field the least
  root-free polynomial has degree exactly 2. Its only real mathematics is
  `exists_ne_sq_add_self` (`r ↦ r² + r` is 2-to-1, so on a finite set it misses some `c`, and
  `X² + X + c` has no root); the lower bound `2 ≤ degree` is CGT's
  `IsField.one_lt_degree_leastNoRoots`.
* `enumField_natCast` is then a short induction on CGT's
  `enumField_zero`, `enumField_add_one`, `IsField.fieldClosure_succ_eq_pow_natDegree_leastNoRoots`.
* `isField_two_two_pow` is `IsField.enumField` rewritten by `enumField_natCast`.

CGT API used: `leastNoRoots_le_of_not_isRoot`, `Lex.degree_mono`, `leastNoRoots_ne_zero'`,
`IsField.one_lt_degree_leastNoRoots`, `IsField.fieldClosure_succ_eq_pow_natDegree_leastNoRoots`,
`enumField_zero`, `enumField_add_one`, `IsField.enumField`, `IsRing.pow_lt`, `IsGroup.add_lt`,
`add_eq_zero`, `add_self`. Mathlib: `Finite.injective_iff_surjective`, `degree_quadratic`.

Possible clean-ups before upstreaming:
* state `exists_ne_sq_add_self` / `natDegree_leastNoRoots_of_finite` for any `IsField x` with
  `Finite (Iio x)` (or `x < ∗ω`) instead of `x = ∗N`, dropping `natCard_Iio_natCast`;
* `enumField_natCast` would make CGT's private `enumField_natCast_lt_omega0` (`Omega.lean`)
  a corollary, matching its TODO about quadratic extensions;
* in CGT's spelling the statement is `IsField (∗(2 ^ 2 ^ n))` with the power taken in `Ordinal`,
  so a `Nat.cast_pow` rewrite is needed at the end.
-/

open Polynomial Order

/-- A finite nimber field `∗N` has a root-free quadratic `X² + X + c`: `r ↦ r² + r` sends `0` and
`1` to `0`, so on the finite set `Iio (∗N)` it is not surjective. -/
theorem exists_ne_sq_add_self {N : ℕ} (h : IsField (∗(N : Ordinal.{u}))) :
    ∃ c < ∗(N : Ordinal.{u}), ∀ r < ∗(N : Ordinal.{u}), r ^ 2 + r ≠ c := by
  set F := ∗(N : Ordinal.{u}) with hFdef
  have hN : N ≠ 0 := by
    rintro rfl; exact h.toIsRing.toIsGroup.ne_zero (by simp [hFdef])
  have : Finite (Set.Iio F) :=
    Nat.finite_of_card_ne_zero (by rw [hFdef, natCard_Iio_natCast]; exact hN)
  let g : Set.Iio F → Set.Iio F := fun r =>
    ⟨r.1 ^ 2 + r.1, h.toIsRing.toIsGroup.add_lt (h.toIsRing.pow_lt r.2) r.2⟩
  have hni : ¬ Function.Injective g := by
    intro hi
    have h0 : (0 : Nimber) < F := h.toIsRing.toIsGroup.zero_lt
    have h1 : (1 : Nimber) < F := h.toIsRing.one_lt
    have := @hi ⟨0, h0⟩ ⟨1, h1⟩ (by apply Subtype.ext; simp [g, add_self])
    simpa using congrArg Subtype.val this
  rw [Finite.injective_iff_surjective] at hni
  simp only [Function.Surjective, not_forall, not_exists] at hni
  obtain ⟨⟨c, hc⟩, hcg⟩ := hni
  exact ⟨c, hc, fun r hr hrc => hcg ⟨r, hr⟩ (Subtype.ext hrc)⟩

/-- Over a finite nimber field, the least root-free polynomial is quadratic. -/
theorem natDegree_leastNoRoots_of_finite {N : ℕ} (h : IsField (∗(N : Ordinal.{u}))) :
    ∃ ht, ((leastNoRoots (∗(N : Ordinal.{u}))).untop ht).natDegree = 2 := by
  set F := ∗(N : Ordinal.{u}) with hFdef
  obtain ⟨c, hc, hroot⟩ := exists_ne_sq_add_self h
  set p : Nimber.{u}[X] := C 1 * X ^ 2 + C 1 * X + C c with hpdef
  have hdeg : p.degree = 2 := degree_quadratic one_ne_zero
  have h0 : (0 : Nimber) < F := h.toIsRing.toIsGroup.zero_lt
  have h1 : (1 : Nimber) < F := h.toIsRing.one_lt
  have hcoeff : ∀ k, p.coeff k < F := by
    intro k
    simp only [hpdef, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, one_mul]
    refine h.toIsRing.toIsGroup.add_lt (h.toIsRing.toIsGroup.add_lt ?_ ?_) ?_ <;>
      split_ifs <;> assumption
  have hnr : ∀ r < F, ¬ p.IsRoot r := by
    intro r hr hpr
    apply hroot r hr
    rw [IsRoot, hpdef] at hpr
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul] at hpr
    exact add_eq_zero.mp hpr
  have hle := leastNoRoots_le_of_not_isRoot (x := F) (by rw [hdeg]; norm_num) hcoeff hnr
  have ht : leastNoRoots F ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
  refine ⟨ht, le_antisymm ?_ ?_⟩
  · have hle' : (leastNoRoots F).untop ht ≤ p := by
      rw [← WithTop.coe_le_coe, WithTop.coe_untop]; exact hle
    have := Lex.degree_mono hle'
    rw [hdeg] at this
    exact natDegree_le_iff_degree_le.mpr this
  · have := h.one_lt_degree_leastNoRoots ht
    rw [degree_eq_natDegree (leastNoRoots_ne_zero' _)] at this
    exact_mod_cast this

/-- The `n`-th nimber field is `∗(2^(2^n))`. -/
theorem enumField_natCast (n : ℕ) :
    enumField (n : Ordinal.{u}) = ∗((2 ^ 2 ^ n : ℕ) : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, enumField_add_one, ih]
    have hF : IsField (∗((2 ^ 2 ^ n : ℕ) : Ordinal.{u})) := ih ▸ IsField.enumField _
    obtain ⟨ht, hd⟩ := natDegree_leastNoRoots_of_finite hF
    rw [hF.fieldClosure_succ_eq_pow_natDegree_leastNoRoots ht, hd, val_of]
    congr 1
    push_cast
    rw [← pow_mul, ← pow_succ]

/-- **Conway: `∗(2^(2^n))` is a field** (CombinatorialGames' `proof_wanted IsField.two_two_pow`). -/
theorem isField_two_two_pow (n : ℕ) : IsField (∗((2 ^ 2 ^ n : ℕ) : Ordinal.{u})) :=
  enumField_natCast n ▸ IsField.enumField _

/-- **`deg (∗x) = 2^j` for `2^(2^(j-1)) ≤ x < 2^(2^j)`** (C++ `nim_finite_degree`), unconditionally. -/
theorem deg_natCast {x j : ℕ} (hj : 1 ≤ j) (hlo : 2 ^ 2 ^ (j - 1) ≤ x) (hhi : x < 2 ^ 2 ^ j) :
    deg (∗(x : Ordinal.{u}) : Nimber.{u}) = 2 ^ j :=
  deg_natCast_of_isField isField_two_two_pow hj hlo hhi

end TransfiniteNim
