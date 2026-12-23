import TransfiniteNim.Kornblum.Basic
import TransfiniteNim.Kornblum.Analytic

/-!
# Kornblum's theorem, stage 1 (end): the inverse roots of the L-polynomial

For a nontrivial character `χ` of `F[X]/(P)` there is a multiset `s` of fewer than `deg P`
complex numbers, all of absolute value at most `q = |F|`, with
`S (χ ∘ mk P) n = -∑_{α ∈ s} αⁿ` for every `n ≥ 1` (`exists_roots`).
-/

open Polynomial Finset

set_option linter.unusedSectionVars false

namespace Kornblum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem norm_mulChar_le_one {R : Type*} [CommRing R] [Fintype R] (χ : MulChar R ℂ) (x : R) :
    ‖χ x‖ ≤ 1 := by
  classical
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have h0 : (u ^ Fintype.card Rˣ : Rˣ) = 1 := pow_card_eq_one
    have h1 : χ (u : R) ^ Fintype.card Rˣ = 1 := by
      have := congrArg (fun v : Rˣ => χ (v : R)) h0
      simpa only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one] using this
    have h2 : ‖χ (u : R)‖ ^ Fintype.card Rˣ = 1 := by rw [← norm_pow, h1, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h2).le
  · rw [MulChar.map_nonunit χ hx, norm_zero]; exact zero_le_one

open scoped Classical in
/-- If `|f| ≤ 1` then `|S f n| ≤ qⁿ`. -/
theorem norm_S_le {f : F[X] → ℂ} (hf : ∀ G, ‖f G‖ ≤ 1) (n : ℕ) :
    ‖S f n‖ ≤ (Fintype.card F : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S_zero]
  have hreal : ((∑ H ∈ irrLe (F := F) n, ∑ j ∈ Icc 1 n,
      if j * H.natDegree = n then (H.natDegree : ℝ) else 0 : ℝ) : ℂ) =
      S (fun _ : F[X] => (1 : ℂ)) n := by
    simp only [S, one_pow, mul_one]
    push_cast
    refine sum_congr rfl (fun H _ => sum_congr rfl (fun j _ => ?_))
    split_ifs <;> simp
  rw [S_one hn] at hreal
  have hq : (∑ H ∈ irrLe (F := F) n, ∑ j ∈ Icc 1 n,
      if j * H.natDegree = n then (H.natDegree : ℝ) else 0) = (Fintype.card F : ℝ) ^ n := by
    exact_mod_cast hreal
  rw [← hq, S]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun H _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum (fun j _ => ?_))
  split_ifs
  · rw [norm_mul, norm_pow, Complex.norm_natCast]
    calc (H.natDegree : ℝ) * ‖f H‖ ^ j ≤ H.natDegree * 1 ^ j := by
          gcongr; exact hf H
      _ = H.natDegree := by ring
  · simp

variable {P : F[X]} [Fact (Irreducible P)]

/-- **Stage 1.** The L-polynomial of a nontrivial character mod `P` has fewer than `deg P`
inverse roots, all of absolute value at most `q`, and they compute the prime-power sums. -/
theorem exists_roots (hP : P.Monic) {χ : MulChar (AdjoinRoot P) ℂ} (hχ : χ ≠ 1) :
    ∃ s : Multiset ℂ, Multiset.card s < P.natDegree ∧
      (∀ n, S (fun G => χ (AdjoinRoot.mk P G)) n = psum s n) ∧
      ∀ α ∈ s, ‖α‖ ≤ Fintype.card F := by
  classical
  set f : F[X] → ℂ := fun G => χ (AdjoinRoot.mk P G) with hfdef
  have hf1 : f 1 = 1 := by simp [hfdef]
  have hfmul : ∀ G K, f (G * K) = f G * f K := fun G K => by simp [hfdef]
  have hd : 0 < P.natDegree := natDegree_pos_of_irr (Fact.out : Irreducible P)
  set A : ℂ[X] := ∑ n ∈ range P.natDegree, Polynomial.C (a f n) * X ^ n with hA
  have hcoeff : ∀ n, A.coeff n = a f n := by
    intro n
    rw [hA, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (sum_monics_eq_zero hP hχ (by simpa using h)).symm
  have hA0 : A.coeff 0 = 1 := by rw [hcoeff, a_zero, hf1]
  obtain ⟨s, hcard, hs⟩ := Kornblum.exists_Q_eq A hA0
  have hdegA : A.natDegree < P.natDegree := by
    rw [hA]
    refine (natDegree_sum_le_of_forall_le _ _ (n := P.natDegree - 1) (fun n hn => ?_)).trans_lt
      (by omega)
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := mem_range.mp hn; omega
  have hSeq : S f = psum s := by
    refine eq_of_recursion (c := a f) (by rw [a_zero, hf1]) (fun n => explicit_formula hf1 hfmul n)
      (fun n => ?_)
    have := newton s n
    simp only [← hs, hcoeff] at this
    exact this
  refine ⟨s, hcard ▸ hdegA, fun n => congrFun hSeq n, ?_⟩
  refine norm_le_of_psum_le (C := 1) (by exact_mod_cast Fintype.card_pos) zero_le_one
    (fun n => ?_)
  rw [one_mul, ← hSeq]
  exact norm_S_le (fun G => norm_mulChar_le_one χ _) n

end Kornblum
