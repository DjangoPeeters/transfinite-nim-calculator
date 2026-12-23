import TransfiniteNim.Kornblum.Roots

/-!
# Kornblum's theorem, stage 2: no inverse roots on the circle `|α| = q`

If the unit group of `F[X]/(P)` has odd order (for instance when `F` has characteristic `2`),
every inverse root `α` of the L-polynomial of a nontrivial character `χ` satisfies `|α| < q`
(`norm_lt_of_roots`).

The proof is the `3-4-1` argument. If `α = q w` with `|w| = 1`, then for `0 < r < 1/q`

  `3 Re ∑ S(χ₀, n) rⁿ + 4 Re ∑ S(χ, n) (r/w)ⁿ + Re ∑ S(χ², n) (r/w²)ⁿ ≥ 0`

termwise, because `3 + 4 Re z + Re z² = 2 (1 + Re z)² ≥ 0` for `|z| = 1`. The first sum is at
most `1/(1 - qr)`, the second is at most `|s| - 1/(1 - qr)` and the third is bounded, which is
impossible for `r` close to `1/q`. Here `χ² ≠ 1` because the unit group has odd order.
-/

open Polynomial Finset

set_option linter.unusedSectionVars false

namespace Kornblum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem three_four_one {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
  rw [pow_two, Complex.mul_re]
  nlinarith [sq_nonneg (1 + z.re)]

theorem norm_mulChar_unit {R : Type*} [CommRing R] [Fintype R] (χ : MulChar R ℂ) {x : R}
    (hx : IsUnit x) : ‖χ x‖ = 1 := by
  classical
  obtain ⟨u, rfl⟩ := hx
  have h0 : (u ^ Fintype.card Rˣ : Rˣ) = 1 := pow_card_eq_one
  have h1 : χ (u : R) ^ Fintype.card Rˣ = 1 := by
    have := congrArg (fun v : Rˣ => χ (v : R)) h0
    simpa only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one] using this
  have h2 : ‖χ (u : R)‖ ^ Fintype.card Rˣ = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h2

theorem sq_ne_one_of_odd {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (hodd : Odd (Fintype.card Rˣ)) {χ : MulChar R ℂ} (hχ : χ ≠ 1) : χ ^ 2 ≠ 1 := by
  intro h2
  apply hχ
  refine MulChar.ext (fun u => ?_)
  obtain ⟨k, hk⟩ := hodd
  have h0 : (u ^ Fintype.card Rˣ : Rˣ) = 1 := pow_card_eq_one
  have h1 : χ (u : R) ^ Fintype.card Rˣ = 1 := by
    have := congrArg (fun v : Rˣ => χ (v : R)) h0
    simpa only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one] using this
  have hsq : χ (u : R) ^ 2 = 1 := by
    have := congrArg (fun ψ : MulChar R ℂ => ψ (u : R)) h2
    simpa [MulChar.pow_apply' χ two_ne_zero, MulChar.one_apply_coe] using this
  rw [MulChar.one_apply_coe]
  rw [hk, pow_succ, pow_mul, hsq, one_pow, one_mul] at h1
  exact h1

variable {P : F[X]} [Fact (Irreducible P)]

open scoped Classical in
/-- The `3-4-1` combination of prime-power sums is termwise nonnegative. -/
theorem combo_nonneg (χ : MulChar (AdjoinRoot P) ℂ) {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ}
    (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ 3 * (S (fun G => (1 : MulChar (AdjoinRoot P) ℂ) (AdjoinRoot.mk P G)) n * (r : ℂ) ^ n).re
      + 4 * (S (fun G => χ (AdjoinRoot.mk P G)) n * ((r : ℂ) * w⁻¹) ^ n).re
      + (S (fun G => (χ ^ 2) (AdjoinRoot.mk P G)) n * ((r : ℂ) * w⁻¹ ^ 2) ^ n).re := by
  simp only [S, sum_mul, Complex.re_sum, mul_sum, ← sum_add_distrib]
  refine sum_nonneg (fun H _ => sum_nonneg (fun j hj => ?_))
  split_ifs with hjn
  swap
  · simp
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  set x := AdjoinRoot.mk P H
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  by_cases hx : IsUnit x
  · rw [MulChar.one_apply hx, MulChar.pow_apply' χ two_ne_zero]
    set z := χ x ^ j * w⁻¹ ^ n with hz
    have hzn : ‖z‖ = 1 := by
      rw [hz, norm_mul, norm_pow, norm_pow, norm_inv, hw, norm_mulChar_unit χ hx]; simp
    have key : 0 ≤ (H.natDegree : ℝ) * (r ^ n * (3 + 4 * z.re + (z ^ 2).re)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hr n) (three_four_one hzn))
    convert key using 1
    have e1 : ((H.natDegree : ℂ) * 1 ^ j * (r : ℂ) ^ n).re = H.natDegree * r ^ n := by
      rw [one_pow, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have e2 : ((H.natDegree : ℂ) * χ x ^ j * ((r : ℂ) * w⁻¹) ^ n).re =
        H.natDegree * r ^ n * z.re := by
      rw [show (H.natDegree : ℂ) * χ x ^ j * ((r : ℂ) * w⁻¹) ^ n =
        ((H.natDegree * r ^ n : ℝ) : ℂ) * z by rw [hz]; push_cast; ring, Complex.re_ofReal_mul]
    have e3 : ((H.natDegree : ℂ) * (χ x ^ 2) ^ j * ((r : ℂ) * w⁻¹ ^ 2) ^ n).re =
        H.natDegree * r ^ n * (z ^ 2).re := by
      rw [show (H.natDegree : ℂ) * (χ x ^ 2) ^ j * ((r : ℂ) * w⁻¹ ^ 2) ^ n =
        ((H.natDegree * r ^ n : ℝ) : ℂ) * z ^ 2 by rw [hz]; push_cast; ring,
        Complex.re_ofReal_mul]
    rw [e1, e2, e3]; ring
  · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx,
      zero_pow (by omega)]
    simp

theorem re_V_eq {s : Multiset ℂ} (u : ℂ) :
    ((s.map fun β => 1 - (1 - β * u)⁻¹).sum).re =
      Multiset.card s - (s.map fun β => ((1 - β * u)⁻¹).re).sum := by
  rw [re_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, Complex.sub_re, Complex.one_re]
  rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]

theorem re_V_le_sub {s : Multiset ℂ} {u : ℂ} (h : ∀ β ∈ s, ‖β * u‖ < 1) {α : ℂ} (hα : α ∈ s) :
    ((s.map fun β => 1 - (1 - β * u)⁻¹).sum).re ≤
      Multiset.card s - ((1 - α * u)⁻¹).re := by
  rw [re_V_eq]
  have := le_sum_of_mem (s := s) (g := fun β => ((1 - β * u)⁻¹).re)
    (fun β hβ => le_trans (by norm_num) (one_half_lt_re_inv (h β hβ)).le) hα
  linarith

theorem re_V_le {s : Multiset ℂ} {u : ℂ} (h : ∀ β ∈ s, ‖β * u‖ < 1) :
    ((s.map fun β => 1 - (1 - β * u)⁻¹).sum).re ≤ Multiset.card s := by
  rw [re_V_eq]
  have : 0 ≤ (s.map fun β => ((1 - β * u)⁻¹).re).sum :=
    Multiset.sum_nonneg (fun x hx => by
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
      exact le_trans (by norm_num) (one_half_lt_re_inv (h β hβ)).le)
  linarith

/-- **Stage 2.** If the unit group of `F[X]/(P)` has odd order, the inverse roots of the
L-polynomial of a nontrivial character all satisfy `|α| < q`. -/
theorem norm_lt_of_roots (hP : P.Monic) (hodd : Odd (Fintype.card (AdjoinRoot P)ˣ))
    {χ : MulChar (AdjoinRoot P) ℂ} (hχ : χ ≠ 1) {s : Multiset ℂ}
    (hs : ∀ n, S (fun G => χ (AdjoinRoot.mk P G)) n = psum s n)
    (hsq : ∀ α ∈ s, ‖α‖ ≤ Fintype.card F) : ∀ α ∈ s, ‖α‖ < Fintype.card F := by
  classical
  intro α hα
  by_contra hlt
  have hαq : ‖α‖ = Fintype.card F := le_antisymm (hsq α hα) (not_lt.mp hlt)
  obtain ⟨s₂, -, hs₂, hs₂q⟩ := exists_roots hP (sq_ne_one_of_odd hodd hχ)
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast Fintype.card_pos
  set N₁ : ℝ := (Multiset.card s : ℝ)
  set N₂ : ℝ := (Multiset.card s₂ : ℝ)
  set K : ℝ := 4 * N₁ + N₂ + 1 with hK
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg _
    linarith
  set t : ℝ := 1 - 1 / K with ht
  have ht0 : 0 ≤ t := by rw [ht, sub_nonneg, div_le_one (by linarith)]; exact hK1
  have ht1 : t < 1 := by rw [ht]; have := one_div_pos.mpr (show 0 < K by linarith); linarith
  have hinvt : (1 - t)⁻¹ = K := by rw [ht]; field_simp; ring
  set r : ℝ := t / q with hr
  have hr0 : 0 ≤ r := div_nonneg ht0 hq.le
  have hqr : q * r = t := by rw [hr]; field_simp
  set w : ℂ := α / (q : ℂ) with hw
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_div, hαq, Complex.norm_real, Real.norm_of_nonneg hq.le, div_self hq.ne']
  have hw0 : w ≠ 0 := by rintro h; rw [h, norm_zero] at hwn; exact zero_ne_one hwn
  set u₁ : ℂ := (r : ℂ) * w⁻¹
  set u₂ : ℂ := (r : ℂ) * w⁻¹ ^ 2
  have hsmall : ∀ (s' : Multiset ℂ) (v : ℂ), ‖v‖ = r → (∀ β ∈ s', ‖β‖ ≤ q) →
      ∀ β ∈ s', ‖β * v‖ < 1 := by
    intro s' v hv hs' β hβ
    rw [norm_mul, hv]
    calc ‖β‖ * r ≤ q * r := by gcongr; exact hs' β hβ
      _ = t := hqr
      _ < 1 := ht1
  have hu₁ : ‖u₁‖ = r := by
    simp only [u₁, norm_mul, norm_inv, hwn, Complex.norm_real, Real.norm_of_nonneg hr0]; simp
  have hu₂ : ‖u₂‖ = r := by
    simp only [u₂, norm_mul, norm_inv, norm_pow, hwn, Complex.norm_real,
      Real.norm_of_nonneg hr0]; simp
  have h₁ := hasSum_psum (hsmall s u₁ hu₁ hsq)
  have h₂ := hasSum_psum (hsmall s₂ u₂ hu₂ hs₂q)
  simp_rw [← hs] at h₁
  simp_rw [← hs₂] at h₂
  -- the trivial character
  set f₀ : F[X] → ℂ := fun G => (1 : MulChar (AdjoinRoot P) ℂ) (AdjoinRoot.mk P G)
  have hb : ∀ n, ‖S f₀ n * (r : ℂ) ^ n‖ ≤ t ^ n := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, ← hqr, mul_pow]
    gcongr
    exact norm_S_le (fun G => norm_mulChar_le_one _ _) n
  have hgeom := hasSum_geometric_of_lt_one ht0 ht1
  have hsum₀ : Summable fun n => S f₀ n * (r : ℂ) ^ n :=
    Summable.of_norm_bounded hgeom.summable hb
  have h₀ := hsum₀.hasSum
  have hV₀ : (∑' n, S f₀ n * (r : ℂ) ^ n).re ≤ (1 - t)⁻¹ :=
    (Complex.re_le_norm _).trans (h₀.norm_le_of_bounded hgeom hb)
  have hV₁ := re_V_le_sub (hsmall s u₁ hu₁ hsq) hα
  have hαu : α * u₁ = (t : ℂ) := by
    have hα0 : α ≠ 0 := by
      rintro rfl; rw [norm_zero] at hαq; linarith
    rw [← hqr]; simp only [u₁, hw, inv_div]; push_cast; field_simp
  have hre1 : ((1 - α * u₁)⁻¹).re = (1 - t)⁻¹ := by
    rw [hαu, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre1] at hV₁
  have hV₂ := re_V_le (hsmall s₂ u₂ hu₂ hs₂q)
  have hcombo := (((Complex.hasSum_re h₀).mul_left 3).add
    ((Complex.hasSum_re h₁).mul_left 4)).add (Complex.hasSum_re h₂)
  have hnonneg := hcombo.nonneg (fun n => combo_nonneg χ hwn hr0 n)
  rw [hinvt] at hV₀ hV₁
  linarith

end Kornblum
