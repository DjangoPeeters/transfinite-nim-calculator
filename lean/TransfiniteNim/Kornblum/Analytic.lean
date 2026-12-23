import TransfiniteNim.Kornblum.Newton

/-!
# Analytic facts about negated power sums

* `hasSum_psum`: for `|α u| < 1` (all `α ∈ s`), `∑ₙ psum s n uⁿ = ∑_{α ∈ s} (1 - (1 - α u)⁻¹)`.
* `one_half_lt_re_inv`: `Re (1 - z)⁻¹ > 1/2` for `|z| < 1`.
* `norm_le_of_psum_le`: if `|psum s n| ≤ C Rⁿ` for all `n`, every `α ∈ s` has `|α| ≤ R`.
-/

open Finset

namespace Kornblum

theorem hasSum_geom_term {α u : ℂ} (h : ‖α * u‖ < 1) :
    HasSum (fun n => (if n = 0 then 0 else -α ^ n) * u ^ n) (1 - (1 - α * u)⁻¹) := by
  have hg := hasSum_geometric_of_norm_lt_one h
  have h0 : HasSum (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
  convert (hg.sub h0).neg using 1
  · funext n; split_ifs with hn <;> simp [hn, mul_pow]
  · ring

theorem hasSum_psum {s : Multiset ℂ} {u : ℂ} (h : ∀ α ∈ s, ‖α * u‖ < 1) :
    HasSum (fun n => psum s n * u ^ n) (s.map fun α => 1 - (1 - α * u)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [psum]
  | cons α t ih =>
    have ht := ih (fun β hβ => h β (Multiset.mem_cons_of_mem hβ))
    have hα := hasSum_geom_term (h α (Multiset.mem_cons_self α t))
    convert hα.add ht using 1
    · funext n; simp only [psum, Multiset.map_cons, Multiset.sum_cons]
      split_ifs <;> ring
    · simp

theorem one_half_lt_re_inv {z : ℂ} (hz : ‖z‖ < 1) : 1 / 2 < ((1 - z)⁻¹).re := by
  have hw : (1 - z) ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h] at hz; simp at hz
  rw [Complex.inv_re, Complex.normSq_apply]
  have hn : z.re * z.re + z.im * z.im < 1 := by
    have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    exact h2
  have hpos : 0 < (1 - z).re * (1 - z).re + (1 - z).im * (1 - z).im := by
    rw [← Complex.normSq_apply]; exact Complex.normSq_pos.mpr hw
  rw [lt_div_iff₀ hpos]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith

theorem re_multiset_sum (s : Multiset ℂ) : s.sum.re = (s.map Complex.re).sum :=
  map_multiset_sum Complex.reAddGroupHom s

/-- Multiset sums of terms `≥ 0` dominate each term. -/
theorem le_sum_of_mem {s : Multiset ℂ} {g : ℂ → ℝ} (hg : ∀ β ∈ s, 0 ≤ g β) {α : ℂ}
    (hα : α ∈ s) : g α ≤ (s.map g).sum :=
  Multiset.single_le_sum (fun x hx => by
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx; exact hg β hβ) _ (Multiset.mem_map_of_mem g hα)

/-- **Growth of power sums.** If `|psum s n| ≤ C Rⁿ` for all `n`, then `|α| ≤ R` for `α ∈ s`. -/
theorem norm_le_of_psum_le {s : Multiset ℂ} {C R : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (h : ∀ n, ‖psum s n‖ ≤ C * R ^ n) : ∀ α ∈ s, ‖α‖ ≤ R := by
  by_contra hcon
  push Not at hcon
  obtain ⟨α, hα, hαR⟩ := hcon
  obtain ⟨α₁, hα₁, hmax⟩ := Multiset.exists_max_image (s := s) (fun β : ℂ => ‖β‖) (by rintro rfl; simp at hα)
  set M := ‖α₁‖ with hM
  have hRM : R < M := hαR.trans_le (hmax α hα)
  have hM0 : 0 < M := hR.trans hRM
  have hα₁0 : α₁ ≠ 0 := norm_pos_iff.mp hM0
  set B := C * (1 - R / M)⁻¹ with hB
  have hRM1 : R / M < 1 := (div_lt_one hM0).mpr hRM
  have hB0 : 0 ≤ B := mul_nonneg hC (inv_nonneg.mpr (by linarith))
  set N : ℝ := (Multiset.card s : ℝ) with hN
  set t : ℝ := 1 - 1 / (B + N + 1) with ht
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hden : 0 < B + N + 1 := by linarith
  have ht1 : t < 1 := by rw [ht]; have := one_div_pos.mpr hden; linarith
  have ht0 : 0 ≤ t := by
    rw [ht, sub_nonneg, div_le_one hden]; linarith
  set u : ℂ := (t : ℂ) * α₁⁻¹ with hu
  have hnu : ‖u‖ = t / M := by
    rw [hu, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0, div_eq_mul_inv]
  have hβu : ∀ β ∈ s, ‖β * u‖ < 1 := by
    intro β hβ
    rw [norm_mul, hnu]
    calc ‖β‖ * (t / M) ≤ M * (t / M) := by gcongr; exact hmax β hβ
      _ = t := by field_simp
      _ < 1 := ht1
  have hV := hasSum_psum hβu
  set V := (s.map fun β => 1 - (1 - β * u)⁻¹).sum with hVdef
  -- upper bound
  have hr : 0 ≤ R * t / M := by positivity
  have hRt : R * t / M ≤ R / M := by
    apply div_le_div_of_nonneg_right _ hM0.le; nlinarith
  have hr1 : R * t / M < 1 := hRt.trans_lt hRM1
  have hg := (hasSum_geometric_of_lt_one hr hr1).mul_left C
  have hup : ‖V‖ ≤ C * (1 - R * t / M)⁻¹ := by
    refine hV.norm_le_of_bounded hg (fun n => ?_)
    rw [norm_mul, norm_pow, hnu]
    calc ‖psum s n‖ * (t / M) ^ n ≤ C * R ^ n * (t / M) ^ n := by gcongr; exact h n
      _ = C * (R * t / M) ^ n := by rw [mul_assoc, ← mul_pow, mul_div_assoc]
  have hup' : ‖V‖ ≤ B := by
    refine hup.trans ?_
    rw [hB]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) hC
  -- lower bound
  have hα₁u : α₁ * u = (t : ℂ) := by rw [hu]; field_simp
  have hlow : 1 / (1 - t) - N ≤ -V.re := by
    have hre : -V.re = (s.map fun β => ((1 - β * u)⁻¹).re).sum - N := by
      rw [hVdef, re_multiset_sum, Multiset.map_map]
      simp only [Function.comp_def, Complex.sub_re, Complex.one_re]
      rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
      ring
    rw [hre]
    have hterm : 1 / (1 - t) = ((1 - α₁ * u)⁻¹).re := by
      rw [hα₁u, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
        Complex.ofReal_re, one_div]
    rw [hterm]
    have := le_sum_of_mem (s := s) (g := fun β => ((1 - β * u)⁻¹).re)
      (fun β hβ => le_trans (by norm_num) (one_half_lt_re_inv (hβu β hβ)).le) hα₁
    linarith
  have hneg : -V.re ≤ ‖V‖ := by
    have := Complex.abs_re_le_norm V
    have := neg_le_abs V.re
    linarith
  have : 1 / (1 - t) = B + N + 1 := by
    rw [ht]; field_simp; ring
  linarith

end Kornblum
