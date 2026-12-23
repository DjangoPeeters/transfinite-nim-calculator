import TransfiniteNim.Kornblum.ZeroFree

/-!
# Kornblum's theorem, stage 3: irreducibles of 2-power degree generate `(F[X]/P)ˣ`

If the unit group of `F[X]/(P)` has odd order (for instance when `F` has characteristic `2`),
it is generated, already as a monoid, by the residues of the monic irreducible polynomials whose
degree is a power of `2` (`mem_closure_twoPowSet`).

If not, some nontrivial character `χ` is trivial on all those residues. For `n = 2ᴺ` every
prime power `Hʲ` of degree `n` has `deg H` a power of `2`, so `Re S(χ, n) ≥ qⁿ - deg P`. But
`S(χ, n) = -∑ αⁿ` with all `|α| < q`, so `S(χ, n) = o(qⁿ)`.
-/

open Polynomial Finset Filter Topology

set_option linter.unusedSectionVars false

namespace Kornblum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Residues of monic irreducible polynomials whose degree is a power of `2`. -/
def twoPowSet (P : F[X]) : Set (AdjoinRoot P)ˣ :=
  {v | ∃ H : F[X], H.Monic ∧ Irreducible H ∧ (∃ N : ℕ, H.natDegree = 2 ^ N) ∧
    (v : AdjoinRoot P) = AdjoinRoot.mk P H}

variable {P : F[X]} [Fact (Irreducible P)]

theorem isUnit_mk_of_ne (hP : P.Monic) {H : F[X]} (hH : H.Monic) (hirr : Irreducible H)
    (hne : H ≠ P) : IsUnit (AdjoinRoot.mk P H) := by
  rw [isUnit_iff_ne_zero, Ne, AdjoinRoot.mk_eq_zero]
  intro hdvd
  exact hne (eq_of_monic_of_associated hP hH
    ((Fact.out : Irreducible P).associated_of_dvd hirr hdvd)).symm

theorem sum_ite_mul_eq_le {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∑ j ∈ Icc 1 n, (if j * d = n then (d : ℝ) else 0) ≤ d := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : ((Icc 1 n).filter (fun j => j * d = n)).card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    rw [mem_filter] at ha hb
    exact Nat.eq_of_mul_eq_mul_right hd (ha.2.trans hb.2.symm)
  have : (((Icc 1 n).filter (fun j => j * d = n)).card : ℝ) ≤ 1 := by exact_mod_cast this
  nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]

open scoped Classical in
theorem sum_real_eq {n : ℕ} (hn : 0 < n) :
    (∑ H ∈ irrLe (F := F) n, ∑ j ∈ Icc 1 n,
      if j * H.natDegree = n then (H.natDegree : ℝ) else 0) = (Fintype.card F : ℝ) ^ n := by
  have hreal : ((∑ H ∈ irrLe (F := F) n, ∑ j ∈ Icc 1 n,
      if j * H.natDegree = n then (H.natDegree : ℝ) else 0 : ℝ) : ℂ) =
      S (fun _ : F[X] => (1 : ℂ)) n := by
    simp only [S, one_pow, mul_one]
    push_cast
    refine sum_congr rfl (fun H _ => sum_congr rfl (fun j _ => ?_))
    split_ifs <;> simp
  rw [S_one hn] at hreal
  exact_mod_cast hreal

open scoped Classical in
/-- If `χ` is trivial on `twoPowSet P`, then `Re S(χ, 2ᴺ) ≥ q^(2ᴺ) - deg P`. -/
theorem S_re_ge (hP : P.Monic) {χ : MulChar (AdjoinRoot P) ℂ}
    (hχ : ∀ v ∈ twoPowSet P, χ (v : AdjoinRoot P) = 1) (N : ℕ) :
    (Fintype.card F : ℝ) ^ (2 ^ N) - P.natDegree ≤
      (S (fun G => χ (AdjoinRoot.mk P G)) (2 ^ N)).re := by
  set n := 2 ^ N with hn
  have hn0 : 0 < n := by positivity
  have hd : 0 < P.natDegree := natDegree_pos_of_irr (Fact.out : Irreducible P)
  rw [← sum_real_eq hn0, S, Complex.re_sum]
  -- termwise: the term of `H ≠ P` is `deg H`, the term of `P` is `0`
  have hterm : ∀ H ∈ irrLe (F := F) n, ∀ j ∈ Icc 1 n,
      (if j * H.natDegree = n then (H.natDegree : ℝ) else 0) -
        (if H = P then (if j * H.natDegree = n then (H.natDegree : ℝ) else 0) else 0) ≤
      ((if j * H.natDegree = n then (H.natDegree : ℂ) * χ (AdjoinRoot.mk P H) ^ j
        else 0)).re := by
    intro H hH j hj
    split_ifs with hjn hHP
    · subst hHP
      rw [AdjoinRoot.mk_self, MulChar.map_zero, zero_pow (by have := (mem_Icc.mp hj).1; omega)]
      simp
    · obtain ⟨hHm, hHirr, -⟩ := mem_irrLe.mp hH
      have hdvd : H.natDegree ∣ 2 ^ N := ⟨j, by rw [← hn, ← hjn]; ring⟩
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      have hu := isUnit_mk_of_ne hP hHm hHirr hHP
      have h1 : χ (AdjoinRoot.mk P H) = 1 := by
        have := hχ hu.unit ⟨H, hHm, hHirr, ⟨i, hi⟩, rfl⟩
        simpa using this
      rw [h1, one_pow, mul_one, Complex.natCast_re]; simp
    · simp
    · simp
  calc (∑ H ∈ irrLe (F := F) n, ∑ j ∈ Icc 1 n,
        if j * H.natDegree = n then (H.natDegree : ℝ) else 0) - P.natDegree
      ≤ (∑ H ∈ irrLe (F := F) n, ∑ j ∈ Icc 1 n,
        if j * H.natDegree = n then (H.natDegree : ℝ) else 0) -
        ∑ H ∈ irrLe (F := F) n, ∑ j ∈ Icc 1 n,
          (if H = P then (if j * H.natDegree = n then (H.natDegree : ℝ) else 0) else 0) := by
        gcongr
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_ite_eq']
        refine (sum_le_sum (fun j _ => ?_)).trans (sum_ite_mul_eq_le hd n)
        split_ifs <;> simp
    _ = ∑ H ∈ irrLe (F := F) n, ∑ j ∈ Icc 1 n,
          ((if j * H.natDegree = n then (H.natDegree : ℝ) else 0) -
          (if H = P then (if j * H.natDegree = n then (H.natDegree : ℝ) else 0) else 0)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl (fun H _ => ?_)
        rw [← sum_sub_distrib]
    _ ≤ _ := by
        refine sum_le_sum (fun H hH => ?_)
        rw [Complex.re_sum]
        exact sum_le_sum (fun j hj => hterm H hH j hj)

/-- `‖psum s n‖ ≤ ∑ ‖α‖ⁿ`. -/
theorem norm_psum_le (s : Multiset ℂ) (n : ℕ) :
    ‖psum s n‖ ≤ (s.map fun α => ‖α‖ ^ n).sum := by
  unfold psum
  split_ifs
  · simp only [norm_zero]
    exact Multiset.sum_nonneg (fun x hx => by
      obtain ⟨α, -, rfl⟩ := Multiset.mem_map.mp hx; positivity)
  · rw [norm_neg]
    refine (norm_multiset_sum_le _).trans (le_of_eq ?_)
    rw [Multiset.map_map]
    simp

theorem tendsto_sum_pow {s : Multiset ℂ} {q : ℝ} (hq : 0 < q) (h : ∀ α ∈ s, ‖α‖ < q) :
    Tendsto (fun n : ℕ => (s.map fun α => (‖α‖ / q) ^ n).sum) atTop (𝓝 0) := by
  classical
  have : ∀ n : ℕ, (s.map fun α => (‖α‖ / q) ^ n).sum =
      ∑ α ∈ s.toFinset, s.count α • (‖α‖ / q) ^ n := fun n =>
    Finset.sum_multiset_map_count s _
  simp_rw [this]
  rw [show (0 : ℝ) = ∑ α ∈ s.toFinset, s.count α • (0 : ℝ) by simp]
  refine tendsto_finsetSum _ (fun α hα => Tendsto.const_smul ?_ _)
  refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
  rw [div_lt_one hq]
  exact h α (Multiset.mem_toFinset.mp hα)

/-- **Stage 3 (Kornblum's theorem, 2-power form).** If `(F[X]/P)ˣ` has odd order, it is
generated by the residues of monic irreducible polynomials of 2-power degree. -/
theorem closure_twoPowSet (hP : P.Monic) (hodd : Odd (Fintype.card (AdjoinRoot P)ˣ)) :
    Subgroup.closure (twoPowSet P) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, a ∉ Subgroup.closure (twoPowSet P) := by
    by_contra h; push Not at h; exact hne (eq_top_iff.mpr (fun a _ => h a))
  set T := Subgroup.closure (twoPowSet P)
  have hqa : (QuotientGroup.mk a : (AdjoinRoot P)ˣ ⧸ T) ≠ 1 := by
    rwa [Ne, QuotientGroup.eq_one_iff]
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    ((AdjoinRoot P)ˣ ⧸ T) ℂ hqa
  set χ : MulChar (AdjoinRoot P) ℂ := MulChar.ofUnitHom (φ.comp (QuotientGroup.mk' T))
  have hχ1 : χ ≠ 1 := by
    intro h
    apply hφ
    have := congrArg (fun ψ : MulChar (AdjoinRoot P) ℂ => ψ (a : AdjoinRoot P)) h
    simp only [χ, MulChar.ofUnitHom_coe, MulChar.one_apply_coe] at this
    exact Units.ext this
  have hχT : ∀ v ∈ twoPowSet P, χ (v : AdjoinRoot P) = 1 := by
    intro v hv
    have hvT : (QuotientGroup.mk' T) v = 1 := (QuotientGroup.eq_one_iff v).mpr
      (Subgroup.subset_closure hv)
    show MulChar.ofUnitHom (φ.comp (QuotientGroup.mk' T)) (v : AdjoinRoot P) = 1
    rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, hvT, map_one, Units.val_one]
  obtain ⟨s, -, hs, hsq⟩ := exists_roots hP hχ1
  have hlt := norm_lt_of_roots hP hodd hχ1 hs hsq
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq1 : 1 < q := by rw [hqdef]; exact_mod_cast Fintype.one_lt_card
  have hq0 : 0 < q := by linarith
  set d : ℝ := (P.natDegree : ℝ)
  have hlim : Tendsto (fun n : ℕ => (s.map fun α => (‖α‖ / q) ^ n).sum + d * (q⁻¹) ^ n)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 + d * 0 by ring]
    exact (tendsto_sum_pow hq0 hlt).add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) (inv_lt_one_of_one_lt₀ hq1)).const_mul d)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  set n := 2 ^ M with hn
  have hMn : M ≤ n := (Nat.lt_two_pow_self).le
  have hsmall := hM n hMn
  have hbig := S_re_ge hP hχT M
  rw [← hn, hs n] at hbig
  have hb2 := (Complex.re_le_norm _).trans (norm_psum_le s n)
  have hqn : 0 < q ^ n := pow_pos hq0 n
  have hdiv : (s.map fun α => (‖α‖ / q) ^ n).sum = (s.map fun α => ‖α‖ ^ n).sum * (q ^ n)⁻¹ := by
    rw [← Multiset.sum_map_mul_right]
    simp [div_eq_mul_inv, mul_pow, inv_pow]
  rw [hdiv, inv_pow] at hsmall
  have : q ^ n - d ≤ (s.map fun α => ‖α‖ ^ n).sum := hbig.trans hb2
  have h3 : (q ^ n - d) * (q ^ n)⁻¹ ≤ (s.map fun α => ‖α‖ ^ n).sum * (q ^ n)⁻¹ :=
    mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hqn.le)
  rw [sub_mul, mul_inv_cancel₀ hqn.ne'] at h3
  linarith

/-- Every unit of `F[X]/(P)` is a product of residues of monic irreducible polynomials of
2-power degree, provided the unit group has odd order. -/
theorem mem_closure_twoPowSet (hP : P.Monic) (hodd : Odd (Fintype.card (AdjoinRoot P)ˣ))
    (u : (AdjoinRoot P)ˣ) : u ∈ Submonoid.closure (twoPowSet P) := by
  rw [← Subgroup.closure_toSubmonoid_of_finite, closure_twoPowSet hP hodd]
  exact Subgroup.mem_top u

end Kornblum
