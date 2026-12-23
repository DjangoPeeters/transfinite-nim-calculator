import Mathlib

/-!
# Kornblum's theorem, stage 1: L-polynomials over `F[X]` modulo an irreducible `P`

Throughout, `F` is a finite field and `P` a monic irreducible polynomial of degree `d`.
For a function `f : F[X] → ℂ` we set

* `a n f = ∑_{G monic, deg G = n} f G`,
* `S n f = ∑_{(H, j) : H monic irreducible, j ≥ 1, j·deg H = n} deg H · f H ^ j`.

For `f = χ ∘ mk P` with `χ` a nontrivial multiplicative character of `F[X]/(P)`,
`a n f = 0` once `n ≥ d` (`sum_monics_eq_zero`), and for every completely multiplicative
`f` the two sequences satisfy the explicit formula `n · a n = ∑_{k + l = n} S k · a l`
(`explicit_formula`).
-/

open Polynomial Finset

set_option linter.unusedSectionVars false

namespace Kornblum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The polynomial `X ^ n + ∑ c i X ^ i`. -/
noncomputable def monicOf (n : ℕ) (c : Fin n → F) : F[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

theorem coeff_lowSum {n : ℕ} (c : Fin n → F) (i : Fin n) :
    (∑ j : Fin n, C (c j) * X ^ (j : ℕ)).coeff i = c i := by
  simp [Fin.val_inj]

theorem monicOf_injective (n : ℕ) : Function.Injective (monicOf (F := F) n) := by
  intro c c' h
  funext i
  have := congrArg (fun p => p.coeff i) (add_left_cancel h)
  simpa only [coeff_lowSum] using this

theorem monicOf_monic {n : ℕ} (c : Fin n → F) : (monicOf n c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt c)

theorem natDegree_monicOf {n : ℕ} (c : Fin n → F) : (monicOf n c).natDegree = n := by
  unfold monicOf
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_sum_fin_lt c

/-- The monic polynomials of degree `n`. -/
noncomputable def monics (n : ℕ) : Finset F[X] := univ.image (monicOf (F := F) n)

theorem mem_monics {n : ℕ} {G : F[X]} : G ∈ monics n ↔ G.Monic ∧ G.natDegree = n := by
  constructor
  · intro h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨monicOf_monic c, natDegree_monicOf c⟩
  · rintro ⟨hm, rfl⟩
    refine Finset.mem_image.mpr ⟨fun i => G.coeff i, mem_univ _, ?_⟩
    unfold monicOf
    conv_rhs => rw [hm.as_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun i => C (G.coeff i) * X ^ i)]

theorem card_monics (n : ℕ) : (monics (F := F) n).card = Fintype.card F ^ n := by
  rw [monics, card_image_of_injective _ (monicOf_injective n)]
  simp

section Character

variable (P : F[X]) [hPirr : Fact (Irreducible P)]

theorem ne_zero_of_fact : P ≠ 0 := hPirr.out.ne_zero

noncomputable instance : Fintype (AdjoinRoot P) :=
  haveI := (AdjoinRoot.powerBasis (ne_zero_of_fact P)).finite
  haveI : Finite (AdjoinRoot P) := Module.finite_of_finite F
  Fintype.ofFinite _

variable {P}

/-- For a nontrivial character `χ` of `F[X]/(P)`, the sum of `χ` over the monic polynomials of
a degree `n ≥ deg P` vanishes. -/
theorem sum_monics_eq_zero (hP : P.Monic) {χ : MulChar (AdjoinRoot P) ℂ} (hχ : χ ≠ 1)
    {n : ℕ} (hn : P.natDegree ≤ n) :
    ∑ G ∈ monics n, χ (AdjoinRoot.mk P G) = 0 := by
  classical
  rw [monics, sum_image fun c _ c' _ h => monicOf_injective n h]
  let φ : (Fin n → F) →+ AdjoinRoot P :=
    { toFun := fun c => AdjoinRoot.mk P (∑ i : Fin n, C (c i) * X ^ (i : ℕ))
      map_zero' := by simp
      map_add' := fun c c' => by simp [add_mul, Finset.sum_add_distrib] }
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => (g %ₘ P).coeff i, ?_⟩
    show AdjoinRoot.mk P _ = _
    have hlt : (g %ₘ P).natDegree < n :=
      (natDegree_modByMonic_lt g hP (fun h => hPirr.out.not_isUnit (h ▸ isUnit_one))).trans_le hn
    have e := as_sum_range' (g %ₘ P) n hlt
    simp only [← C_mul_X_pow_eq_monomial] at e
    rw [Fin.sum_univ_eq_sum_range (fun i => C ((g %ₘ P).coeff i) * X ^ i), ← e]
    refine AdjoinRoot.mk_eq_mk.mpr ⟨-(g /ₘ P), ?_⟩
    have := modByMonic_add_div g P
    linear_combination this
  have key : ∀ y y' : AdjoinRoot P, ∑ c, χ (y + φ c) = ∑ c, χ (y' + φ c) := by
    intro y y'
    obtain ⟨c0, hc0⟩ := hφ (y - y')
    refine Fintype.sum_equiv (Equiv.addRight c0) _ _ (fun c => ?_)
    simp only [Equiv.coe_addRight, map_add, hc0]
    congr 1; abel
  have hsum : (Fintype.card (AdjoinRoot P) : ℂ) *
      ∑ c, χ (AdjoinRoot.mk P (X ^ n) + φ c) = 0 := by
    calc (Fintype.card (AdjoinRoot P) : ℂ) * ∑ c, χ (AdjoinRoot.mk P (X ^ n) + φ c)
        = ∑ y : AdjoinRoot P, ∑ c, χ (y + φ c) := by
          rw [Finset.sum_congr rfl (fun y _ => key y (AdjoinRoot.mk P (X ^ n)))]
          simp
      _ = ∑ c, ∑ y : AdjoinRoot P, χ (y + φ c) := Finset.sum_comm
      _ = ∑ c, ∑ y : AdjoinRoot P, χ y := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          exact Fintype.sum_equiv (Equiv.addRight (φ c)) _ _ (fun y => rfl)
      _ = 0 := by simp [MulChar.sum_eq_zero_of_ne_one hχ]
  have hcard : (Fintype.card (AdjoinRoot P) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have := (mul_eq_zero.mp hsum).resolve_left hcard
  simpa [monicOf, φ] using this

end Character

section Explicit

open UniqueFactorizationMonoid
open scoped Classical

/-- Monic irreducible polynomials of degree `m`. -/
noncomputable def irr (m : ℕ) : Finset F[X] := (monics m).filter Irreducible

/-- Monic irreducible polynomials of degree between `1` and `n`. -/
noncomputable def irrLe (n : ℕ) : Finset F[X] := (Icc 1 n).biUnion irr

theorem mem_irr {m : ℕ} {H : F[X]} :
    H ∈ irr m ↔ H.Monic ∧ H.natDegree = m ∧ Irreducible H := by
  simp [irr, mem_monics, and_assoc]

theorem natDegree_pos_of_irr {H : F[X]} (h : Irreducible H) : 0 < H.natDegree :=
  natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible h)

theorem mem_irrLe {n : ℕ} {H : F[X]} :
    H ∈ irrLe n ↔ H.Monic ∧ Irreducible H ∧ H.natDegree ≤ n := by
  simp only [irrLe, mem_biUnion, mem_Icc, mem_irr]
  constructor
  · rintro ⟨m, ⟨-, hm⟩, h1, rfl, h3⟩; exact ⟨h1, h3, hm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, ⟨natDegree_pos_of_irr h2, h3⟩, h1, rfl, h2⟩

/-- The coefficients of the L-series of `f`. -/
noncomputable def a (f : F[X] → ℂ) (n : ℕ) : ℂ := ∑ G ∈ monics n, f G

/-- The prime-power sums of `f`: `∑ deg H · f H ^ j` over monic irreducible `H` and `j ≥ 1`
with `j · deg H = n`. -/
noncomputable def S (f : F[X] → ℂ) (n : ℕ) : ℂ :=
  ∑ H ∈ irrLe n, ∑ j ∈ Icc 1 n, if j * H.natDegree = n then (H.natDegree : ℂ) * f H ^ j else 0

theorem S_zero (f : F[X] → ℂ) : S f 0 = 0 := by simp [S]

/-- `S f k`, written over the larger index set used for degree `n ≥ k`. -/
theorem S_eq_of_le (f : F[X] → ℂ) {k n : ℕ} (hk : k ≤ n) :
    S f k = ∑ H ∈ irrLe n, ∑ j ∈ Icc 1 n,
      if j * H.natDegree = k then (H.natDegree : ℂ) * f H ^ j else 0 := by
  unfold S
  have hsub : irrLe k ⊆ irrLe (F := F) n := fun H hH => by
    rw [mem_irrLe] at hH ⊢; exact ⟨hH.1, hH.2.1, hH.2.2.trans hk⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun H hH => ?_)
    have hd := natDegree_pos_of_irr (mem_irrLe.mp hH).2.1
    refine Finset.sum_subset (Icc_subset_Icc le_rfl hk) (fun j hj hj' => ?_)
    rw [ite_eq_right_iff.mpr]
    intro h
    simp only [mem_Icc, not_and, not_le] at hj hj'
    have := hj' hj.1
    nlinarith
  · intro H hH hH'
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [ite_eq_right_iff.mpr]
    intro h
    rw [mem_irrLe] at hH hH'
    simp only [mem_Icc] at hj
    exfalso
    apply hH'
    refine ⟨hH.1, hH.2.1, ?_⟩
    rw [← h]; nlinarith

/-- A monic irreducible `H` divides `G ≠ 0` to the power `j` iff `j` is at most the number of
times `H` occurs among the normalized factors of `G`. -/
theorem pow_dvd_iff_le_count {H G : F[X]} (hH : H.Monic) (hirr : Irreducible H) (hG : G ≠ 0)
    (j : ℕ) : H ^ j ∣ G ↔ j ≤ (normalizedFactors G).count H := by
  classical
  rw [pow_dvd_iff_le_emultiplicity, le_emultiplicity_iff_replicate_le_normalizedFactors hirr hG,
    hH.normalize_eq_self, Multiset.le_count_iff_replicate_le]

theorem monic_of_mem_normalizedFactors {G H : F[X]} (h : H ∈ normalizedFactors G) : H.Monic := by
  classical
  have h0 : H ≠ 0 := (irreducible_of_normalized_factor H h).ne_zero
  rw [← normalize_normalized_factor H h]
  exact monic_normalize h0

theorem prod_normalizedFactors_of_monic {G : F[X]} (hG : G.Monic) :
    (normalizedFactors G).prod = G := by
  classical
  refine eq_of_monic_of_associated ?_ hG (prod_normalizedFactors hG.ne_zero)
  have := monic_multiset_prod_of_monic (normalizedFactors G) id
    (fun H hH => monic_of_mem_normalizedFactors hH)
  simpa using this

theorem natDegree_eq_sum_normalizedFactors {G : F[X]} (hG : G.Monic) :
    G.natDegree = ((normalizedFactors G).map natDegree).sum := by
  conv_lhs => rw [← prod_normalizedFactors_of_monic hG]
  exact natDegree_multiset_prod_of_monic _ (fun H hH => monic_of_mem_normalizedFactors hH)

/-- `deg G = ∑ deg H` over monic irreducible `H` and `j ≥ 1` with `H ^ j ∣ G`. -/
theorem natDegree_eq_sum_pow_dvd {n : ℕ} {G : F[X]} (hG : G ∈ monics n) :
    (n : ℂ) = ∑ H ∈ irrLe n, ∑ j ∈ Icc 1 n, if H ^ j ∣ G then (H.natDegree : ℂ) else 0 := by
  classical
  obtain ⟨hm, rfl⟩ := mem_monics.mp hG
  have hG0 := hm.ne_zero
  have hdeg := natDegree_eq_sum_normalizedFactors hm
  -- each inner sum counts the multiplicity
  have hinner : ∀ H ∈ irrLe G.natDegree, (∑ j ∈ Icc 1 G.natDegree,
      if H ^ j ∣ G then (H.natDegree : ℂ) else 0) =
      ((normalizedFactors G).count H : ℂ) * H.natDegree := by
    intro H hH
    obtain ⟨hHm, hHirr, -⟩ := mem_irrLe.mp hH
    have hcount : (normalizedFactors G).count H ≤ G.natDegree := by
      calc (normalizedFactors G).count H ≤ Multiset.card (normalizedFactors G) :=
            Multiset.count_le_card _ _
        _ = ((normalizedFactors G).map (fun _ => 1)).sum := by simp
        _ ≤ ((normalizedFactors G).map natDegree).sum := by
            refine Multiset.sum_map_le_sum_map _ _ (fun x hx => ?_)
            exact natDegree_pos_of_irr (irreducible_of_normalized_factor x hx)
        _ = G.natDegree := hdeg.symm
    simp_rw [pow_dvd_iff_le_count hHm hHirr hG0]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have : (Icc 1 G.natDegree).filter (fun j => j ≤ (normalizedFactors G).count H) =
        Icc 1 ((normalizedFactors G).count H) := by
      ext j; simp only [mem_filter, mem_Icc]; omega
    rw [this, Nat.card_Icc]; simp
  rw [Finset.sum_congr rfl hinner]
  have hsub : (normalizedFactors G).toFinset ⊆ irrLe G.natDegree := by
    intro H hH
    rw [Multiset.mem_toFinset] at hH
    rw [mem_irrLe]
    refine ⟨monic_of_mem_normalizedFactors hH, irreducible_of_normalized_factor H hH, ?_⟩
    exact natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hH) hG0
  rw [← Finset.sum_subset hsub (fun H _ hH => by
    rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hH; simp [hH])]
  conv_lhs => rw [hdeg]
  rw [Finset.sum_multiset_map_count]
  push_cast
  simp

variable {f : F[X] → ℂ}

theorem map_pow_of_mul (hf1 : f 1 = 1) (hfmul : ∀ G K, f (G * K) = f G * f K) (H : F[X])
    (j : ℕ) : f (H ^ j) = f H ^ j := by
  induction j with
  | zero => simp [hf1]
  | succ j ih => rw [pow_succ, hfmul, ih, pow_succ]

/-- Summing a multiplicative `f` over monic polynomials of degree `n` divisible by `H ^ j`. -/
theorem sum_monics_pow_dvd (hf1 : f 1 = 1) (hfmul : ∀ G K, f (G * K) = f G * f K)
    {H : F[X]} (hH : H.Monic) (n j : ℕ) :
    ∑ G ∈ (monics n).filter (H ^ j ∣ ·), f G =
      if j * H.natDegree ≤ n then f H ^ j * a f (n - j * H.natDegree) else 0 := by
  classical
  have hHj : (H ^ j).Monic := hH.pow j
  have hdegj : (H ^ j).natDegree = j * H.natDegree := by rw [hH.natDegree_pow]
  split_ifs with hle
  · have himage : (monics n).filter (H ^ j ∣ ·) =
        (monics (n - j * H.natDegree)).image (H ^ j * ·) := by
      ext G
      simp only [mem_filter, mem_image, mem_monics]
      constructor
      · rintro ⟨⟨hGm, hGd⟩, K, rfl⟩
        refine ⟨K, ⟨hHj.of_mul_monic_left hGm, ?_⟩, rfl⟩
        have hK0 : K ≠ 0 := by rintro rfl; simp at hGm
        rw [natDegree_mul hHj.ne_zero hK0, hdegj] at hGd
        omega
      · rintro ⟨K, ⟨hKm, hKd⟩, rfl⟩
        refine ⟨⟨hHj.mul hKm, ?_⟩, dvd_mul_right _ _⟩
        rw [natDegree_mul hHj.ne_zero hKm.ne_zero, hdegj, hKd]
        omega
    rw [himage, sum_image (fun K _ K' _ h => mul_left_cancel₀ hHj.ne_zero h), a, mul_sum]
    refine Finset.sum_congr rfl (fun K _ => ?_)
    rw [hfmul, map_pow_of_mul hf1 hfmul]
  · refine Finset.sum_eq_zero (fun G hG => ?_)
    exfalso
    obtain ⟨⟨hGm, hGd⟩, hdvd⟩ := by simpa only [mem_filter, mem_monics] using hG
    have := natDegree_le_of_dvd hdvd hGm.ne_zero
    rw [hdegj] at this
    omega

/-- **The explicit formula.** For a completely multiplicative `f`,
`n · a n = ∑_{k ≤ n} S k · a (n - k)`. -/
theorem explicit_formula (hf1 : f 1 = 1) (hfmul : ∀ G K, f (G * K) = f G * f K) (n : ℕ) :
    (n : ℂ) * a f n = ∑ k ∈ range (n + 1), S f k * a f (n - k) := by
  classical
  -- left side
  have hL : (n : ℂ) * a f n = ∑ H ∈ irrLe n, ∑ j ∈ Icc 1 n,
      (H.natDegree : ℂ) * ∑ G ∈ (monics n).filter (H ^ j ∣ ·), f G := by
    rw [a, mul_sum]
    calc ∑ G ∈ monics n, (n : ℂ) * f G
        = ∑ G ∈ monics n, ∑ H ∈ irrLe n, ∑ j ∈ Icc 1 n,
            (if H ^ j ∣ G then (H.natDegree : ℂ) else 0) * f G := by
          refine Finset.sum_congr rfl (fun G hG => ?_)
          rw [natDegree_eq_sum_pow_dvd hG, sum_mul]
          simp_rw [sum_mul]
      _ = ∑ H ∈ irrLe n, ∑ j ∈ Icc 1 n, ∑ G ∈ monics n,
            (if H ^ j ∣ G then (H.natDegree : ℂ) else 0) * f G := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun H _ => ?_)
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl (fun H _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun G _ => ?_)
          split_ifs <;> simp
  rw [hL]
  -- right side
  have hR : ∑ k ∈ range (n + 1), S f k * a f (n - k) = ∑ H ∈ irrLe n, ∑ j ∈ Icc 1 n,
      ∑ k ∈ range (n + 1), if j * H.natDegree = k then
        (H.natDegree : ℂ) * f H ^ j * a f (n - k) else 0 := by
    calc ∑ k ∈ range (n + 1), S f k * a f (n - k)
        = ∑ k ∈ range (n + 1), ∑ H ∈ irrLe n, ∑ j ∈ Icc 1 n,
            if j * H.natDegree = k then (H.natDegree : ℂ) * f H ^ j * a f (n - k) else 0 := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [S_eq_of_le f (Nat.lt_succ_iff.mp (mem_range.mp hk)), sum_mul]
          refine Finset.sum_congr rfl (fun H _ => ?_)
          rw [sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          split_ifs <;> simp
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun H _ => ?_)
          rw [Finset.sum_comm]
  rw [hR]
  refine Finset.sum_congr rfl (fun H hH => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Finset.sum_ite_eq, sum_monics_pow_dvd hf1 hfmul (mem_irrLe.mp hH).1]
  simp only [mem_range, Nat.lt_succ_iff]
  split_ifs <;> ring

end Explicit

section Bounds

open scoped Classical

theorem a_zero {f : F[X] → ℂ} : a f 0 = f 1 := by
  have : monics (F := F) 0 = {1} := by
    ext G; simp only [mem_monics, mem_singleton]
    constructor
    · rintro ⟨hm, hd⟩; exact eq_one_of_monic_natDegree_zero hm hd
    · rintro rfl; exact ⟨monic_one, natDegree_one⟩
  simp [a, this]

theorem a_one (n : ℕ) : a (fun _ : F[X] => (1 : ℂ)) n = (Fintype.card F : ℂ) ^ n := by
  simp [a, card_monics]

/-- `S 1 n = q ^ n`: the prime-power count `∑ deg H` over `H ^ j` of degree `n` is `q ^ n`. -/
theorem S_one {n : ℕ} (hn : 0 < n) :
    S (fun _ : F[X] => (1 : ℂ)) n = (Fintype.card F : ℂ) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := explicit_formula (f := fun _ : F[X] => (1 : ℂ)) rfl (fun _ _ => by ring) n
    rw [Finset.sum_range_succ, a_one, a_one, Nat.sub_self, pow_zero, mul_one] at h
    have hrest : ∑ k ∈ range n, S (fun _ : F[X] => (1 : ℂ)) k * a (fun _ : F[X] => (1 : ℂ)) (n - k)
        = ((n : ℂ) - 1) * (Fintype.card F : ℂ) ^ n := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, S_zero, zero_mul, zero_add]
      rw [Finset.sum_congr rfl (g := fun _ => (Fintype.card F : ℂ) ^ n) (fun k hk => by
        rw [mem_Ico] at hk
        rw [ih k hk.2 (by omega), a_one, ← pow_add]; congr 1; omega)]
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      push_cast [Nat.cast_sub hn]; ring
    rw [hrest] at h
    linear_combination -h

end Bounds

end Kornblum
