import TransfiniteNim.TermAlgebra

/-!
# Phase 5: C++ `excess()` returns Lenstra's excess

`important_funcs::excess(p)` (`p` odd) searches `m = guess, guess + 1, …`. For each `m` it builds
the algebra whose components are `primitive_components(q)` for `q ∈ Q(f(p))` plus
`finite_components(p, m)`. In it, it forms the candidate `cand p m` (the odd `κ_q` plus the bits
of `finite_summand(p, m)`), and it stops at the first `m` with
`cand^((2^T - 1)/p) ≠ 1` (`cppTest`).

* `cand_eq`: `cand p m = [κ_{f(p)} + m]` for every `m` (generalizing
  `Lenstra.alpha_eq_oddSum_add_finiteSummand`).
* `cppTest_iff`: the test in `GF(2^T)` is Lenstra's test. It holds iff `cand p m` is not a
  `p`-th power below `κ_p`. This uses (3.6), `FieldSize`, `p ∤ T` and `f(p) ∣ T`
  (`TermAlgebra.hD_true`).
* `guess_le`: the starting guess (`0`, `1` by (4.3), `4` by (4.4)) is at most the excess.
* **`isSearchResult_iff`**: if the excesses used for the smaller primes are right, the search
  returns exactly Lenstra's excess.
* **`cpp_excess_correct`**: hence, by strong induction over primes, **every** excess the C++
  records is Lenstra's. The only hypothesis is (3.1), that the excess exists, which ensures the
  search terminates. (3.1) is `Lenstra.exists_excess`, now proved outright (Lemma (3.4) is
  proved via Kornblum's theorem, see `Kornblum/`), so `cpp_excess_correct_of_3_4` is unconditional.

As in `TermAlgebra`, the C++ quantities are read in `Nimber`. `termBasis` justifies this: the
algebra is `GF(2^T)`, and the C++ terms and products are the nimber ones. `degree()` is taken
to return true degrees (`degKappaH`), which holds because it computes in that field.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-- C++ `excess()`'s candidate at excess `m`: the odd `κ_q` (`q ∈ Q(f(p))`) plus the finite
nimber `finite_summand(p, m) = headFin Q(f(p)) + m`. -/
noncomputable def cand (p m : ℕ) : Nimber.{0} :=
  oddSum (kappaSet degKappaH (ordTwo p)) +
    ∗((headFin (kappaSet degKappaH (ordTwo p)) + m : ℕ) : Ordinal)

/-- **The candidate is `[κ_{f(p)} + m]`**, for every `m`. -/
theorem cand_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) :
    cand p m = ∗((kappaH (ordTwo p)).val + m) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1, z, hz⟩ := kappaH_eq_oddSum_add (two_le_ordTwo hp2)
  rw [cand, h1, val_of, add_assoc, ← Nat.cast_add, hz,
    isGroup_omega.mul_add_eq_of_lt' (natCast_lt_omega0 _) z, ← hz, of_val]

theorem kappaH_ne_zero {g : ℕ} (hg : 2 ≤ g) : kappaH g ≠ 0 := by
  intro h0
  have := (kappaH_spec (g := g) (by omega)).2
  rw [h0, deg_zero] at this
  have := Nat.le_of_dvd one_pos this
  omega

theorem cand_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) : cand p m ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [cand_eq hp hp2]
  intro h
  have h' : (kappaH (ordTwo p)).val + m = 0 := by
    have := congrArg Nimber.val h; simpa using this
  have hk : (kappaH (ordTwo p)).val = 0 := (add_eq_zero.mp h').1
  exact kappaH_ne_zero (two_le_ordTwo hp2) (by rw [← of_val (kappaH _), hk]; rfl)

theorem list_sum_lt {K : Nimber.{0}} (hK : IsGroup K) :
    ∀ L : List Nimber.{0}, (∀ x ∈ L, x < K) → L.sum < K
  | [], _ => by
    simp only [List.sum_nil]
    exact pos_iff_ne_zero.mpr hK.ne_zero
  | x :: L, h => by
    rw [List.sum_cons]
    exact hK.add_lt (h x (by simp)) (list_sum_lt hK L fun y hy => h y (by simp [hy]))

/-- The candidate lies below `κ_p`. -/
theorem cand_lt_kappa {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) : cand p m < kappa p := by
  have : Fact p.Prime := ⟨hp⟩
  have hF := isField_kappa (q := p) hp.isPrimePow
  have hG := hF.toIsRing.toIsGroup
  refine hG.add_lt (list_sum_lt hG _ fun x hx => ?_) ?_
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hqQ := (List.mem_filter.mp hq).1
    have hqS : q ∈ qSet degKappaH p := by simpa [qSet, hp2] using hqQ
    obtain ⟨hpp, hlt⟩ := mem_qSet hp hqS
    have hℓ := Nat.minFac_prime hpp.ne_one
    have hqe := hpp.minFac_pow_factorization_eq
    have hn : q.factorization q.minFac ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hqe; exact hpp.ne_one hqe.symm
    rw [← hqe]
    exact kappa_lt_kappa_of_lt hℓ hp hn hlt
  · refine lt_of_lt_of_le ?_ (by simpa using omega_le_kappa_odd hp hp2 one_ne_zero)
    rw [OrderIso.lt_iff_lt]
    exact natCast_lt_omega0 _

/-! ## The algebra of the `m`-th trial -/

section Trial

variable {m : ℕ → ℕ} {F : ℕ → Set ℕ}

/-- The components of the algebra built for the `m`-th trial (`q_components` in C++). -/
noncomputable def trialSet (F : ℕ → Set ℕ) (p m : ℕ) : Set ℕ :=
  algSet F (qSet degKappaH p) (finComps (headFin (kappaSet degKappaH (ordTwo p)) + m))

/-- Its `term_count`. -/
noncomputable def trialT (F : ℕ → Set ℕ) (p m : ℕ) : ℕ := termCountSet (trialSet F p m)

/-- **C++ `excess()`'s stopping test**: `respow != one`. -/
def cppTest (F : ℕ → Set ℕ) (p m : ℕ) : Prop := cand p m ^ ((2 ^ trialT F p m - 1) / p) ≠ 1

open Classical in
/-- C++ starting guess `excess1`. -/
noncomputable def guess (p : ℕ) : ℕ :=
  if ordTwo p ≠ 2 ∧ Even (ordTwo p) ∧ ∃ k, ordTwo p / 2 = 3 ^ k then 4
  else if ∃ q, kappaSet degKappaH (ordTwo p) = [q] ∧ Odd q then 1 else 0

/-- `r` is what the C++ loop returns: the first `m ≥ guess p` passing the test. -/
def IsSearchResult (F : ℕ → Set ℕ) (p r : ℕ) : Prop :=
  guess p ≤ r ∧ cppTest F p r ∧ ∀ m', guess p ≤ m' → m' < r → ¬ cppTest F p m'

theorem qSet_eq {p : ℕ} (hp2 : p ≠ 2) : qSet degKappaH p = kappaSet degKappaH (ordTwo p) := by
  simp [qSet, hp2]

variable (hF : FinTrue m F) (hm : ExcessTrue m)
include hF hm

theorem trialSet_finite {p : ℕ} (hp : p.Prime) (k : ℕ) : (trialSet F p k).Finite :=
  (algSet_spec hF hm (fun _ hq => (mem_qSet hp hq).1) _).1

/-- `d(cand) ∣ T`: the candidate lies in the trial's `GF(2^T)`. -/
theorem deg_cand_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    deg (cand p k) ∣ trialT F p k := by
  have hfin := trialSet_finite hF hm hp k
  rw [← mem_fixField_iff_deg_dvd, cand]
  refine add_mem (list_sum_mem fun x hx => ?_) ?_
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hqQ := (List.mem_filter.mp hq).1
    have hqS : q ∈ qSet degKappaH p := by rw [qSet_eq hp2]; exact hqQ
    rw [mem_fixField_iff_deg_dvd]
    exact (deg_kappa_dvd_termCount hF hm q (mem_qSet hp hqS).1).trans
      (termCountSet_dvd_of_subset hfin fun c hc => Or.inl ⟨q, hqS, hc⟩)
  · rw [mem_fixField_iff_deg_dvd]
    exact (deg_natCast_dvd_finComps _).trans
      (termCountSet_dvd_of_subset hfin fun c hc => Or.inr hc)

/-- `p ∤ T`: every component prime is `< p`. -/
theorem not_dvd_trialT {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) : ¬ p ∣ trialT F p k := by
  have hfin := trialSet_finite hF hm hp k
  have hT : trialT F p k = termCount hfin.toFinset := by
    unfold trialT termCountSet termCount; rw [finprod_mem_eq_finite_toFinset_prod _ hfin]
  rw [hT]
  refine not_dvd_termCount_of_lt hp fun c hc => ?_
  rcases hfin.mem_toFinset.mp hc with ⟨q, hq, hc⟩ | hc
  · obtain ⟨h2, hle⟩ := PrimComp.minFac_le hF.finOK hc (mem_qSet hp hq).1
    exact ⟨h2, hle.trans_lt (mem_qSet hp hq).2⟩
  · obtain ⟨j, hj, rfl, -⟩ := mem_finComps hc
    have h2 : (2 ^ j).minFac = 2 := by
      rw [← Nat.sub_add_cancel hj]; exact minFac_two_pow_succ _
    refine ⟨?_, ?_⟩
    · calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    · rw [h2]; have := hp.two_le; omega

/-- `f(p) ∣ T`, i.e. `p ∣ 2^T - 1`: the trial algebra contains `κ_{f(p)}`'s components. -/
theorem dvd_two_pow_trialT_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    p ∣ 2 ^ trialT F p k - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hfin := trialSet_finite hF hm hp k
  refine (dvd_two_pow_sub_one_iff _).mpr ?_
  refine (dvd_termCount_kappaSet hF.finite (hD_true hF hm) _ (two_le_ordTwo hp2)).trans
    (termCountSet_dvd_of_subset hfin ?_)
  rintro c ⟨q, hq, hc⟩
  exact Or.inl ⟨q, by rw [qSet_eq hp2]; exact hq, hc⟩

/-- **The C++ test is Lenstra's test**: it passes iff the candidate is not a `p`-th power of an
element below `κ_p`. -/
theorem cppTest_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    cppTest F p k ↔ ¬ ∃ γ < kappa p, γ ^ p = cand p k := by
  have hβ0 := cand_ne_zero hp hp2 k
  have hβlt := cand_lt_kappa hp hp2 k
  have hβd : cand p k ^ 2 ^ deg (cand p k) = cand p k :=
    (pow_two_pow_eq_self_iff _ _).mpr dvd_rfl
  obtain ⟨r, hr⟩ := deg_cand_dvd hF hm hp hp2 k
  have hpr : ¬ p ∣ r := fun h =>
    not_dvd_trialT hF hm hp hp2 k (hr ▸ dvd_mul_of_dvd_right h _)
  have hpT := dvd_two_pow_trialT_sub_one hF hm hp hp2 k
  unfold cppTest
  rw [hr] at hpT ⊢
  by_cases hpd : p ∣ 2 ^ deg (cand p k) - 1
  · rw [ne_eq, pow_test_eq_of_not_dvd hp hβ0 hβd hpd hpr, isPthPower_iff hp hp2 hβlt hβ0 hpd]
  · rw [pow_test_eq_one_of_not_dvd hp hβ0 hβd hpd hpT]
    simp only [ne_eq, not_true_eq_false, false_iff, not_not]
    obtain ⟨j, hj⟩ := exists_pow_pow_eq_of_pow_eq_one (pow_two_pow_sub_one_eq_one hβ0 hβd)
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
    exact ⟨cand p k ^ j, (isField_kappa hp.isPrimePow).toIsRing.pow_lt hβlt, hj⟩

end Trial

/-! ## Lenstra's side: the excess is the first non-`p`-th power -/

/-- Below the excess every candidate is a `p`-th power, and at the excess it is not. -/
theorem isPthPower_cand_iff {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) {k : ℕ} (hk : k ≤ e) :
    (¬ ∃ γ < kappa p, γ ^ p = cand p k) ↔ k = e := by
  obtain ⟨hαlt, hαnot⟩ := alpha_spec hp hp2
  constructor
  · intro hnot
    by_contra hne
    have hlt : k < e := lt_of_le_of_ne hk hne
    have hck : cand p k < alpha p := by
      rw [cand_eq hp hp2, he, OrderIso.lt_iff_lt]
      exact (add_lt_add_iff_left _).mpr (by exact_mod_cast hlt)
    have hmem : cand p k ∈ {a | a < kappa p ∧ ∀ b < kappa p, b ^ p ≠ a} :=
      ⟨cand_lt_kappa hp hp2 k, fun b hb hbp => hnot ⟨b, hb, hbp⟩⟩
    exact absurd (csInf_le' hmem) (not_le.mpr hck)
  · rintro rfl ⟨γ, hγ, hγp⟩
    rw [cand_eq hp hp2, ← he] at hγp
    exact hαnot γ hγ hγp

/-- **The starting guess is sound**: `guess p ≤` the excess. Guess 4 is (4.4) (`rule_4_4`),
guess 1 is (4.3) (`rule_4_3`). -/
theorem guess_le {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) : guess p ≤ e := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨-, hαnot⟩ := alpha_spec hp hp2
  unfold guess
  split_ifs with h4 h1
  · obtain ⟨hf2, ⟨t, ht⟩, k, hk⟩ := h4
    have hf : ordTwo p = 2 * 3 ^ k := by omega
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hf; exact absurd hf hf2
      · exact h
    by_contra hlt
    obtain ⟨b, hb, hbp⟩ := rule_4_4 hp hp2 hk1 hf e (by exact_mod_cast (not_le.mp hlt))
    exact hαnot b hb (by rw [hbp, he])
  · obtain ⟨q, hQ, hq⟩ := h1
    by_contra hlt
    have he0 : e = 0 := by omega
    obtain ⟨b, hb, hbp⟩ := rule_4_3 hp2 hQ hq
    exact hαnot b hb (by rw [hbp, he, he0]; simp)
  · exact Nat.zero_le _

/-! ## The search returns the excess -/

/-- **`excess(p)` returns Lenstra's excess**, given the true excesses for the other primes
(only those below `p` enter the algebra). -/
theorem isSearchResult_iff {m : ℕ → ℕ} {F : ℕ → Set ℕ} (hF : FinTrue m F) (hm : ExcessTrue m)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (r : ℕ) : IsSearchResult F p r ↔ r = m p := by
  have he := hm p hp hp2
  have hg := guess_le hp hp2 he
  have htest : ∀ k ≤ m p, cppTest F p k ↔ k = m p := fun k hk =>
    (cppTest_iff hF hm hp hp2 k).trans (isPthPower_cand_iff hp hp2 he hk)
  constructor
  · rintro ⟨hgr, hr, hmin⟩
    rcases lt_trichotomy r (m p) with hlt | heq | hgt
    · exact absurd ((htest r hlt.le).mp hr) hlt.ne
    · exact heq
    · exact absurd ((htest _ le_rfl).mpr rfl) (hmin _ hg hgt)
  · rintro rfl
    exact ⟨hg, (htest _ le_rfl).mpr rfl, fun k _ hk => fun h => hk.ne ((htest k hk.le).mp h)⟩

/-! ## Induction over primes -/

/-- Changing `F` at primes `≥ p` does not change `primitive_components(q)` for `q` below `p`. -/
theorem primComp_congr {F F' : ℕ → Set ℕ} {p : ℕ} (hFF : ∀ ℓ < p, F ℓ = F' ℓ) {q c : ℕ}
    (h : PrimComp degKappaH F q c) (hq : IsPrimePow q) (hqp : q.minFac < p) :
    PrimComp degKappaH F' q c := by
  induction h with
  | chain hi hin => exact PrimComp.chain hi hin
  | @sub q q1 c hq1 _ ih =>
    obtain ⟨hpp, hlt⟩ := mem_qSet (Nat.minFac_prime hq.ne_one) hq1
    exact PrimComp.sub hq1 (ih hpp (hlt.trans hqp))
  | @fin q c hc => exact PrimComp.fin (by rw [← hFF _ hqp]; exact hc)

theorem trialSet_congr {F F' : ℕ → Set ℕ} {p : ℕ} (hp : p.Prime) (hFF : ∀ ℓ < p, F ℓ = F' ℓ)
    (k : ℕ) : trialSet F p k = trialSet F' p k := by
  ext c
  simp only [trialSet, algSet, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨q, hq, h⟩ | h)
    · obtain ⟨hpp, hlt⟩ := mem_qSet hp hq
      exact Or.inl ⟨q, hq, primComp_congr hFF h hpp hlt⟩
    · exact Or.inr h
  · rintro (⟨q, hq, h⟩ | h)
    · obtain ⟨hpp, hlt⟩ := mem_qSet hp hq
      exact Or.inl ⟨q, hq, primComp_congr (fun ℓ hℓ => (hFF ℓ hℓ).symm) h hpp hlt⟩
    · exact Or.inr h

/-- **Every excess the C++ computes is Lenstra's.** Let `e` be the values `excess()` returns and
`F` the `finite_components` it builds from them. If every odd `p` has an excess at all ((3.1),
which makes the search terminate), then `α_p = [κ_{f(p)} + e p]` for every odd prime `p`.
Strong induction on `p`: the algebra for `p` only sees `F ℓ` for `ℓ < p`. -/
theorem cpp_excess_correct (e : ℕ → ℕ) (F : ℕ → Set ℕ) (hF1 : ∀ ℓ, ∃ s, F ℓ = finComps s)
    (hFe : ∀ ℓ, ℓ.Prime → ℓ ≠ 2 →
      F ℓ = finComps (headFin (kappaSet degKappaH (ordTwo ℓ)) + e ℓ))
    (hrec : ∀ p, p.Prime → p ≠ 2 → IsSearchResult F p (e p))
    (h31 : ∀ p, p.Prime → p ≠ 2 → ∃ k : ℕ, alpha p = ∗((kappaH (ordTwo p)).val + k)) :
    ExcessTrue e := by
  classical
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp hp2
    -- true excesses: `e` below `p`, (3.1) from `p` on
    let m' : ℕ → ℕ := fun ℓ =>
      if h : ℓ < p then e ℓ else if h' : ℓ.Prime ∧ ℓ ≠ 2 then (h31 ℓ h'.1 h'.2).choose else 0
    let F' : ℕ → Set ℕ := fun ℓ =>
      if ℓ < p then F ℓ else if ℓ.Prime ∧ ℓ ≠ 2 then
        finComps (headFin (kappaSet degKappaH (ordTwo ℓ)) + m' ℓ) else F ℓ
    have hm' : ExcessTrue m' := by
      intro ℓ hℓ hℓ2
      by_cases h : ℓ < p
      · simp only [m', h, ↓reduceDIte]; exact ih ℓ h hℓ hℓ2
      · simp only [m', h, hℓ, hℓ2, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
        exact (h31 ℓ hℓ hℓ2).choose_spec
    have hF' : FinTrue m' F' := by
      refine ⟨fun ℓ => ?_, fun ℓ hℓ hℓ2 => ?_⟩
      · simp only [F']
        split_ifs
        · exact hF1 ℓ
        · exact ⟨_, rfl⟩
        · exact hF1 ℓ
      · by_cases h : ℓ < p
        · simp only [F', m', h, ↓reduceIte, ↓reduceDIte]; exact hFe ℓ hℓ hℓ2
        · simp only [F', h, hℓ, hℓ2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    have hFF : ∀ ℓ < p, F ℓ = F' ℓ := fun ℓ h => by simp only [F', h, ↓reduceIte]
    have hsame : IsSearchResult F p (e p) ↔ IsSearchResult F' p (e p) := by
      unfold IsSearchResult cppTest trialT
      simp only [trialSet_congr hp hFF]
    have := (isSearchResult_iff hF' hm' hp hp2 (e p)).mp (hsame.mp (hrec p hp hp2))
    have hmp : m' p = (h31 p hp hp2).choose := by
      simp only [m', lt_irrefl, hp, hp2, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    rw [this, hmp]
    exact (h31 p hp hp2).choose_spec

/-- `cpp_excess_correct` with (3.1) supplied by `Lenstra.exists_excess`. Since Lemma (3.4) is
proved (`TransfiniteNim.lemma_3_4_proof`), this is unconditional: every excess the C++ records is
Lenstra's. -/
theorem cpp_excess_correct_of_3_4 (e : ℕ → ℕ) (F : ℕ → Set ℕ) (hF1 : ∀ ℓ, ∃ s, F ℓ = finComps s)
    (hFe : ∀ ℓ, ℓ.Prime → ℓ ≠ 2 →
      F ℓ = finComps (headFin (kappaSet degKappaH (ordTwo ℓ)) + e ℓ))
    (hrec : ∀ p, p.Prime → p ≠ 2 → IsSearchResult F p (e p)) : ExcessTrue e :=
  cpp_excess_correct e F hF1 hFe hrec fun _ hp hp2 => exists_excess hp hp2

end TransfiniteNim
