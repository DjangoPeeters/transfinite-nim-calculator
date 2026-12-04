import TransfiniteNim.Lenstra
import TransfiniteNim.KummerSum
import TransfiniteNim.Components

/-!
# Phase 4: `impartial_term_algebra` is a tower of field extensions

The C++ represents each algebra it computes in (for `excess(p)`, and for the degrees `kappa_set`
needs) by `T` terms: the mixed-radix monomials `∏ κ_c^(e_c)` over its components `c` (prime
powers, sorted by (prime, exponent); `e_c` below the prime of `c`), with `κ_c^ℓ` reduced by
`kappa_table`. Several earlier results assumed that this really is a basis of a field
(`Components.hD`, the `KummerStep` hypotheses of `KummerSum`). This file proves it.

* `linearIndependent_pow_of_dvd` (any field): if `E` has `2^d` elements, `y` is a root of a monic
  degree-`r` polynomial over `E`, and `d·r ∣ lcm(d, deg y)`, then `1, y, …, y^(r-1)` are
  independent over `E`. This is pure degree counting: `E(y)` has `2^(d·[E(y):E])` elements.
* `card_fixField`: `{y | y^(2^h) = y}` has `2^h` elements (it contains a primitive root of degree
  `h`), so it is `GF(2^h)`.
* **Ties (`KummerSum`)**: `kummerStep_kappa`, `towerSteps_kappaSet`, `towerSteps_alpha`. The sums
  `κ(g) = κ_{q₀} + κ_{q₁} + …` and `α_p = F + κ_{q₁} + …` are tower sums, so `combine2` is
  sound for them with no assumption (`combine2_sound_kappaH`, `combine2_sound_alpha`).
* **`Components.hD`**: `hD_true`. With true degrees and excesses, `d(κ_g)` divides the term count,
  so `f(p) ∣ T` unconditionally (`ordTwo_dvd_termCount_excess_true`).
* **The term basis**: `towerList h` is the C++ tower for term count `h`, top first.
  `mono (towerList h) t` is C++ term `t`. If `h` is `α`-closed, `termBasis` shows that the `2^h`
  subset sums of the terms are distinct and are exactly `GF(2^h)`. Each step adds the top
  generator `κ_{ℓ^n}` by the `kappa_table` rule: (1.5) for `ℓ = 2`, (1.6)/(1.7) for odd `ℓ`. The
  degree `d(κ_{ℓ^n}) = ℓ^n d(α_ℓ)` forces the step to have degree `ℓ`.
* **The C++ algebras** (`algSet_spec`, `excess_algebra_termBasis`,
  `kappaSet_algebra_termBasis`): their components are the prime-power divisors of `T`, and `T`
  is `α`-closed. So the C++ terms are an `𝔽₂`-basis of `GF(2^T)`, and the C++ product is the
  nim-product, since it only applies `kappa_table` identities that hold in `Nimber`.

The hypotheses are only that `degree()` returned true degrees (`D = degKappaH`) and that the
excesses `m ℓ` used for the finite components are Lenstra's (`ExcessTrue`, `FinTrue`). This is
the induction the C++ itself runs: each algebra is built from earlier results.
-/

open Polynomial IntermediateField

namespace TransfiniteNim

section Abstract

variable {K : Type*} [Field K]

/-- **One step of a tower, by counting degrees.** Let `E` be a subfield with `2^d` elements and
let `y` be a root of a monic polynomial of degree `r` over `E`. If `d * r ∣ lcm d (deg y)` (the
degree of `y` forces `[E(y) : E]` to be a multiple of `r`), then `1, y, …, y^(r-1)` are linearly
independent over `E`. -/
theorem linearIndependent_pow_of_dvd (E : Subfield K) [Fintype E] {d r : ℕ}
    (hE : Fintype.card E = 2 ^ d) {y : K} (p : E[X]) (hpm : p.Monic) (hpr : p.natDegree = r)
    (hpy : aeval y p = 0) (hdvd : d * r ∣ Nat.lcm d (deg y)) :
    LinearIndependent E (fun i : Fin r => y ^ (i : ℕ)) := by
  classical
  have hint : IsIntegral E y := ⟨p, hpm, by rwa [← aeval_def]⟩
  set n := (minpoly E y).natDegree with hndef
  have hnr : n ≤ r := by
    have := minpoly.min E y hpm hpy
    rw [degree_eq_natDegree (minpoly.ne_zero hint), degree_eq_natDegree hpm.ne_zero] at this
    rw [← hpr]; exact_mod_cast this
  have hn0 : 0 < n := minpoly.natDegree_pos hint
  have hd0 : d ≠ 0 := by
    rintro rfl
    have := Fintype.one_lt_card (α := E)
    rw [hE] at this; simp at this
  -- `E⟮y⟯` has `2^(d n)` elements
  have hfd : FiniteDimensional E E⟮y⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : Finite E⟮y⟯ := Module.finite_of_finite E
  have : Fintype E⟮y⟯ := Fintype.ofFinite _
  have hcard : Fintype.card E⟮y⟯ = 2 ^ (d * n) := by
    rw [Module.card_eq_pow_finrank (K := E), IntermediateField.adjoin.finrank hint, hE, ← pow_mul]
  have hy : y ^ 2 ^ (d * n) = y := by
    have := FiniteField.pow_card (⟨y, IntermediateField.mem_adjoin_simple_self E y⟩ : E⟮y⟯)
    rw [hcard] at this
    exact congrArg Subtype.val this
  have hlcm : Nat.lcm d (deg y) ∣ d * n :=
    Nat.lcm_dvd (dvd_mul_right d n) ((pow_two_pow_eq_self_iff _ _).mp hy)
  have hrn : r ∣ n := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hd0) (hdvd.trans hlcm)
  have hn : n = r := le_antisymm hnr (Nat.le_of_dvd hn0 hrn)
  have := linearIndependent_pow (K := E) y
  rw [← hndef, hn] at this
  exact this

/-- The Kummer case: `y^r ∈ E` and `z ∈ E` give `KummerStep z y`. -/
theorem kummerStep_of_dvd (E : Subfield K) [Fintype E] {d r : ℕ}
    (hE : Fintype.card E = 2 ^ d) (hr : 2 ≤ r) {z y : K} (hz : z ∈ E) (hyr : y ^ r ∈ E)
    (hdvd : d * r ∣ Nat.lcm d (deg y)) : KummerStep z y := by
  refine ⟨E, r, hr, hz, hyr, ?_⟩
  set b : E := ⟨y ^ r, hyr⟩
  refine linearIndependent_pow_of_dvd E hE (X ^ r - C b) (monic_X_pow_sub_C b (by omega))
    (natDegree_X_pow_sub_C (a := b)) ?_ hdvd
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  exact sub_eq_zero.mpr rfl


/-! ### Mixed-radix monomials of a tower

A tower is a list of steps `(y, r)`, **top first**. Its term `t` (`t < tcount`) is the C++ term
`t` of `impartial_term_algebra`: write `t` in mixed radix, the lowest digit for the bottom step,
and take `∏ y^digit`. -/

/-- C++ `term_count`: the product of the radices. -/
def tcount : List (K × ℕ) → ℕ
  | [] => 1
  | (_, r) :: L => tcount L * r

/-- C++ term `t`. -/
def mono : List (K × ℕ) → ℕ → K
  | [], _ => 1
  | (y, _) :: L, t => mono L (t % tcount L) * y ^ (t / tcount L)

/-- Each step `(y, r)` has `1, y, …, y^(r-1)` linearly independent over a subfield containing
the terms below it. -/
def Tower : List (K × ℕ) → Prop
  | [] => True
  | (y, r) :: L => Tower L ∧ ∃ E : Subfield K, (∀ t < tcount L, mono L t ∈ E) ∧
      LinearIndependent E (fun e : Fin r => y ^ (e : ℕ))

/-- **The terms of a tower are independent over `𝔽₂`**: no nonempty set of them sums to `0`. -/
theorem tower_indep : ∀ L : List (K × ℕ), Tower L → ∀ s : Finset ℕ, (∀ t ∈ s, t < tcount L) →
    ∑ t ∈ s, mono L t = 0 → s = ∅
  | [], _, s, hs, hsum => by
    simp only [tcount, Nat.lt_one_iff] at hs
    rcases s.eq_empty_or_nonempty with h | ⟨t, ht⟩
    · exact h
    have hs1 : s = {0} := by
      ext x; constructor
      · intro hx; rw [hs x hx]; simp
      · intro hx; rw [Finset.mem_singleton.mp hx, ← hs t ht]; exact ht
    rw [hs1] at hsum
    simp [mono] at hsum
  | (y, r) :: L, hT, s, hs, hsum => by
    classical
    obtain ⟨hL, E, hE, hind⟩ := hT
    rcases s.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
    · exact h
    simp only [tcount] at hs
    have hsum : ∑ t ∈ s, mono L (t % tcount L) * y ^ (t / tcount L) = 0 := hsum
    set T := tcount L with hTdef
    have hT0 : 0 < T := by
      have := hs t0 ht0
      rcases Nat.eq_zero_or_pos T with h0 | h0
      · rw [h0, zero_mul] at this; omega
      · exact h0
    -- group by the top digit
    have hmaps : ∀ t ∈ s, t / T ∈ Finset.range r := fun t ht => by
      rw [Finset.mem_range]; exact Nat.div_lt_of_lt_mul (hs t ht)
    set c : ℕ → K := fun e => ∑ t ∈ s with t / T = e, mono L (t % T)
    have hc : ∀ e, c e ∈ E := fun e => Subfield.sum_mem _ fun t ht =>
      hE _ (Nat.mod_lt _ hT0)
    have hsum' : ∑ e ∈ Finset.range r, c e * y ^ e = 0 := by
      rw [← hsum, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [(Finset.mem_filter.mp ht).2]
    have hc0 : ∀ e < r, c e = 0 := by
      have := Fintype.linearIndependent_iff.mp hind (fun e => ⟨c e, hc e⟩) (by
        rw [← Fin.sum_univ_eq_sum_range] at hsum'
        convert hsum' using 1)
      intro e he
      have := this ⟨e, he⟩
      exact congrArg Subtype.val this
    -- each fiber is empty, by induction
    have hfib : ∀ e < r, s.filter (fun t => t / T = e) = ∅ := by
      intro e he
      have hinj : Set.InjOn (· % T) (s.filter (fun t => t / T = e) : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
        rw [← Nat.div_add_mod a T, ← Nat.div_add_mod b T, ha.2, hb.2]
        exact congrArg _ hab
      have h1 := tower_indep L hL ((s.filter fun t => t / T = e).image (· % T))
        (fun t ht => by
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
          exact Nat.mod_lt _ hT0)
        (by rw [Finset.sum_image hinj]; exact hc0 e he)
      exact Finset.image_eq_empty.mp h1
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    have := hfib _ (Finset.mem_range.mp (hmaps t ht))
    have : t ∈ s.filter (fun u => u / T = t / T) := Finset.mem_filter.mpr ⟨ht, rfl⟩
    simp_all

/-- Equal subset sums of tower terms come from equal sets (char 2). -/
theorem tower_sum_injective [CharP K 2] {L : List (K × ℕ)} (hL : Tower L) {s u : Finset ℕ}
    (hs : ∀ t ∈ s, t < tcount L) (hu : ∀ t ∈ u, t < tcount L)
    (h : ∑ t ∈ s, mono L t = ∑ t ∈ u, mono L t) : s = u := by
  classical
  have e1 := Finset.sum_sdiff (s₁ := s ∩ u) (s₂ := s) (f := mono L) Finset.inter_subset_left
  have e2 := Finset.sum_sdiff (s₁ := s ∩ u) (s₂ := u) (f := mono L) Finset.inter_subset_right
  have hd : ∑ t ∈ s \ (s ∩ u), mono L t = ∑ t ∈ u \ (s ∩ u), mono L t := by
    have := e1.trans (h.trans e2.symm); exact add_right_cancel this
  have hdisj : Disjoint (s \ (s ∩ u)) (u \ (s ∩ u)) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_sdiff, Finset.mem_inter] at ha hb
    exact ha.2 ⟨ha.1, hb.1⟩
  have h0 := tower_indep L hL ((s \ (s ∩ u)) ∪ (u \ (s ∩ u))) (fun t ht => by
      rcases Finset.mem_union.mp ht with h' | h'
      · exact hs t (Finset.mem_sdiff.mp h').1
      · exact hu t (Finset.mem_sdiff.mp h').1)
    (by rw [Finset.sum_union hdisj, hd]; exact CharTwo.add_self_eq_zero _)
  have h1 : s \ (s ∩ u) = ∅ := Finset.subset_empty.mp (h0 ▸ Finset.subset_union_left)
  have h2 : u \ (s ∩ u) = ∅ := Finset.subset_empty.mp (h0 ▸ Finset.subset_union_right)
  rw [Finset.sdiff_eq_empty_iff_subset] at h1 h2
  exact (h1.trans Finset.inter_subset_right).antisymm (h2.trans Finset.inter_subset_left)

end Abstract

/-! ## Nimber facts -/

open Lenstra Nimber Ordinal

theorem prime_dvd_lcm {ℓ a b : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ Nat.lcm a b) : ℓ ∣ a ∨ ℓ ∣ b :=
  hℓ.dvd_mul.mp (h.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)))

theorem fixField_finite {h : ℕ} (hh : h ≠ 0) : Finite (fixField h) :=
  ((finite_ncard_fix hh).1.subset fun _ hy => hy).to_subtype

theorem mem_fixField_iff_deg_dvd {T : ℕ} {x : Nimber.{0}} : x ∈ fixField T ↔ deg x ∣ T :=
  pow_two_pow_eq_self_iff _ _

/-- **`{y | y^(2^h) = y}` is the field with `2^h` elements** (it contains an element of degree
exactly `h`). -/
theorem card_fixField {h : ℕ} (hh : h ≠ 0) [Fintype (fixField h)] :
    Fintype.card (fixField h) = 2 ^ h := by
  obtain ⟨g, -, hg⟩ := exists_primitive_deg hh
  obtain ⟨t, -, hcard⟩ := FiniteField.card (fixField h) 2
  have hgt : h ∣ t := by
    have := FiniteField.pow_card (⟨g, (pow_two_pow_eq_self_iff _ _).mpr (hg ▸ dvd_rfl)⟩ :
      fixField h)
    rw [hcard] at this
    rw [← hg]; exact (pow_two_pow_eq_self_iff _ _).mp (congrArg Subtype.val this)
  have hle : 2 ^ (t : ℕ) ≤ 2 ^ h := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    change Nat.card ((fixField h : Set Nimber.{0})) ≤ 2 ^ h
    rw [Nat.card_coe_set_eq]
    exact (finite_ncard_fix hh).2
  have := (Nat.pow_le_pow_iff_right (by norm_num)).mp hle
  rw [hcard, Nat.le_antisymm (Nat.le_of_dvd t.pos hgt) this]

/-- The primes of `d(α_p)` are `< p` (from (1.8): `α_p < κ_p`). -/
theorem lt_of_dvd_deg_alpha {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : r.Prime)
    (h : r ∣ deg (alpha p)) : r < p := by
  obtain ⟨hlt, -⟩ := alpha_spec hp hp2
  obtain ⟨h1, h2⟩ := (lt_kappa_prime_iff hp (deg_ne_zero_of_lt_kappa hp hlt)).mp hlt
  have := h1 r hr h
  rcases this.lt_or_eq with h' | rfl
  · exact h'
  · exact absurd h h2

theorem deg_alpha_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : deg (alpha p) ≠ 0 :=
  deg_ne_zero_of_lt_kappa hp (alpha_spec hp hp2).1

/-- The primes of `d(κ_q)` are at most the prime of `q`. -/
theorem le_of_dvd_deg_kappa {q r : ℕ} (hq : IsPrimePow q) (hr : r.Prime)
    (h : r ∣ deg (kappa q : Nimber.{0})) : r ≤ q.minFac := by
  obtain ⟨ℓ, n, hℓ, hn, rfl⟩ := hq
  have hℓ' := hℓ.nat_prime
  rw [hℓ'.pow_minFac hn.ne']
  rcases eq_or_ne ℓ 2 with rfl | hℓ2
  · rw [deg_kappa_two_pow hn] at h
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h) |>.le
  · rw [deg_kappa_odd hℓ' hℓ2 hn] at h
    rcases hr.dvd_mul.mp h with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hr hℓ').mp (hr.dvd_of_dvd_pow h)).le
    · exact (lt_of_dvd_deg_alpha hℓ' hℓ2 hr h).le

theorem deg_kappa_ne_zero {q : ℕ} (hq : IsPrimePow q) : deg (kappa q : Nimber.{0}) ≠ 0 :=
  (deg_ne_zero_iff_lt_closure _).mpr (kappa_lt_closure hq)

/-! ## The Kummer steps of the C++ sums -/

/-- **`κ_{ℓ^n}` is a Kummer step over anything of degree prime to `ℓ`.** For `ℓ` odd, take
`E = {y | y^(2^d) = y}` with `d = lcm(d(z), d(α_ℓ))`: `κ_{ℓ^n}^(ℓ^n) = α_ℓ ∈ E`, `ℓ ∤ d`, and
`d(κ_{ℓ^n}) = ℓ^n d(α_ℓ)`. -/
theorem kummerStep_kappa {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hn : 1 ≤ n) {z : Nimber.{0}}
    (hz : deg z ≠ 0) (hzℓ : ¬ ℓ ∣ deg z) : KummerStep z (kappa (ℓ ^ n)) := by
  set a := deg (alpha ℓ)
  have ha := deg_alpha_ne_zero hℓ hℓ2
  have haℓ : ¬ ℓ ∣ a := fun h => (lt_of_dvd_deg_alpha hℓ hℓ2 hℓ h).false
  set d := Nat.lcm (deg z) a
  have hd : d ≠ 0 := Nat.lcm_ne_zero hz ha
  have hdℓ : Nat.Coprime d (ℓ ^ n) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr
      fun h => (prime_dvd_lcm hℓ h).elim hzℓ haℓ)))
  have := fixField_finite hd
  have : Fintype (fixField d) := Fintype.ofFinite _
  refine kummerStep_of_dvd (r := ℓ ^ n) (fixField d) (card_fixField hd) ?_ ?_ ?_ ?_
  · exact le_trans (by have := hℓ.two_le; omega) (Nat.le_self_pow (by omega) ℓ)
  · exact (pow_two_pow_eq_self_iff _ _).mpr (Nat.dvd_lcm_left _ _)
  · rw [kappa_pow_self hℓ hℓ2 hn]
    exact (pow_two_pow_eq_self_iff _ _).mpr (Nat.dvd_lcm_right _ _)
  · rw [deg_kappa_odd hℓ hℓ2 hn]
    exact hdℓ.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
      ((dvd_mul_right _ _).trans (Nat.dvd_lcm_right _ _))

/-- **A sum of odd `κ_q` with increasing primes, on top of `z`, is a tower sum** — provided
every prime of `d(z)` is below the first prime. -/
theorem towerSteps_kappa : ∀ (L : List ℕ) (z : Nimber.{0}), deg z ≠ 0 →
    (∀ q ∈ L, IsPrimePow q ∧ q.minFac ≠ 2) →
    L.Pairwise (fun a b => a.minFac < b.minFac) →
    (∀ q ∈ L, ∀ r, r.Prime → r ∣ deg z → r < q.minFac) →
    TowerSteps z (L.map kappa)
  | [], _, _, _, _, _ => trivial
  | q :: L, z, hz, hpp, hsort, hlt => by
    obtain ⟨hq, hq2⟩ := hpp q (by simp)
    have hℓ : q.minFac.Prime := Nat.minFac_prime hq.ne_one
    obtain ⟨n, hn, hqn⟩ : ∃ n, 1 ≤ n ∧ q = q.minFac ^ n := by
      obtain ⟨ℓ, n, hℓ', hn, rfl⟩ := hq
      exact ⟨n, hn, by rw [hℓ'.nat_prime.pow_minFac hn.ne']⟩
    have hzℓ : ¬ q.minFac ∣ deg z := fun h => (hlt q (by simp) _ hℓ h).false
    have hstep := kummerStep_kappa hℓ hq2 hn hz hzℓ
    rw [← hqn] at hstep
    refine ⟨hstep, towerSteps_kappa L _ ?_ (fun x hx => hpp x (by simp [hx]))
      (List.pairwise_cons.mp hsort).2 ?_⟩
    · exact ne_zero_of_dvd_ne_zero (Nat.lcm_ne_zero hz (deg_kappa_ne_zero hq))
        (deg_add_dvd_lcm _ _)
    · intro x hx r hr hrd
      have hqx := (List.pairwise_cons.mp hsort).1 x hx
      rcases prime_dvd_lcm hr ((Nat.dvd_trans hrd (deg_add_dvd_lcm _ _))) with h | h
      · exact (hlt q (by simp) r hr h).trans hqx
      · exact (le_of_dvd_deg_kappa hq hr h).trans_lt hqx

/-- C++ `kappa_set` lists its prime powers by strictly increasing prime (whatever `degree()`
returns). -/
theorem kappaSet_pairwise (D : ℕ → ℕ) (h : ℕ) :
    (kappaSet D h).Pairwise (fun a b => a.minFac < b.minFac) := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rw [kappaSet]
    split_ifs with hc hdvd
    · exact ih _ (Nat.div_lt_self (by omega) (one_lt_maxPowMinPrimeDiv hc.1))
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_,
        ih _ (Nat.div_lt_self (by omega) (one_lt_maxPowMinPrimeDiv hc.1))⟩
      set q := maxPowMinPrimeDiv h
      have hg := mem_kappaSet.two_le_div_of_ne hc
      obtain ⟨hxd, hxpp⟩ := mem_kappaSet D hx
      have hxpp := hxpp hg
      have hhp : h.minFac.Prime := Nat.minFac_prime (by omega)
      have hk : 0 < h.factorization h.minFac :=
        hhp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd h)
      have hqmin : q.minFac = h.minFac := hhp.pow_minFac hk.ne'
      have hxm : (Nat.minFac x).Prime := Nat.minFac_prime hxpp.ne_one
      have hxdh : x.minFac ∣ h / q := (Nat.minFac_dvd x).trans hxd
      have hle : h.minFac ≤ x.minFac :=
        Nat.minFac_le_of_dvd hxm.two_le
          (hxdh.trans (Nat.div_dvd_of_dvd (maxPowMinPrimeDiv_dvd h)))
      rw [hqmin]
      refine lt_of_le_of_ne hle fun heq => ?_
      have hcop := coprime_maxPowMinPrimeDiv (n := h) (by omega)
      have h1 : h.minFac ∣ q := dvd_pow_self _ hk.ne'
      have h2 : h.minFac ∣ h / q := heq ▸ hxdh
      exact hhp.one_lt.ne' (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd h1 h2))
    · exact List.pairwise_singleton _ _

/-- A finite nimber below `2^(2^j)` has degree dividing `2^j`. -/
theorem deg_natCast_dvd {x j : ℕ} (hx : x < 2 ^ 2 ^ j) :
    deg (∗(x : Ordinal) : Nimber.{0}) ∣ 2 ^ j := by
  have hlt : (∗(x : Ordinal) : Nimber.{0}) < kappa (2 ^ (j + 1)) := by
    rw [kappa_two_pow (by omega), Nat.add_sub_cancel, OrderIso.lt_iff_lt]
    exact_mod_cast hx
  have := (goodDeg_two_iff (n := j + 1) (by omega)).mp ((lt_kappa_two_pow_iff (by omega) _).mp hlt)
  simpa using this

/-- Every prime of the degree of a finite nimber is `2`. -/
theorem eq_two_of_dvd_deg_natCast {x r : ℕ} (hr : r.Prime)
    (h : r ∣ deg (∗(x : Ordinal) : Nimber.{0})) : r = 2 := by
  have hx : x < 2 ^ 2 ^ x :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num)
      (Nat.lt_two_pow_self).le)
  exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
    (hr.dvd_of_dvd_pow (h.trans (deg_natCast_dvd hx)))

theorem deg_natCast_ne_zero (x : ℕ) : deg (∗(x : Ordinal) : Nimber.{0}) ≠ 0 :=
  ne_zero_of_dvd_ne_zero (pow_ne_zero _ two_ne_zero)
    (deg_natCast_dvd (j := x) (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)))

/-- **`κ(g) = κ_{q₀} + κ_{q₁} + …` is a tower sum** (`q_i` = C++ `kappa_set(g)`, any `degree()`
oracle): every summand after the first is a Kummer step. -/
theorem towerSteps_kappaSet (D : ℕ → ℕ) {g q0 : ℕ} {rest : List ℕ} (hg : 2 ≤ g)
    (h : kappaSet D g = q0 :: rest) :
    TowerSteps (kappa q0 : Nimber.{0}) (rest.map (kappa : ℕ → Nimber.{0})) := by
  have hpw := kappaSet_pairwise D g
  rw [h] at hpw
  have hmem : ∀ x ∈ q0 :: rest, IsPrimePow x := fun x hx =>
    (mem_kappaSet D (h ▸ hx : x ∈ kappaSet D g)).2 hg
  have hq0 := hmem q0 (by simp)
  have h0lt := (List.pairwise_cons.mp hpw).1
  refine towerSteps_kappa rest _ (deg_kappa_ne_zero hq0) (fun x hx => ⟨hmem x (by simp [hx]), ?_⟩)
    (List.pairwise_cons.mp hpw).2 (fun x hx r hr hrd => ?_)
  · have := h0lt x hx
    have := (Nat.minFac_prime hq0.ne_one).two_le
    omega
  · exact (le_of_dvd_deg_kappa hq0 hr hrd).trans_lt (h0lt x hx)

/-- **`α_p = F + κ_{q₁} + …` is a tower sum** (`F` finite, `q_i` the odd elements of
`Q(f(p))`, in C++ order). -/
theorem towerSteps_alpha (D : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (F : ℕ) :
    TowerSteps (∗(F : Ordinal) : Nimber.{0})
      (((kappaSet D (ordTwo p)).filter fun q => decide (q % 2 = 1)).map
        (kappa : ℕ → Nimber.{0})) := by
  have : Fact p.Prime := ⟨hp⟩
  set Q := kappaSet D (ordTwo p)
  have hpw := (kappaSet_pairwise D (ordTwo p)).filter (fun q => decide (q % 2 = 1))
  have hodd : ∀ x ∈ Q.filter (fun q => decide (q % 2 = 1)), x % 2 = 1 ∧ x ∈ Q := fun x hx => by
    simp only [List.mem_filter, decide_eq_true_eq] at hx; exact ⟨hx.2, hx.1⟩
  have hpp : ∀ x ∈ Q.filter (fun q => decide (q % 2 = 1)), IsPrimePow x ∧ x.minFac ≠ 2 := by
    intro x hx
    obtain ⟨hx1, hxQ⟩ := hodd x hx
    refine ⟨(mem_kappaSet D hxQ).2 (two_le_ordTwo hp2), fun h2 => ?_⟩
    have := Nat.minFac_dvd x
    rw [h2] at this
    omega
  refine towerSteps_kappa _ _ (deg_natCast_ne_zero F) hpp hpw (fun x hx r hr hrd => ?_)
  rw [eq_two_of_dvd_deg_natCast hr hrd]
  obtain ⟨hxpp, hx2⟩ := hpp x hx
  have := (Nat.minFac_prime hxpp.ne_one).two_le
  omega

/-! ## Ties: the C++ `combine` without the unique-maximum condition is sound -/

/-- **`combine2` is sound for `d(κ_g)`**: the C++ may settle ties at the maximum valuation
when combining the parts of `κ(g) = Σ_{q ∈ Q(g)} κ_q`. No assumption on the term algebra. -/
theorem combine2_sound_kappaH {ℓ g q0 : ℕ} {rest : List ℕ} (hg : 2 ≤ g)
    (h : kappaSet degKappaH g = q0 :: rest) (x0 : DegVal) (L : List (DegVal × ℕ))
    (hL : L.map Prod.snd = rest) (h0 : x0.Sound ℓ (deg (kappa q0 : Nimber.{0})))
    (hs : ∀ y ∈ L, y.1.Sound ℓ (deg (kappa y.2 : Nimber.{0}))) :
    (combine2 (x0 :: L.map Prod.fst)).Sound ℓ (deg (kappaH g)) := by
  set L' : List (DegVal × Nimber.{0}) := L.map fun y => (y.1, kappa y.2)
  have h1 : L'.map Prod.snd = rest.map kappa := by rw [← hL]; simp [L']
  have h2 : L'.map Prod.fst = L.map Prod.fst := by simp [L']
  have hT : TowerSteps (kappa q0 : Nimber.{0}) (L'.map Prod.snd) := by
    rw [h1]; exact towerSteps_kappaSet degKappaH hg h
  have := combine2_sound' x0 _ L' hT h0 (fun y hy => by
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    exact hs y' hy') (deg_kappa_ne_zero ((mem_kappaSet degKappaH (h ▸ List.mem_cons_self ..)).2 hg))
    (fun y hy => by
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      have : y'.2 ∈ kappaSet degKappaH g := by
        rw [h, ← hL]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hy')
      exact deg_kappa_ne_zero ((mem_kappaSet degKappaH this).2 hg))
  rwa [h2, h1, ← List.sum_cons, ← List.map_cons, ← h, ← kappaH_eq_sum hg] at this

/-- **`combine2` is sound for `d(α_p)`**, for the encoding `α_p = F + Σ_{odd q ∈ Q(f(p))} κ_q`
(`F = finite_summand(p, m)`, `Lenstra.alpha_eq_oddSum_add_finiteSummand`). -/
theorem combine2_sound_alpha {ℓ p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : alpha p = ∗((kappaH (ordTwo p)).val + m)) (x0 : DegVal) (L : List (DegVal × ℕ))
    (hL : L.map Prod.snd =
      (kappaSet degKappaH (ordTwo p)).filter fun q => decide (q % 2 = 1))
    (h0 : x0.Sound ℓ
      (deg (∗((headFin (kappaSet degKappaH (ordTwo p)) + m : ℕ) : Ordinal) : Nimber.{0})))
    (hs : ∀ y ∈ L, y.1.Sound ℓ (deg (kappa y.2 : Nimber.{0}))) :
    (combine2 (x0 :: L.map Prod.fst)).Sound ℓ (deg (alpha p)) := by
  set L' : List (DegVal × Nimber.{0}) := L.map fun y => (y.1, kappa y.2)
  have h1 : L'.map Prod.snd =
      ((kappaSet degKappaH (ordTwo p)).filter fun q => decide (q % 2 = 1)).map kappa := by
    rw [← hL]; simp [L']
  have h2 : L'.map Prod.fst = L.map Prod.fst := by simp [L']
  have hT : TowerSteps (∗((headFin (kappaSet degKappaH (ordTwo p)) + m : ℕ) : Ordinal) :
      Nimber.{0}) (L'.map Prod.snd) := by
    rw [h1]; exact towerSteps_alpha degKappaH hp hp2 _
  have : Fact p.Prime := ⟨hp⟩
  have := combine2_sound' x0 _ L' hT h0 (fun y hy => by
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    exact hs y' hy') (deg_natCast_ne_zero _)
    (fun y hy => by
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      have : y'.2 ∈ (kappaSet degKappaH (ordTwo p)).filter fun q => decide (q % 2 = 1) := by
        rw [← hL]; exact List.mem_map_of_mem hy'
      exact deg_kappa_ne_zero ((mem_kappaSet degKappaH (List.mem_filter.mp this).1).2
        (two_le_ordTwo hp2)))
  rwa [h2, h1, ← oddSum, add_comm, ← alpha_eq_oddSum_add_finiteSummand hp hp2 hm] at this

/-! ## The term basis of `impartial_term_algebra` is a basis of `GF(2^T)` -/

/-- The largest prime factor (`0` for `h ≤ 1`). -/
noncomputable def topPrime (h : ℕ) : ℕ := if hh : 1 < h then
  h.primeFactors.max' (Nat.nonempty_primeFactors.mpr hh) else 0

theorem topPrime_spec {h : ℕ} (hh : 1 < h) :
    (topPrime h).Prime ∧ topPrime h ∣ h ∧ ∀ p, p.Prime → p ∣ h → p ≤ topPrime h := by
  have hmem := Finset.max'_mem _ (Nat.nonempty_primeFactors.mpr hh)
  simp only [topPrime, hh, ↓reduceDIte]
  refine ⟨Nat.prime_of_mem_primeFactors hmem, Nat.dvd_of_mem_primeFactors hmem, fun p hp hpd => ?_⟩
  exact Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)

/-- The tower of the algebra with term count `h`, **top first**: its components are the prime
powers dividing `h`, sorted by (prime, exponent) as in C++, so the top step is the largest prime
`ℓ` with its full power `ℓ^(v_ℓ h)` and radix `ℓ`. -/
noncomputable def towerList (h : ℕ) : List (Nimber.{0} × ℕ) :=
  if hh : 1 < h then
    have : h / topPrime h < h := Nat.div_lt_self (by omega) (topPrime_spec hh).1.one_lt
    (kappa (topPrime h ^ h.factorization (topPrime h)), topPrime h) :: towerList (h / topPrime h)
  else []
termination_by h

theorem tcount_towerList (h : ℕ) (hh : h ≠ 0) : tcount (towerList h) = h := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rw [towerList]
    split_ifs with h1
    · obtain ⟨hp, hd, -⟩ := topPrime_spec h1
      rw [tcount, ih _ (Nat.div_lt_self (by omega) hp.one_lt)
        (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos; omega),
        Nat.div_mul_cancel hd]
    · simp [tcount]; omega

/-- `h` is closed under `α`: every odd prime `p ∣ h` has `d(α_p) ∣ h`. (For the algebra C++
builds, this is `deg_kappa_dvd_termCount` read at the components.) -/
def AlphaClosed (h : ℕ) : Prop := ∀ p, p.Prime → p ≠ 2 → p ∣ h → deg (alpha p) ∣ h

theorem deg_kappa_dvd_of_alphaClosed {h c : ℕ} (hA : AlphaClosed h) (hc : IsPrimePow c)
    (hch : c ∣ h) : deg (kappa c : Nimber.{0}) ∣ h := by
  obtain ⟨ℓ, n, hℓ', hn, rfl⟩ := hc
  have hℓ := hℓ'.nat_prime
  rcases eq_or_ne ℓ 2 with rfl | hℓ2
  · rwa [deg_kappa_two_pow hn]
  rw [deg_kappa_odd hℓ hℓ2 hn]
  have hcop : Nat.Coprime (ℓ ^ n) (deg (alpha ℓ)) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr
      fun h => (lt_of_dvd_deg_alpha hℓ hℓ2 hℓ h).false)
  exact hcop.mul_dvd_of_dvd_of_dvd hch (hA ℓ hℓ hℓ2 ((dvd_pow_self ℓ hn.ne').trans hch))

theorem alphaClosed_div_topPrime {h : ℕ} (hh : 1 < h) (hA : AlphaClosed h) :
    AlphaClosed (h / topPrime h) := by
  obtain ⟨hℓ, hd, hmax⟩ := topPrime_spec hh
  intro p hp hp2 hpd
  have hph : p ∣ h := hpd.trans (Nat.div_dvd_of_dvd hd)
  have hα := hA p hp hp2 hph
  rw [← Nat.div_mul_cancel hd] at hα
  refine (Nat.Coprime.dvd_of_dvd_mul_right ?_ hα)
  refine (Nat.Prime.coprime_iff_not_dvd hℓ).mpr (fun h' => ?_) |>.symm
  have := lt_of_dvd_deg_alpha hp hp2 hℓ h'
  have := hmax p hp hph
  omega

/-- Every term of the tower for `h` lies in `GF(2^h) = {y | y^(2^h) = y}`. -/
theorem mono_towerList_mem : ∀ (h : ℕ), AlphaClosed h → ∀ t, mono (towerList h) t ∈ fixField h := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro hA t
    rw [towerList]
    split_ifs with h1
    · obtain ⟨hp, hd, -⟩ := topPrime_spec h1
      set ℓ := topPrime h
      have hlt : h / ℓ < h := Nat.div_lt_self (by omega) hp.one_lt
      refine mul_mem ?_ (pow_mem ?_ _)
      · have := ih _ hlt (alphaClosed_div_topPrime h1 hA) (t % tcount (towerList (h / ℓ)))
        rw [mem_fixField_iff_deg_dvd] at this ⊢
        exact this.trans (Nat.div_dvd_of_dvd hd)
      · rw [mem_fixField_iff_deg_dvd]
        refine deg_kappa_dvd_of_alphaClosed hA ⟨ℓ, _, hp.prime, ?_, rfl⟩ (Nat.ordProj_dvd h ℓ)
        exact hp.factorization_pos_of_dvd (by omega) hd
    · exact one_mem _

/-- `(h / ℓ) · ℓ ∣ lcm(h / ℓ, d)` once `ℓ^(v_ℓ h) ∣ d`: the degree of the top generator forces
the top step to have degree `ℓ`. -/
theorem dvd_lcm_top {h ℓ d : ℕ} (hh : h ≠ 0) (hℓ : ℓ.Prime) (hd : ℓ ∣ h)
    (hpow : ℓ ^ h.factorization ℓ ∣ d) : h / ℓ * ℓ ∣ Nat.lcm (h / ℓ) d := by
  rw [Nat.div_mul_cancel hd]
  have hu : h / ℓ ^ h.factorization ℓ ∣ h / ℓ := by
    have hn : h.factorization ℓ ≠ 0 := (hℓ.factorization_pos_of_dvd hh hd).ne'
    have e : h = ℓ * (ℓ ^ (h.factorization ℓ - 1) * (h / ℓ ^ h.factorization ℓ)) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),
        Nat.ordProj_mul_ordCompl_eq_self]
    have e2 : h / ℓ = ℓ ^ (h.factorization ℓ - 1) * (h / ℓ ^ h.factorization ℓ) := by
      conv_lhs => rw [e]
      exact Nat.mul_div_cancel_left _ hℓ.pos
    rw [e2]; exact dvd_mul_left _ _
  have hcop := Nat.coprime_ordCompl hℓ hh
  have := (Nat.Coprime.pow_left (h.factorization ℓ) hcop).symm.mul_dvd_of_dvd_of_dvd
    (hu.trans (Nat.dvd_lcm_left _ _)) (hpow.trans (Nat.dvd_lcm_right _ _))
  rwa [mul_comm, Nat.ordProj_mul_ordCompl_eq_self] at this

/-- **`towerList h` is a tower** (for `α`-closed `h`): over `E = GF(2^(h/ℓ))`, the top generator
`y = κ_{ℓ^n}` satisfies the C++ `kappa_table` rule — `y^ℓ = κ_{ℓ^(n-1)}` or `α_ℓ` (`ℓ` odd), or
`y² = y + ∏ κ_{2^j}` (`ℓ = 2`, (1.5)) — and its degree forces `[E(y) : E] = ℓ`. -/
theorem tower_towerList : ∀ (h : ℕ), h ≠ 0 → AlphaClosed h → Tower (towerList h) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro hh hA
    rw [towerList]
    split_ifs with h1
    swap
    · trivial
    obtain ⟨hp, hd, hmax⟩ := topPrime_spec h1
    set ℓ := topPrime h with hℓdef
    set n := h.factorization ℓ with hndef
    have hn : 0 < n := hp.factorization_pos_of_dvd hh hd
    set h' := h / ℓ with hh'def
    have hlt : h' < h := Nat.div_lt_self (by omega) hp.one_lt
    have hh' : h' ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos; omega
    have hA' := alphaClosed_div_topPrime h1 hA
    refine ⟨ih _ hlt hh' hA', fixField h', fun t _ => mono_towerList_mem _ hA' t, ?_⟩
    have := fixField_finite hh'
    have : Fintype (fixField h') := Fintype.ofFinite _
    have hcard := card_fixField (h := h') hh'
    have hvn : h'.factorization ℓ = n - 1 := by
      rw [hh'def, Nat.factorization_div hd]
      simp [hp.factorization_self, hndef]
    have hlcm : h' * ℓ ∣ Nat.lcm h' (deg (kappa (ℓ ^ n) : Nimber.{0})) := by
      refine dvd_lcm_top hh hp hd ?_
      rcases eq_or_ne ℓ 2 with h2 | h2
      · have := deg_kappa_two_pow (n := n) hn
        rw [h2, this, hndef, h2]
      · rw [deg_kappa_odd hp h2 hn]; exact dvd_mul_right _ _
    set y : Nimber.{0} := kappa (ℓ ^ n)
    rcases eq_or_ne ℓ 2 with h2 | h2
    · -- Artin–Schreier step `y² = y + π`
      set π : Nimber.{0} := ∏ i ∈ Finset.Ico 1 n, kappa (2 ^ i)
      have hπ : π ∈ fixField h' := by
        refine prod_mem fun i hi => ?_
        rw [mem_fixField_iff_deg_dvd, Finset.mem_Ico] at *
        rw [deg_kappa_two_pow hi.1]
        refine (Nat.pow_dvd_pow 2 (by omega : i ≤ n - 1)).trans ?_
        rw [← hvn, h2]; exact Nat.ordProj_dvd h' 2
      set b : fixField h' := ⟨π, hπ⟩
      have hy : y ^ 2 = y + π := by
        simp only [y, π]; rw [h2]; exact kappa_two_pow_sq hn
      have hmon : (X ^ 2 - (X + C b) : (fixField h')[X]).Monic :=
        monic_X_pow_sub (by rw [degree_X_add_C]; norm_num)
      have hdeg : (X ^ 2 - (X + C b) : (fixField h')[X]).natDegree = 2 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
      have := linearIndependent_pow_of_dvd (y := y) (fixField h') hcard (X ^ 2 - (X + C b)) hmon
        hdeg (by
          simp only [map_sub, map_pow, map_add, aeval_X, aeval_C]
          exact sub_eq_zero.mpr hy) (by rw [← h2]; exact hlcm)
      rw [h2]; exact this
    · -- Kummer step `y^ℓ = κ_{ℓ^(n-1)}` or `α_ℓ`
      have hyℓ : y ^ ℓ ∈ fixField h' := by
        rw [mem_fixField_iff_deg_dvd]
        rcases Nat.lt_or_ge 1 n with hn1 | hn1
        · have : y ^ ℓ = kappa (ℓ ^ (n - 1)) := by
            simp only [y]; rw [show n = n - 1 + 1 by omega]
            simpa using kappa_pow_prime hp h2 (by omega : 1 ≤ n - 1)
          rw [this]
          refine deg_kappa_dvd_of_alphaClosed hA' ⟨ℓ, _, hp.prime, by omega, rfl⟩ ?_
          rw [← hvn]; exact Nat.ordProj_dvd h' ℓ
        · have : y ^ ℓ = alpha ℓ := by
            simp only [y]; rw [show n = 1 by omega, pow_one]; exact kappa_prime_pow_self hp h2
          rw [this]
          have hα := hA ℓ hp h2 hd
          rw [← Nat.div_mul_cancel hd] at hα
          exact Nat.Coprime.dvd_of_dvd_mul_right ((Nat.Prime.coprime_iff_not_dvd hp).mpr
            (fun h' => (lt_of_dvd_deg_alpha hp h2 hp h').false) |>.symm) hα
      set b : fixField h' := ⟨y ^ ℓ, hyℓ⟩
      exact linearIndependent_pow_of_dvd (y := y) (fixField h') hcard (X ^ ℓ - C b)
        (monic_X_pow_sub_C b hp.ne_zero) (natDegree_X_pow_sub_C (a := b))
        (by
          simp only [map_sub, map_pow, aeval_X, aeval_C]
          exact sub_eq_zero.mpr rfl) hlcm

/-- **The C++ term basis is a basis of `GF(2^h)`** (`h` `α`-closed). The `2^h` subsets of the
terms `mono (towerList h) t`, `t < h`, have distinct sums, and these sums are exactly the
elements of `{y | y^(2^h) = y}`. -/
theorem termBasis {h : ℕ} (hh : h ≠ 0) (hA : AlphaClosed h) :
    (∀ s u : Finset ℕ, s ⊆ Finset.range h → u ⊆ Finset.range h →
      ∑ t ∈ s, mono (towerList h) t = ∑ t ∈ u, mono (towerList h) t → s = u) ∧
    ∀ x : Nimber.{0}, x ∈ fixField h ↔
      ∃ s ⊆ Finset.range h, ∑ t ∈ s, mono (towerList h) t = x := by
  classical
  have hT := tower_towerList h hh hA
  have hc := tcount_towerList h hh
  have hinj : ∀ s u : Finset ℕ, s ⊆ Finset.range h → u ⊆ Finset.range h →
      ∑ t ∈ s, mono (towerList h) t = ∑ t ∈ u, mono (towerList h) t → s = u :=
    fun s u hs hu => tower_sum_injective hT
      (fun t ht => by rw [hc]; exact Finset.mem_range.mp (hs ht))
      (fun t ht => by rw [hc]; exact Finset.mem_range.mp (hu ht))
  refine ⟨hinj, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · -- counting: `2^h` distinct sums inside a set of size `2^h`
    set f : Finset ℕ → Nimber.{0} := fun s => ∑ t ∈ s, mono (towerList h) t
    set S := (Finset.range h).powerset.image f
    have hScard : S.card = 2 ^ h := by
      rw [Finset.card_image_of_injOn (fun s hs u hu e => hinj s u
        (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp hu) e), Finset.card_powerset,
        Finset.card_range]
    have hsub : (S : Set Nimber.{0}) ⊆ {y | y ^ 2 ^ h = y} := by
      intro y hy
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy
      exact sum_mem fun t _ => mono_towerList_mem h hA t
    obtain ⟨hfin, hle⟩ := finite_ncard_fix hh
    have heq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [Set.ncard_coe_finset, hScard]; exact hle) hfin
    have : x ∈ (S : Set Nimber.{0}) := heq ▸ hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp this
    exact ⟨s, Finset.mem_powerset.mp hs, rfl⟩
  · rintro ⟨s, -, rfl⟩
    exact sum_mem fun t _ => mono_towerList_mem h hA t

/-! ## README caveat 2 without hypotheses: `hD` holds for the true degrees -/

/-- C++ `finite_components(p, ·)` for the finite summand `s`: `{}` if `s ≤ 1`, else
`{2, 4, …, 2^(K+1)}` with `K = msb(msb(s))` (the chain of `2^(K+1)`). -/
noncomputable def finComps (s : ℕ) : Set ℕ :=
  if s ≤ 1 then ∅ else chainSet (2 ^ (Nat.log 2 (Nat.log 2 s) + 1))

/-- `s < 2^(2^(K+1))` for `K = msb(msb(s))`: the finite components cover `s`. -/
theorem lt_two_pow_two_pow_log_log (s : ℕ) : s < 2 ^ 2 ^ (Nat.log 2 (Nat.log 2 s) + 1) := by
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.log 2 s)
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)

/-- The degree of the finite summand divides the term count of its finite components. -/
theorem deg_natCast_dvd_finComps (s : ℕ) :
    deg (∗(s : Ordinal) : Nimber.{0}) ∣ termCountSet (finComps s) := by
  unfold finComps
  split_ifs with hs
  · have : termCountSet (∅ : Set ℕ) = 1 := by simp [termCountSet]
    rw [this]
    simpa using deg_natCast_dvd (j := 0) (by simp; omega)
  · rw [termCountSet_chainSet ⟨2, _, Nat.prime_two.prime, Nat.succ_pos _, rfl⟩]
    exact deg_natCast_dvd (lt_two_pow_two_pow_log_log s)

section TrueDegrees

variable {m : ℕ → ℕ} {F : ℕ → Set ℕ}

/-- The finite components are C++ `finite_components` sets, and for odd `ℓ` the ones for the
true excess `m ℓ` (`F 2` comes from the hard-coded `excess(2)`). -/
def FinTrue (m : ℕ → ℕ) (F : ℕ → Set ℕ) : Prop :=
  (∀ ℓ, ∃ s, F ℓ = finComps s) ∧
    ∀ ℓ, ℓ.Prime → ℓ ≠ 2 → F ℓ = finComps (headFin (kappaSet degKappaH (ordTwo ℓ)) + m ℓ)

theorem finComps_finite (s : ℕ) : (finComps s).Finite := by
  unfold finComps chainSet; split_ifs
  · exact Set.finite_empty
  · exact (Set.finite_Icc _ _).image _

/-- Elements of `finite_components` are `2^j`, `j ≥ 1`, closed downwards. -/
theorem mem_finComps {s c : ℕ} (hc : c ∈ finComps s) :
    ∃ j, 1 ≤ j ∧ c = 2 ^ j ∧ ∀ i, 1 ≤ i → i ≤ j → 2 ^ i ∈ finComps s := by
  unfold finComps at *
  split_ifs at hc ⊢ with hs
  · exact absurd hc (Set.notMem_empty _)
  obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hc
  have hmin : (2 ^ (Nat.log 2 (Nat.log 2 s) + 1)).minFac = 2 := minFac_two_pow_succ _
  rw [hmin] at hj2 ⊢
  refine ⟨j, hj1, rfl, fun i hi1 hi2 => ⟨i, ⟨hi1, ?_⟩, ?_⟩⟩
  · rw [hmin]; exact hi2.trans hj2
  · simp only [hmin]

theorem FinTrue.finite (hF : FinTrue m F) (ℓ : ℕ) : (F ℓ).Finite := by
  obtain ⟨s, hs⟩ := hF.1 ℓ; rw [hs]; exact finComps_finite s

theorem FinTrue.finOK (hF : FinTrue m F) : FinOK F := by
  intro ℓ c hc
  obtain ⟨s, hs⟩ := hF.1 ℓ
  rw [hs] at hc
  obtain ⟨j, hj, rfl, -⟩ := mem_finComps hc
  exact ⟨j - 1, by rw [Nat.sub_add_cancel hj]⟩

/-- `m ℓ` is Lenstra's excess of `ℓ`: `α_ℓ = [κ_{f(ℓ)} + m]`. -/
def ExcessTrue (m : ℕ → ℕ) : Prop :=
  ∀ ℓ, ℓ.Prime → ℓ ≠ 2 → alpha ℓ = ∗((kappaH (ordTwo ℓ)).val + m ℓ)

/-- **`d(κ_q)` divides the term count of `primitive_components(q)`**, when `degree()` returns
true degrees and the excesses are right. Strong induction on `q`: the chain gives `q`, and `α_ℓ`
is a sum of `κ_{q₁}` (`q₁ ∈ Q(f(ℓ))`, smaller) and the finite summand, covered by
`finite_components`. -/
theorem deg_kappa_dvd_termCount (hF : FinTrue m F) (hm : ExcessTrue m) :
    ∀ q, IsPrimePow q →
      deg (kappa q : Nimber.{0}) ∣ termCountSet {c | PrimComp degKappaH F q c} := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    set T := termCountSet {c | PrimComp degKappaH F q c}
    have hfin := primComp_finite (D := degKappaH) hF.finite hq
    have hchain : q ∣ T := by
      rw [← termCountSet_chainSet hq]
      refine termCountSet_dvd_of_subset hfin ?_
      rintro c ⟨i, ⟨hi1, hi2⟩, rfl⟩
      exact PrimComp.chain hi1 hi2
    obtain ⟨ℓ, n, hℓ', hn, rfl⟩ := hq
    have hℓ := hℓ'.nat_prime
    have hmin : (ℓ ^ n).minFac = ℓ := hℓ.pow_minFac hn.ne'
    rcases eq_or_ne ℓ 2 with rfl | hℓ2
    · rwa [deg_kappa_two_pow hn]
    rw [deg_kappa_odd hℓ hℓ2 hn]
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hαT : deg (alpha ℓ) ∣ T := by
      rw [← mem_fixField_iff_deg_dvd, alpha_eq_oddSum_add_finiteSummand hℓ hℓ2 (hm ℓ hℓ hℓ2)]
      refine add_mem ?_ ?_
      · -- the odd `κ_{q₁}`
        refine list_sum_mem fun x hx => ?_
        obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp hx
        have hq1Q : q1 ∈ kappaSet degKappaH (ordTwo ℓ) := (List.mem_filter.mp hq1).1
        have hq1S : q1 ∈ qSet degKappaH ℓ := by simpa [qSet, hℓ2] using hq1Q
        have hq1pp := (mem_kappaSet degKappaH hq1Q).2 (two_le_ordTwo hℓ2)
        have hq1le : q1 < ℓ ^ n := by
          have h1 := Nat.le_of_dvd (by have := two_le_ordTwo (p := ℓ) hℓ2; omega)
            (mem_kappaSet degKappaH hq1Q).1
          have h2 := Nat.le_of_dvd (by have := hℓ.two_le; omega) (ordTwo_dvd_sub_one (p := ℓ) hℓ2)
          have h3 := Nat.le_self_pow hn.ne' ℓ
          have := hℓ.two_le
          omega
        rw [mem_fixField_iff_deg_dvd]
        refine (ih q1 hq1le hq1pp).trans
          (termCountSet_dvd_of_subset hfin fun c hc => ?_)
        exact PrimComp.sub (by rw [hmin]; exact hq1S) hc
      · -- the finite summand
        rw [mem_fixField_iff_deg_dvd]
        refine (deg_natCast_dvd_finComps _).trans
          (termCountSet_dvd_of_subset hfin fun c hc => ?_)
        rw [← hF.2 ℓ hℓ hℓ2] at hc
        exact PrimComp.fin (by rw [hmin]; exact hc)
    have hcop : Nat.Coprime (ℓ ^ n) (deg (alpha ℓ)) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr
        fun h => (lt_of_dvd_deg_alpha hℓ hℓ2 hℓ h).false)
    exact hcop.mul_dvd_of_dvd_of_dvd hchain hαT

/-- **`Components.hD` holds** for the true degrees `D = degKappaH`: `d(κ_g)` divides the term
count of the algebra C++ builds for `kappa_set(g)`. -/
theorem hD_true (hF : FinTrue m F) (hm : ExcessTrue m) :
    ∀ g, 2 ≤ g → degKappaH g ∣ termCountSet (compSet degKappaH F (kappaSet degKappaH g)) := by
  intro g hg
  have hQ : ∀ q ∈ kappaSet degKappaH g, IsPrimePow q := fun q hq =>
    (mem_kappaSet degKappaH hq).2 hg
  have hfin := compSet_finite (D := degKappaH) hF.finite hQ
  set T := termCountSet (compSet degKappaH F (kappaSet degKappaH g))
  rw [degKappaH, ← mem_fixField_iff_deg_dvd, kappaH_eq_sum hg]
  refine list_sum_mem fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  rw [mem_fixField_iff_deg_dvd]
  exact (deg_kappa_dvd_termCount hF hm q (hQ q hq)).trans
    (termCountSet_dvd_of_subset hfin fun c hc => ⟨q, hq, hc⟩)

/-- **README caveat 2, unconditionally** (given the true excesses): `f(p) ∣ T` for the algebra
`excess(p)` builds, so `div_2_pow_min_1(p, T)` never fails. -/
theorem ordTwo_dvd_termCount_excess_true (hF : FinTrue m F) (hm : ExcessTrue m) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ordTwo p ∣ termCountSet {c | ExcessComp degKappaH F p c} :=
  ordTwo_dvd_termCount_excess hF.finite (hD_true hF hm) hp hp2

/-! ### The algebras C++ builds are `GF(2^T)` with the `towerList T` basis -/

/-- A set of components closed downwards along chains: `ℓ^i ∈ C → ℓ, …, ℓ^i ∈ C`. -/
def DownClosed (C : Set ℕ) : Prop :=
  ∀ c ∈ C, IsPrimePow c ∧ ∀ j, 1 ≤ j → j ≤ c.factorization c.minFac → c.minFac ^ j ∈ C

theorem termCountSet_ne_zero {C : Set ℕ} (hC : C.Finite) : termCountSet C ≠ 0 := by
  unfold termCountSet
  rw [finprod_mem_eq_finite_toFinset_prod _ hC]
  exact Finset.prod_ne_zero_iff.mpr fun c _ => (Nat.minFac_pos c).ne'

/-- **A downward-closed set of components is the set of prime-power divisors of its term
count**: so its monomials are exactly those of `towerList T`. -/
theorem eq_ppDivisors {C : Set ℕ} (hC : C.Finite) (hD : DownClosed C) :
    C = {c | IsPrimePow c ∧ c ∣ termCountSet C} := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨hpp, hdown⟩ := hD c hc
    refine ⟨hpp, ?_⟩
    rw [← termCountSet_chainSet hpp]
    exact termCountSet_dvd_of_subset hC (by rintro _ ⟨j, ⟨h1, h2⟩, rfl⟩; exact hdown j h1 h2)
  · rintro ⟨hpp, hdvd⟩
    obtain ⟨ℓ, i, hℓ', hi, rfl⟩ := hpp
    have hℓ := hℓ'.nat_prime
    by_contra hni
    set S := hC.toFinset
    have hT : termCountSet C = ∏ c ∈ S, c.minFac := by
      unfold termCountSet; rw [finprod_mem_eq_finite_toFinset_prod _ hC]
    have hv : (termCountSet C).factorization ℓ = (S.filter fun c => c.minFac = ℓ).card := by
      rw [hT, Nat.factorization_prod (fun c _ => (Nat.minFac_pos c).ne'), Finset.sum_apply',
        Finset.card_filter]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcpp := (hD c (hC.mem_toFinset.mp hc)).1
      rw [(Nat.minFac_prime hcpp.ne_one).factorization, Finsupp.single_apply]
    -- the `ℓ`-components are `ℓ^j` with `j < i`
    have hsmall : ∀ c ∈ S.filter (fun c => c.minFac = ℓ), c.factorization ℓ ∈ Finset.Icc 1 (i - 1) := by
      intro c hc
      obtain ⟨hcS, hcm⟩ := Finset.mem_filter.mp hc
      obtain ⟨hcpp, hdown⟩ := hD c (hC.mem_toFinset.mp hcS)
      have hpos : 1 ≤ c.factorization ℓ := by
        rw [← hcm]
        exact (Nat.minFac_prime hcpp.ne_one).factorization_pos_of_dvd hcpp.ne_zero
          (Nat.minFac_dvd c)
      rw [Finset.mem_Icc]
      refine ⟨hpos, ?_⟩
      by_contra hge
      have := hdown i hi (by rw [hcm]; omega)
      rw [hcm] at this
      exact hni this
    have hinj : Set.InjOn (fun c => c.factorization ℓ)
        (S.filter fun c => c.minFac = ℓ : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      have ea := (hD a (hC.mem_toFinset.mp ha.1)).1.minFac_pow_factorization_eq
      have eb := (hD b (hC.mem_toFinset.mp hb.1)).1.minFac_pow_factorization_eq
      rw [ha.2] at ea; rw [hb.2] at eb
      rw [← ea, ← eb]; exact congrArg _ hab
    have hcard := Finset.card_le_card_of_injOn _ hsmall hinj
    rw [Nat.card_Icc] at hcard
    have := (hℓ.pow_dvd_iff_le_factorization (termCountSet_ne_zero hC)).mp hdvd
    omega

variable (hF : FinTrue m F) (hm : ExcessTrue m)
include hF

/-- Components of `primitive_components(q)` are prime powers, closed downwards. -/
theorem primComp_down {q c : ℕ} (h : PrimComp degKappaH F q c) (hq : IsPrimePow q) :
    IsPrimePow c ∧ ∀ j, 1 ≤ j → j ≤ c.factorization c.minFac →
      PrimComp degKappaH F q (c.minFac ^ j) := by
  induction h with
  | @chain q i hi hin =>
    have hℓ := Nat.minFac_prime hq.ne_one
    have hmin : (q.minFac ^ i).minFac = q.minFac := hℓ.pow_minFac (by omega)
    refine ⟨⟨_, _, hℓ.prime, hi, rfl⟩, fun j hj1 hj2 => ?_⟩
    rw [hmin, hℓ.factorization_pow, Finsupp.single_eq_same] at *
    exact PrimComp.chain hj1 (hj2.trans hin)
  | @sub q q1 c hq1 h ih =>
    obtain ⟨hpp, -⟩ := mem_qSet (Nat.minFac_prime hq.ne_one) hq1
    obtain ⟨hc, hdown⟩ := ih hpp
    exact ⟨hc, fun j h1 h2 => PrimComp.sub hq1 (hdown j h1 h2)⟩
  | @fin q c hc =>
    obtain ⟨s, hs⟩ := hF.1 q.minFac
    rw [hs] at hc
    obtain ⟨j, hj, rfl, hdown⟩ := mem_finComps hc
    have h2 : (2 ^ j).minFac = 2 := by
      rw [← Nat.sub_add_cancel hj]; exact minFac_two_pow_succ _
    refine ⟨⟨2, j, Nat.prime_two.prime, hj, rfl⟩, fun i h1 h2' => ?_⟩
    rw [h2, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at *
    exact PrimComp.fin (by rw [hs]; exact hdown i h1 h2')

/-- An odd component `c` of `primitive_components(q)` sits in a sub-algebra
`primitive_components(q')` with the same prime. -/
theorem primComp_source {q c : ℕ} (h : PrimComp degKappaH F q c) (hq : IsPrimePow q)
    (hc2 : c.minFac ≠ 2) :
    ∃ q', IsPrimePow q' ∧ q'.minFac = c.minFac ∧
      ∀ c', PrimComp degKappaH F q' c' → PrimComp degKappaH F q c' := by
  induction h with
  | @chain q i hi hin =>
    have hℓ := Nat.minFac_prime hq.ne_one
    exact ⟨q, hq, (hℓ.pow_minFac (by omega)).symm, fun _ h => h⟩
  | @sub q q1 c hq1 h ih =>
    obtain ⟨hpp, -⟩ := mem_qSet (Nat.minFac_prime hq.ne_one) hq1
    obtain ⟨q', h1, h2, h3⟩ := ih hpp hc2
    exact ⟨q', h1, h2, fun c' h' => PrimComp.sub hq1 (h3 c' h')⟩
  | @fin q c hc =>
    obtain ⟨j, rfl⟩ := hF.finOK _ c hc
    exact absurd (minFac_two_pow_succ j) hc2

include hm

/-- The component set of an algebra C++ builds: `⋃_{q ∈ Q} primitive_components(q) ∪ X`, with
`X` a `finite_components` set (`F p` for `excess(p)`, empty for `kappa_set(g)`). -/
def algSet (F : ℕ → Set ℕ) (Q : List ℕ) (X : Set ℕ) : Set ℕ :=
  {c | (∃ q ∈ Q, PrimComp degKappaH F q c) ∨ c ∈ X}

/-- **The algebras C++ builds are fields with the `towerList` basis.** For a list `Q` of prime
powers and a `finite_components` set `X`, the components `C` of the algebra are the prime-power
divisors of its term count `T`, and `T` is `α`-closed; so by `termBasis` its `T` terms are an
`𝔽₂`-basis of `GF(2^T)` in which `κ_q^ℓ` reduces as `kappa_table` says. -/
theorem algSet_spec {Q : List ℕ} (hQ : ∀ q ∈ Q, IsPrimePow q) (s : ℕ) :
    let C := algSet F Q (finComps s)
    C.Finite ∧ termCountSet C ≠ 0 ∧ C = {c | IsPrimePow c ∧ c ∣ termCountSet C} ∧
      AlphaClosed (termCountSet C) := by
  intro C
  have hfin : C.Finite := by
    refine ((compSet_finite (D := degKappaH) hF.finite hQ).union (finComps_finite s)).subset ?_
    rintro c (⟨q, hq, hc⟩ | hc)
    · exact Or.inl ⟨q, hq, hc⟩
    · exact Or.inr hc
  have hdown : DownClosed C := by
    rintro c (⟨q, hq, hc⟩ | hc)
    · obtain ⟨h1, h2⟩ := primComp_down hF hc (hQ q hq)
      exact ⟨h1, fun j a b => Or.inl ⟨q, hq, h2 j a b⟩⟩
    · obtain ⟨j, hj, rfl, hd⟩ := mem_finComps hc
      have h2 : (2 ^ j).minFac = 2 := by
        rw [← Nat.sub_add_cancel hj]; exact minFac_two_pow_succ _
      refine ⟨⟨2, j, Nat.prime_two.prime, hj, rfl⟩, fun i h1 h2' => Or.inr ?_⟩
      rw [h2, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at *
      exact hd i h1 h2'
  refine ⟨hfin, termCountSet_ne_zero hfin, eq_ppDivisors hfin hdown, ?_⟩
  intro p hp hp2 hpT
  -- `p` is the prime of some component `c`
  have hT : termCountSet C = ∏ c ∈ hfin.toFinset, c.minFac := by
    unfold termCountSet; rw [finprod_mem_eq_finite_toFinset_prod _ hfin]
  rw [hT] at hpT
  obtain ⟨c, hcS, hpc⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpT
  have hcC := hfin.mem_toFinset.mp hcS
  have hcpp := (hdown c hcC).1
  have hpc' : c.minFac = p :=
    ((Nat.prime_dvd_prime_iff_eq hp (Nat.minFac_prime hcpp.ne_one)).mp hpc).symm
  rcases hcC with ⟨q, hq, hc⟩ | hc
  · obtain ⟨q', hq'pp, hq'm, hsub⟩ := primComp_source hF hc (hQ q hq) (by rw [hpc']; exact hp2)
    have h1 := deg_kappa_dvd_termCount hF hm q' hq'pp
    obtain ⟨n, hn, hq'n⟩ : ∃ n, 1 ≤ n ∧ q' = p ^ n := by
      obtain ⟨ℓ, n, hℓ, hn, rfl⟩ := hq'pp
      rw [hℓ.nat_prime.pow_minFac hn.ne', hpc'] at hq'm
      exact ⟨n, hn, by rw [hq'm]⟩
    rw [hq'n, deg_kappa_odd hp hp2 hn] at h1
    refine (dvd_mul_left _ _).trans (h1.trans (termCountSet_dvd_of_subset hfin ?_))
    intro c' hc'
    exact Or.inl ⟨q, hq, hsub c' (hq'n ▸ hc')⟩
  · obtain ⟨j, hj, rfl, -⟩ := mem_finComps hc
    have : (2 ^ j).minFac = 2 := by rw [← Nat.sub_add_cancel hj]; exact minFac_two_pow_succ _
    exact absurd (hpc'.symm.trans this) hp2

/-- **`excess(p)`'s algebra is `GF(2^T)` with the C++ term basis.** -/
theorem excess_algebra_termBasis {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let T := termCountSet {c | ExcessComp degKappaH F p c}
    (∀ s u : Finset ℕ, s ⊆ Finset.range T → u ⊆ Finset.range T →
      ∑ t ∈ s, mono (towerList T) t = ∑ t ∈ u, mono (towerList T) t → s = u) ∧
    ∀ x : Nimber.{0}, x ∈ fixField T ↔
      ∃ s ⊆ Finset.range T, ∑ t ∈ s, mono (towerList T) t = x := by
  intro T
  have hQ : ∀ q ∈ qSet degKappaH p, IsPrimePow q := fun q hq => (mem_qSet hp hq).1
  have hE : {c | ExcessComp degKappaH F p c} = algSet F (qSet degKappaH p) (F p) := rfl
  rw [hF.2 p hp hp2] at hE
  obtain ⟨-, hT0, -, hA⟩ := algSet_spec hF hm hQ (headFin (kappaSet degKappaH (ordTwo p)) + m p)
  rw [← hE] at hT0 hA
  exact termBasis hT0 hA

/-- **The algebra `kappa_set(g)` is evaluated in is `GF(2^T)` with the C++ term basis.** -/
theorem kappaSet_algebra_termBasis {g : ℕ} (hg : 2 ≤ g) :
    let T := termCountSet (compSet degKappaH F (kappaSet degKappaH g))
    (∀ s u : Finset ℕ, s ⊆ Finset.range T → u ⊆ Finset.range T →
      ∑ t ∈ s, mono (towerList T) t = ∑ t ∈ u, mono (towerList T) t → s = u) ∧
    ∀ x : Nimber.{0}, x ∈ fixField T ↔
      ∃ s ⊆ Finset.range T, ∑ t ∈ s, mono (towerList T) t = x := by
  intro T
  have hQ : ∀ q ∈ kappaSet degKappaH g, IsPrimePow q := fun q hq =>
    (mem_kappaSet degKappaH hq).2 hg
  have hE : compSet degKappaH F (kappaSet degKappaH g) =
      algSet F (kappaSet degKappaH g) (finComps 0) := by
    ext c; simp [compSet, algSet, finComps]
  obtain ⟨-, hT0, -, hA⟩ := algSet_spec hF hm hQ 0
  rw [← hE] at hT0 hA
  exact termBasis hT0 hA

end TrueDegrees

end TransfiniteNim
