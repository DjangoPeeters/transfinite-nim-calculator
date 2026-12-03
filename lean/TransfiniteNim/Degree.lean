import Mathlib

/-!
# Degrees of sums in characteristic 2

C++ `impartial_term_algebra::degree(a)` returns the least `m ≥ 1` with `a ^ (2^m) = a`, i.e. the
minimal period of squaring at `a` — which, for an element of a finite field of characteristic 2,
is `[F₂(a) : F₂]`. We define `deg a` that way and prove:

* `deg_add_dvd_lcm`, `deg_dvd_lcm_deg_add`: `deg (a + b) ∣ lcm (deg a) (deg b)` and
  `deg a ∣ lcm (deg (a + b)) (deg b)` (since `a = (a + b) + b` in characteristic 2).
* `deg_add_eq_lcm`: **if for every prime `ℓ` the `ℓ`-adic valuations of `deg a` and `deg b`
  differ (or are both 0), then `deg (a + b) = lcm (deg a) (deg b)`.**

This is the "unique max valuation" condition checked by `scripts/check_conjectures.py`; whenever
it holds, `kappa_set`'s brute-force `degree()` can be replaced by an lcm.
-/

namespace TransfiniteNim

open Function

variable {K : Type*} [CommRing K]

/-- Squaring. -/
def sq (x : K) : K := x ^ 2

/-- C++ `impartial_term_algebra::degree`: the least `m ≥ 1` with `a ^ (2 ^ m) = a`
(`0` if there is none). -/
noncomputable def deg (a : K) : ℕ := minimalPeriod (sq (K := K)) a

theorem sq_iterate (m : ℕ) (a : K) : (sq (K := K))^[m] a = a ^ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply', ih, sq, ← pow_mul, pow_succ]

theorem isPeriodicPt_sq_iff (m : ℕ) (a : K) : IsPeriodicPt (sq (K := K)) m a ↔ a ^ 2 ^ m = a := by
  rw [IsPeriodicPt, IsFixedPt, sq_iterate]

/-- `a ^ (2^m) = a` iff `deg a ∣ m`. -/
theorem pow_two_pow_eq_self_iff (m : ℕ) (a : K) : a ^ 2 ^ m = a ↔ deg a ∣ m := by
  rw [← isPeriodicPt_sq_iff, deg, isPeriodicPt_iff_minimalPeriod_dvd]

variable [CharP K 2]

theorem pow_two_pow_add (m : ℕ) (a b : K) : (a + b) ^ 2 ^ m = a ^ 2 ^ m + b ^ 2 ^ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow a b 2 m

theorem add_add_cancel (a b : K) : a + b + b = a := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem deg_add_dvd_lcm (a b : K) : deg (a + b) ∣ Nat.lcm (deg a) (deg b) := by
  rw [← pow_two_pow_eq_self_iff, pow_two_pow_add,
    (pow_two_pow_eq_self_iff _ a).mpr (Nat.dvd_lcm_left _ _),
    (pow_two_pow_eq_self_iff _ b).mpr (Nat.dvd_lcm_right _ _)]

theorem deg_dvd_lcm_deg_add (a b : K) : deg a ∣ Nat.lcm (deg (a + b)) (deg b) := by
  have := deg_add_dvd_lcm (a + b) b
  rwa [add_add_cancel] at this

/-- Pure arithmetic core of `deg_add_eq_lcm`. -/
theorem lcm_eq_of_unique_max {x y z : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : z ∣ Nat.lcm x y) (h2 : x ∣ Nat.lcm z y) (h3 : y ∣ Nat.lcm z x)
    (hcond : ∀ ℓ, x.factorization ℓ = y.factorization ℓ → x.factorization ℓ = 0) :
    z = Nat.lcm x y := by
  have hL : Nat.lcm x y ≠ 0 := Nat.lcm_ne_zero hx hy
  have hz : z ≠ 0 := by rintro rfl; exact hL (zero_dvd_iff.mp h1)
  refine Nat.dvd_antisymm h1 ((Nat.factorization_le_iff_dvd hL hz).mp ?_)
  rw [Nat.factorization_lcm hx hy]
  have e2 := (Nat.factorization_le_iff_dvd hx (Nat.lcm_ne_zero hz hy)).mpr h2
  have e3 := (Nat.factorization_le_iff_dvd hy (Nat.lcm_ne_zero hz hx)).mpr h3
  rw [Nat.factorization_lcm hz hy] at e2
  rw [Nat.factorization_lcm hz hx] at e3
  intro ℓ
  have a2 := e2 ℓ
  have a3 := e3 ℓ
  have c := hcond ℓ
  simp only [Finsupp.sup_apply] at a2 a3 ⊢
  omega

/-- **Degree of a sum.** If `deg a, deg b ≠ 0` and at every prime the valuations of `deg a` and
`deg b` differ (or both vanish), then `deg (a + b) = lcm (deg a) (deg b)`. -/
theorem deg_add_eq_lcm {a b : K} (ha : deg a ≠ 0) (hb : deg b ≠ 0)
    (hcond : ∀ ℓ, (deg a).factorization ℓ = (deg b).factorization ℓ →
      (deg a).factorization ℓ = 0) :
    deg (a + b) = Nat.lcm (deg a) (deg b) := by
  refine lcm_eq_of_unique_max ha hb (deg_add_dvd_lcm a b) (deg_dvd_lcm_deg_add a b) ?_ hcond
  have := deg_dvd_lcm_deg_add b a
  rwa [add_comm b a] at this

omit [CharP K 2] in
/-- `deg 0 = 1`, since `0 ^ 2 = 0`. -/
theorem deg_zero : deg (0 : K) = 1 := by
  rw [deg, Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt, sq]; simp

/-- A prime dividing neither `deg a` nor `deg b` does not divide `deg (a + b)`. This is the
inductive step behind "`ℓ ∤ deg α_ℓ`": α_ℓ is a sum of terms whose degrees avoid `ℓ`. -/
theorem not_dvd_deg_add {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : K} (ha : ¬ ℓ ∣ deg a)
    (hb : ¬ ℓ ∣ deg b) : ¬ ℓ ∣ deg (a + b) := by
  intro h
  have := (h.trans (deg_add_dvd_lcm a b)).trans (Nat.lcm_dvd_mul _ _)
  rcases (Nat.Prime.dvd_mul hℓ).mp this with h' | h'
  · exact ha h'
  · exact hb h'

/-- Same for a finite sum. -/
theorem not_dvd_deg_sum {ι : Type*} {ℓ : ℕ} (hℓ : ℓ.Prime) (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, ¬ ℓ ∣ deg (f i)) : ¬ ℓ ∣ deg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, deg_zero]
    exact hℓ.not_dvd_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact not_dvd_deg_add hℓ (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- In a finite field of characteristic 2 every element has positive degree
(`a ^ |K| = a` and `|K| = 2 ^ n`). -/
theorem deg_ne_zero {F : Type*} [Field F] [Finite F] [CharP F 2] (a : F) : deg a ≠ 0 := by
  have := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  have hpow : a ^ 2 ^ (n : ℕ) = a := by rw [← hn]; exact FiniteField.pow_card a
  intro h0
  have := (pow_two_pow_eq_self_iff _ a).mp hpow
  rw [h0, zero_dvd_iff] at this
  exact n.ne_zero this

/-- `deg_add_eq_lcm` in a finite field, where the nonvanishing hypotheses are automatic. -/
theorem deg_add_eq_lcm_of_finite {F : Type*} [Field F] [Finite F] [CharP F 2] {a b : F}
    (hcond : ∀ ℓ, (deg a).factorization ℓ = (deg b).factorization ℓ →
      (deg a).factorization ℓ = 0) :
    deg (a + b) = Nat.lcm (deg a) (deg b) :=
  deg_add_eq_lcm (deg_ne_zero a) (deg_ne_zero b) hcond

/-! ### One prime at a time

`kappa_set(h)` only needs to know whether `q ∣ deg κ(g)`, where `q = ℓ ^ e`. That depends only
on the `ℓ`-adic valuation of `deg κ(g)`, so ties at *other* primes don't matter. -/

/-- Upper bound: `v_ℓ(deg (a + b)) ≤ max (v_ℓ(deg a)) (v_ℓ(deg b))`. -/
theorem factorization_deg_add_le {a b : K} (ha : deg a ≠ 0) (hb : deg b ≠ 0) (ℓ : ℕ) :
    deg (a + b) ≠ 0 ∧
      (deg (a + b)).factorization ℓ ≤ max ((deg a).factorization ℓ) ((deg b).factorization ℓ) := by
  have hL : Nat.lcm (deg a) (deg b) ≠ 0 := Nat.lcm_ne_zero ha hb
  have h1 := deg_add_dvd_lcm a b
  have hz : deg (a + b) ≠ 0 := by rintro h; rw [h, zero_dvd_iff] at h1; exact hL h1
  refine ⟨hz, ?_⟩
  have := (Nat.factorization_le_iff_dvd hz hL).mpr h1 ℓ
  rwa [Nat.factorization_lcm ha hb, Finsupp.sup_apply] at this

/-- **Strict maximum at one prime.** If `v_ℓ(deg b) < v_ℓ(deg a)` then
`v_ℓ(deg (a + b)) = v_ℓ(deg a)`. -/
theorem factorization_deg_add_of_lt {a b : K} (ha : deg a ≠ 0) (hb : deg b ≠ 0) {ℓ : ℕ}
    (h : (deg b).factorization ℓ < (deg a).factorization ℓ) :
    (deg (a + b)).factorization ℓ = (deg a).factorization ℓ := by
  obtain ⟨hz, hle⟩ := factorization_deg_add_le ha hb ℓ
  have h2 := deg_dvd_lcm_deg_add a b
  have e2 := (Nat.factorization_le_iff_dvd ha (Nat.lcm_ne_zero hz hb)).mpr h2 ℓ
  rw [Nat.factorization_lcm hz hb, Finsupp.sup_apply] at e2
  simp only [max_def] at hle e2
  split_ifs at hle e2 <;> omega

/-- Sums whose terms all have `ℓ`-valuation `< V` (with `0 < V`) still do. -/
theorem factorization_deg_sum_lt {ι : Type*} (s : Finset ι) (f : ι → K) {ℓ V : ℕ} (hV : 0 < V)
    (hf : ∀ i ∈ s, deg (f i) ≠ 0 ∧ (deg (f i)).factorization ℓ < V) :
    deg (∑ i ∈ s, f i) ≠ 0 ∧ (deg (∑ i ∈ s, f i)).factorization ℓ < V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deg_zero, hV]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨hfi0, hfiV⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs0, hsV⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨hz, hle⟩ := factorization_deg_add_le hfi0 hs0 ℓ
    exact ⟨hz, lt_of_le_of_lt hle (max_lt hfiV hsV)⟩

/-- **Unique maximum at one prime.** If one term `f i` has strictly larger `ℓ`-valuation of its
degree than every other term, the sum's degree has that same `ℓ`-valuation. This is the rule
the C++ shortcut in `kappa_set` uses, one prime at a time. -/
theorem factorization_deg_sum_of_unique_max {ι : Type*} (s : Finset ι) (f : ι → K) {ℓ : ℕ}
    {i : ι} (hi : i ∈ s) (hfi : deg (f i) ≠ 0)
    (hrest : ∀ j ∈ s, j ≠ i → deg (f j) ≠ 0 ∧
      (deg (f j)).factorization ℓ < (deg (f i)).factorization ℓ) :
    (deg (∑ j ∈ s, f j)).factorization ℓ = (deg (f i)).factorization ℓ := by
  classical
  rw [← Finset.add_sum_erase s f hi]
  rcases Nat.eq_zero_or_pos ((deg (f i)).factorization ℓ) with hV | hV
  · -- valuation 0: every other term would need negative valuation, so there are none
    have hempty : s.erase i = ∅ := by
      ext j
      simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
      intro hj hjs
      have := (hrest j hjs hj).2
      omega
    simp [hempty]
  · obtain ⟨hs0, hsV⟩ := factorization_deg_sum_lt (s.erase i) f hV
      fun j hj => hrest j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    exact factorization_deg_add_of_lt hfi hs0 hsV

end TransfiniteNim
