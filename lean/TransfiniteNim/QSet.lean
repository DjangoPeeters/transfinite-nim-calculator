import TransfiniteNim.Sharpness
import TransfiniteNim.TermAlgebra

/-!
# Structure of the Q-sets

`Q(h) = kappa_set(h)` peels off `q`, the full power of the smallest prime of `h`, and keeps it
iff `q ∤ d(κ_g)`, `g = h/q`. This file bounds `d(κ_h)` by `α`-closed numbers, which turns the
membership rule into arithmetic of the orders `f(ℓ) = ord_ℓ(2)`:

* `degKappaH_dvd_of_alphaClosed`: `d(κ_h)` divides every `α`-closed multiple of `h`
  (`κ_h = Σ_{q ∈ Q(h)} κ_q`, and each `κ_q` lies in `GF(2^n)` for `α`-closed `n` with `q ∣ n`).
* `mem_kappaSet_of_not_dvd`: so if `q` does not divide some `α`-closed multiple of `g`,
  then `q ∈ Q(h)`.
* `degKappaH_eq_alphaClosure` (**Theorem Q**, given (3.1) as the hypothesis `ExcessForm`):
  `d(κ_h)` is `α`-closed, hence it is the least `α`-closed multiple of `h`.
* `mem_kappaSet_iff`: the membership rule in closed form, `q ∈ Q(h)` iff `q` does not divide the
  least `α`-closed multiple of `g`.
* `degKappaH_eq_alphaHull`: `d(κ_h) = lcm(h, d(α_ℓ) : ℓ ∣ h odd prime)`.
* `deg_alpha_dvd_iff`, `degKappaH_dvd_iff` (the 2-order tree): `d(α_ℓ) = lcm(d(κ_{f(ℓ)}), d(∗e_ℓ))`
  when the excess is small against the finite tail of `κ_{f(ℓ)}` (`SmallTail`, true when the
  excess is the guess), so `d(κ_h)` is the lcm of `h, f(ℓ), f(ℓ'), …` and the `d(∗e_ℓ)`.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-- `d(κ_h)` divides every `α`-closed multiple of `h`. -/
theorem degKappaH_dvd_of_alphaClosed {h n : ℕ} (hh : 2 ≤ h) (hA : AlphaClosed n)
    (hhn : h ∣ n) : degKappaH h ∣ n := by
  rw [degKappaH, ← mem_fixField_iff_deg_dvd, kappaH_eq_sum hh]
  refine list_sum_mem fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hqh, hpp⟩ := mem_kappaSet degKappaH hq
  exact mem_fixField_iff_deg_dvd.mpr (deg_kappa_dvd_of_alphaClosed hA (hpp hh) (hqh.trans hhn))

/-- **A lower bound for `Q(h)`.** Let `q` be the full power of the smallest prime of `h`, with
cofactor `g = h/q ≥ 2`. If `q` does not divide some `α`-closed multiple `n` of `g`, then
`q ∈ Q(h)`. -/
theorem mem_kappaSet_of_not_dvd {h n : ℕ} (hh : 2 ≤ h) (hq : maxPowMinPrimeDiv h ≠ h)
    (hA : AlphaClosed n) (hgn : h / maxPowMinPrimeDiv h ∣ n)
    (hqn : ¬ maxPowMinPrimeDiv h ∣ n) : maxPowMinPrimeDiv h ∈ kappaSet degKappaH h := by
  have hg : 2 ≤ h / maxPowMinPrimeDiv h := mem_kappaSet.two_le_div_of_ne ⟨hh, hq⟩
  have hnd : ¬ maxPowMinPrimeDiv h ∣ degKappaH (h / maxPowMinPrimeDiv h) := fun hd =>
    hqn (hd.trans (degKappaH_dvd_of_alphaClosed hg hA hgn))
  rw [kappaSet]
  simp only [hh, hq, ne_eq, not_false_eq_true, and_self, ↓reduceDIte, hnd, ↓reduceIte]
  exact List.mem_cons_self

/-! ## `d(κ_h)` is the least `α`-closed multiple of `h`

Tower sums have `lcm` degrees (`deg_add_kummer`), and an `lcm` of `α`-closed numbers is
`α`-closed. Every `κ_q` has an `α`-closed degree, by induction on the prime of `q`:
`d(κ_{ℓ^n}) = ℓ^n·d(α_ℓ)`, and `α_ℓ = ∗F + Σ κ_{q'}` (by (3.1)) is a tower sum over
`κ_{q'}` with primes below `ℓ`. So `d(κ_h)` is `α`-closed, and with
`degKappaH_dvd_of_alphaClosed` it is the least `α`-closed multiple of `h`. -/

theorem AlphaClosed.lcm {a b : ℕ} (ha : AlphaClosed a) (hb : AlphaClosed b) :
    AlphaClosed (Nat.lcm a b) := by
  intro p hp hp2 hd
  rcases prime_dvd_lcm hp hd with h | h
  · exact (ha p hp hp2 h).trans (Nat.dvd_lcm_left _ _)
  · exact (hb p hp hp2 h).trans (Nat.dvd_lcm_right _ _)

theorem alphaClosed_towerSum : ∀ (L : List Nimber.{0}) (s : Nimber.{0}), TowerSteps s L →
    AlphaClosed (deg s) → (∀ y ∈ L, AlphaClosed (deg y)) → AlphaClosed (deg (s + L.sum))
  | [], s, _, hs, _ => by simpa using hs
  | y :: L, s, ⟨hstep, hrest⟩, hs, hL => by
    have h1 : AlphaClosed (deg (s + y)) := by
      rw [deg_add_kummer hstep]; exact hs.lcm (hL y (by simp))
    have := alphaClosed_towerSum L (s + y) hrest h1 (fun x hx => hL x (by simp [hx]))
    rwa [List.sum_cons, ← add_assoc]

theorem alphaClosed_deg_kappa_two_pow {n : ℕ} (hn : 1 ≤ n) :
    AlphaClosed (deg (kappa (2 ^ n) : Nimber.{0})) := by
  intro p hp hp2 hd
  rw [deg_kappa_two_pow hn] at hd
  exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)) hp2

theorem alphaClosed_deg_kappa_odd {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hn : 1 ≤ n)
    (hA : AlphaClosed (deg (alpha ℓ))) : AlphaClosed (deg (kappa (ℓ ^ n) : Nimber.{0})) := by
  intro p hp hp2 hd
  rw [deg_kappa_odd hℓ hℓ2 hn] at hd ⊢
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow h)]
    exact dvd_mul_left _ _
  · exact (hA p hp hp2 h).trans (dvd_mul_left _ _)

/-- Lenstra's (3.1) for every odd prime, as a hypothesis (the repository proves it from the
open Lemma (3.4)). -/
def ExcessForm : Prop :=
  ∀ p, p.Prime → p ≠ 2 → ∃ e : ℕ, alpha p = ∗((kappaH (ordTwo p)).val + e)

/-- **`d(α_p)` is `α`-closed**, given (3.1). -/
theorem alphaClosed_deg_alpha (h31 : ExcessForm) :
    ∀ p, p.Prime → p ≠ 2 → AlphaClosed (deg (alpha p)) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp hp2
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨e, he⟩ := h31 p hp hp2
    set Q := kappaSet degKappaH (ordTwo p)
    have hα : alpha p = ∗((headFin Q + e : ℕ) : Ordinal) +
        ((Q.filter fun q => decide (q % 2 = 1)).map (kappa : ℕ → Nimber.{0})).sum := by
      rw [he, ← cand_eq hp hp2, cand, add_comm]; rfl
    rw [hα]
    refine alphaClosed_towerSum _ _ (towerSteps_alpha degKappaH hp hp2 _) ?_ ?_
    · intro r hr hr2 hd
      exact absurd (eq_two_of_dvd_deg_natCast hr hd) hr2
    · intro y hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      simp only [List.mem_filter, decide_eq_true_eq] at hq
      obtain ⟨hqQ, hqodd⟩ := hq
      obtain ⟨hqf, hpp⟩ := mem_kappaSet degKappaH hqQ
      obtain ⟨ℓ, n, hℓ', hn, rfl⟩ := hpp (two_le_ordTwo hp2)
      have hℓ := hℓ'.nat_prime
      have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
        omega
      have hℓp : ℓ < p := by
        have h1 : ℓ ∣ ordTwo p := (dvd_pow_self ℓ (by omega)).trans hqf
        have h2 : ℓ ≤ ordTwo p := Nat.le_of_dvd (ordTwo_pos hp2) h1
        have hp1 : 0 < p - 1 := by have := hp.two_le; omega
        have h3 : ordTwo p ≤ p - 1 := Nat.le_of_dvd hp1 (ordTwo_dvd_sub_one (p := p) hp2)
        have := hp.two_le
        exact lt_of_le_of_lt (h2.trans h3) (by omega)
      exact alphaClosed_deg_kappa_odd hℓ hℓ2 hn (ih ℓ hℓp hℓ hℓ2)

theorem alphaClosed_deg_kappa (h31 : ExcessForm) {q : ℕ} (hq : IsPrimePow q) :
    AlphaClosed (deg (kappa q : Nimber.{0})) := by
  obtain ⟨ℓ, n, hℓ', hn, rfl⟩ := hq
  have hℓ := hℓ'.nat_prime
  rcases eq_or_ne ℓ 2 with rfl | hℓ2
  · exact alphaClosed_deg_kappa_two_pow hn
  · exact alphaClosed_deg_kappa_odd hℓ hℓ2 hn (alphaClosed_deg_alpha h31 ℓ hℓ hℓ2)

/-- **`d(κ_h)` is `α`-closed**, given (3.1). -/
theorem alphaClosed_degKappaH (h31 : ExcessForm) {h : ℕ} (hh : 2 ≤ h) :
    AlphaClosed (degKappaH h) := by
  rw [degKappaH, kappaH_eq_sum hh]
  rcases hQ : kappaSet degKappaH h with _ | ⟨q0, rest⟩
  · intro p hp hp2 hd
    simp only [List.map_nil, List.sum_nil, deg_zero] at hd
    exact absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
  · have hmem : ∀ x ∈ q0 :: rest, IsPrimePow x := fun x hx =>
      (mem_kappaSet degKappaH (hQ ▸ hx : x ∈ kappaSet degKappaH h)).2 hh
    have := alphaClosed_towerSum _ _ (towerSteps_kappaSet degKappaH hh hQ)
      (alphaClosed_deg_kappa h31 (hmem q0 (by simp)))
      (fun y hy => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        exact alphaClosed_deg_kappa h31 (hmem q (by simp [hq])))
    simpa [List.map_cons, List.sum_cons] using this

/-- **Theorem Q.** Given (3.1), `d(κ_h)` is the least `α`-closed multiple of `h`: it is
`α`-closed, divisible by `h`, and divides every `α`-closed multiple of `h`. -/
theorem degKappaH_eq_alphaClosure (h31 : ExcessForm) {h : ℕ} (hh : 2 ≤ h) :
    AlphaClosed (degKappaH h) ∧ h ∣ degKappaH h ∧
      ∀ n, AlphaClosed n → h ∣ n → degKappaH h ∣ n :=
  ⟨alphaClosed_degKappaH h31 hh, (kappaH_spec (by omega)).2,
    fun _ hA hn => degKappaH_dvd_of_alphaClosed hh hA hn⟩

/-- **The Q-set rule in closed form.** Given (3.1): with `q` the full power of the smallest
prime of `h` and `g = h/q ≥ 2`, `q ∈ Q(h)` iff `q` fails to divide some (equivalently, the
least) `α`-closed multiple of `g`. -/
theorem mem_kappaSet_iff (h31 : ExcessForm) {h : ℕ} (hh : 2 ≤ h)
    (hq : maxPowMinPrimeDiv h ≠ h) :
    maxPowMinPrimeDiv h ∈ kappaSet degKappaH h ↔
      ∃ n, AlphaClosed n ∧ h / maxPowMinPrimeDiv h ∣ n ∧ ¬ maxPowMinPrimeDiv h ∣ n := by
  have hg : 2 ≤ h / maxPowMinPrimeDiv h := mem_kappaSet.two_le_div_of_ne ⟨hh, hq⟩
  constructor
  · intro hmem
    refine ⟨degKappaH (h / maxPowMinPrimeDiv h), alphaClosed_degKappaH h31 hg,
      (kappaH_spec (by omega)).2, fun hd => ?_⟩
    rw [kappaSet] at hmem
    simp only [hh, hq, ne_eq, not_false_eq_true, and_self, ↓reduceDIte, hd, ↓reduceIte] at hmem
    -- then `q` would lie in `Q(g)`, so divide `g`, but `q` is coprime to `g`
    have hqg := (mem_kappaSet degKappaH hmem).1
    have hcop := coprime_maxPowMinPrimeDiv (by omega : h ≠ 0)
    have h1 : maxPowMinPrimeDiv h = 1 :=
      Nat.Coprime.eq_one_of_dvd hcop hqg
    exact absurd h1 (one_lt_maxPowMinPrimeDiv hh).ne'
  · rintro ⟨n, hA, hgn, hqn⟩
    exact mem_kappaSet_of_not_dvd hh hq hA hgn hqn

/-! ## The `α`-closure in closed form: the 2-order tree

`cl(h) = lcm(h, d(α_ℓ) : ℓ ∣ h odd)` (`degKappaH_eq_alphaHull`), and
`d(α_ℓ) = lcm(d(κ_{f(ℓ)}), d(∗e_ℓ))` when the excess `e_ℓ` is small against the finite part of
`κ_{f(ℓ)}` (`deg_alpha_dvd_iff`). Unrolled (`degKappaH_dvd_iff`), `d(κ_h)` is the lcm of the
2-order tree `h, f(ℓ), f(ℓ'), …` together with `d(∗e_ℓ)` at its nodes; `d(∗e) = 4` exactly for
`4 ≤ e < 16`, which is the extra factor for guess-4 primes. -/

/-- `lcm(h, d(α_ℓ) : ℓ ∣ h, ℓ odd prime)`. -/
noncomputable def alphaHull (h : ℕ) : ℕ :=
  Nat.lcm h ((h.primeFactors.filter (· ≠ 2)).lcm fun ℓ => deg (alpha ℓ))

theorem prime_dvd_finset_lcm {ι : Type*} {s : Finset ι} {f : ι → ℕ} {r : ℕ} (hr : r.Prime)
    (h : r ∣ s.lcm f) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at h
    exact absurd (Nat.le_of_dvd one_pos h) (by have := hr.two_le; omega)
  | insert a s ha ih =>
    rw [Finset.lcm_insert] at h
    rcases prime_dvd_lcm hr h with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h1
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

theorem alphaClosed_alphaHull (h31 : ExcessForm) {h : ℕ} (hh : h ≠ 0) :
    AlphaClosed (alphaHull h) := by
  intro r hr hr2 hd
  have hmem : ∀ ℓ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ h → deg (alpha ℓ) ∣ alphaHull h := fun ℓ hℓ hℓ2 hℓh =>
    (Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓ, hℓh, hh⟩, hℓ2⟩)).trans
      (Nat.dvd_lcm_right _ _)
  rcases prime_dvd_lcm hr hd with h1 | h1
  · exact hmem r hr hr2 h1
  · obtain ⟨ℓ, hℓ, hrℓ⟩ := prime_dvd_finset_lcm hr h1
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hℓ
    exact (alphaClosed_deg_alpha h31 ℓ hℓ.1.1 hℓ.2 r hr hr2 hrℓ).trans
      (hmem ℓ hℓ.1.1 hℓ.2 hℓ.1.2.1)

/-- **`cl(h)` one level down.** Given (3.1), `d(κ_h) = lcm(h, d(α_ℓ) : ℓ ∣ h odd prime)`. -/
theorem degKappaH_eq_alphaHull (h31 : ExcessForm) {h : ℕ} (hh : 2 ≤ h) :
    degKappaH h = alphaHull h := by
  refine Nat.dvd_antisymm
    (degKappaH_dvd_of_alphaClosed hh (alphaClosed_alphaHull h31 (by omega))
      (Nat.dvd_lcm_left _ _)) (Nat.lcm_dvd (kappaH_spec (by omega)).2 ?_)
  rw [Finset.lcm_dvd_iff]
  intro ℓ hℓ
  simp only [Finset.mem_filter, Nat.mem_primeFactors] at hℓ
  exact alphaClosed_degKappaH h31 hh ℓ hℓ.1.1 hℓ.2
    (hℓ.1.2.1.trans (kappaH_spec (by omega)).2)

/-- Degrees of tower sums, as a divisibility characterization of the `lcm`. -/
theorem towerSum_deg_dvd_iff : ∀ (L : List Nimber.{0}) (s : Nimber.{0}), TowerSteps s L →
    ∀ n, (deg (s + L.sum) ∣ n ↔ deg s ∣ n ∧ ∀ y ∈ L, deg y ∣ n)
  | [], s, _, n => by simp
  | y :: L, s, ⟨hstep, hrest⟩, n => by
    rw [List.sum_cons, ← add_assoc, towerSum_deg_dvd_iff L (s + y) hrest n,
      deg_add_kummer hstep, Nat.lcm_dvd_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- If `H = 2^(2^j)` and `H ≤ H + e < H²`, then `∗(H + e)` and `∗H` have the same degree, and
`d(∗e)` divides it. -/
theorem deg_natCast_add_dvd_iff {j e : ℕ} (he : 2 ^ 2 ^ j + e < 2 ^ 2 ^ (j + 1)) (n : ℕ) :
    deg (∗((2 ^ 2 ^ j + e : ℕ) : Ordinal) : Nimber.{0}) ∣ n ↔
      deg (∗((2 ^ 2 ^ j : ℕ) : Ordinal) : Nimber.{0}) ∣ n ∧
        deg (∗((e : ℕ) : Ordinal) : Nimber.{0}) ∣ n := by
  have h1 : deg (∗((2 ^ 2 ^ j + e : ℕ) : Ordinal) : Nimber.{0}) = 2 ^ (j + 1) :=
    deg_natCast (by omega) (by simp) (by simpa using he)
  have h2 : deg (∗((2 ^ 2 ^ j : ℕ) : Ordinal) : Nimber.{0}) = 2 ^ (j + 1) :=
    deg_natCast (by omega) (by simp) (Nat.pow_lt_pow_right (by norm_num)
      (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have h3 : deg (∗((e : ℕ) : Ordinal) : Nimber.{0}) ∣ 2 ^ (j + 1) :=
    deg_natCast_dvd (lt_of_le_of_lt (Nat.le_add_left e _) he)
  rw [h1, h2]
  exact ⟨fun h => ⟨h, h3.trans h⟩, fun h => h.1⟩

/-- The finite tail `headFin Q(f)` is `0` or `2^(2^j)`. -/
theorem headFin_kappaSet {f : ℕ} (hf : 2 ≤ f) :
    headFin (kappaSet degKappaH f) = 0 ∨
      ∃ j, headFin (kappaSet degKappaH f) = 2 ^ 2 ^ j := by
  rcases hQ : kappaSet degKappaH f with _ | ⟨q0, rest⟩
  · left; rfl
  · simp only [headFin]
    split_ifs with hev
    · right
      have hpp := (mem_kappaSet degKappaH (hQ ▸ (List.mem_cons_self : q0 ∈ q0 :: rest))).2 hf
      obtain ⟨ℓ, a, hℓ', ha, rfl⟩ := hpp
      have hℓ := hℓ'.nat_prime
      have h2 : ℓ = 2 := by
        by_contra hne
        have hodd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hne)
        have : ℓ ^ a % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow]; norm_num
        omega
      subst h2
      exact ⟨a - 1, by rw [show 2 ^ a / 2 = 2 ^ (a - 1) by
        rw [show a = a - 1 + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]; simp]⟩
    · left; rfl

/-- The excess is small against the finite tail of `κ_{f(p)}`: true whenever the excess is
the guess (then the tail is `0` for guess `1` and `4`). -/
def SmallTail (p e : ℕ) : Prop :=
  headFin (kappaSet degKappaH (ordTwo p)) = 0 ∨
    headFin (kappaSet degKappaH (ordTwo p)) + e <
      headFin (kappaSet degKappaH (ordTwo p)) ^ 2

/-- **`d(α_p) = lcm(d(κ_{f(p)}), d(∗e))`**, for the excess `e`, when it is small against the
finite tail of `κ_{f(p)}`. -/
theorem deg_alpha_dvd_iff {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hs : SmallTail p e) (n : ℕ) :
    deg (alpha p) ∣ n ↔ degKappaH (ordTwo p) ∣ n ∧ deg (∗((e : ℕ) : Ordinal) : Nimber.{0}) ∣ n := by
  have : Fact p.Prime := ⟨hp⟩
  set Q := kappaSet degKappaH (ordTwo p)
  set O := ((Q.filter fun q => decide (q % 2 = 1)).map (kappa : ℕ → Nimber.{0}))
  have hα : alpha p = ∗((headFin Q + e : ℕ) : Ordinal) + O.sum := by
    rw [he, ← cand_eq hp hp2, cand, add_comm]; rfl
  have hκ : kappaH (ordTwo p) = ∗((headFin Q : ℕ) : Ordinal) + O.sum := by
    have := cand_eq hp hp2 0
    simp only [Nat.cast_zero, add_zero, of_val] at this
    rw [← this, cand, add_comm]; simp; rfl
  rw [degKappaH, hα, hκ,
    towerSum_deg_dvd_iff O _ (towerSteps_alpha degKappaH hp hp2 _) n,
    towerSum_deg_dvd_iff O _ (towerSteps_alpha degKappaH hp hp2 _) n]
  rcases hs with h0 | hlt
  · rw [h0, zero_add]; simp only [Nat.cast_zero]
    rw [show (∗(0 : Ordinal) : Nimber.{0}) = 0 from rfl, deg_zero]
    simp only [one_dvd, true_and]; tauto
  · rcases headFin_kappaSet (two_le_ordTwo hp2) with h0 | ⟨j, hj⟩
    · rw [h0, zero_add]; simp only [Nat.cast_zero]
      rw [show (∗(0 : Ordinal) : Nimber.{0}) = 0 from rfl, deg_zero]
      simp only [one_dvd, true_and]; tauto
    · rw [hj] at hlt ⊢
      rw [deg_natCast_add_dvd_iff (j := j) (by rw [pow_succ, pow_mul]; simpa [sq] using hlt)]
      tauto

/-- **The 2-order tree.** Given (3.1) and small excesses: `d(κ_h) ∣ n` iff `h ∣ n` and, for every
odd prime `ℓ ∣ h`, `d(κ_{f(ℓ)}) ∣ n` and `d(∗e_ℓ) ∣ n`. Unrolling, `d(κ_h)` is the lcm of the
2-order tree of `h` and of the `d(∗e_ℓ)` at its nodes. -/
theorem degKappaH_dvd_iff (h31 : ExcessForm)
    (hs : ∀ p e : ℕ, p.Prime → p ≠ 2 → alpha p = ∗((kappaH (ordTwo p)).val + e) → SmallTail p e)
    {h : ℕ} (hh : 2 ≤ h) (n : ℕ) :
    degKappaH h ∣ n ↔ h ∣ n ∧ ∀ ℓ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ h →
      degKappaH (ordTwo ℓ) ∣ n ∧ ∀ e : ℕ, alpha ℓ = ∗((kappaH (ordTwo ℓ)).val + e) →
        deg (∗((e : ℕ) : Ordinal) : Nimber.{0}) ∣ n := by
  rw [degKappaH_eq_alphaHull h31 hh, alphaHull, Nat.lcm_dvd_iff, Finset.lcm_dvd_iff]
  have hh0 : h ≠ 0 := by omega
  constructor
  · rintro ⟨hn, hα⟩
    refine ⟨hn, fun ℓ hℓ hℓ2 hℓh => ?_⟩
    have hd := hα ℓ (by simp [hℓ, hℓ2, hℓh, hh0])
    obtain ⟨e0, he0⟩ := h31 ℓ hℓ hℓ2
    refine ⟨((deg_alpha_dvd_iff hℓ hℓ2 he0 (hs ℓ e0 hℓ hℓ2 he0) n).mp hd).1, fun e he => ?_⟩
    exact ((deg_alpha_dvd_iff hℓ hℓ2 he (hs ℓ e hℓ hℓ2 he) n).mp hd).2
  · rintro ⟨hn, hT⟩
    refine ⟨hn, fun ℓ hℓ => ?_⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hℓ
    obtain ⟨⟨hℓp, hℓh, -⟩, hℓ2⟩ := hℓ
    obtain ⟨e0, he0⟩ := h31 ℓ hℓp hℓ2
    obtain ⟨h1, h2⟩ := hT ℓ hℓp hℓ2 hℓh
    exact (deg_alpha_dvd_iff hℓp hℓ2 he0 (hs ℓ e0 hℓp hℓ2 he0) n).mpr ⟨h1, h2 e0 he0⟩

end TransfiniteNim
