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

end TransfiniteNim
