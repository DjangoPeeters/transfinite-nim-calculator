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

end TransfiniteNim
