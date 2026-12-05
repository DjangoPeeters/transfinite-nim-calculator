import TransfiniteNim.Basic

/-!
# `kappa_set`, modeled after `important_funcs.cpp`

```
kappa_set(h): q = max_pow_min_prime_div(h)
              if h == q: return {h}
              g = h / q; S = kappa_set(g)
              return (degree(κ(g)) % q == 0) ? S : {q} ∪ S
```

The degree of κ(g) is passed in as an arbitrary function `D : ℕ → ℕ`. The structural facts below
therefore hold whatever `degree()` returns. In particular every element of
`Q(p) = kappa_set(f(p))` is a prime power dividing `f(p)`, which discharges the `ℓ ∣ f(p)`
hypothesis of `Excess.kappa_isPthPower`.
-/

namespace TransfiniteNim

theorem one_lt_maxPowMinPrimeDiv {h : ℕ} (hh : 2 ≤ h) : 1 < maxPowMinPrimeDiv h := by
  have hp : h.minFac.Prime := Nat.minFac_prime (by omega)
  have hk : 0 < h.factorization h.minFac :=
    hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd h)
  exact Nat.one_lt_pow hk.ne' hp.one_lt

theorem isPrimePow_maxPowMinPrimeDiv {h : ℕ} (hh : 2 ≤ h) : IsPrimePow (maxPowMinPrimeDiv h) := by
  have hp : h.minFac.Prime := Nat.minFac_prime (by omega)
  have hk : 0 < h.factorization h.minFac :=
    hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd h)
  exact ⟨h.minFac, _, hp.prime, hk, rfl⟩

/-- C++ `important_funcs::kappa_set`, with `D g` standing in for `degree(κ(g))`. -/
def kappaSet (D : ℕ → ℕ) (h : ℕ) : List ℕ :=
  if hh : 2 ≤ h ∧ maxPowMinPrimeDiv h ≠ h then
    have : h / maxPowMinPrimeDiv h < h :=
      Nat.div_lt_self (by omega) (one_lt_maxPowMinPrimeDiv hh.1)
    let S := kappaSet D (h / maxPowMinPrimeDiv h)
    if maxPowMinPrimeDiv h ∣ D (h / maxPowMinPrimeDiv h) then S else maxPowMinPrimeDiv h :: S
  else [h]
termination_by h

/-- Every element of `kappa_set(h)` divides `h`, and for `h ≥ 2` it is a prime power. -/
theorem mem_kappaSet (D : ℕ → ℕ) {h x : ℕ} (hx : x ∈ kappaSet D h) :
    x ∣ h ∧ (2 ≤ h → IsPrimePow x) := by
  induction h using Nat.strong_induction_on generalizing x with
  | _ h ih =>
    rw [kappaSet] at hx
    split_ifs at hx with hh hdvd
    · -- x ∈ S
      have hlt : h / maxPowMinPrimeDiv h < h :=
        Nat.div_lt_self (by omega) (one_lt_maxPowMinPrimeDiv hh.1)
      obtain ⟨h1, h2⟩ := ih _ hlt hx
      refine ⟨h1.trans (Nat.div_dvd_of_dvd (maxPowMinPrimeDiv_dvd h)), fun _ => h2 ?_⟩
      exact two_le_div_of_ne hh
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨maxPowMinPrimeDiv_dvd h, fun h2 => isPrimePow_maxPowMinPrimeDiv h2⟩
      · have hlt : h / maxPowMinPrimeDiv h < h :=
          Nat.div_lt_self (by omega) (one_lt_maxPowMinPrimeDiv hh.1)
        obtain ⟨h1, h2⟩ := ih _ hlt hx
        exact ⟨h1.trans (Nat.div_dvd_of_dvd (maxPowMinPrimeDiv_dvd h)),
          fun _ => h2 (two_le_div_of_ne hh)⟩
    · rcases List.mem_singleton.mp hx with rfl
      refine ⟨dvd_rfl, fun h2 => ?_⟩
      push Not at hh
      rw [← hh h2]
      exact isPrimePow_maxPowMinPrimeDiv h2
where
  /-- If `q = maxPowMinPrimeDiv h` is a proper divisor, the cofactor `h / q` is at least 2. -/
  two_le_div_of_ne {h : ℕ} (hh : 2 ≤ h ∧ maxPowMinPrimeDiv h ≠ h) :
      2 ≤ h / maxPowMinPrimeDiv h := by
    have hd := maxPowMinPrimeDiv_dvd h
    have hq := one_lt_maxPowMinPrimeDiv hh.1
    obtain ⟨c, hc⟩ := hd
    have hc0 : c ≠ 0 := by rintro rfl; omega
    have hc1 : c ≠ 1 := by rintro rfl; exact hh.2 (by omega)
    nth_rewrite 1 [hc]
    rw [Nat.mul_div_cancel_left c (by omega)]
    omega

/-- The prime underlying any `q ∈ kappa_set(h)` (`h ≥ 2`) divides `h`. -/
theorem minFac_dvd_of_mem_kappaSet (D : ℕ → ℕ) {h q : ℕ}
    (hq : q ∈ kappaSet D h) : q.minFac ∣ h :=
  (Nat.minFac_dvd q).trans (mem_kappaSet D hq).1

/-- For an odd prime `p`, `f(p) ≥ 2` (since `2 ≢ 1 mod p`). -/
theorem two_le_ordTwo {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : 2 ≤ ordTwo p := by
  have hpos := ordTwo_pos (p := p) hp2
  by_contra h
  have h1 : orderOf (2 : ZMod p) = 1 := by unfold ordTwo at hpos; unfold ordTwo at h; omega
  have h2 : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp h1
  have h3 : (1 : ZMod p) = 0 := by linear_combination h2
  exact one_ne_zero h3

end TransfiniteNim
