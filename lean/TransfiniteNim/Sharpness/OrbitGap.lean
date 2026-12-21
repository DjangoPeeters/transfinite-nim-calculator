import TransfiniteNim.Sharpness.Gaps

/-!
# Sharpness, part 6: an orbit gap for `f(p) = 3^k`

For `f(p) = 3^k` the guess is `1` and the candidates are `κ + ∗m`, `κ = κ_{3^k}`. The Frobenius
`σ = x ↦ x^(2^(3^(k-1)))` sends `κ` to `∗2·κ⁻¹` (`kappa_pow_frob`), so `κ + ζ` and
`κ + ∗2·σ(ζ)⁻¹` are `p`-th powers together for `0 ≠ ζ ∈ GF(16)` (`PT_pi'`, which holds for every
prime `p ≠ 3, 5` dividing `2^(4·3^k) - 1`, in particular for `f(p) = 3^k`). On `GF(16)* = ⟨∗4⟩`
this is `∗4^e ↦ ∗4^(5 + 13e)`, whose orbits are `{1, ∗2, ∗3}` and the twelve elements of
`GF(16) ∖ GF(4)`. Since `κ` itself is a `p`-th power, the excess is the least element of a failing
orbit:

* **`excess_gap_three_pow`**: for `f(p) = 3^k` the excess is `1`, `4`, or at least `16`.

The same orbits give Theorem F's `4 or ≥ 16` for `f(p) = 2·3^k`, where `{1, ∗2, ∗3}` passes by
(4.4). (A computation over `GF(256)` shows that the next possible values are `16, 18, 24, 26, 64,
65, 67, 72, 97, 99`; only the `GF(16)` part is formalized here.)
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

theorem ne_three_five_of_ordTwo_three_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hf : ordTwo p = 3 ^ k) : p ≠ 3 ∧ p ≠ 5 := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hodd : (3 ^ k) % 2 = 1 := three_pow_mod_two k
  constructor
  · rintro rfl
    have h : ordTwo 3 ∣ 2 := by rw [← dvd_two_pow_sub_one_iff]; norm_num
    have := Nat.le_of_dvd (by norm_num) h
    omega
  · rintro rfl
    have h : ordTwo 5 ∣ 4 := by rw [← dvd_two_pow_sub_one_iff]; norm_num
    rw [hf] at h
    have hle := Nat.le_of_dvd (by norm_num) h
    interval_cases h' : 3 ^ k <;> omega

/-- `{1, ∗2, ∗3} = {∗4^0, ∗4^5, ∗4^10}` is one orbit: the three candidates `κ + 1`, `κ + ∗2`,
`κ + ∗3` are `p`-th powers together. -/
theorem PT_zero_five_ten {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hk : 1 ≤ k)
    (hpD : p ∣ 2 ^ (4 * 3 ^ k) - 1) :
    (PT p k 5 ↔ PT p k 0) ∧ (PT p k 10 ↔ PT p k 0) := by
  have hπ := PT_pi' hp hp3 hp5 hk hpD
  have q5 : PT p k 5 ↔ PT p k 0 := (hπ 0).symm
  have q10 : PT p k 10 ↔ PT p k 0 := ((hπ 5).trans (PT_mod (by norm_num))).symm.trans q5
  exact ⟨q5, q10⟩

theorem four_pow_ten : (∗4 : Nimber.{0}) ^ 10 = ∗3 := by
  rw [show 10 = 5 * 2 by norm_num, pow_mul, four_pow_five, two_sq]
  have h := Nimber.add_nat.{0} 2 1
  norm_num at h ⊢

/-- **Gap for `f(p) = 3^k`.** The excess is `1`, `4`, or at least `16`: the candidates
`κ + 1, κ + ∗2, κ + ∗3` are `p`-th powers together, and so are `κ + ∗4, …, κ + ∗15`. -/
theorem excess_gap_three_pow {p e k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hf : ordTwo p = 3 ^ k) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 1 ∨ e = 4 ∨ 16 ≤ e := by
  have : Fact p.Prime := ⟨hp⟩
  have hge : 1 ≤ e :=
    guess_of_odd_prime_pow Nat.prime_three (by norm_num) hk hf ▸ guess_le hp hp2 he
  obtain ⟨hp3, hp5⟩ := ne_three_five_of_ordTwo_three_pow hp hk hf
  have hpD : p ∣ 2 ^ (4 * 3 ^ k) - 1 :=
    (dvd_two_pow_sub_one_iff _).mpr (by rw [hf]; exact ⟨4, by ring⟩)
  have hQ : kappaSet degKappaH (3 ^ k) = [3 ^ k] :=
    kappaSet_prime_pow _ (Nat.prime_three.isPrimePow.pow (by omega))
  have hcand : ∀ m : ℕ, cand p m = kappa (3 ^ k) + ∗((m : ℕ) : Ordinal) := by
    intro m
    simp [cand, hf, hQ, oddSum, headFin, three_pow_mod_two]
  -- the status of a small candidate is a `chiTest`
  have hstat : ∀ m : ℕ, m < 16 → ((∃ γ < kappa p, γ ^ p = cand p m) ↔
      chiTest p k (kappa (3 ^ k) + ∗((m : ℕ) : Ordinal)) = 1) := by
    intro m hm
    have hy16 : (∗((m : ℕ) : Ordinal) : Nimber.{0}) < ∗16 := by
      rw [OrderIso.lt_iff_lt]; exact_mod_cast hm
    rw [status_iff_chiTest hp hp2 hp3 hpD (cand_ne_zero hp hp2 m) (cand_lt_kappa hp hp2 m)
      (by rw [hcand]; exact kappa_add_small_frob hk hy16), hcand]
  -- `m = 1, 2, 3` share the status of `PT p k 0`
  have hst1 : ∀ m : ℕ, 1 ≤ m → m < 4 → ((∃ γ < kappa p, γ ^ p = cand p m) ↔ PT p k 0) := by
    intro m hm1 hm4
    obtain ⟨q5, q10⟩ := PT_zero_five_ten hp hp3 hp5 hk hpD
    rw [hstat m (by omega)]
    interval_cases m
    · rw [PT, pow_zero]; simp
    · rw [← q5, PT, four_pow_five]; simp
    · rw [← q10, PT, four_pow_ten]; simp
  -- `m = 4, …, 15` share the status of `PT p k 1`
  have hst4 : ∀ m : ℕ, 4 ≤ m → m < 16 → ((∃ γ < kappa p, γ ^ p = cand p m) ↔ PT p k 1) := by
    intro m hm4 hm16
    have hy4 : (∗4 : Nimber.{0}) ≤ ∗((m : ℕ) : Ordinal) := by
      rw [OrderIso.le_iff_le]; exact_mod_cast hm4
    have hy16 : (∗((m : ℕ) : Ordinal) : Nimber.{0}) < ∗16 := by
      rw [OrderIso.lt_iff_lt]; exact_mod_cast hm16
    obtain ⟨j, hj, hjy⟩ := exists_four_pow hy4 hy16
    rw [hstat m hm16, hjy, ← PT_iff_PT_one' hp hp3 hp5 hk hpD hj, PT]
  have hpow : ∀ m : ℕ, m < e → ∃ γ < kappa p, γ ^ p = cand p m := by
    intro m hm
    by_contra hn
    have := (isPthPower_cand_iff hp hp2 he (k := m) hm.le).mp hn
    omega
  have he' : ¬ ∃ γ < kappa p, γ ^ p = cand p e :=
    (isPthPower_cand_iff hp hp2 he (k := e) le_rfl).mpr rfl
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h4, h16⟩ := hcon
  by_cases hsmall : e < 4
  · exact he' ((hst1 e (by omega) hsmall).mpr ((hst1 1 le_rfl (by norm_num)).mp
      (hpow 1 (by omega))))
  · exact he' ((hst4 e (by omega) h16).mpr ((hst4 4 le_rfl (by norm_num)).mp
      (hpow 4 (by omega))))

end TransfiniteNim
