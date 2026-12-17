import TransfiniteNim.Sharpness.Towers

/-!
# Sharpness, part 3: the 3-adic towers. All-or-nothing for `f = 2·3^k` (Theorem F), the cyclotomic unit (Theorem G), Kummer norms and Theorem I, and the `ℓ = 3` tower in closed form (Conjecture T₃ reduction).

See `TransfiniteNim.Sharpness` for an overview.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-! ## Theorem F: all or nothing for `f(p) = 2·3^k`

Let `s = 3^k`, `κ = κ_s` and `χ(x) = x^((2^(4s) - 1)/p)` (`chiTest`), the `p`-th power test in
`GF(2^(4s)) ⊇ GF(16)(κ)`. The Frobenius `σ = x ↦ x^(2^(3^(k-1)))` sends `κ` to `∗2·κ⁻¹`
(`kappa_pow_frob`, by lifting the exponent: `2^(3^(k-1)) + 1 = 3^k (3w + 1)`), so

  `σ(κ + ζ) = κ⁻¹ ζ' (κ + ∗2 ζ'⁻¹)`, `ζ' = σ(ζ)`,

and `χ(κ + ζ)^(2^(3^(k-1))) = χ(κ + ∗2 ζ'⁻¹)` (`chiTest_frob`). With the Frobenius
`x ↦ x^(2^(2s))` (`ζ ↦ ζ^4`) this links all twelve `κ + ∗4^j` (`5 ∤ j`), and
**`excess_eq_four_iff_all`**: the excess is `4` iff `κ + ∗4^j` is not a `p`-th power, for any one
(equivalently every) `j` with `5 ∤ j`. -/

/-- Lifting the exponent at `3`: `2^(3^j) + 1 = 3^(j+1) (3w + 1)`. -/
theorem two_pow_three_pow_add_one (j : ℕ) : ∃ w, 2 ^ 3 ^ j + 1 = 3 ^ (j + 1) * (3 * w + 1) := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    set c := 3 * w + 1 with hc
    have hle : 3 ^ j * c ^ 2 ≤ 3 ^ (2 * j) * c ^ 3 := by
      have h1 : 3 ^ j ≤ 3 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact Nat.mul_le_mul h1 h2
    refine ⟨3 ^ (2 * j) * c ^ 3 - 3 ^ j * c ^ 2 + w, ?_⟩
    have hx : (2 : ℤ) ^ 3 ^ j = 3 ^ (j + 1) * c - 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hw; push_cast at this; linarith
    zify [hle]
    rw [pow_succ 3 j, pow_mul, hx]
    push_cast [hc]
    ring

theorem four_pow_five : (∗4 : Nimber.{0}) ^ 5 = ∗2 := by
  have h : (∗4 + 1) * ∗4 = (∗4 : Nimber.{0}) ^ 2 + ∗4 := by ring
  rw [pow_succ, four_pow_four, h, four_sq, add_right_comm, add_self, zero_add]

theorem four_pow_fifteen : (∗4 : Nimber.{0}) ^ 15 = 1 := by
  rw [show 15 = 5 * 3 by norm_num, pow_mul, four_pow_five]; simp

theorem isField_sixteen : IsField (∗16 : Nimber.{0}) := by
  have := isField_two_two_pow.{0} 2
  simpa using this

theorem pow_fifteen_of_lt {y : Nimber.{0}} (hy0 : y ≠ 0) (hy : y < ∗16) : y ^ 15 = 1 := by
  have h16 : y ^ 16 = y := by simpa using pow_sixteen_pow_of_lt hy 1
  have : y ^ 15 * y = 1 * y := by rw [← pow_succ, h16, one_mul]
  exact mul_right_cancel₀ hy0 this

theorem lt_sixteen_lt_omega {y : Nimber.{0}} (hy : y < ∗16) : y < ∗ω :=
  hy.trans (by rw [OrderIso.lt_iff_lt]; exact_mod_cast natCast_lt_omega0 16)

/-- `σ(κ) = ∗2 · κ⁻¹` for `σ = x ↦ x^(2^(3^(k-1)))`, `κ = κ_{3^k}`. -/
theorem kappa_pow_frob {k : ℕ} (hk : 1 ≤ k) :
    (kappa (3 ^ k) : Nimber.{0}) ^ 2 ^ 3 ^ (k - 1) = ∗2 * (kappa (3 ^ k))⁻¹ := by
  have hκ3 : (kappa (3 ^ k) : Nimber.{0}) ^ 3 ^ k = ∗2 := by
    rw [kappa_pow_self Nat.prime_three (by norm_num) hk, alpha_three]
  have hκ0 : (kappa (3 ^ k) : Nimber.{0}) ≠ 0 := by
    intro h; rw [h, zero_pow (by positivity)] at hκ3; exact absurd hκ3.symm (by simp)
  obtain ⟨w, hw⟩ := two_pow_three_pow_add_one (k - 1)
  rw [show k - 1 + 1 = k by omega] at hw
  rw [eq_mul_inv_iff_mul_eq₀ hκ0, ← pow_succ, hw, pow_mul, hκ3, pow_succ, pow_mul]
  simp

section TheoremF

variable {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) (hf : ordTwo p = 2 * 3 ^ k)
include hp hp2 hk hf

/-- The `p`-th power test in `GF(2^(4·3^k))`. -/
noncomputable def chiTest (p k : ℕ) (x : Nimber.{0}) : Nimber.{0} :=
  x ^ ((2 ^ (4 * 3 ^ k) - 1) / p)

omit hp hp2 hk hf in
theorem chiTest_mul (x y : Nimber.{0}) : chiTest p k (x * y) = chiTest p k x * chiTest p k y :=
  mul_pow _ _ _

theorem three_lt_of_two_mul_three_pow : 3 < p := by
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have : Fact p.Prime := ⟨hp⟩
  have h := ordTwo_dvd_sub_one (p := p) hp2
  rw [hf] at h
  have := Nat.le_of_dvd (by have := hp.two_le; omega) h
  omega

omit hp2 hk in
theorem chiTest_pow_p {x : Nimber.{0}} (hx0 : x ≠ 0) (hx : x ^ 2 ^ (4 * 3 ^ k) = x) :
    chiTest p k x ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpD : p ∣ 2 ^ (4 * 3 ^ k) - 1 :=
    (dvd_two_pow_sub_one_iff _).mpr (by rw [hf]; exact ⟨2, by ring⟩)
  rw [chiTest, ← pow_mul, Nat.div_mul_cancel hpD]
  exact pow_two_pow_sub_one_eq_one hx0 hx

theorem chiTest_of_lt_sixteen {y : Nimber.{0}} (hy0 : y ≠ 0) (hy : y < ∗16) :
    chiTest p k y = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 := three_lt_of_two_mul_three_pow hp hp2 hk hf
  have hpD : p ∣ 2 ^ (4 * 3 ^ k) - 1 :=
    (dvd_two_pow_sub_one_iff _).mpr (by rw [hf]; exact ⟨2, by ring⟩)
  have h15 : 15 ∣ 2 ^ (4 * 3 ^ k) - 1 := by
    have := two_pow_sub_one_dvd (e := 4) (D := 4 * 3 ^ k) (dvd_mul_right 4 _)
    simpa using this
  have hp5 : p ≠ 5 := by
    rintro rfl
    have h4 : ordTwo 5 ∣ 4 := by
      rw [← dvd_two_pow_sub_one_iff]; norm_num
    rw [hf] at h4
    have := Nat.le_of_dvd (by norm_num) h4
    have : 6 ≤ 2 * 3 ^ k := by
      have : 3 ≤ 3 ^ k := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    omega
  have hcop : Nat.Coprime 15 p := by
    rw [show 15 = 3 * 5 by norm_num]
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
    · exact (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    · exact (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp5)
  obtain ⟨c, hc⟩ : 15 ∣ (2 ^ (4 * 3 ^ k) - 1) / p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rwa [Nat.mul_div_cancel' hpD]
  rw [chiTest, hc, pow_mul, pow_fifteen_of_lt hy0 hy, one_pow]

theorem kappa_lt_kappa_p : (kappa (3 ^ k) : Nimber.{0}) < kappa p :=
  kappa_lt_kappa_of_lt Nat.prime_three hp (by omega) (three_lt_of_two_mul_three_pow hp hp2 hk hf)

theorem chiTest_kappa : chiTest p k (kappa (3 ^ k)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : k ≠ 0 := by omega
  have hK : kappaH (ordTwo p) = kappa (3 ^ k) := by
    rw [kappaH_eq_sum (by rw [hf]; have := Nat.one_le_pow k 3 (by norm_num); omega), hf,
      kappaSet_two_mul_three_pow hk]
    simp
  obtain ⟨b, hb, hbp⟩ := rule_4_4_zero hp hp2 hk hf
  rw [hK] at hbp
  have hκ0 : (kappa (3 ^ k) : Nimber.{0}) ≠ 0 := by
    have := omega_le_kappa_odd Nat.prime_three (by norm_num) hk0
    intro h; rw [h] at this; exact absurd this (by simp)
  have hpd : p ∣ 2 ^ deg (kappa (3 ^ k) : Nimber.{0}) - 1 := by
    rw [deg_kappa_three_pow hk, dvd_two_pow_sub_one_iff, hf]
  have h1 := (isPthPower_iff hp hp2 (kappa_lt_kappa_p hp hp2 hk hf) hκ0 hpd).mp ⟨b, hb, hbp⟩
  rw [deg_kappa_three_pow hk] at h1 hpd
  rw [chiTest, pow_test_norm _ hp.pos (e := 2 * 3 ^ k) ⟨2, by ring⟩ hpd, ← pow_mul, mul_comm,
    pow_mul, h1, one_pow]

/-- **The Frobenius relation.** For `0 ≠ ζ < ∗16`, with `σ = x ↦ x^(2^(3^(k-1)))`:
`χ(κ + ζ)^(2^(3^(k-1))) = χ(κ + ∗2 · σ(ζ)⁻¹)`. -/
theorem chiTest_frob {ζ : Nimber.{0}} (hζ0 : ζ ≠ 0) (hζ : ζ < ∗16) :
    chiTest p k (kappa (3 ^ k) + ζ) ^ 2 ^ 3 ^ (k - 1) =
      chiTest p k (kappa (3 ^ k) + ∗2 * (ζ ^ 2 ^ 3 ^ (k - 1))⁻¹) := by
  have hκ0 : (kappa (3 ^ k) : Nimber.{0}) ≠ 0 := by
    have := omega_le_kappa_odd Nat.prime_three (by norm_num) (show k ≠ 0 by omega)
    intro h; rw [h] at this; exact absurd this (by simp)
  have hκE := kappa_pow_frob hk
  set κ : Nimber.{0} := kappa (3 ^ k) with hκdef
  set E := 2 ^ 3 ^ (k - 1)
  have hζ'0 : ζ ^ E ≠ 0 := pow_ne_zero _ hζ0
  have hζ'lt : ζ ^ E < ∗16 := isField_sixteen.toIsRing.pow_lt hζ
  have hsplit : (κ + ζ) ^ E = κ⁻¹ * ζ ^ E * (κ + ∗2 * (ζ ^ E)⁻¹) := by
    rw [pow_two_pow_add, hκE]
    field_simp
    ring
  rw [chiTest, ← pow_mul, mul_comm, pow_mul, ← chiTest, hsplit, chiTest_mul, chiTest_mul,
    chiTest_of_lt_sixteen hp hp2 hk hf hζ'0 hζ'lt, mul_one]
  have hinv : chiTest p k κ⁻¹ = 1 := by
    rw [chiTest, inv_pow, ← chiTest, chiTest_kappa hp hp2 hk hf, inv_one]
  rw [hinv, one_mul]

omit hp hp2 hk hf in
theorem chiTest_pow_comm (x : Nimber.{0}) (n : ℕ) :
    chiTest p k x ^ n = chiTest p k (x ^ n) := by
  rw [chiTest, chiTest, ← pow_mul, ← pow_mul, mul_comm]

omit hp hp2 hk hf in
theorem four_pow_lt (e : ℕ) : (∗4 : Nimber.{0}) ^ e < ∗16 ∧ (∗4 : Nimber.{0}) ^ e ≠ 0 :=
  ⟨isField_sixteen.toIsRing.pow_lt (by rw [OrderIso.lt_iff_lt]; norm_num),
    pow_ne_zero _ (by simp)⟩

omit hp hp2 hk hf in
/-- `∗2 · (∗4^m)⁻¹ = ∗4^(5 + 14m)`. -/
theorem two_mul_inv_four_pow (m : ℕ) :
    ∗2 * ((∗4 : Nimber.{0}) ^ m)⁻¹ = (∗4 : Nimber.{0}) ^ (5 + 14 * m) := by
  rw [eq_comm, eq_mul_inv_iff_mul_eq₀ (four_pow_lt m).2, ← pow_add,
    show 5 + 14 * m + m = 5 + 15 * m by ring, pow_add, pow_mul, four_pow_five, four_pow_fifteen,
    one_pow, mul_one]

omit hp hp2 hk hf in
theorem two_pow_odd_mod_fifteen (m : ℕ) : 2 ^ (2 * m + 1) % 15 = 2 ∨ 2 ^ (2 * m + 1) % 15 = 8 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- `P(e)`: `κ + ∗4^e` passes the `p`-th power test. -/
def PT (p k e : ℕ) : Prop := chiTest p k (kappa (3 ^ k) + (∗4 : Nimber.{0}) ^ e) = 1

omit hp hp2 hk hf in
theorem PT_mod {e e' : ℕ} (h : e % 15 = e' % 15) : PT p k e ↔ PT p k e' := by
  rw [PT, PT, pow_eq_pow_mod e four_pow_fifteen, pow_eq_pow_mod e' four_pow_fifteen, h]

omit hp hp2 hf in
/-- The Frobenius `x ↦ x^(2^(2s))` fixes `κ` and sends `∗4` to `∗4^4`. -/
theorem PT_four_mul (e : ℕ) : PT p k e ↔ PT p k (4 * e) := by
  have hκN : (kappa (3 ^ k) : Nimber.{0}) ^ 2 ^ (2 * 3 ^ k) = kappa (3 ^ k) :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hk])
  have h4N : (∗4 : Nimber.{0}) ^ 2 ^ (2 * 3 ^ k) = (∗4 : Nimber.{0}) ^ 4 := by
    rw [four_pow_four_pow_odd (Odd.pow (by decide)), four_pow_four]
  apply eq_one_iff_of_pow_two_pow (n := 2 * 3 ^ k)
  rw [chiTest_pow_comm, pow_two_pow_add, hκN, ← pow_mul, mul_comm, pow_mul, h4N, ← pow_mul]

/-- The Frobenius `σ = x ↦ x^(2^(3^(k-1)))`: `P(e) ↔ P(5 + 13e)`. -/
theorem PT_pi (e : ℕ) : PT p k e ↔ PT p k (5 + 13 * e) := by
  set E := 2 ^ 3 ^ (k - 1) with hE
  have hfr := chiTest_frob hp hp2 hk hf (four_pow_lt e).2 (four_pow_lt e).1
  rw [← pow_mul, two_mul_inv_four_pow] at hfr
  have h1 : PT p k e ↔ PT p k (5 + 14 * (e * E)) := eq_one_iff_of_pow_two_pow hfr
  obtain ⟨m, hm⟩ : Odd (3 ^ (k - 1)) := Odd.pow (by decide)
  have hE15 := two_pow_odd_mod_fifteen m
  rw [← hm, ← hE] at hE15
  obtain ⟨q, r, hr, hEq⟩ : ∃ q r, (r = 2 ∨ r = 8) ∧ E = 15 * q + r :=
    ⟨E / 15, E % 15, hE15, (Nat.div_add_mod E 15).symm⟩
  have hexp : 5 + 14 * (e * E) = 15 * (14 * e * q) + (5 + 14 * r * e) := by rw [hEq]; ring
  rw [h1, hexp]
  rcases hr with rfl | rfl
  · exact PT_mod (by omega)
  · rw [PT_four_mul hk]
    exact PT_mod (by omega)

/-- All twelve `κ + ∗4^j` with `5 ∤ j` pass or fail the test together. -/
theorem PT_iff_PT_one {j : ℕ} (hj : ¬ 5 ∣ j) : PT p k j ↔ PT p k 1 := by
  have hπ := PT_pi hp hp2 hk hf
  have h4 := PT_four_mul (p := p) hk
  have q3 : PT p k 3 ↔ PT p k 1 := ((hπ 1).trans (PT_mod (by norm_num))).symm
  have q14 : PT p k 14 ↔ PT p k 1 := ((hπ 3).trans (PT_mod (by norm_num))).symm.trans q3
  have q7 : PT p k 7 ↔ PT p k 1 := ((hπ 14).trans (PT_mod (by norm_num))).symm.trans q14
  have q6 : PT p k 6 ↔ PT p k 1 := ((hπ 7).trans (PT_mod (by norm_num))).symm.trans q7
  have q8 : PT p k 8 ↔ PT p k 1 := ((hπ 6).trans (PT_mod (by norm_num))).symm.trans q6
  have q4 : PT p k 4 ↔ PT p k 1 := (h4 1).symm
  have q2 : PT p k 2 ↔ PT p k 1 := (h4 2).trans q8
  have q12 : PT p k 12 ↔ PT p k 1 := (h4 3).symm.trans q3
  have q9 : PT p k 9 ↔ PT p k 1 := ((h4 6).trans (PT_mod (by norm_num))).symm.trans q6
  have q13 : PT p k 13 ↔ PT p k 1 := ((h4 7).trans (PT_mod (by norm_num))).symm.trans q7
  have q11 : PT p k 11 ↔ PT p k 1 := ((h4 11).trans (PT_mod (by norm_num))).trans q14
  rw [PT_mod (e' := j % 15) (Nat.mod_mod j 15).symm]
  have hlt : j % 15 < 15 := Nat.mod_lt _ (by norm_num)
  interval_cases h : j % 15 <;> first | omega | exact Iff.rfl

theorem excess_eq_four_iff_chi {e : ℕ} (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 4 ↔ ¬ PT p k 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpd : p ∣ 2 ^ (2 * 3 ^ k) - 1 := by rw [dvd_two_pow_sub_one_iff, hf]
  have hs1 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hexp : (2 ^ (4 * 3 ^ k) - 1) / (2 ^ (2 * 3 ^ k) - 1) = 2 ^ (2 * 3 ^ k) + 1 := by
    have hpos : 0 < 2 ^ (2 * 3 ^ k) - 1 := by
      have := Nat.one_lt_two_pow (n := 2 * 3 ^ k) (by omega); omega
    rw [show 4 * 3 ^ k = 2 * (2 * 3 ^ k) by ring, two_pow_two_mul_sub_one,
      Nat.mul_div_cancel_left _ hpos]
  have hκN : (kappa (3 ^ k) : Nimber.{0}) ^ 2 ^ (2 * 3 ^ k) = kappa (3 ^ k) :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hk])
  have h4N : (∗4 : Nimber.{0}) ^ 2 ^ (2 * 3 ^ k) = ∗4 + 1 :=
    four_pow_four_pow_odd (Odd.pow (by decide))
  have hnorm : ((kappa (3 ^ k) : Nimber.{0}) + ∗4) ^ (2 ^ (2 * 3 ^ k) + 1) =
      (kappa (3 ^ k) : Nimber.{0}) ^ 2 + kappa (3 ^ k) + ∗2 := by
    rw [pow_succ, pow_two_pow_add, hκN, h4N]
    set κ : Nimber.{0} := kappa (3 ^ k)
    have : (κ + (∗4 + 1)) * (κ + ∗4) =
        κ ^ 2 + κ + ((∗4 : Nimber.{0}) ^ 2 + ∗4) + (κ * ∗4 + κ * ∗4) := by ring
    rw [this, four_sq, add_self, add_zero,
      show (∗4 : Nimber.{0}) + ∗2 + ∗4 = ∗2 + (∗4 + ∗4) by ring, add_self, add_zero]
  have key : ((kappa (3 ^ k) : Nimber.{0}) + ∗4) ^ ((2 ^ (4 * 3 ^ k) - 1) / p) =
      ((kappa (3 ^ k) : Nimber.{0}) ^ 2 + kappa (3 ^ k) + ∗2) ^ ((2 ^ (2 * 3 ^ k) - 1) / p) := by
    rw [pow_test_norm _ hp.pos (e := 2 * 3 ^ k) ⟨2, by ring⟩ hpd, hexp, hnorm]
  rw [excess_eq_four_iff hp hp2 hk hf he, PT, pow_one, chiTest, key]

/-- **Theorem F (all or nothing).** For `f(p) = 2·3^k` and any `j` with `5 ∤ j`, the excess is `4`
iff `κ_{3^k} + ∗4^j` is not a `p`-th power, i.e. fails the test in `GF(2^(4·3^k))`. -/
theorem excess_eq_four_iff_all {e j : ℕ} (hj : ¬ 5 ∣ j)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 4 ↔ chiTest p k (kappa (3 ^ k) + (∗4 : Nimber.{0}) ^ j) ≠ 1 := by
  rw [excess_eq_four_iff_chi hp hp2 hk hf he, ← PT_iff_PT_one hp hp2 hk hf hj, PT]

/-! ### Theorem G: a cyclotomic unit

`κ = κ_{3^k}` is a primitive `3^(k+1)`-th root of unity (`κ^(3^k) = ∗2` has order `3`), `∗4` a
primitive `15`-th one, so `ζ = κ·∗4⁻¹` has order `M = 5·3^(k+1)` (`orderOf_zeta`) and
`κ + ∗4 = ∗4·(1 + ζ)`. Hence the excess is `4` iff the cyclotomic unit `1 + ζ_M` is not a `p`-th
power (`excess_eq_four_iff_cyclotomic`). -/

omit hp hp2 hk hf in
theorem two_pow_three : (∗2 : Nimber.{0}) ^ 3 = 1 := by
  have h : (∗2 : Nimber.{0}) ^ 3 = (∗2 : Nimber.{0}) ^ 2 * ∗2 := by ring
  have h2 : ((∗2 : Nimber.{0}) + 1) * ∗2 = (∗2 : Nimber.{0}) ^ 2 + ∗2 := by ring
  rw [h, two_sq, h2, two_sq, add_right_comm, add_self, zero_add]

omit hp hp2 hf in
theorem kappa_pow_three_pow : (kappa (3 ^ k) : Nimber.{0}) ^ 3 ^ k = ∗2 := by
  rw [kappa_pow_self Nat.prime_three (by norm_num) hk, alpha_three]

omit hp hp2 hf in
theorem orderOf_kappa_three_pow : orderOf (kappa (3 ^ k) : Nimber.{0}) = 3 ^ (k + 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime_pow
  · rw [kappa_pow_three_pow hk]; simp
  · rw [pow_succ, pow_mul, kappa_pow_three_pow hk, two_pow_three]

/-- `ζ = κ / ∗4`. -/
noncomputable def zetaM (k : ℕ) : Nimber.{0} := kappa (3 ^ k) * (∗4)⁻¹

omit hp hp2 hk hf in
theorem four_ne_zero' : (∗4 : Nimber.{0}) ≠ 0 := by simp

omit hp hp2 hf in
theorem orderOf_zeta : orderOf (zetaM k) = 5 * 3 ^ (k + 1) := by
  have hκM : (kappa (3 ^ k) : Nimber.{0}) ^ (5 * 3 ^ (k + 1)) = 1 := by
    rw [mul_comm, pow_mul, ← orderOf_kappa_three_pow hk, pow_orderOf_eq_one, one_pow]
  have h4M : (∗4 : Nimber.{0}) ^ (5 * 3 ^ (k + 1)) = 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 5 * 3 ^ (j + 1 + 1) = 15 * 3 ^ (j + 1) by ring, pow_mul, four_pow_fifteen, one_pow]
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [zetaM, mul_pow, inv_pow, hκM, h4M, inv_one, mul_one]
  · intro r hr hrd
    have hr35 : r = 3 ∨ r = 5 := by
      rcases (Nat.Prime.dvd_mul hr).mp hrd with h | h
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h))
    rw [zetaM, mul_pow, inv_pow]
    rcases hr35 with rfl | rfl
    · -- `ζ^(5·3^k) = κ^(5·3^k) = ∗2^5 = ∗2^2 ≠ 1`
      rw [show 5 * 3 ^ (k + 1) / 3 = 3 ^ k * 5 by rw [pow_succ]; omega, pow_mul, pow_mul,
        kappa_pow_three_pow hk]
      have h4 : ((∗4 : Nimber.{0}) ^ 3 ^ k) ^ 5 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, four_pow_five]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ, pow_mul', two_pow_three, one_pow]
      rw [h4, inv_one, mul_one, show (5 : ℕ) = 3 + 2 by rfl, pow_add, two_pow_three, one_mul,
        two_sq]
      intro h
      have : (∗2 : Nimber.{0}) = 0 := by
        rw [← add_add_cancel (∗2 : Nimber.{0}) 1, h, add_self]
      simp at this
    · -- `ζ^(3^(k+1)) = ∗4^(-3^(k+1)) ≠ 1` since `5 ∤ 3^(k+1)`
      rw [show 5 * 3 ^ (k + 1) / 5 = 3 ^ (k + 1) by omega, ← orderOf_kappa_three_pow hk,
        pow_orderOf_eq_one, one_mul, orderOf_kappa_three_pow hk, inv_ne_one]
      intro h
      have hg : Nat.gcd (3 ^ (k + 1)) 15 = 3 := by
        rw [pow_succ, show 15 = 5 * 3 by rfl, Nat.gcd_mul_right,
          (Nat.Coprime.pow_left k ((Nat.coprime_primes Nat.prime_three Nat.prime_five).mpr
            (by norm_num))), one_mul]
      have h43' : (∗4 : Nimber.{0}) ^ 3 = 1 := by
        have := pow_gcd_eq_one.mpr ⟨h, four_pow_fifteen⟩; rwa [hg] at this
      have : (∗4 : Nimber.{0}) ^ 5 = (∗4 : Nimber.{0}) ^ 2 := by
        rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, h43', one_mul]
      rw [four_pow_five, four_sq] at this
      have h0 : (∗4 : Nimber.{0}) = 0 :=
        calc (∗4 : Nimber.{0}) = (∗4 + ∗2) + ∗2 := (add_add_cancel _ _).symm
          _ = ∗2 + ∗2 := by rw [← this]
          _ = 0 := add_self _
      exact four_ne_zero' h0

omit hp hp2 hk hf in
/-- `κ + ∗4 = ∗4 · (1 + ζ)`. -/
theorem kappa_add_four_eq : (kappa (3 ^ k) : Nimber.{0}) + ∗4 = ∗4 * (1 + zetaM k) := by
  rw [zetaM, mul_add, mul_one, mul_comm (kappa _), ← mul_assoc, mul_inv_cancel₀ four_ne_zero',
    one_mul, add_comm]

/-- **Theorem G.** For `f(p) = 2·3^k`, the excess is `4` iff the cyclotomic unit `1 + ζ`,
`ζ = κ_{3^k}/∗4` of order `5·3^(k+1)`, is not a `p`-th power in `GF(2^(4·3^k))`. -/
theorem excess_eq_four_iff_cyclotomic {e : ℕ}
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 4 ↔ chiTest p k (1 + zetaM k) ≠ 1 := by
  rw [excess_eq_four_iff_chi hp hp2 hk hf he, PT, pow_one, kappa_add_four_eq, chiTest_mul,
    chiTest_of_lt_sixteen hp hp2 hk hf four_ne_zero' (by rw [OrderIso.lt_iff_lt]; norm_num),
    one_mul]

end TheoremF

/-! ## Kummer norms and Theorem I

`kummer_norm`: if `κ^ℓ = c₀` generates a degree-`ℓ` step `GF(2^(Dℓ)) / GF(2^D)` and `c` lies in the
base, then `N(κ + c) = c^ℓ + c₀` (the minimal polynomial of `κ` is `X^ℓ - c₀`). With `ℓ = 3`,
`c = ∗4^e` and `κ = κ_{3^(n+1)}` this pushes the test of `κ_{3^b} + ∗4` down to every level
`j ≤ b`, for every prime `p ∣ 2^(4·3^j) - 1` (`chi_descent`). Together with the Theorem F relations,
which hold for every such `p ≠ 3, 5` (`PT_iff_PT_one'`), one element `1 + ζ_(5·3^(b+1))` decides all
primes with `f(p) ∈ {2·3^j, 4·3^j}`, `1 ≤ j ≤ b` (**Theorem I**: `excess_eq_four_iff_top`,
`excess_eq_zero_iff_top`, `PT_iff_cyclotomic`). -/

theorem frob_inj {a b : Nimber.{0}} {m : ℕ} (h : a ^ 2 ^ m = b ^ 2 ^ m) : a = b := by
  have h0 : (a + b) ^ 2 ^ m = 0 := by rw [pow_two_pow_add, h, add_self]
  have h1 : a + b = 0 := pow_eq_zero_iff (by positivity) |>.mp h0
  calc a = (a + b) + b := (add_add_cancel a b).symm
    _ = b := by rw [h1, zero_add]

theorem pow_two_pow_mul_fixed {c : Nimber.{0}} {D : ℕ} (hc : c ^ 2 ^ D = c) (j : ℕ) :
    c ^ 2 ^ (D * j) = c := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hc]

/-- **Kummer norm.** If `κ^ℓ = c₀ ≠ 0` with `c₀`, `c ∈ GF(2^D)`, `d(κ) ∣ Dℓ` and `d(κ) ∤ D`, then
the norm `GF(2^(Dℓ)) → GF(2^D)` of `κ + c` is `c^ℓ + c₀`. -/
theorem kummer_norm {κ c₀ c : Nimber.{0}} {ℓ D : ℕ} (hℓ : ℓ.Prime) (hD : 0 < D)
    (hκc : κ ^ ℓ = c₀) (hc0 : c₀ ≠ 0) (hc0D : c₀ ^ 2 ^ D = c₀) (hc : c ^ 2 ^ D = c)
    (hd1 : deg κ ∣ D * ℓ) (hd2 : ¬ deg κ ∣ D) :
    (κ + c) ^ ((2 ^ (D * ℓ) - 1) / (2 ^ D - 1)) = c ^ ℓ + c₀ := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hκ0 : κ ≠ 0 := by
    rintro rfl; rw [zero_pow hℓ.ne_zero] at hκc; exact hc0 hκc.symm
  rw [norm_eq_prod_pow _ hD]
  simp only [pow_two_pow_add, pow_two_pow_mul_fixed hc]
  have hcj := pow_two_pow_mul_fixed hc0D
  have hconjℓ : ∀ j, (κ ^ 2 ^ (D * j)) ^ ℓ = c₀ := fun j => by
    rw [← pow_mul, mul_comm, pow_mul, hκc, hcj]
  set ζ := κ ^ 2 ^ D * κ⁻¹ with hζ
  have hζℓ : ζ ^ ℓ = 1 := by
    have := hconjℓ 1
    rw [mul_one] at this
    rw [hζ, mul_pow, inv_pow, this, hκc, mul_inv_cancel₀ hc0]
  have hζ1 : ζ ≠ 1 := by
    intro h
    rw [hζ, mul_inv_eq_one₀ hκ0, pow_two_pow_eq_self_iff] at h
    exact hd2 h
  have hprim : IsPrimitiveRoot ζ ℓ := by
    have := IsPrimitiveRoot.orderOf ζ
    rwa [orderOf_eq_prime hζℓ hζ1] at this
  have hP : ∏ i ∈ Finset.range ℓ, (ζ ^ i * κ + c) = c ^ ℓ + c₀ := by
    have h := X_pow_sub_C_eq_prod hprim hℓ.pos hκc
    have h1 := congrArg (Polynomial.eval c) h
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at h1
    simp only [CharTwo.sub_eq_add] at h1
    rw [h1]
    exact Finset.prod_congr rfl (fun i _ => add_comm _ _)
  rw [← hP]
  have hfinj : Set.InjOn (fun j => κ ^ 2 ^ (D * j)) (Finset.range ℓ) := by
    have aux : ∀ i j, i < j → j < ℓ → κ ^ 2 ^ (D * i) = κ ^ 2 ^ (D * j) → False := by
      intro i j hij hj h
      have h' : (κ ^ 2 ^ (D * (j - i))) ^ 2 ^ (D * i) = κ ^ 2 ^ (D * i) := by
        rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hij.le]
        exact h.symm
      have hfix := frob_inj h'
      rw [pow_two_pow_eq_self_iff] at hfix
      have hcop : Nat.Coprime (j - i) ℓ := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ]
        intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      have := Nat.dvd_gcd hfix hd1
      rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hcop, mul_one] at this
      exact hd2 this
    intro i hi j hj h
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact aux i j hlt hj' h
    · exact aux j i hlt hi' h.symm
  have hginj : Set.InjOn (fun i => ζ ^ i * κ) (Finset.range ℓ) := by
    intro i hi j hj hij
    exact hprim.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (mul_right_cancel₀ hκ0 hij)
  have hsub : (Finset.range ℓ).image (fun j => κ ^ 2 ^ (D * j)) ⊆
      (Finset.range ℓ).image (fun i => ζ ^ i * κ) := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hyℓ : (κ ^ 2 ^ (D * j) * κ⁻¹) ^ ℓ = 1 := by
      rw [mul_pow, inv_pow, hconjℓ, hκc, mul_inv_cancel₀ hc0]
    obtain ⟨i, hi, hζi⟩ := hprim.eq_pow_of_pow_eq_one hyℓ
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    rw [hζi, mul_assoc, inv_mul_cancel₀ hκ0, mul_one]
  have heq : (Finset.range ℓ).image (fun j => κ ^ 2 ^ (D * j)) =
      (Finset.range ℓ).image (fun i => ζ ^ i * κ) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hfinj, Finset.card_image_of_injOn hginj]
  have h1 := Finset.prod_image (f := fun y => y + c) hfinj
  have h2 := Finset.prod_image (f := fun y => y + c) hginj
  rw [← h1, heq, h2]

/-- One level of the `3`-adic tower over `GF(16)`: `N(κ_{3^(n+1)} + ∗4^e) = κ_{3^n} + ∗4^(3e)`. -/
theorem kappa_four_level_norm {n : ℕ} (hn : 1 ≤ n) (e : ℕ) :
    ((kappa (3 ^ (n + 1)) : Nimber.{0}) + (∗4 : Nimber.{0}) ^ e) ^
      ((2 ^ (4 * 3 ^ (n + 1)) - 1) / (2 ^ (4 * 3 ^ n) - 1)) = kappa (3 ^ n) + (∗4 : Nimber.{0}) ^ (3 * e) := by
  have hD : 0 < 4 * 3 ^ n := by positivity
  have h16 : ∀ y : Nimber.{0}, y < ∗16 → y ^ 2 ^ (4 * 3 ^ n) = y := fun y hy => by
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num]; exact pow_sixteen_pow_of_lt hy _
  have hd1 : deg (kappa (3 ^ (n + 1)) : Nimber.{0}) ∣ 4 * 3 ^ n * 3 := by
    rw [deg_kappa_three_pow (by omega)]; exact ⟨2, by ring⟩
  have hd2 : ¬ deg (kappa (3 ^ (n + 1)) : Nimber.{0}) ∣ 4 * 3 ^ n := by
    rw [deg_kappa_three_pow (by omega)]
    intro h
    have h' : 2 * 3 ^ n * 3 ∣ 2 * 3 ^ n * 2 := by
      rw [show 2 * 3 ^ n * 3 = 2 * 3 ^ (n + 1) by ring, show 2 * 3 ^ n * 2 = 4 * 3 ^ n by ring]
      exact h
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity) h'
    omega
  have hc0D : (kappa (3 ^ n) : Nimber.{0}) ^ 2 ^ (4 * 3 ^ n) = kappa (3 ^ n) :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hn]; exact ⟨2, by ring⟩)
  have h := kummer_norm Nat.prime_three hD (kappa_pow_prime Nat.prime_three (by norm_num) hn)
    (kappa_ne_zero_odd Nat.prime_three (by norm_num) hn) hc0D (h16 _ (four_pow_lt e).1) hd1 hd2
  rw [show 4 * 3 ^ n * 3 = 4 * 3 ^ (n + 1) by ring] at h
  rw [h, ← pow_mul, mul_comm e 3, add_comm]

/-- **Descent.** For `1 ≤ j ≤ b` and `p ∣ 2^(4·3^j) - 1`, the test of `κ_{3^b} + ∗4^e` in
`GF(2^(4·3^b))` equals that of `κ_{3^j} + ∗4^(e·3^(b-j))` in `GF(2^(4·3^j))`. -/
theorem chi_descent {p j b : ℕ} (hp : 0 < p) (hj : 1 ≤ j) (hjb : j ≤ b)
    (hpj : p ∣ 2 ^ (4 * 3 ^ j) - 1) (e : ℕ) :
    chiTest p b (kappa (3 ^ b) + (∗4 : Nimber.{0}) ^ e) = chiTest p j (kappa (3 ^ j) + (∗4 : Nimber.{0}) ^ (e * 3 ^ (b - j))) := by
  induction b, hjb using Nat.le_induction generalizing e with
  | base => simp
  | succ b hjb ih =>
    have hpb : p ∣ 2 ^ (4 * 3 ^ b) - 1 :=
      hpj.trans (two_pow_sub_one_dvd (Nat.mul_dvd_mul_left 4 (Nat.pow_dvd_pow 3 hjb)))
    rw [chiTest, pow_test_norm _ hp (e := 4 * 3 ^ b) ⟨3, by ring⟩ hpb,
      kappa_four_level_norm (by omega) e, ← chiTest, ih (3 * e)]
    congr 3
    rw [show b + 1 - j = (b - j) + 1 by omega, pow_succ]
    ring

section TheoremI

variable {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hk : 1 ≤ k)
  (hpD : p ∣ 2 ^ (4 * 3 ^ k) - 1)
include hp hp3 hp5 hk hpD

omit hk in
theorem chiTest_of_lt_sixteen' {y : Nimber.{0}} (hy0 : y ≠ 0) (hy : y < ∗16) :
    chiTest p k y = 1 := by
  have hcop : Nat.Coprime 15 p := by
    rw [show 15 = 3 * 5 by norm_num]
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
    · exact (Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3)
    · exact (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp5)
  obtain ⟨c, hc⟩ : 15 ∣ (2 ^ (4 * 3 ^ k) - 1) / p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [Nat.mul_div_cancel' hpD]
    have := two_pow_sub_one_dvd (e := 4) (D := 4 * 3 ^ k) (dvd_mul_right 4 _)
    simpa using this
  rw [chiTest, hc, pow_mul, pow_fifteen_of_lt hy0 hy, one_pow]

omit hp5 in
/-- `κ_{3^k}` has order `3^(k+1)`, prime to `p`, so it passes the test. -/
theorem chiTest_kappa' : chiTest p k (kappa (3 ^ k)) = 1 := by
  have hκ := orderOf_kappa_three_pow hk
  have hκ0 : (kappa (3 ^ k) : Nimber.{0}) ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hk
  have hκN : (kappa (3 ^ k) : Nimber.{0}) ^ 2 ^ (4 * 3 ^ k) = kappa (3 ^ k) :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hk]; exact ⟨2, by ring⟩)
  have h1 := pow_two_pow_sub_one_eq_one hκ0 hκN
  have hdvd : 3 ^ (k + 1) ∣ 2 ^ (4 * 3 ^ k) - 1 := hκ ▸ orderOf_dvd_of_pow_eq_one h1
  have hcop : Nat.Coprime (3 ^ (k + 1)) p :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3))
  obtain ⟨c, hc⟩ : 3 ^ (k + 1) ∣ (2 ^ (4 * 3 ^ k) - 1) / p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rwa [Nat.mul_div_cancel' hpD]
  rw [chiTest, hc, pow_mul, ← hκ, pow_orderOf_eq_one, one_pow]

theorem chiTest_frob' {ζ : Nimber.{0}} (hζ0 : ζ ≠ 0) (hζ : ζ < ∗16) :
    chiTest p k (kappa (3 ^ k) + ζ) ^ 2 ^ 3 ^ (k - 1) =
      chiTest p k (kappa (3 ^ k) + ∗2 * (ζ ^ 2 ^ 3 ^ (k - 1))⁻¹) := by
  have hκ0 : (kappa (3 ^ k) : Nimber.{0}) ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hk
  have hκE := kappa_pow_frob hk
  set κ : Nimber.{0} := kappa (3 ^ k) with hκdef
  set E := 2 ^ 3 ^ (k - 1)
  have hζ'0 : ζ ^ E ≠ 0 := pow_ne_zero _ hζ0
  have hζ'lt : ζ ^ E < ∗16 := isField_sixteen.toIsRing.pow_lt hζ
  have hsplit : (κ + ζ) ^ E = κ⁻¹ * ζ ^ E * (κ + ∗2 * (ζ ^ E)⁻¹) := by
    rw [pow_two_pow_add, hκE]
    field_simp
    ring
  rw [chiTest, ← pow_mul, mul_comm, pow_mul, ← chiTest, hsplit, chiTest_mul, chiTest_mul,
    chiTest_of_lt_sixteen' hp hp3 hp5 hpD hζ'0 hζ'lt, mul_one]
  have hinv : chiTest p k κ⁻¹ = 1 := by
    rw [chiTest, inv_pow, ← chiTest, chiTest_kappa' hp hp3 hk hpD, inv_one]
  rw [hinv, one_mul]

theorem PT_pi' (e : ℕ) : PT p k e ↔ PT p k (5 + 13 * e) := by
  set E := 2 ^ 3 ^ (k - 1) with hE
  have hfr := chiTest_frob' hp hp3 hp5 hk hpD (four_pow_lt e).2 (four_pow_lt e).1
  rw [← pow_mul, two_mul_inv_four_pow] at hfr
  have h1 : PT p k e ↔ PT p k (5 + 14 * (e * E)) := eq_one_iff_of_pow_two_pow hfr
  obtain ⟨m, hm⟩ : Odd (3 ^ (k - 1)) := Odd.pow (by decide)
  have hE15 := two_pow_odd_mod_fifteen m
  rw [← hm, ← hE] at hE15
  obtain ⟨q, r, hr, hEq⟩ : ∃ q r, (r = 2 ∨ r = 8) ∧ E = 15 * q + r :=
    ⟨E / 15, E % 15, hE15, (Nat.div_add_mod E 15).symm⟩
  have hexp : 5 + 14 * (e * E) = 15 * (14 * e * q) + (5 + 14 * r * e) := by rw [hEq]; ring
  rw [h1, hexp]
  rcases hr with rfl | rfl
  · exact PT_mod (by omega)
  · rw [PT_four_mul hk]
    exact PT_mod (by omega)

/-- Theorem F's all-or-nothing, for every prime `p ≠ 3, 5` dividing `2^(4·3^k) - 1`. -/
theorem PT_iff_PT_one' {j : ℕ} (hj : ¬ 5 ∣ j) : PT p k j ↔ PT p k 1 := by
  have hπ := PT_pi' hp hp3 hp5 hk hpD
  have h4 := PT_four_mul (p := p) hk
  have q3 : PT p k 3 ↔ PT p k 1 := ((hπ 1).trans (PT_mod (by norm_num))).symm
  have q14 : PT p k 14 ↔ PT p k 1 := ((hπ 3).trans (PT_mod (by norm_num))).symm.trans q3
  have q7 : PT p k 7 ↔ PT p k 1 := ((hπ 14).trans (PT_mod (by norm_num))).symm.trans q14
  have q6 : PT p k 6 ↔ PT p k 1 := ((hπ 7).trans (PT_mod (by norm_num))).symm.trans q7
  have q8 : PT p k 8 ↔ PT p k 1 := ((hπ 6).trans (PT_mod (by norm_num))).symm.trans q6
  have q4 : PT p k 4 ↔ PT p k 1 := (h4 1).symm
  have q2 : PT p k 2 ↔ PT p k 1 := (h4 2).trans q8
  have q12 : PT p k 12 ↔ PT p k 1 := (h4 3).symm.trans q3
  have q9 : PT p k 9 ↔ PT p k 1 := ((h4 6).trans (PT_mod (by norm_num))).symm.trans q6
  have q13 : PT p k 13 ↔ PT p k 1 := ((h4 7).trans (PT_mod (by norm_num))).symm.trans q7
  have q11 : PT p k 11 ↔ PT p k 1 := ((h4 11).trans (PT_mod (by norm_num))).trans q14
  rw [PT_mod (e' := j % 15) (Nat.mod_mod j 15).symm]
  have hlt : j % 15 < 15 := Nat.mod_lt _ (by norm_num)
  interval_cases h : j % 15 <;> first | omega | exact Iff.rfl

/-- The test at any higher level `b ≥ k` agrees with the test at level `k`. -/
theorem PT_level {b : ℕ} (hkb : k ≤ b) : PT p b 1 ↔ PT p k 1 := by
  have h := chi_descent hp.pos hk hkb hpD 1
  rw [one_mul] at h
  rw [PT, h, ← PT]
  refine PT_iff_PT_one' hp hp3 hp5 hk hpD ?_
  intro h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_three).mp
    (Nat.prime_five.dvd_of_dvd_pow h)
  omega

omit hk in
/-- The level-`k` test in cyclotomic form: `κ + ∗4 = ∗4·(1 + ζ)`. -/
theorem PT_iff_cyclotomic : PT p k 1 ↔ chiTest p k (1 + zetaM k) = 1 := by
  rw [PT, pow_one, kappa_add_four_eq, chiTest_mul,
    chiTest_of_lt_sixteen' hp hp3 hp5 hpD four_ne_zero' (by rw [OrderIso.lt_iff_lt]; norm_num),
    one_mul]

end TheoremI

theorem ne_three_five_of_ordTwo {p f : ℕ} (hp : p.Prime) (hf : 6 ≤ ordTwo p) (hf' : ordTwo p = f) :
    p ≠ 3 ∧ p ≠ 5 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro rfl
    have h : ordTwo 3 ∣ 2 := by rw [← dvd_two_pow_sub_one_iff]; norm_num
    have := Nat.le_of_dvd (by norm_num) h
    omega
  · rintro rfl
    have h : ordTwo 5 ∣ 4 := by rw [← dvd_two_pow_sub_one_iff]; norm_num
    have := Nat.le_of_dvd (by norm_num) h
    omega

theorem kappaSet_four_mul_three_pow {k : ℕ} (hk : 1 ≤ k) :
    kappaSet degKappaH (4 * 3 ^ k) = [4, 3 ^ k] := by
  have hk0 : k ≠ 0 := by omega
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hmax : maxPowMinPrimeDiv (4 * 3 ^ k) = 4 := by
    have hmin : (4 * 3 ^ k).minFac = 2 :=
      Nat.minFac_eq_two_iff _ |>.mpr ⟨2 * 3 ^ k, by ring⟩
    rw [maxPowMinPrimeDiv, hmin, show 4 * 3 ^ k = 2 ^ 2 * 3 ^ k by ring,
      Nat.factorization_mul (by norm_num) (pow_ne_zero _ (by norm_num)),
      Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization,
      Nat.prime_three.factorization]
    simp
  have hdiv : 4 * 3 ^ k / 4 = 3 ^ k := by omega
  have hdeg : ¬ 4 ∣ degKappaH (3 ^ k) := by
    rw [degKappaH, kappaH_prime_pow (Nat.prime_three.isPrimePow.pow hk0),
      deg_kappa_odd Nat.prime_three (by norm_num) hk, deg_alpha_three]
    intro h
    obtain ⟨c, hc⟩ := h
    have : 2 ∣ 3 ^ k := ⟨c, by omega⟩
    exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
      (Nat.prime_two.dvd_of_dvd_pow this)) (by norm_num)
  rw [kappaSet, dite_eq_left ⟨by omega, by rw [hmax]; omega⟩]
  simp only [hmax, hdiv, hdeg, ↓reduceIte]
  rw [kappaSet_prime_pow _ (Nat.prime_three.isPrimePow.pow hk0)]

theorem guess_of_four_mul_three_pow {p k : ℕ} (hk : 1 ≤ k) (hf : ordTwo p = 4 * 3 ^ k) :
    guess p = 0 := by
  unfold guess
  split_ifs with h4 h1
  · exfalso
    obtain ⟨-, -, j, hj⟩ := h4
    rw [hf, show 4 * 3 ^ k / 2 = 2 * 3 ^ k by omega] at hj
    have h2 : Even (2 * 3 ^ k) := even_two_mul _
    rw [hj] at h2
    exact (Nat.not_even_iff_odd.mpr (Odd.pow (by decide))) h2
  · exfalso
    obtain ⟨q, hQ, -⟩ := h1
    rw [hf, kappaSet_four_mul_three_pow hk] at hQ
    simp at hQ
  · rfl

/-- **The `f = 4·3^k` family.** Here `Q(f) = {4, 3^k}`, the guess is `0` and the candidate is
`κ_{3^k} + ∗4`, of degree dividing `f`; so the excess is `0` iff it fails the test in `GF(2^f)`. -/
theorem excess_eq_zero_iff_four_mul {p e k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hf : ordTwo p = 4 * 3 ^ k) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 0 ↔ ¬ PT p k 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : k ≠ 0 := by omega
  have hK : kappaH (ordTwo p) = kappa (3 ^ k) + ∗4 := by
    rw [kappaH_eq_sum (two_le_ordTwo hp2), hf, kappaSet_four_mul_three_pow hk]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, kappa_two_pow (by norm_num), add_comm]
    simp
  have hc : cand p (guess p) = kappa (3 ^ k) + ∗4 := by
    rw [guess_of_four_mul_three_pow hk hf, cand_eq hp hp2, hK]
    simp
  have hdvd : deg (cand p (guess p)) ∣ 4 * 3 ^ k := by
    rw [hc, ← pow_two_pow_eq_self_iff, pow_two_pow_add,
      (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hk]; exact ⟨2, by ring⟩),
      (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_four]; exact dvd_mul_right 4 _)]
  have hr : 4 * 3 ^ k = deg (cand p (guess p)) * (4 * 3 ^ k / deg (cand p (guess p))) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hp3 : p ≠ 3 := (ne_three_five_of_ordTwo hp (by
    have : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega) rfl).1
  have hpr : ¬ p ∣ 4 * 3 ^ k / deg (cand p (guess p)) := by
    intro h
    have h4s := h.trans (Nat.div_dvd_of_dvd hdvd)
    rcases (Nat.Prime.dvd_mul hp).mp h4s with h4 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4))
      exact hp2 this
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
  have hA := excess_eq_guess_iff hp hp2 he hr hpr (e' := 4 * 3 ^ k) (by rw [hf]) dvd_rfl
  have hpos : 0 < 2 ^ (4 * 3 ^ k) - 1 := by
    have := Nat.one_lt_two_pow (n := 4 * 3 ^ k) (by positivity); omega
  rw [hc, guess_of_four_mul_three_pow hk hf, Nat.div_self hpos, pow_one] at hA
  rw [hA, PT, pow_one, chiTest]

/-- **Theorem I (excess-4 side).** If `f(p) = 2·3^j` with `1 ≤ j ≤ b`, the excess is `4` iff
`κ_{3^b} + ∗4` (equivalently `1 + ζ_(5·3^(b+1))`) fails the `p`-th power test in `GF(2^(4·3^b))`. -/
theorem excess_eq_four_iff_top {p e j b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    (hjb : j ≤ b) (hf : ordTwo p = 2 * 3 ^ j) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 4 ↔ ¬ PT p b 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : 3 ≤ 3 ^ j := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  obtain ⟨hp3, hp5⟩ := ne_three_five_of_ordTwo hp (by omega) rfl
  have hpD : p ∣ 2 ^ (4 * 3 ^ j) - 1 := by
    rw [dvd_two_pow_sub_one_iff, hf]; exact ⟨2, by ring⟩
  rw [excess_eq_four_iff_chi hp hp2 hj hf he, PT_level hp hp3 hp5 hj hpD hjb]

/-- **Theorem I (excess-0 side).** If `f(p) = 4·3^j` with `1 ≤ j ≤ b`, the excess is `0` iff the
same element fails the `p`-th power test in `GF(2^(4·3^b))`. -/
theorem excess_eq_zero_iff_top {p e j b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    (hjb : j ≤ b) (hf : ordTwo p = 4 * 3 ^ j) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 0 ↔ ¬ PT p b 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : 3 ≤ 3 ^ j := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  obtain ⟨hp3, hp5⟩ := ne_three_five_of_ordTwo hp (by omega) rfl
  have hpD : p ∣ 2 ^ (4 * 3 ^ j) - 1 := by rw [dvd_two_pow_sub_one_iff, hf]
  rw [excess_eq_zero_iff_four_mul hp hp2 hj hf he, PT_level hp hp3 hp5 hj hpD hjb]

/-! ## The `ℓ = 3` tower in closed form, and the torus reduction behind Conjecture T₃

`ν_n = κ + κ⁻¹` (`nuH_three`), `σ(ν_n) = ∗2 κ⁻¹ + (∗2 + 1) κ` for `σ = x ↦ x^(2^(3^(n-1)))`
(`nuH_three_frob`), and for `f(p) = 3^n` the test of `ν_n` is the test of
`w_n = ν_n^(2^(3^(n-1)) - 1) = σ(ν_n)/ν_n` in the norm-one torus of order
`Φ = (2^(3^n) - 1)/(2^(3^(n-1)) - 1)` (`excess_eq_one_iff_torus3`). -/

theorem kappa_three_pow_frob_full {n : ℕ} (hn : 1 ≤ n) :
    (kappa (3 ^ n) : Nimber.{0}) ^ 2 ^ 3 ^ n = (kappa (3 ^ n))⁻¹ := by
  have hκ0 : (kappa (3 ^ n) : Nimber.{0}) ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hn
  obtain ⟨w, hw⟩ := two_pow_three_pow_add_one n
  apply eq_inv_of_mul_eq_one_left
  have h1 : (kappa (3 ^ n) : Nimber.{0}) ^ 3 ^ (n + 1) = 1 := by
    rw [← orderOf_kappa_three_pow hn]; exact pow_orderOf_eq_one _
  rw [← pow_succ, hw, pow_mul, h1, one_pow]

theorem nuH_three {n : ℕ} (hn : 1 ≤ n) :
    nuH 3 n = kappa (3 ^ n) + (kappa (3 ^ n) : Nimber.{0})⁻¹ := by
  have hκ0 : (kappa (3 ^ n) : Nimber.{0}) ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hn
  have hexp : (2 ^ (3 ^ n * deg (alpha 3)) - 1) / (2 ^ 3 ^ n - 1) = 2 ^ 3 ^ n + 1 := by
    have hpos : 0 < 2 ^ 3 ^ n - 1 := by
      have := Nat.one_lt_two_pow (n := 3 ^ n) (by positivity); omega
    rw [deg_alpha_three, mul_comm, two_pow_two_mul_sub_one, Nat.mul_div_cancel_left _ hpos]
  rw [nuH, hexp, pow_succ, pow_two_pow_add, one_pow, kappa_three_pow_frob_full hn]
  have h1 : (kappa (3 ^ n) : Nimber.{0})⁻¹ * kappa (3 ^ n) = 1 := inv_mul_cancel₀ hκ0
  linear_combination h1 + (add_self (1 : Nimber.{0}))

theorem two_inv : (∗2 : Nimber.{0})⁻¹ = ∗2 + 1 := by
  apply inv_eq_of_mul_eq_one_right
  have h : (∗2 : Nimber.{0}) * (∗2 + 1) = (∗2 : Nimber.{0}) ^ 2 + ∗2 := by ring
  rw [h, two_sq, add_right_comm, add_self, zero_add]

/-- `σ(ν_n) = ∗2 κ⁻¹ + (∗2 + 1) κ`, `σ = x ↦ x^(2^(3^(n-1)))`. -/
theorem nuH_three_frob {n : ℕ} (hn : 1 ≤ n) :
    nuH 3 n ^ 2 ^ 3 ^ (n - 1) =
      ∗2 * (kappa (3 ^ n) : Nimber.{0})⁻¹ + (∗2 + 1) * kappa (3 ^ n) := by
  rw [nuH_three hn, pow_two_pow_add, inv_pow, kappa_pow_frob hn, mul_inv, inv_inv, two_inv]

/-- **The torus element in closed form.** With `κ = κ_{3^n}` (a primitive `3^(n+1)`-th root of
unity, `ω = κ^(3^n) = ∗2`) and `η = κ²`:
`w_n = ν_n^(2^(3^(n-1)) - 1) = σ(ν_n)/ν_n = ω (1 + η^(1 + 2·3^n)) / (1 + η)`. -/
theorem nuH_three_torus {n : ℕ} (hn : 1 ≤ n) :
    nuH 3 n ^ (2 ^ 3 ^ (n - 1) - 1) =
      ∗2 * (1 + ((kappa (3 ^ n) : Nimber.{0}) ^ 2) ^ (1 + 2 * 3 ^ n)) /
        (1 + (kappa (3 ^ n) : Nimber.{0}) ^ 2) := by
  set κ : Nimber.{0} := kappa (3 ^ n) with hκ
  have hκ0 : κ ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hn
  have hω : κ ^ 3 ^ n = ∗2 := kappa_pow_three_pow (k := n) hn
  have hsq1 : 1 + κ ^ 2 ≠ 0 := by
    intro h
    have h1 : κ ^ 2 = 1 := by
      have := congrArg (· + 1) h; simp only [add_comm (1 : Nimber), add_assoc, add_self,
        add_zero, zero_add] at this; exact this
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [orderOf_kappa_three_pow (k := n) hn] at hdvd
    have : 3 ∣ 2 := (dvd_pow_self 3 (by omega)).trans hdvd
    omega
  have hν : nuH 3 n = κ⁻¹ * (1 + κ ^ 2) := by
    rw [nuH_three hn, ← hκ]; field_simp; ring
  have hν0 : nuH 3 n ≠ 0 := by rw [hν]; exact mul_ne_zero (inv_ne_zero hκ0) hsq1
  have ht : 1 ≤ 2 ^ 3 ^ (n - 1) := Nat.one_le_two_pow
  have hsplit : nuH 3 n ^ (2 ^ 3 ^ (n - 1) - 1) = nuH 3 n ^ 2 ^ 3 ^ (n - 1) / nuH 3 n := by
    rw [eq_div_iff hν0, ← pow_succ, Nat.sub_add_cancel ht]
  have hη : (κ ^ 2) ^ (1 + 2 * 3 ^ n) = ∗2 * κ ^ 2 := by
    have h4 : (∗2 : Nimber.{0}) ^ 4 = ∗2 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, two_pow_three, one_mul]
    rw [← pow_mul, show 2 * (1 + 2 * 3 ^ n) = 2 + 3 ^ n * 4 by ring, pow_add, pow_mul, hω, h4,
      mul_comm]
  rw [hsplit, nuH_three_frob hn, hν, ← hκ, hη, div_eq_div_iff (mul_ne_zero (inv_ne_zero hκ0) hsq1)
    hsq1]
  have h22 : (∗2 : Nimber.{0}) ^ 2 = ∗2 + 1 := two_sq
  field_simp
  linear_combination (-(κ ^ 2)) * h22

/-- **Torus reduction (ℓ = 3).** If `f(p) = 3^n`, the excess is `1` iff
`w_n = ν_n^(2^(3^(n-1)) - 1)` fails the `p`-th power test in the torus of order
`Φ = (2^(3^n) - 1)/(2^(3^(n-1)) - 1)`. -/
theorem excess_eq_one_iff_torus3 {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hf : ordTwo p = 3 ^ n) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 1 ↔ (nuH 3 n ^ (2 ^ 3 ^ (n - 1) - 1)) ^
      (((2 ^ 3 ^ n - 1) / (2 ^ 3 ^ (n - 1) - 1)) / p) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [excess_eq_one_iff_nuH Nat.prime_three (by norm_num) hp hp2 hn le_rfl hf he]
  obtain ⟨Φ, hΦ⟩ := two_pow_sub_one_dvd (e := 3 ^ (n - 1)) (D := 3 ^ n)
    (Nat.pow_dvd_pow 3 (by omega))
  have hA : 0 < 2 ^ 3 ^ (n - 1) - 1 := by
    have := Nat.one_lt_two_pow (n := 3 ^ (n - 1)) (by positivity); omega
  have hpN : p ∣ 2 ^ 3 ^ n - 1 := by rw [dvd_two_pow_sub_one_iff, hf]
  have hpA : ¬ p ∣ 2 ^ 3 ^ (n - 1) - 1 := by
    rw [dvd_two_pow_sub_one_iff, hf]
    intro h
    have := Nat.le_of_dvd (by positivity) h
    have : 3 ^ n ≤ 3 ^ (n - 1) := this
    have := Nat.pow_le_pow_iff_right (by norm_num : 1 < 3) |>.mp this
    omega
  have hpΦ : p ∣ Φ := by
    rw [hΦ] at hpN
    exact ((Nat.Prime.dvd_mul hp).mp hpN).resolve_left hpA
  rw [hΦ, Nat.mul_div_cancel_left _ hA, Nat.mul_div_assoc _ hpΦ, pow_mul]


/-! ## Theorem W₃: sharpness at the primes `Φ_{3^n}(2)`

The torus element `w_n = ν_n^(2^(3^(n-1)) - 1)` is never `1`: otherwise `ν_n = κ + κ⁻¹` would be
fixed by `σ = x ↦ x^(2^(3^(n-1)))`, which by `nuH_three_frob` forces `κ² = ∗2`, so `κ⁶ = 1`,
contradicting `orderOf κ = 3^(n+1)`. When the torus has prime order `p`, any `w_n ≠ 1` generates
it, so the excess is `1`. This is the `3`-adic analogue of the Fermat-prime case. -/

theorem nuH_three_torus_ne_one {n : ℕ} (hn : 1 ≤ n) :
    nuH 3 n ^ (2 ^ 3 ^ (n - 1) - 1) ≠ 1 := by
  set κ : Nimber.{0} := kappa (3 ^ n) with hκ
  have hκ0 : κ ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hn
  have ht : 2 ≤ 2 ^ 3 ^ (n - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 3 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by norm_num))
  intro h1
  have hfix : nuH 3 n ^ 2 ^ 3 ^ (n - 1) = nuH 3 n := by
    rw [← Nat.sub_add_cancel (show 1 ≤ 2 ^ 3 ^ (n - 1) by omega), pow_succ, h1, one_mul]
  rw [nuH_three_frob hn, nuH_three hn, ← hκ] at hfix
  have h22 : (∗2 : Nimber.{0}) ^ 2 = ∗2 + 1 := two_sq
  have h20 : (∗2 : Nimber.{0}) ≠ 0 := by
    intro h; have := two_pow_three; rw [h] at this; simp at this
  have h2 : (2 : Nimber.{0}) = 0 := by
    have := add_self (1 : Nimber.{0}); rwa [one_add_one_eq_two] at this
  have hsq : κ ^ 2 = ∗2 := by
    have e1 : (∗2 * κ⁻¹ + (∗2 + 1) * κ) * κ = (κ + κ⁻¹) * κ := by rw [hfix]
    have hi : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ0
    have e2 : ∗2 + (∗2 + 1) * κ ^ 2 = κ ^ 2 + 1 := by
      linear_combination e1 + (1 + ∗2) * hi + (∗2 - ∗2 * κ * κ⁻¹) * h2
    have e3 : ∗2 * (κ ^ 2 + ∗2) = 0 := by
      linear_combination e2 + h22 + h2
    have := (mul_eq_zero.mp e3).resolve_left h20
    linear_combination this - ∗2 * h2
  have h6 : κ ^ 6 = 1 := by
    rw [show 6 = 2 * 3 by rfl, pow_mul, hsq, two_pow_three]
  have hdvd := orderOf_dvd_of_pow_eq_one h6
  rw [hκ, orderOf_kappa_three_pow hn] at hdvd
  have h9 : 9 ∣ 3 ^ (n + 1) := by
    rw [show 9 = 3 ^ 2 by rfl]; exact Nat.pow_dvd_pow 3 (by omega)
  have := Nat.le_of_dvd (by norm_num) (h9.trans hdvd)
  omega

/-- **Theorem W₃.** If `f(p) = 3^n` and `p = Φ_{3^n}(2) = (2^(3^n) - 1)/(2^(3^(n-1)) - 1)`, then
the excess of `p` is `1` (it equals the guess). Covers `7, 73, 262657`. -/
theorem excess_eq_one_of_cyclotomic_three {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hf : ordTwo p = 3 ^ n) (hΦ : p = (2 ^ 3 ^ n - 1) / (2 ^ 3 ^ (n - 1) - 1))
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) : e = 1 := by
  rw [excess_eq_one_iff_torus3 hp hp2 hn hf he, ← hΦ, Nat.div_self hp.pos, pow_one]
  exact nuH_three_torus_ne_one hn

end TransfiniteNim
