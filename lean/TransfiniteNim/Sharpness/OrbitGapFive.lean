import TransfiniteNim.Sharpness.OrbitGap

/-!
# Sharpness, part 7: an orbit gap for `f(p) = 5^n`

For `f(p) = 5^n` the guess is `1` and the candidates are `κ + ∗m`, `κ = κ_{5^n}`, with
`κ^(5^n) = α_5 = ∗4` (`alpha_five`, proved here from (3.6)). So `GF(16)(κ) = GF(2^(4·5^n))`.

Lifting the exponent at `5` gives `16^(5^(n-1)) = 1 + 5^n·u` with `u ≡ 3 (mod 15)`
(`sixteen_pow_five_pow`). Hence the Frobenius `τ = x ↦ x^(16^(5^(n-1)))` fixes `GF(16)` and sends
`κ` to `∗4^3·κ`, so `τ(κ + ζ) = ∗4^3·(κ + ∗4^12·ζ)` for `ζ ∈ GF(16)`. As `∗4^3` is a `p`-th power,
`κ + ∗4^e` and `κ + ∗4^(e+12)` are `p`-th powers together, and the status of `κ + ∗4^e` depends
only on `e mod 3`. The three classes contain `1 = ∗4^0`, `∗3 = ∗4^10` and `∗2 = ∗4^5`, so:

* **`excess_gap_five_pow`**: for `f(p) = 5^n` the excess is `1`, `2`, `3`, or at least `16`.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-! ### `α_5 = ∗4` -/

theorem four_lt_kappa_five : (∗4 : Nimber.{0}) < kappa 5 := by
  rw [kappa_five, OrderIso.lt_iff_lt]
  exact (natCast_lt_omega0 4).trans_le (left_le_opow _ omega0_pos)

theorem two_pow_five : (∗2 : Nimber.{0}) ^ 5 = ∗3 := by
  have h : (∗2 : Nimber.{0}) ^ 5 = (∗2) ^ 3 * (∗2) ^ 2 := by ring
  rw [h, two_pow_three, one_mul, two_sq]
  have := Nimber.add_nat.{0} 2 1
  norm_num at this ⊢

theorem three_pow_five : (∗3 : Nimber.{0}) ^ 5 = ∗2 := by
  have h3 : (∗3 : Nimber.{0}) = (∗2) ^ 2 := by
    rw [two_sq]; have := Nimber.add_nat.{0} 2 1; norm_num at this ⊢
  rw [h3, ← pow_mul, show 2 * 5 = 3 * 3 + 1 by norm_num, pow_add, pow_mul, two_pow_three]
  simp

/-- `α_5 = ∗4`: `0, 1, ∗2, ∗3` are fifth powers, and `∗4` fails the test in `GF(16)`:
`∗4^((16 - 1)/5) = ∗4^3 ≠ 1`. -/
theorem alpha_five : alpha 5 = ∗4 := by
  have h5 : Nat.Prime 5 := by norm_num
  have hnot : ∀ b < kappa 5, b ^ 5 ≠ (∗4 : Nimber.{0}) := by
    intro b hb hb5
    have h := (isPthPower_iff h5 (by norm_num) four_lt_kappa_five
      (by simp) (by rw [deg_four]; norm_num)).mp ⟨b, hb, hb5⟩
    rw [deg_four] at h
    norm_num at h
    have := pow_ne_one_of_lt_orderOf (x := (∗4 : Nimber.{0})) (n := 3) (by norm_num)
      (by rw [orderOf_four]; norm_num)
    exact this h
  have hmem : (∗4 : Nimber.{0}) ∈ {a | a < kappa 5 ∧ ∀ b < kappa 5, b ^ 5 ≠ a} :=
    ⟨four_lt_kappa_five, hnot⟩
  refine le_antisymm (csInf_le' hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro a ⟨ha, hna⟩
  by_contra hlt
  push Not at hlt
  have hv : a.val < 4 := by
    have := (OrderIso.lt_iff_lt Nimber.val).mpr hlt
    simpa using this
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (hv.trans (natCast_lt_omega0 4))
  have hm4 : m < 4 := by rw [hm] at hv; exact_mod_cast hv
  have ha' : a = ∗(m : Ordinal) := by rw [← hm]; simp
  have h2lt : (∗2 : Nimber.{0}) < kappa 5 :=
    lt_trans (by rw [OrderIso.lt_iff_lt]; norm_num) four_lt_kappa_five
  have h3lt : (∗3 : Nimber.{0}) < kappa 5 :=
    lt_trans (by rw [OrderIso.lt_iff_lt]; norm_num) four_lt_kappa_five
  interval_cases m
  · exact hna 0 (by rw [ha'] at ha; simpa using ha) (by rw [ha']; simp)
  · exact hna 1 (by rw [ha'] at ha; simpa using ha) (by rw [ha']; simp)
  · exact hna (∗3) h3lt (by rw [ha', three_pow_five]; rfl)
  · exact hna (∗2) h2lt (by rw [ha', two_pow_five]; rfl)

theorem deg_kappa_five_pow {n : ℕ} (hn : 1 ≤ n) :
    deg (kappa (5 ^ n) : Nimber.{0}) = 4 * 5 ^ n := by
  rw [deg_kappa_odd (by norm_num) (by norm_num) hn, alpha_five, deg_four, mul_comm]

theorem kappa_pow_five_pow {n : ℕ} (hn : 1 ≤ n) : (kappa (5 ^ n) : Nimber.{0}) ^ 5 ^ n = ∗4 := by
  rw [kappa_pow_self (by norm_num) (by norm_num) hn, alpha_five]

/-! ### Lifting the exponent at `5` -/

/-- `16^(5^j) = 1 + 5^(j+1)·(15t + 3)`. -/
theorem sixteen_pow_five_pow (j : ℕ) : ∃ t, 16 ^ 5 ^ j = 1 + 5 ^ (j + 1) * (15 * t + 3) := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    set c := 15 * t + 3 with hc
    set x := 5 ^ (j + 1) * c with hx
    refine ⟨t + 5 ^ j * (5 * t + 1) * c * (2 + 2 * x + x ^ 2) + 5 ^ (4 * j + 2) * (5 * t + 1) * c ^ 4,
      ?_⟩
    rw [pow_succ 5 j, pow_mul, ht]
    simp only [hx, hc]
    ring

/-! ### The orbit relation -/

section Orbit

variable {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hn : 1 ≤ n)
  (hpD : p ∣ 2 ^ (4 * 5 ^ n) - 1)

/-- The `p`-th power test in `GF(2^(4·5^n))`. -/
noncomputable def chiFive (p n : ℕ) (x : Nimber.{0}) : Nimber.{0} :=
  x ^ ((2 ^ (4 * 5 ^ n) - 1) / p)

theorem chiFive_mul (x y : Nimber.{0}) : chiFive p n (x * y) = chiFive p n x * chiFive p n y :=
  mul_pow _ _ _

include hp hp3 hp5 hpD in
theorem chiFive_of_lt_sixteen {y : Nimber.{0}} (hy0 : y ≠ 0) (hy : y < ∗16) :
    chiFive p n y = 1 := by
  have hcop : Nat.Coprime 15 p := by
    rw [show 15 = 3 * 5 by norm_num]
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
    · exact (Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3)
    · exact (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp5)
  have h15 : 15 ∣ 2 ^ (4 * 5 ^ n) - 1 := by
    have := two_pow_sub_one_dvd (e := 4) (D := 4 * 5 ^ n) (dvd_mul_right 4 _)
    simpa using this
  obtain ⟨c, hc⟩ : 15 ∣ (2 ^ (4 * 5 ^ n) - 1) / p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rwa [Nat.mul_div_cancel' hpD]
  rw [chiFive, hc, pow_mul, pow_fifteen_of_lt hy0 hy, one_pow]

/-- `P(e)`: `κ + ∗4^e` passes the `p`-th power test. -/
def PF (p n e : ℕ) : Prop := chiFive p n (kappa (5 ^ n) + (∗4 : Nimber.{0}) ^ e) = 1

theorem PF_mod {e e' : ℕ} (h : e % 15 = e' % 15) : PF p n e ↔ PF p n e' := by
  rw [PF, PF, pow_eq_pow_mod e four_pow_fifteen, pow_eq_pow_mod e' four_pow_fifteen, h]

include hp hp3 hp5 hn hpD in
/-- The Frobenius `τ = x ↦ x^(16^(5^(n-1)))`: `P(e) ↔ P(e + 12)`. -/
theorem PF_add_twelve (e : ℕ) : PF p n e ↔ PF p n (e + 12) := by
  obtain ⟨t, ht⟩ := sixteen_pow_five_pow (n - 1)
  rw [show n - 1 + 1 = n by omega] at ht
  set E := 16 ^ 5 ^ (n - 1) with hE
  have hE2 : E = 2 ^ (4 * 5 ^ (n - 1)) := by rw [hE, pow_mul]; norm_num
  have hκ : (kappa (5 ^ n) : Nimber.{0}) ^ E = (∗4) ^ 3 * kappa (5 ^ n) := by
    rw [ht, pow_add, pow_one, pow_mul, kappa_pow_five_pow hn, pow_add, pow_mul,
      four_pow_fifteen, one_pow, one_mul, mul_comm]
  have hy : ((∗4 : Nimber.{0}) ^ e) ^ E = (∗4) ^ e := by
    rw [hE]; exact pow_sixteen_pow_of_lt (four_pow_lt e).1 _
  have hsplit : ((kappa (5 ^ n) : Nimber.{0}) + (∗4) ^ e) ^ E =
      (∗4) ^ 3 * (kappa (5 ^ n) + (∗4) ^ (e + 12)) := by
    rw [hE2, pow_two_pow_add, ← hE2, hκ, hy, mul_add, ← pow_add,
      show 3 + (e + 12) = e + 15 by ring, pow_add, four_pow_fifteen, mul_one]
  have h3 := chiFive_of_lt_sixteen hp hp3 hp5 hpD (four_pow_lt 3).2 (four_pow_lt 3).1
  have hrel : chiFive p n (kappa (5 ^ n) + (∗4 : Nimber.{0}) ^ e) ^ 2 ^ (4 * 5 ^ (n - 1)) =
      chiFive p n (kappa (5 ^ n) + (∗4) ^ (e + 12)) := by
    rw [← hE2, chiFive, ← pow_mul, mul_comm, pow_mul, ← chiFive, hsplit, chiFive_mul, h3, one_mul]
  exact eq_one_iff_of_pow_two_pow hrel

include hp hp3 hp5 hn hpD in
/-- The status of `κ + ∗4^e` depends only on `e mod 3`. -/
theorem PF_iff_mod_three {e e' : ℕ} (h : e % 3 = e' % 3) : PF p n e ↔ PF p n e' := by
  have h12 := PF_add_twelve hp hp3 hp5 hn hpD (p := p)
  -- `e ↦ e + 12` generates all shifts by multiples of `3` modulo `15`
  have step : ∀ a, PF p n a ↔ PF p n (a + 3) := by
    intro a
    have h1 := h12 a
    have h2 := h12 (a + 12)
    have h3 := h12 (a + 24)
    have h4 := h12 (a + 36)
    rw [PF_mod (e := a + 48) (e' := a + 3) (by omega)] at h4
    exact h1.trans (h2.trans (h3.trans h4))
  have base : ∀ a, PF p n a ↔ PF p n (a % 3 + 3 * (a / 3 % 5)) := by
    intro a
    rw [PF_mod (e' := a % 3 + 3 * (a / 3 % 5)) (by omega)]
  have red : ∀ r s, PF p n (r + 3 * s) ↔ PF p n r := by
    intro r s
    induction s with
    | zero => simp
    | succ s ih => rw [show r + 3 * (s + 1) = r + 3 * s + 3 by ring, ← step]; exact ih
  rw [base e, base e', red, red, h]

end Orbit

theorem ne_three_five_of_ordTwo_five_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hf : ordTwo p = 5 ^ n) : p ≠ 3 ∧ p ≠ 5 := by
  have : Fact p.Prime := ⟨hp⟩
  have h5 : 5 ≤ 5 ^ n := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  constructor
  · rintro rfl
    have h : ordTwo 3 ∣ 2 := by rw [← dvd_two_pow_sub_one_iff]; norm_num
    have := Nat.le_of_dvd (by norm_num) h
    omega
  · rintro rfl
    have h : ordTwo 5 ∣ 4 := by rw [← dvd_two_pow_sub_one_iff]; norm_num
    have := Nat.le_of_dvd (by norm_num) h
    omega

theorem kappa_add_small_frob_five {n : ℕ} (hn : 1 ≤ n) {y : Nimber.{0}} (hy : y < ∗16) :
    ((kappa (5 ^ n) : Nimber.{0}) + y) ^ 2 ^ (4 * 5 ^ n) = kappa (5 ^ n) + y := by
  rw [pow_two_pow_add, (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_five_pow hn])]
  congr 1
  have := pow_sixteen_pow_of_lt hy (5 ^ n)
  rwa [show (16 : ℕ) ^ 5 ^ n = 2 ^ (4 * 5 ^ n) by rw [pow_mul]; norm_num] at this

/-- In `GF(2^(4·5^n))`, the `p`-th power status below `κ_p` is the test `chiFive`. -/
theorem status_iff_chiFive {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpD : p ∣ 2 ^ (4 * 5 ^ n) - 1) {β : Nimber.{0}} (hβ0 : β ≠ 0) (hβlt : β < kappa p)
    (hβD : β ^ 2 ^ (4 * 5 ^ n) = β) :
    (∃ γ < kappa p, γ ^ p = β) ↔ chiFive p n β = 1 := by
  have hdvd : deg β ∣ 4 * 5 ^ n := (pow_two_pow_eq_self_iff _ _).mp hβD
  have hr : 4 * 5 ^ n = deg β * (4 * 5 ^ n / deg β) := (Nat.mul_div_cancel' hdvd).symm
  have hpr : ¬ p ∣ 4 * 5 ^ n / deg β := by
    intro h
    have h4s := h.trans (Nat.div_dvd_of_dvd hdvd)
    rcases (Nat.Prime.dvd_mul hp).mp h4s with h4 | h5
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4)))
    · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h5))
  have := notPthPower_iff_pow_test hp hp2 hβ0 hβlt hr hpr hpD
  rw [chiFive]
  constructor
  · intro h; by_contra h'; exact (this.mpr h') h
  · intro h; by_contra h'; exact this.mp h' h

/-- `GF(16)^* = ⟨∗4⟩`. -/
theorem exists_four_pow' {y : Nimber.{0}} (hy0 : y ≠ 0) (h16 : y < ∗16) :
    ∃ j, y = (∗4 : Nimber.{0}) ^ j := by
  have hprim : IsPrimitiveRoot (∗4 : Nimber.{0}) 15 := orderOf_four ▸ IsPrimitiveRoot.orderOf _
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (pow_fifteen_of_lt hy0 h16)
  exact ⟨i, hi.symm⟩

/-- **Gap for `f(p) = 5^n`.** The excess is `1`, `2`, `3`, or at least `16`: the status of
`κ + ∗m` for `0 < m < 16` depends only on the class of `m = ∗4^e` in `e mod 3`, and the classes
are represented by `1`, `∗2`, `∗3`. -/
theorem excess_gap_five_pow {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hf : ordTwo p = 5 ^ n) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 1 ∨ e = 2 ∨ e = 3 ∨ 16 ≤ e := by
  have : Fact p.Prime := ⟨hp⟩
  have hge : 1 ≤ e :=
    guess_of_odd_prime_pow (by norm_num) (by norm_num) hn hf ▸ guess_le hp hp2 he
  obtain ⟨hp3, hp5⟩ := ne_three_five_of_ordTwo_five_pow hp hn hf
  have hpD : p ∣ 2 ^ (4 * 5 ^ n) - 1 :=
    (dvd_two_pow_sub_one_iff _).mpr (by rw [hf]; exact ⟨4, by ring⟩)
  have hQ : kappaSet degKappaH (5 ^ n) = [5 ^ n] :=
    kappaSet_prime_pow _ ((show Nat.Prime 5 by norm_num).isPrimePow.pow (by omega))
  have hodd : 5 ^ n % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have hcand : ∀ m : ℕ, cand p m = kappa (5 ^ n) + ∗((m : ℕ) : Ordinal) := by
    intro m
    simp [cand, hf, hQ, oddSum, headFin, hodd]
  -- the status of a small candidate is `PF` of an exponent of `∗4`
  have hstat : ∀ m : ℕ, 0 < m → m < 16 → ∃ j, ((∃ γ < kappa p, γ ^ p = cand p m) ↔ PF p n j) ∧
      (m = 1 → j = 0) ∧ (m = 2 → j = 5) ∧ (m = 3 → j = 10) := by
    intro m hm0 hm
    have hy16 : (∗((m : ℕ) : Ordinal) : Nimber.{0}) < ∗16 := by
      rw [OrderIso.lt_iff_lt]; exact_mod_cast hm
    have hy0 : (∗((m : ℕ) : Ordinal) : Nimber.{0}) ≠ 0 := by
      intro h
      have := congrArg Nimber.val h
      simp at this
      omega
    have hs := status_iff_chiFive hp hp2 hp5 hpD (cand_ne_zero hp hp2 m) (cand_lt_kappa hp hp2 m)
      (by rw [hcand]; exact kappa_add_small_frob_five hn hy16)
    rw [hcand] at hs ⊢
    by_cases h1 : m = 1
    · subst h1; refine ⟨0, ?_, fun _ => rfl, by omega, by omega⟩
      rw [hs, PF, pow_zero]; simp
    by_cases h2 : m = 2
    · subst h2; refine ⟨5, ?_, by omega, fun _ => rfl, by omega⟩
      rw [hs, PF, four_pow_five]; simp
    by_cases h3 : m = 3
    · subst h3; refine ⟨10, ?_, by omega, by omega, fun _ => rfl⟩
      rw [hs, PF, four_pow_ten]; simp
    obtain ⟨j, hj⟩ := exists_four_pow' hy0 hy16
    exact ⟨j, by rw [hs, PF, ← hj], by omega, by omega, by omega⟩
  have hpow : ∀ m : ℕ, m < e → ∃ γ < kappa p, γ ^ p = cand p m := by
    intro m hm
    by_contra hn'
    have := (isPthPower_cand_iff hp hp2 he (k := m) hm.le).mp hn'
    omega
  have he' : ¬ ∃ γ < kappa p, γ ^ p = cand p e :=
    (isPthPower_cand_iff hp hp2 he (k := e) le_rfl).mpr rfl
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3, h16⟩ := hcon
  obtain ⟨j, hj, -, -, -⟩ := hstat e (by omega) h16
  obtain ⟨j1, hj1, hj1e, -, -⟩ := hstat 1 (by norm_num) (by norm_num)
  obtain ⟨j2, hj2, -, hj2e, -⟩ := hstat 2 (by norm_num) (by norm_num)
  obtain ⟨j3, hj3, -, -, hj3e⟩ := hstat 3 (by norm_num) (by norm_num)
  have e1 := hj1e rfl; have e2 := hj2e rfl; have e3 := hj3e rfl
  subst e1 e2 e3
  have hmod : ∀ a b, a % 3 = b % 3 → (PF p n a ↔ PF p n b) :=
    fun a b h => PF_iff_mod_three hp hp3 hp5 hn hpD h
  apply he'
  rw [hj]
  have hr : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hjr : j % 3
  · exact (hmod j 0 (by omega)).mpr (hj1.mp (hpow 1 (by omega)))
  · exact (hmod j 10 (by omega)).mpr (hj3.mp (hpow 3 (by omega)))
  · exact (hmod j 5 (by omega)).mpr (hj2.mp (hpow 2 (by omega)))

end TransfiniteNim
