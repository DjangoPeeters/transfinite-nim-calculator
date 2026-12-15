import TransfiniteNim.Sharpness.Bounds

/-!
# Sharpness, part 5: gaps in the possible values of the excess

The Galois relations of Theorems B, F and I tie the statuses of whole blocks of candidates
together. With the lower bound `guess_le`, this rules out whole ranges of values, unconditionally:

* `excess_gap_two_mul_three_pow`: for `f(p) = 2·3^k`, the excess is `4` or at least `16`;
* `excess_gap_four_mul_three_pow`: for `f(p) = 4·3^k`, the excess is `0` or at least `12`;
* `excess_ne_one_fermat`, `excess_even_fermat`: for `f(p) = 2^(m+1)` (`p ∣ F_m`), the excess is
  not `1`, and any excess below `2^(2^m)` is even.

The key fact is `exists_four_pow`: the nimbers `∗4, …, ∗15`, i.e. `GF(16) ∖ GF(4)`, are exactly the
powers `∗4^j` with `5 ∤ j`.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

theorem orderOf_four : orderOf (∗4 : Nimber.{0}) = 15 := by
  have hd : orderOf (∗4 : Nimber.{0}) ∣ 15 := orderOf_dvd_of_pow_eq_one four_pow_fifteen
  have hmem : orderOf (∗4 : Nimber.{0}) ∈ Nat.divisors 15 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  have hdiv : Nat.divisors 15 = {1, 3, 5, 15} := by decide
  rw [hdiv] at hmem
  have h1 := pow_orderOf_eq_one (∗4 : Nimber.{0})
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · rw [h, pow_one] at h1; exact absurd h1 (by simp)
  · rw [h] at h1
    have h5 : (∗4 : Nimber.{0}) ^ 5 = (∗4) ^ 2 := by
      rw [show 5 = 3 + 2 from rfl, pow_add, h1, one_mul]
    rw [four_pow_five, four_sq] at h5
    have : (∗4 : Nimber.{0}) = 0 := by
      have := congrArg (· + (∗2 : Nimber.{0})) h5
      simpa [add_assoc] using this.symm
    exact absurd this (by simp)
  · rw [h, four_pow_five] at h1; exact absurd h1 (by simp)
  · exact h

/-- `GF(16) ∖ GF(4) = {∗4^j : 5 ∤ j}`. -/
theorem exists_four_pow {y : Nimber.{0}} (h4 : ∗4 ≤ y) (h16 : y < ∗16) :
    ∃ j, ¬ 5 ∣ j ∧ y = (∗4 : Nimber.{0}) ^ j := by
  have hy0 : y ≠ 0 := by
    rintro rfl; exact absurd h4 (not_le.mpr (by simp))
  have hy15 := pow_fifteen_of_lt hy0 h16
  have hprim : IsPrimitiveRoot (∗4 : Nimber.{0}) 15 := orderOf_four ▸ IsPrimitiveRoot.orderOf _
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hy15
  refine ⟨i, ?_, hi.symm⟩
  rintro ⟨c, rfl⟩
  rw [pow_mul, four_pow_five] at hi
  have hF : IsField (∗4 : Nimber.{0}) := by simp
  have h2 : (∗2 : Nimber.{0}) < ∗4 := by rw [OrderIso.lt_iff_lt]; norm_num
  have : (∗2 : Nimber.{0}) ^ c < ∗4 := hF.toIsRing.pow_lt h2
  rw [hi] at this
  exact absurd h4 (not_le.mpr this)

/-- In `GF(2^(4·3^k))`, the `p`-th power status below `κ_p` is the test `chiTest`. -/
theorem status_iff_chiTest {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hpD : p ∣ 2 ^ (4 * 3 ^ k) - 1) {β : Nimber.{0}} (hβ0 : β ≠ 0) (hβlt : β < kappa p)
    (hβD : β ^ 2 ^ (4 * 3 ^ k) = β) :
    (∃ γ < kappa p, γ ^ p = β) ↔ chiTest p k β = 1 := by
  have hdvd : deg β ∣ 4 * 3 ^ k := (pow_two_pow_eq_self_iff _ _).mp hβD
  have hr : 4 * 3 ^ k = deg β * (4 * 3 ^ k / deg β) := (Nat.mul_div_cancel' hdvd).symm
  have hpr : ¬ p ∣ 4 * 3 ^ k / deg β := by
    intro h
    have h4s := h.trans (Nat.div_dvd_of_dvd hdvd)
    rcases (Nat.Prime.dvd_mul hp).mp h4s with h4 | h3
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4)))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
  have := notPthPower_iff_pow_test hp hp2 hβ0 hβlt hr hpr hpD
  rw [chiTest]
  constructor
  · intro h; by_contra h'; exact (this.mpr h') h
  · intro h; by_contra h'; exact this.mp h' h

theorem kappa_add_small_frob {k : ℕ} (hk : 1 ≤ k) {y : Nimber.{0}} (hy : y < ∗16) :
    ((kappa (3 ^ k) : Nimber.{0}) + y) ^ 2 ^ (4 * 3 ^ k) = kappa (3 ^ k) + y := by
  rw [pow_two_pow_add, (pow_two_pow_eq_self_iff _ _).mpr
    (by rw [deg_kappa_three_pow hk]; exact ⟨2, by ring⟩)]
  congr 1
  have := pow_sixteen_pow_of_lt hy (3 ^ k)
  rwa [show (16 : ℕ) ^ 3 ^ k = 2 ^ (4 * 3 ^ k) by rw [pow_mul]; norm_num] at this

theorem three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))

/-- **Gap for `f(p) = 2·3^k`.** The excess is `4` or at least `16`: by Theorem F the candidates
`κ + ∗4, …, κ + ∗15` are all `p`-th powers or none is. -/
theorem excess_gap_two_mul_three_pow {p e k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hf : ordTwo p = 2 * 3 ^ k) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 4 ∨ 16 ≤ e := by
  have : Fact p.Prime := ⟨hp⟩
  have hge : 4 ≤ e := guess_of_two_mul_three_pow hk hf ▸ guess_le hp hp2 he
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hlt⟩ := hcon
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h3 : ordTwo 3 = 2 := by simpa using ordTwo_three
    have : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hpD : p ∣ 2 ^ (4 * 3 ^ k) - 1 :=
    (dvd_two_pow_sub_one_iff _).mpr (by rw [hf]; exact ⟨2, by ring⟩)
  have hcand : ∀ m : ℕ, cand p m = kappa (3 ^ k) + ∗((m : ℕ) : Ordinal) := by
    intro m
    simp [cand, hf, kappaSet_two_mul_three_pow hk, oddSum, headFin, three_pow_mod_two]
  -- every candidate `4 ≤ m < 16` has the status of `PT p k 1`
  have hst : ∀ m : ℕ, 4 ≤ m → m < 16 → ((∃ γ < kappa p, γ ^ p = cand p m) ↔ PT p k 1) := by
    intro m hm4 hm16
    have hy4 : (∗4 : Nimber.{0}) ≤ ∗((m : ℕ) : Ordinal) := by
      rw [OrderIso.le_iff_le]; exact_mod_cast hm4
    have hy16 : (∗((m : ℕ) : Ordinal) : Nimber.{0}) < ∗16 := by
      rw [OrderIso.lt_iff_lt]; exact_mod_cast hm16
    obtain ⟨j, hj, hjy⟩ := exists_four_pow hy4 hy16
    rw [status_iff_chiTest hp hp2 hp3 hpD (cand_ne_zero hp hp2 m) (cand_lt_kappa hp hp2 m)
      (by rw [hcand]; exact kappa_add_small_frob hk hy16), hcand, hjy,
      ← PT_iff_PT_one hp hp2 hk hf hj, PT]
  have h4 : ∃ γ < kappa p, γ ^ p = cand p 4 := by
    by_contra hn
    have := (isPthPower_cand_iff hp hp2 he (k := 4) hge).mp hn
    omega
  have he' : ¬ ∃ γ < kappa p, γ ^ p = cand p e :=
    (isPthPower_cand_iff hp hp2 he (k := e) le_rfl).mpr rfl
  exact he' ((hst e hge hlt).mpr ((hst 4 le_rfl (by norm_num)).mp h4))

/-- **Gap for `f(p) = 4·3^k`.** The excess is `0` or at least `12`: by Theorem I the candidates
`κ + ∗4, …, κ + ∗15` (`m = 0, …, 11`) are all `p`-th powers or none is. -/
theorem excess_gap_four_mul_three_pow {p e k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hf : ordTwo p = 4 * 3 ^ k) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 0 ∨ 12 ≤ e := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hlt⟩ := hcon
  have h35 := ne_three_five_of_ordTwo hp (by
    have : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega) rfl
  have hpD : p ∣ 2 ^ (4 * 3 ^ k) - 1 := (dvd_two_pow_sub_one_iff _).mpr (by rw [hf])
  have hcand : ∀ m : ℕ, cand p m = kappa (3 ^ k) + ∗((4 + m : ℕ) : Ordinal) := by
    intro m
    simp [cand, hf, kappaSet_four_mul_three_pow hk, oddSum, headFin, three_pow_mod_two]
  have hst : ∀ m : ℕ, m < 12 → ((∃ γ < kappa p, γ ^ p = cand p m) ↔ PT p k 1) := by
    intro m hm
    have hy4 : (∗4 : Nimber.{0}) ≤ ∗((4 + m : ℕ) : Ordinal) := by
      rw [OrderIso.le_iff_le]; exact_mod_cast (by omega : 4 ≤ 4 + m)
    have hy16 : (∗((4 + m : ℕ) : Ordinal) : Nimber.{0}) < ∗16 := by
      rw [OrderIso.lt_iff_lt]; exact_mod_cast (by omega : 4 + m < 16)
    obtain ⟨j, hj, hjy⟩ := exists_four_pow hy4 hy16
    rw [status_iff_chiTest hp hp2 h35.1 hpD (cand_ne_zero hp hp2 m) (cand_lt_kappa hp hp2 m)
      (by rw [hcand]; exact kappa_add_small_frob hk hy16), hcand, hjy,
      ← PT_iff_PT_one' hp h35.1 h35.2 hk hpD hj, PT]
  have h0 : ∃ γ < kappa p, γ ^ p = cand p 0 := by
    by_contra hn
    have := (isPthPower_cand_iff hp hp2 he (k := 0) (Nat.zero_le _)).mp hn
    omega
  have he' : ¬ ∃ γ < kappa p, γ ^ p = cand p e :=
    (isPthPower_cand_iff hp hp2 he (k := e) le_rfl).mpr rfl
  exact he' ((hst e hlt).mpr ((hst 0 (by norm_num)).mp h0))

/-- **Gap for the Fermat family.** For `f(p) = 2^(m+1)` the excess is not `1`: the Frobenius
`x ↦ x^(2^(2^m))` sends `F = ∗2^(2^m)` to `F + 1` (`fermat_pow_self`), so `F` and `F + 1` are
`p`-th powers together. -/
theorem excess_ne_one_fermat {p e m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : ordTwo p = 2 ^ (m + 1)) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rintro rfl
  have hq : IsPrimePow (2 ^ (m + 1)) := (Nat.prime_two.isPrimePow.pow (by omega))
  have hcand : ∀ x : ℕ, cand p x = ∗((2 ^ 2 ^ m + x : ℕ) : Ordinal) := by
    intro x
    have hev : 2 ^ (m + 1) % 2 = 0 := by simp [Nat.pow_succ]
    have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    simp [cand, hf, kappaSet_prime_pow _ hq, oddSum, headFin, hev, hdiv]
  have h1 : cand p 1 = fermat m + 1 := by
    rw [hcand, fermat]
    have := Nimber.add_nat (2 ^ 2 ^ m) 1
    rw [nat_xor_eq_add (i := 1) (by
      exact (Nat.pow_dvd_pow 2 (Nat.one_le_two_pow)).trans dvd_rfl) (by norm_num)] at this
    simpa using this.symm
  have h0 : cand p 0 = fermat m := by rw [hcand]; simp [fermat]
  have hp0 : ∃ γ < kappa p, γ ^ p = cand p 0 := by
    by_contra hn
    have := (isPthPower_cand_iff hp hp2 he (k := 0) (Nat.zero_le _)).mp hn
    omega
  have hn1 : ¬ ∃ γ < kappa p, γ ^ p = cand p 1 :=
    (isPthPower_cand_iff hp hp2 he (k := 1) le_rfl).mpr rfl
  apply hn1
  rw [h1, ← fermat_pow_self, isPthPower_pow_two_pow_iff hp, ← h0]
  exact hp0

/-- **Parity for the Fermat family.** For `f(p) = 2^(m+1)`, an excess below `N = 2^(2^m)` is
even: for `x < N` the Frobenius `y ↦ y^N` sends `F + x` to `F + 1 + x`, so the candidates `2t` and
`2t + 1` are `p`-th powers together. -/
theorem excess_even_fermat {p e m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : ordTwo p = 2 ^ (m + 1)) (he : alpha p = ∗((kappaH (ordTwo p)).val + e))
    (hlt : e < 2 ^ 2 ^ m) : Even e := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hodd
  obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp hodd
  have hq : IsPrimePow (2 ^ (m + 1)) := (Nat.prime_two.isPrimePow.pow (by omega))
  have hcand : ∀ x : ℕ, cand p x = ∗((2 ^ 2 ^ m + x : ℕ) : Ordinal) := by
    intro x
    have hev : 2 ^ (m + 1) % 2 = 0 := by simp [Nat.pow_succ]
    have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    simp [cand, hf, kappaSet_prime_pow _ hq, oddSum, headFin, hev, hdiv]
  have hsplit : ∀ x : ℕ, x < 2 ^ 2 ^ m →
      (∗((2 ^ 2 ^ m + x : ℕ) : Ordinal) : Nimber.{0}) = fermat m + ∗((x : ℕ) : Ordinal) := by
    intro x hx
    have := Nimber.add_nat (2 ^ 2 ^ m) x
    rw [nat_xor_eq_add (i := 2 ^ m) dvd_rfl hx] at this
    simpa [fermat] using this.symm
  have hx2 : (2 * t : ℕ) < 2 ^ 2 ^ m := by omega
  have hsmall : (∗((2 * t : ℕ) : Ordinal) : Nimber.{0}) ^ 2 ^ 2 ^ m = ∗((2 * t : ℕ) : Ordinal) :=
    pow_eq_self_of_isField (isField_two_two_pow.{0} m)
      (by rw [OrderIso.lt_iff_lt]; exact_mod_cast hx2)
  have hodd1 : (∗((2 * t + 1 : ℕ) : Ordinal) : Nimber.{0}) = ∗((2 * t : ℕ) : Ordinal) + 1 := by
    have := Nimber.add_nat (2 * t) 1
    rw [nat_xor_eq_add (i := 1) (by simp) (by norm_num)] at this
    simpa using this.symm
  have hpow : (cand p (2 * t)) ^ 2 ^ 2 ^ m = cand p (2 * t + 1) := by
    rw [hcand, hcand, hsplit _ hx2, hsplit _ hlt, pow_two_pow_add, fermat_pow_self, hsmall,
      hodd1]
    ring
  have hp0 : ∃ γ < kappa p, γ ^ p = cand p (2 * t) := by
    by_contra hn
    have := (isPthPower_cand_iff hp hp2 he (k := 2 * t) (by omega)).mp hn
    omega
  have hn1 : ¬ ∃ γ < kappa p, γ ^ p = cand p (2 * t + 1) :=
    (isPthPower_cand_iff hp hp2 he (k := 2 * t + 1) le_rfl).mpr rfl
  exact hn1 (by rw [← hpow, isPthPower_pow_two_pow_iff hp]; exact hp0)

end TransfiniteNim
