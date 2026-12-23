import TransfiniteNim.Sharpness.OrbitGapFive

/-!
# Sharpness, part 10: an orbit gap for `f(p) = 4·5^n`

For `f(p) = 4·5^n` we have `Q(f) = {5^n}` (as `4 ∣ d(κ_{5^n}) = 4·5^n`), the guess is `1`, and the
candidates are again `κ + ∗m` with `κ = κ_{5^n}`, in the same field `GF(2^(4·5^n))` as for
`f = 5^n`. So `PF_iff_mod_three` applies: the status of `κ + ∗4^e` depends only on `e mod 3`.

The new ingredient is the Frobenius `σ = x ↦ x^(4^(5^n))`, which *inverts* the `p`-th power test:
`2^(2·5^n) ≡ -1 (mod p)` since `ord_p(2) = 4·5^n`. Lifting the exponent gives
`4^(5^n) + 1 = 5^(n+1)·s` with `3 ∤ s`, so `σ(κ) = c·κ⁻¹` with `c = ∗4^a`, `a = 5s ≢ 0 (mod 15)`,
and `σ(∗4^e) = ∗4^(4e)`. Hence `σ(κ + ∗4^e) = κ⁻¹·∗4^(4e)·(κ + ∗4^(a + 11e))`, and
`χ(κ + ∗4^e)·χ(κ + ∗4^(a+11e)) = 1` (`chiFive_mul_chiFive_eq_one`). When `a + 11e ≡ e (mod 15)`
this gives `χ² = 1`, so `χ = 1`: one class is a forced `p`-th power, and the other two are linked.

* **`excess_gap_four_mul_five_pow`**: for `f(p) = 4·5^n` the excess is `1` or at least `16`.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-! ### Arithmetic -/

/-- `4^(5^j) ≡ -1 (mod 5^(j+1))`. -/
theorem five_pow_dvd_four_pow_add_one (j : ℕ) : 5 ^ (j + 1) ∣ 4 ^ 5 ^ j + 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    have ha : ((4 : ℤ) ^ 5 ^ j) = 5 ^ (j + 1) * t - 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) ht
      push_cast at this; linarith
    have h : ((4 ^ 5 ^ (j + 1) + 1 : ℕ) : ℤ) =
        ((5 ^ (j + 1 + 1) : ℕ) : ℤ) * (t * (5 ^ (4 * j + 3) * t ^ 4 - 5 ^ (3 * j + 3) * t ^ 3
          + 2 * 5 ^ (2 * j + 2) * t ^ 2 - 2 * 5 ^ (j + 1) * t + 1)) := by
      push_cast
      rw [pow_succ 5 j, pow_mul, ha]; ring
    exact Int.natCast_dvd_natCast.mp ⟨_, h⟩

theorem four_pow_add_one_mod_three (k : ℕ) : (4 ^ k + 1) % 3 = 2 := by
  rw [Nat.add_mod, Nat.pow_mod]; norm_num

theorem four_pow_five_pow_mod_fifteen (n : ℕ) : 4 ^ 5 ^ n % 15 = 4 := by
  obtain ⟨k, hk⟩ : Odd (5 ^ n) := Odd.pow (by decide)
  rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

/-! ### `Q(4·5^n) = {5^n}` and the guess -/

theorem maxPowMinPrimeDiv_four_mul_five_pow (n : ℕ) : maxPowMinPrimeDiv (4 * 5 ^ n) = 4 := by
  have hmin : (4 * 5 ^ n).minFac = 2 := Nat.minFac_eq_two_iff _ |>.mpr ⟨2 * 5 ^ n, by ring⟩
  rw [maxPowMinPrimeDiv, hmin, show 4 * 5 ^ n = 2 ^ 2 * 5 ^ n by ring,
    Nat.factorization_mul (by norm_num) (pow_ne_zero _ (by norm_num)),
    Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization,
    (show Nat.Prime 5 by norm_num).factorization]
  simp

theorem kappaSet_four_mul_five_pow {n : ℕ} (hn : 1 ≤ n) :
    kappaSet degKappaH (4 * 5 ^ n) = [5 ^ n] := by
  have hn0 : n ≠ 0 := by omega
  have h5 : 5 ≤ 5 ^ n := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hdiv : 4 * 5 ^ n / 4 = 5 ^ n := by omega
  have hdeg : 4 ∣ degKappaH (5 ^ n) := by
    rw [degKappaH, kappaH_prime_pow ((show Nat.Prime 5 by norm_num).isPrimePow.pow hn0),
      deg_kappa_five_pow hn]
    exact dvd_mul_right 4 _
  rw [kappaSet, dite_eq_left ⟨by omega, by rw [maxPowMinPrimeDiv_four_mul_five_pow]; omega⟩]
  simp only [maxPowMinPrimeDiv_four_mul_five_pow, hdiv, hdeg, ↓reduceIte]
  exact kappaSet_prime_pow _ ((show Nat.Prime 5 by norm_num).isPrimePow.pow hn0)

theorem guess_of_four_mul_five_pow {p n : ℕ} (hn : 1 ≤ n) (hf : ordTwo p = 4 * 5 ^ n) :
    guess p = 1 := by
  unfold guess
  split_ifs with h4 h1
  · exfalso
    obtain ⟨-, -, j, hj⟩ := h4
    rw [hf, show 4 * 5 ^ n / 2 = 2 * 5 ^ n by omega] at hj
    have h2 : Even (2 * 5 ^ n) := even_two_mul _
    rw [hj] at h2
    exact (Nat.not_even_iff_odd.mpr (Odd.pow (by decide))) h2
  · rfl
  · exact absurd ⟨5 ^ n, by rw [hf, kappaSet_four_mul_five_pow hn], Odd.pow (by decide)⟩ h1

/-! ### The inverting Frobenius -/

theorem kappa_five_add_ne_zero {n : ℕ} (hn : 1 ≤ n) {y : Nimber.{0}} (hy : y < ∗16) :
    (kappa (5 ^ n) : Nimber.{0}) + y ≠ 0 := by
  intro h
  have hk : (kappa (5 ^ n) : Nimber.{0}) = y := by
    have := congrArg (· + y) h
    simpa [add_assoc, add_self] using this
  have h16 := pow_sixteen_pow_of_lt hy 1
  rw [← hk, pow_one, show (16 : ℕ) = 2 ^ 4 by norm_num, pow_two_pow_eq_self_iff,
    deg_kappa_five_pow hn] at h16
  have h5 : 5 ≤ 5 ^ n := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have := Nat.le_of_dvd (by norm_num) h16
  omega

theorem chiFive_pow_prime {p n : ℕ} (hpD : p ∣ 2 ^ (4 * 5 ^ n) - 1) {x : Nimber.{0}} (hx0 : x ≠ 0)
    (hxD : x ^ 2 ^ (4 * 5 ^ n) = x) : chiFive p n x ^ p = 1 := by
  rw [chiFive, ← pow_mul, Nat.div_mul_cancel hpD]
  have hpos : 1 ≤ 2 ^ (4 * 5 ^ n) := Nat.one_le_two_pow
  have h : x ^ (2 ^ (4 * 5 ^ n) - 1) * x = 1 * x := by
    rw [← pow_succ, Nat.sub_add_cancel hpos, hxD, one_mul]
  exact mul_right_cancel₀ hx0 h

theorem eq_one_of_sq_of_pow_prime {A : Nimber.{0}} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h2 : A * A = 1) (hpA : A ^ p = 1) : A = 1 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  rw [hk, pow_succ, pow_mul, pow_two, h2, one_pow, one_mul] at hpA
  exact hpA

/-- The key relation: `χ(κ + ∗4^e) · χ(κ + ∗4^(a + 11e)) = 1`, where `κ^(4^(5^n) + 1) = ∗4^a`. -/
theorem chiFive_mul_chiFive_eq_one {p n a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (hn : 1 ≤ n) (hpD : p ∣ 2 ^ (4 * 5 ^ n) - 1) (hpE : p ∣ 4 ^ 5 ^ n + 1)
    (ha : (kappa (5 ^ n) : Nimber.{0}) ^ (4 ^ 5 ^ n + 1) = (∗4) ^ a)
    (hκ : chiFive p n (kappa (5 ^ n)) = 1) (e : ℕ) :
    chiFive p n (kappa (5 ^ n) + (∗4) ^ e) * chiFive p n (kappa (5 ^ n) + (∗4) ^ (a + 11 * e)) = 1 := by
  set κ : Nimber.{0} := kappa (5 ^ n) with hκdef
  set E := 4 ^ 5 ^ n with hEdef
  have hE2 : E = 2 ^ (2 * 5 ^ n) := by rw [hEdef, pow_mul]; norm_num
  have hκ0 : κ ≠ 0 := kappa_ne_zero_odd (show Nat.Prime 5 by norm_num) (by norm_num) hn
  have hκE : κ ^ E = (∗4) ^ a * κ⁻¹ := by
    rw [← ha, pow_succ, mul_assoc, mul_inv_cancel₀ hκ0, mul_one]
  have hyE : ((∗4 : Nimber.{0}) ^ e) ^ E = (∗4) ^ (4 * e) := by
    rw [← pow_mul, pow_eq_pow_mod _ four_pow_fifteen, pow_eq_pow_mod (4 * e) four_pow_fifteen]
    congr 1
    rw [Nat.mul_mod, four_pow_five_pow_mod_fifteen]
    omega
  have h15 : (∗4 : Nimber.{0}) ^ (4 * e) * (∗4) ^ (a + 11 * e) = (∗4) ^ a := by
    rw [← pow_add, show 4 * e + (a + 11 * e) = a + 15 * e by ring, pow_add, pow_mul,
      four_pow_fifteen, one_pow, mul_one]
  have hsplit : (κ + (∗4) ^ e) ^ E = κ⁻¹ * (∗4) ^ (4 * e) * (κ + (∗4) ^ (a + 11 * e)) := by
    rw [hE2, pow_two_pow_add, ← hE2, hκE, hyE]
    symm
    calc κ⁻¹ * (∗4 : Nimber.{0}) ^ (4 * e) * (κ + (∗4) ^ (a + 11 * e))
        = (∗4) ^ (4 * e) * (κ⁻¹ * κ) + κ⁻¹ * ((∗4) ^ (4 * e) * (∗4) ^ (a + 11 * e)) := by ring
      _ = (∗4) ^ (4 * e) + κ⁻¹ * (∗4) ^ a := by rw [inv_mul_cancel₀ hκ0, mul_one, h15]
      _ = (∗4) ^ a * κ⁻¹ + (∗4) ^ (4 * e) := by ring
  have hinv : chiFive p n κ⁻¹ = 1 := by rw [chiFive, inv_pow, ← chiFive, hκ, inv_one]
  have hsmall : chiFive p n ((∗4 : Nimber.{0}) ^ (4 * e)) = 1 :=
    chiFive_of_lt_sixteen hp hp3 hp5 hpD (four_pow_lt _).2 (four_pow_lt _).1
  have hrel : chiFive p n (κ + (∗4) ^ e) ^ E = chiFive p n (κ + (∗4) ^ (a + 11 * e)) := by
    rw [chiFive, ← pow_mul, mul_comm, pow_mul, ← chiFive, hsplit, chiFive_mul, chiFive_mul, hinv,
      hsmall, one_mul, one_mul]
  have hx0 : κ + (∗4 : Nimber.{0}) ^ e ≠ 0 := kappa_five_add_ne_zero hn (four_pow_lt e).1
  have hpw := chiFive_pow_prime hpD hx0 (kappa_add_small_frob_five hn (four_pow_lt e).1)
  obtain ⟨r, hr⟩ := hpE
  rw [← hrel, ← pow_succ', hr, pow_mul, hpw, one_pow]

/-! ### The gap -/

/-- **Gap for `f(p) = 4·5^n`.** The excess is `1` or at least `16`. -/
theorem excess_gap_four_mul_five_pow {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hf : ordTwo p = 4 * 5 ^ n) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 1 ∨ 16 ≤ e := by
  have : Fact p.Prime := ⟨hp⟩
  have h5 : 5 ≤ 5 ^ n := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hge : 1 ≤ e := guess_of_four_mul_five_pow hn hf ▸ guess_le hp hp2 he
  obtain ⟨hp3, hp5⟩ := ne_three_five_of_ordTwo hp (by omega) hf
  have hpD : p ∣ 2 ^ (4 * 5 ^ n) - 1 := (dvd_two_pow_sub_one_iff _).mpr (by rw [hf])
  have hpE : p ∣ 4 ^ 5 ^ n + 1 := by
    have hfac := two_pow_two_mul_sub_one (2 * 5 ^ n)
    rw [show 2 * (2 * 5 ^ n) = 4 * 5 ^ n by ring] at hfac
    rw [hfac] at hpD
    rcases (Nat.Prime.dvd_mul hp).mp hpD with h | h
    · exfalso
      rw [dvd_two_pow_sub_one_iff, hf] at h
      have := Nat.le_of_dvd (by positivity) h
      omega
    · rwa [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at h
  have hQ := kappaSet_four_mul_five_pow hn
  have hodd : 5 ^ n % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have hcand : ∀ m : ℕ, cand p m = kappa (5 ^ n) + ∗((m : ℕ) : Ordinal) := by
    intro m
    simp [cand, hf, hQ, oddSum, headFin, hodd]
  have hstatus : ∀ m : ℕ, m < 16 → ((∃ γ < kappa p, γ ^ p = cand p m) ↔
      chiFive p n (kappa (5 ^ n) + ∗((m : ℕ) : Ordinal)) = 1) := by
    intro m hm
    have hy16 : (∗((m : ℕ) : Ordinal) : Nimber.{0}) < ∗16 := by
      rw [OrderIso.lt_iff_lt]; exact_mod_cast hm
    have hs := status_iff_chiFive hp hp2 hp5 hpD (cand_ne_zero hp hp2 m) (cand_lt_kappa hp hp2 m)
      (by rw [hcand]; exact kappa_add_small_frob_five hn hy16)
    rw [hs, hcand]
  have hpow : ∀ m : ℕ, m < e → ∃ γ < kappa p, γ ^ p = cand p m := by
    intro m hm
    by_contra hn'
    have := (isPthPower_cand_iff hp hp2 he (k := m) hm.le).mp hn'
    omega
  have he' : ¬ ∃ γ < kappa p, γ ^ p = cand p e :=
    (isPthPower_cand_iff hp hp2 he (k := e) le_rfl).mpr rfl
  -- `κ` is a `p`-th power
  have hκ : chiFive p n (kappa (5 ^ n)) = 1 := by
    have := (hstatus 0 (by norm_num)).mp (hpow 0 hge)
    simpa using this
  -- `κ^(4^(5^n) + 1) = ∗4^(5s)` with `3 ∤ s`
  obtain ⟨s, hs⟩ := five_pow_dvd_four_pow_add_one n
  have hs3 : s % 3 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ 4 ^ 5 ^ n + 1 := by
      rw [hs]; exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    have := four_pow_add_one_mod_three (5 ^ n)
    omega
  have ha : (kappa (5 ^ n) : Nimber.{0}) ^ (4 ^ 5 ^ n + 1) = (∗4) ^ (5 * s) := by
    rw [hs, pow_succ 5 n, mul_assoc, pow_mul, kappa_pow_five_pow hn]
  have hrel := chiFive_mul_chiFive_eq_one hp hp3 hp5 hn hpD hpE ha hκ
  -- `PF e ↔ PF (a + 11 e)`, and the fixed class is forced
  have hlink : ∀ x, PF p n x ↔ PF p n (5 * s + 11 * x) := by
    intro x
    have h := hrel x
    unfold PF
    constructor
    · intro hx; rwa [hx, one_mul] at h
    · intro hx; rwa [hx, mul_one] at h
  have hforced : ∀ x, (5 * s + 11 * x) % 15 = x % 15 → PF p n x := by
    intro x hx
    have h := hrel x
    have heq : chiFive p n (kappa (5 ^ n) + (∗4 : Nimber.{0}) ^ (5 * s + 11 * x)) =
        chiFive p n (kappa (5 ^ n) + (∗4) ^ x) := by
      rw [pow_eq_pow_mod (5 * s + 11 * x) four_pow_fifteen, pow_eq_pow_mod x four_pow_fifteen, hx]
    rw [heq] at h
    exact eq_one_of_sq_of_pow_prime hp hp2 h
      (chiFive_pow_prime hpD (kappa_five_add_ne_zero hn (four_pow_lt x).1)
        (kappa_add_small_frob_five hn (four_pow_lt x).1))
  have hmod : ∀ a b, a % 3 = b % 3 → (PF p n a ↔ PF p n b) :=
    fun a b h => PF_iff_mod_three hp hp3 hp5 hn hpD h
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h16⟩ := hcon
  -- `κ + 1` is a `p`-th power
  have hP0 : PF p n 0 := by
    have := (hstatus 1 (by norm_num)).mp (hpow 1 (by omega))
    unfold PF; simpa using this
  -- all three classes are `p`-th powers
  have hall : ∀ j, PF p n j := by
    have hcls : PF p n 0 ∧ PF p n 1 ∧ PF p n 2 := by
      have hs' : s % 3 = 1 ∨ s % 3 = 2 := by omega
      rcases hs' with hs1 | hs2
      · refine ⟨hP0, hforced 1 (by omega), ?_⟩
        have h5' := (hlink 0).mp hP0
        exact (hmod (5 * s + 11 * 0) 2 (by omega)).mp h5'
      · refine ⟨hP0, ?_, hforced 2 (by omega)⟩
        have h5' := (hlink 0).mp hP0
        exact (hmod (5 * s + 11 * 0) 1 (by omega)).mp h5'
    intro j
    have hr : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hjr : j % 3
    · exact (hmod j 0 (by omega)).mpr hcls.1
    · exact (hmod j 1 (by omega)).mpr hcls.2.1
    · exact (hmod j 2 (by omega)).mpr hcls.2.2
  apply he'
  rw [hstatus e h16]
  have hy16 : (∗((e : ℕ) : Ordinal) : Nimber.{0}) < ∗16 := by
    rw [OrderIso.lt_iff_lt]; exact_mod_cast h16
  have hy0 : (∗((e : ℕ) : Ordinal) : Nimber.{0}) ≠ 0 := by
    intro h
    have := congrArg Nimber.val h
    simp at this
    omega
  obtain ⟨j, hj⟩ := exists_four_pow' hy0 hy16
  rw [hj]
  exact hall j

end TransfiniteNim
