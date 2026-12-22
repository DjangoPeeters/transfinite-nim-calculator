import TransfiniteNim.Sharpness.OrbitGap
import TransfiniteNim.GF256Orbits

/-!
# Sharpness, part 11: an orbit gap for `f(p) = 8·3^k`

For `f(p) = 8·3^k` we have `Q(f) = {8, 3^k}`, the guess is `0` and the candidates are
`κ + ∗(16 + m)` with `κ = κ_{3^k}`, in `GF(2^(8·3^k)) = GF(256)(κ)`.

The Frobenius `σ = x ↦ x^(2^(3^(k-1)))` sends `κ` to `∗2·κ⁻¹` (`kappa_pow_frob`) and acts on
`GF(256)` as `y ↦ y^(2^r)` with `r = 3^(k-1) mod 8 ∈ {1, 3}`. So
`σ(κ + y) = κ⁻¹·y'·(κ + ∗2·y'⁻¹)` with `y' = y^(2^r)`, and `κ + y`, `κ + g_r(y)` are `p`-th powers
together, where `g_r(y) = ∗2·(y⁻¹)^(2^r)` (`chiE_iff_gmap`).

The orbits of `g_r` on `GF(256)` are computed with the verified nim multiplication `nmul`
(`nmul_spec`) by `decide +kernel` (`orbOk_one`, `orbOk_three`): every `z ∈ [16, 64)` other than
`16, 18, 24, 26` has a smaller element `≥ 16` in its orbit.

* **`excess_gap_eight_mul_three_pow`**: for `f(p) = 8·3^k` the excess is `0, 2, 8, 10` or `≥ 48`.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-! ### Correctness of the `ℕ` functions -/

theorem lt_256_iff (z : ℕ) : z < 2 ^ 2 ^ 3 ↔ z < 256 := by norm_num

abbrev nb (z : ℕ) : Nimber.{0} := ∗(z : Ordinal)

theorem nsq_spec {z : ℕ} (hz : z < 256) : nsq z < 256 ∧ nb (nsq z) = nb z ^ 2 := by
  obtain ⟨h1, h2⟩ := nmul_spec 3 z (by norm_num; exact hz) z (by norm_num; exact hz)
  exact ⟨by simpa [nsq] using h1, by simp only [nb, nsq, h2, pow_two]⟩

theorem nfrob_spec (r : ℕ) : ∀ {z : ℕ}, z < 256 → nfrob r z < 256 ∧ nb (nfrob r z) = nb z ^ 2 ^ r := by
  induction r with
  | zero => intro z hz; exact ⟨hz, by simp [nfrob]⟩
  | succ r ih =>
    intro z hz
    obtain ⟨h1, h2⟩ := nsq_spec hz
    obtain ⟨h3, h4⟩ := ih h1
    refine ⟨h3, ?_⟩
    rw [nfrob, h4, h2, ← pow_mul, ← pow_succ']

theorem npm_spec (k : ℕ) : ∀ {z : ℕ}, z < 256 → npm k z < 256 ∧ nb (npm k z) = nb z ^ (2 ^ k - 1) := by
  induction k with
  | zero => intro z _; exact ⟨by simp [npm], by simp [npm]⟩
  | succ k ih =>
    intro z hz
    obtain ⟨h1, h2⟩ := ih hz
    obtain ⟨h3, h4⟩ := nsq_spec h1
    obtain ⟨h5, h6⟩ := nmul_spec 3 _ (by norm_num; exact h3) z (by norm_num; exact hz)
    refine ⟨by simpa [npm] using h5, ?_⟩
    rw [npm, nb, h6, ← nb, ← nb, h4, h2, ← pow_mul, ← pow_succ]
    congr 1
    have := Nat.one_le_two_pow (n := k)
    rw [pow_succ]; omega

theorem nb_lt_256 {z : ℕ} (hz : z < 256) : nb z < ∗((256 : ℕ) : Ordinal) := by
  rw [nb, OrderIso.lt_iff_lt]; exact_mod_cast hz

theorem isField_256 : IsField (∗((256 : ℕ) : Ordinal.{0})) := by
  have := isField_two_two_pow.{0} 3
  norm_num at this ⊢
  exact this

theorem pow_255_of_lt {y : Nimber.{0}} (hy0 : y ≠ 0) (hy : y < ∗((256 : ℕ) : Ordinal)) :
    y ^ 255 = 1 := by
  have h := pow_eq_self_of_isField isField_256 hy
  have : y ^ 255 * y = 1 * y := by rw [← pow_succ, h, one_mul]
  exact mul_right_cancel₀ hy0 this

theorem pow_256_pow_of_lt {y : Nimber.{0}} (hy : y < ∗((256 : ℕ) : Ordinal)) (q : ℕ) :
    y ^ 2 ^ (8 * q) = y := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 8 * (q + 1) = 8 * q + 8 by ring, pow_add, pow_mul, ih]
    exact pow_eq_self_of_isField isField_256 hy

theorem ninv_spec {z : ℕ} (hz0 : 0 < z) (hz : z < 256) : ninv z < 256 ∧ nb (ninv z) = (nb z)⁻¹ := by
  obtain ⟨h1, h2⟩ := npm_spec 7 hz
  obtain ⟨h3, h4⟩ := nsq_spec h1
  refine ⟨h3, ?_⟩
  have hne : nb z ≠ 0 := by
    intro h; have := congrArg Nimber.val h; simp at this; omega
  rw [ninv, h4, h2, ← pow_mul]
  norm_num
  have h255 := pow_255_of_lt hne (nb_lt_256 hz)
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, h255]

theorem nb_ne_zero {z : ℕ} (hz0 : 0 < z) : nb z ≠ 0 := by
  intro h; have := congrArg Nimber.val h; simp at this; omega

theorem gmap_spec (r : ℕ) {z : ℕ} (hz0 : 0 < z) (hz : z < 256) :
    0 < gmap r z ∧ gmap r z < 256 ∧ nb (gmap r z) = ∗2 * ((nb z)⁻¹) ^ 2 ^ r := by
  obtain ⟨h1, h2⟩ := ninv_spec hz0 hz
  obtain ⟨h3, h4⟩ := nfrob_spec r h1
  obtain ⟨h5, h6⟩ := nmul_spec 3 2 (by norm_num) _ (by norm_num; exact h3)
  have hval : nb (gmap r z) = ∗2 * ((nb z)⁻¹) ^ 2 ^ r := by
    have h7 : nb (gmap r z) = nb 2 * nb (nfrob r (ninv z)) := h6
    rw [h7, h4, h2]; simp [nb]
  refine ⟨?_, by simpa [gmap] using h5, hval⟩
  rcases Nat.eq_zero_or_pos (gmap r z) with h0 | h0
  · exfalso
    have : nb (gmap r z) = 0 := by rw [h0]; simp [nb]
    rw [hval] at this
    have h2ne : (∗2 : Nimber.{0}) ≠ 0 := by
      intro h; have := congrArg Nimber.val h; simp at this
    exact mul_ne_zero h2ne (pow_ne_zero _ (inv_ne_zero (nb_ne_zero hz0))) this
  · exact h0

/-- Following the orbit preserves any `g_r`-invariant predicate. -/
theorem orbMin_iff (r : ℕ) (S : ℕ → Prop) (hS : ∀ z, 0 < z → z < 256 → (S z ↔ S (gmap r z))) :
    ∀ n z best, 0 < z → z < 256 → 0 < best → best < 256 → (S z ↔ S best) →
      (S z ↔ S (orbMin r n z best)) := by
  intro n
  induction n with
  | zero => intro z best _ _ _ _ h; exact h
  | succ n ih =>
    intro z best hz0 hz hb0 hb h
    obtain ⟨g0, g1, -⟩ := gmap_spec r hz0 hz
    have hgz := hS z hz0 hz
    rw [orbMin, hgz]
    refine ih _ _ g0 g1 ?_ ?_ ?_
    · rcases le_total best z with hle | hle
      · rw [min_eq_left hle]; exact hb0
      · rw [min_eq_right hle]; exact hz0
    · exact lt_of_le_of_lt (min_le_right _ _) hz
    · rcases le_total best z with hle | hle
      · rw [min_eq_left hle, ← hgz]; exact h
      · rw [min_eq_right hle]; exact hgz.symm

/-! ### `Q(8·3^k) = {8, 3^k}`, the guess, and the test -/

theorem kappaSet_eight_mul_three_pow {k : ℕ} (hk : 1 ≤ k) :
    kappaSet degKappaH (8 * 3 ^ k) = [8, 3 ^ k] := by
  have hk0 : k ≠ 0 := by omega
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hmax : maxPowMinPrimeDiv (8 * 3 ^ k) = 8 := by
    have hmin : (8 * 3 ^ k).minFac = 2 :=
      Nat.minFac_eq_two_iff _ |>.mpr ⟨4 * 3 ^ k, by ring⟩
    rw [maxPowMinPrimeDiv, hmin, show 8 * 3 ^ k = 2 ^ 3 * 3 ^ k by ring,
      Nat.factorization_mul (by norm_num) (pow_ne_zero _ (by norm_num)),
      Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization,
      Nat.prime_three.factorization]
    simp
  have hdiv : 8 * 3 ^ k / 8 = 3 ^ k := by omega
  have hdeg : ¬ 8 ∣ degKappaH (3 ^ k) := by
    rw [degKappaH, kappaH_prime_pow (Nat.prime_three.isPrimePow.pow hk0),
      deg_kappa_odd Nat.prime_three (by norm_num) hk, deg_alpha_three]
    intro h
    obtain ⟨c, hc⟩ := h
    have : 2 ∣ 3 ^ k := ⟨2 * c, by omega⟩
    exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
      (Nat.prime_two.dvd_of_dvd_pow this)) (by norm_num)
  rw [kappaSet, dite_eq_left ⟨by omega, by rw [hmax]; omega⟩]
  simp only [hmax, hdiv, hdeg, ↓reduceIte]
  rw [kappaSet_prime_pow _ (Nat.prime_three.isPrimePow.pow hk0)]

theorem guess_of_eight_mul_three_pow {p k : ℕ} (hk : 1 ≤ k) (hf : ordTwo p = 8 * 3 ^ k) :
    guess p = 0 := by
  unfold guess
  split_ifs with h4 h1
  · exfalso
    obtain ⟨-, -, j, hj⟩ := h4
    rw [hf, show 8 * 3 ^ k / 2 = 2 * (2 * 3 ^ k) by omega] at hj
    have h2 : Even (2 * (2 * 3 ^ k)) := even_two_mul _
    rw [hj] at h2
    exact (Nat.not_even_iff_odd.mpr (Odd.pow (by decide))) h2
  · exfalso
    obtain ⟨q, hQ, -⟩ := h1
    rw [hf, kappaSet_eight_mul_three_pow hk] at hQ
    simp at hQ
  · rfl

/-- The `p`-th power test in `GF(2^(8·3^k))`. -/
noncomputable def chiE (p k : ℕ) (x : Nimber.{0}) : Nimber.{0} :=
  x ^ ((2 ^ (8 * 3 ^ k) - 1) / p)

theorem chiE_mul (p k : ℕ) (x y : Nimber.{0}) : chiE p k (x * y) = chiE p k x * chiE p k y :=
  mul_pow _ _ _

theorem chiE_eq_one_of_pow {p k M : ℕ} (hp : p.Prime) (hcop : Nat.Coprime M p)
    (hM : M ∣ 2 ^ (8 * 3 ^ k) - 1) (hpD : p ∣ 2 ^ (8 * 3 ^ k) - 1) {y : Nimber.{0}}
    (hy : y ^ M = 1) : chiE p k y = 1 := by
  obtain ⟨c, hc⟩ : M ∣ (2 ^ (8 * 3 ^ k) - 1) / p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rwa [Nat.mul_div_cancel' hpD]
  rw [chiE, hc, pow_mul, hy, one_pow]

theorem kappa_three_add_small_frob {k : ℕ} (hk : 1 ≤ k) {y : Nimber.{0}}
    (hy : y < ∗((256 : ℕ) : Ordinal)) :
    ((kappa (3 ^ k) : Nimber.{0}) + y) ^ 2 ^ (8 * 3 ^ k) = kappa (3 ^ k) + y := by
  rw [pow_two_pow_add, (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hk]; exact ⟨4, by ring⟩),
    show 8 * 3 ^ k = 8 * 3 ^ k by rfl, pow_256_pow_of_lt hy]

theorem status_iff_chiE {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hpD : p ∣ 2 ^ (8 * 3 ^ k) - 1) {β : Nimber.{0}} (hβ0 : β ≠ 0) (hβlt : β < kappa p)
    (hβD : β ^ 2 ^ (8 * 3 ^ k) = β) :
    (∃ γ < kappa p, γ ^ p = β) ↔ chiE p k β = 1 := by
  have hdvd : deg β ∣ 8 * 3 ^ k := (pow_two_pow_eq_self_iff _ _).mp hβD
  have hr : 8 * 3 ^ k = deg β * (8 * 3 ^ k / deg β) := (Nat.mul_div_cancel' hdvd).symm
  have hpr : ¬ p ∣ 8 * 3 ^ k / deg β := by
    intro h
    have h8s := h.trans (Nat.div_dvd_of_dvd hdvd)
    rcases (Nat.Prime.dvd_mul hp).mp h8s with h8 | h3
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by norm_num; exact h8)))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
  have := notPthPower_iff_pow_test hp hp2 hβ0 hβlt hr hpr hpD
  rw [chiE]
  constructor
  · intro h; by_contra h'; exact (this.mpr h') h
  · intro h; by_contra h'; exact this.mp h' h

/-! ### The orbit relation -/

theorem three_pow_mod_eight (j : ℕ) : 3 ^ j % 8 = 1 ∨ 3 ^ j % 8 = 3 := by
  induction j with
  | zero => left; rfl
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- `κ + ∗z` and `κ + ∗g_r(z)` are `p`-th powers together, `r = 3^(k-1) mod 8`. -/
theorem chiE_iff_gmap {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpD : p ∣ 2 ^ (8 * 3 ^ k) - 1)
    (hκ : chiE p k (kappa (3 ^ k)) = 1)
    (hsmall : ∀ {y : Nimber.{0}}, y ≠ 0 → y < ∗((256 : ℕ) : Ordinal) → chiE p k y = 1)
    {z : ℕ} (hz0 : 0 < z) (hz : z < 256) :
    chiE p k (kappa (3 ^ k) + nb z) = 1 ↔
      chiE p k (kappa (3 ^ k) + nb (gmap (3 ^ (k - 1) % 8) z)) = 1 := by
  set κ : Nimber.{0} := kappa (3 ^ k) with hκdef
  set r := 3 ^ (k - 1) % 8 with hr
  have hκ0 : κ ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hk
  have hy0 := nb_ne_zero hz0
  have hy256 := nb_lt_256 hz
  set y := nb z with hy
  obtain ⟨h1, h2⟩ := nfrob_spec r hz
  set y' := y ^ 2 ^ r with hy'
  have hy'0 : y' ≠ 0 := pow_ne_zero _ hy0
  have hyE : y ^ 2 ^ 3 ^ (k - 1) = y' := by
    rw [← Nat.div_add_mod (3 ^ (k - 1)) 8, pow_add, pow_mul, pow_256_pow_of_lt hy256]
  obtain ⟨-, -, hg⟩ := gmap_spec r hz0 hz
  have hsplit : (κ + y) ^ 2 ^ 3 ^ (k - 1) = κ⁻¹ * y' * (κ + nb (gmap r z)) := by
    rw [pow_two_pow_add, kappa_pow_frob hk, ← hκdef, hyE, hg, inv_pow, ← hy']
    field_simp
    ring
  have hinv : chiE p k κ⁻¹ = 1 := by rw [chiE, inv_pow, ← chiE, hκ, inv_one]
  have hy'1 : chiE p k y' = 1 := by
    have h' := nb_lt_256 h1
    rw [h2] at h'
    exact hsmall hy'0 h'
  have hrel : chiE p k (κ + y) ^ 2 ^ 3 ^ (k - 1) = chiE p k (κ + nb (gmap r z)) := by
    rw [chiE, ← pow_mul, mul_comm, pow_mul, ← chiE, hsplit, chiE_mul, chiE_mul, hinv, hy'1,
      one_mul, one_mul]
  exact eq_one_iff_of_pow_two_pow hrel

/-! ### The gap -/

theorem ne_three_five_seventeen_of_ordTwo_eight {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hf : ordTwo p = 8 * 3 ^ k) : p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 17 := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  obtain ⟨h3', h5'⟩ := ne_three_five_of_ordTwo hp (by omega) hf
  refine ⟨h3', h5', ?_⟩
  rintro rfl
  have h : ordTwo 17 ∣ 8 := by rw [← dvd_two_pow_sub_one_iff]; norm_num
  have := Nat.le_of_dvd (by norm_num) h
  omega

/-- **Gap for `f(p) = 8·3^k`.** The excess is `0, 2, 8, 10`, or at least `48`. -/
theorem excess_gap_eight_mul_three_pow {p e k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hf : ordTwo p = 8 * 3 ^ k) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 0 ∨ e = 2 ∨ e = 8 ∨ e = 10 ∨ 48 ≤ e := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp3, hp5, hp17⟩ := ne_three_five_seventeen_of_ordTwo_eight hp hk hf
  have hpD : p ∣ 2 ^ (8 * 3 ^ k) - 1 := (dvd_two_pow_sub_one_iff _).mpr (by rw [hf])
  -- small elements and `κ` pass the test
  have hsmall : ∀ {y : Nimber.{0}}, y ≠ 0 → y < ∗((256 : ℕ) : Ordinal) → chiE p k y = 1 := by
    intro y hy0 hy
    refine chiE_eq_one_of_pow hp ?_ ?_ hpD (pow_255_of_lt hy0 hy)
    · rw [show 255 = 3 * 5 * 17 by norm_num]
      refine Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3)
      · exact (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp5)
      · exact (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp17)
    · have := two_pow_sub_one_dvd (e := 8) (D := 8 * 3 ^ k) (dvd_mul_right 8 _)
      simpa using this
  have hκ : chiE p k (kappa (3 ^ k)) = 1 := by
    have hκ0 : (kappa (3 ^ k) : Nimber.{0}) ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) hk
    have hord := orderOf_kappa_three_pow (k := k) hk
    have hfix : (kappa (3 ^ k) : Nimber.{0}) ^ 2 ^ (8 * 3 ^ k) = kappa (3 ^ k) :=
      (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_three_pow hk]; exact ⟨4, by ring⟩)
    have hone : (kappa (3 ^ k) : Nimber.{0}) ^ (2 ^ (8 * 3 ^ k) - 1) = 1 := by
      have : (kappa (3 ^ k) : Nimber.{0}) ^ (2 ^ (8 * 3 ^ k) - 1) * kappa (3 ^ k) =
          1 * kappa (3 ^ k) := by
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, hfix, one_mul]
      exact mul_right_cancel₀ hκ0 this
    refine chiE_eq_one_of_pow (M := 3 ^ (k + 1)) hp ?_ ?_ hpD (y := kappa (3 ^ k)) ?_
    · exact Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3))
    · rw [← hord]; exact orderOf_dvd_of_pow_eq_one hone
    · rw [← hord]; exact pow_orderOf_eq_one _
  have hcand : ∀ m : ℕ, cand p m = kappa (3 ^ k) + nb (16 + m) := by
    intro m
    simp [cand, hf, kappaSet_eight_mul_three_pow hk, oddSum, headFin, three_pow_mod_two, nb]
  have hstatus : ∀ m : ℕ, 16 + m < 256 → ((∃ γ < kappa p, γ ^ p = cand p m) ↔
      chiE p k (kappa (3 ^ k) + nb (16 + m)) = 1) := by
    intro m hm
    have hs := status_iff_chiE hp hp2 hp3 hpD (cand_ne_zero hp hp2 m) (cand_lt_kappa hp hp2 m)
      (by rw [hcand]; exact kappa_three_add_small_frob hk (nb_lt_256 hm))
    rw [hs, hcand]
  have hpow : ∀ m : ℕ, m < e → ∃ γ < kappa p, γ ^ p = cand p m := by
    intro m hm
    by_contra hn'
    have := (isPthPower_cand_iff hp hp2 he (k := m) hm.le).mp hn'
    omega
  have he' : ¬ ∃ γ < kappa p, γ ^ p = cand p e :=
    (isPthPower_cand_iff hp hp2 he (k := e) le_rfl).mpr rfl
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h2, h8, h10, h48⟩ := hcon
  set r := 3 ^ (k - 1) % 8 with hr
  set S : ℕ → Prop := fun z => chiE p k (kappa (3 ^ k) + nb z) = 1 with hSdef
  have hS : ∀ z, 0 < z → z < 256 → (S z ↔ S (gmap r z)) := fun z hz0 hz =>
    chiE_iff_gmap hp hk hpD hκ hsmall hz0 hz
  set z := 16 + e with hzdef
  have hz0 : 0 < z := by omega
  have hz256 : z < 256 := by omega
  have hok : orbOk r = true := by
    rcases three_pow_mod_eight (k - 1) with h | h
    · rw [hr, h]; exact orbOk_one
    · rw [hr, h]; exact orbOk_three
  have hmem : 16 ≤ orbMin r 24 z z ∧ orbMin r 24 z z < z := by
    have hall := List.all_eq_true.mp hok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true] at hall
    rcases hall with ((((h | h) | h) | h) | h) | h
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact h
  set w := orbMin r 24 z z with hw
  have hzw := orbMin_iff r S hS 24 z z hz0 hz256 hz0 hz256 Iff.rfl
  have hSw : S w := by
    have hlt : w - 16 < e := by omega
    have := (hstatus (w - 16) (by omega)).mp (hpow _ hlt)
    rw [show 16 + (w - 16) = w by omega] at this
    exact this
  apply he'
  rw [hstatus e hz256]
  exact hzw.mpr hSw

end TransfiniteNim
