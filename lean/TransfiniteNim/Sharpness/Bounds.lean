import TransfiniteNim.Sharpness.ThreeAdic
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Sharpness, part 4: Theorem A in torus form (Conjecture U reduction), the Katz-conditional upper bound for the excess, and Frobenius invariance of the candidate statuses.

See `TransfiniteNim.Sharpness` for an overview.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-! ## Theorem A in torus form (the reduction behind Conjecture U)

`p` divides `Φ_f(2)`, so the test of the norm `ν_f` is the test of its projection
`w_f = ν_f^((2^f - 1)/Φ_f(2))` to the torus of order `Φ_f(2)`. -/

/-- `Φ_f(2)`, as a natural number. -/
noncomputable def phiTwo (f : ℕ) : ℕ := ((Polynomial.cyclotomic f ℤ).eval 2).natAbs

theorem dvd_phiTwo {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p ∣ phiTwo (ordTwo p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hf0 : 0 < ordTwo p := ordTwo_pos hp2
  have hfp : ¬ p ∣ ordTwo p := fun h => by
    have h1 := Nat.le_of_dvd hf0 h
    have h2 := Nat.le_of_dvd (by have := hp.two_le; omega) (ordTwo_dvd_sub_one (p := p) hp2)
    omega
  have : NeZero (ordTwo p : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have hprim : IsPrimitiveRoot (2 : ZMod p) (ordTwo p) := IsPrimitiveRoot.orderOf 2
  have hroot := (Polynomial.isRoot_cyclotomic_iff (R := ZMod p)).mpr hprim
  rw [phiTwo, ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot, Polynomial.eval_map] at hroot
  have h2 : ((2 : ℤ) : ZMod p) = 2 := by norm_num
  have key : (Int.castRingHom (ZMod p)) ((Polynomial.cyclotomic (ordTwo p) ℤ).eval 2) = 0 := by
    rw [← Polynomial.eval₂_hom, ← hroot]; simp
  simpa using key

theorem phiTwo_dvd (f : ℕ) : phiTwo f ∣ 2 ^ f - 1 := by
  have h := Polynomial.eval_dvd (x := (2 : ℤ)) (Polynomial.cyclotomic.dvd_X_pow_sub_one f ℤ)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h
  have h' := Int.natAbs_dvd_natAbs.mpr h
  have : ((2 : ℤ) ^ f - 1).natAbs = 2 ^ f - 1 := by
    rw [show (2 : ℤ) ^ f - 1 = ((2 ^ f - 1 : ℕ) : ℤ) by
      push_cast [Nat.one_le_two_pow]; ring, Int.natAbs_natCast]
  rwa [this] at h'

/-- **Theorem A, torus form.** The test of the norm is the test of its projection to the torus
of order `Φ_f(2)`. -/
theorem excess_eq_guess_iff_torus {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p))) :
    e = guess p ↔
      ((cand p (guess p) ^ ((2 ^ deg (cand p (guess p)) - 1) / (2 ^ ordTwo p - 1))) ^
        ((2 ^ ordTwo p - 1) / phiTwo (ordTwo p))) ^ (phiTwo (ordTwo p) / p) ≠ 1 := by
  have key : (2 ^ ordTwo p - 1) / phiTwo (ordTwo p) * (phiTwo (ordTwo p) / p) =
      (2 ^ ordTwo p - 1) / p := by
    obtain ⟨a, ha⟩ := phiTwo_dvd (ordTwo p)
    obtain ⟨b, hb⟩ := dvd_phiTwo hp hp2
    have hp0 := hp.pos
    have hΦ0 : 0 < phiTwo (ordTwo p) := by
      rcases Nat.eq_zero_or_pos (phiTwo (ordTwo p)) with h | h
      · have h1 : 1 ≤ 2 ^ ordTwo p - 1 := by
          have := Nat.one_lt_two_pow (ordTwo_pos (p := p) (hp := ⟨hp⟩) hp2).ne'; omega
        rw [ha, h, zero_mul] at h1; omega
      · exact h
    rw [ha, Nat.mul_div_cancel_left _ hΦ0, hb, Nat.mul_div_cancel_left _ hp0, mul_assoc,
      Nat.mul_div_cancel_left _ hp0, mul_comm]
  rw [excess_eq_guess_iff_norm hp hp2 he hfd, ← pow_mul (cand p (guess p) ^ _), key]

/-! ## An upper bound for the excess, from Katz's character-sum estimate

The naturals below `q = 2^(2^k)` are the subfield `GF(q)`. If the excess is at least `m + q`
(with `q ∣ h + m`, `h` the finite tail of `κ_f`), then the `q` candidates `β + x`, `x ∈ GF(q)`,
`β = cand p m`, are all `p`-th powers, so a character `χ` of order `p` of `GF(2^D)`,
`D = d(β)`, is `1` on all of them and `|Σ_x χ(β + x)| = q`. Katz's bound
`|Σ_{x ∈ GF(q)} χ(β + x)| ≤ (n - 1)√q`, `n = [GF(2^D) : GF(q)] = D / 2^k`, then forces
`√q ≤ n - 1`. Katz's theorem is not in Mathlib; `KatzBound` states its instance for the
nimber model of `GF(q) ⊆ GF(2^D)` and is taken as a hypothesis. -/

open Classical in
/-- A character of `fixField D`, extended by `0` to all nimbers. -/
noncomputable def chiN {D : ℕ} (χ : MulChar (fixField D) ℂ) (y : Nimber.{0}) : ℂ :=
  if h : y ∈ fixField D then χ ⟨y, h⟩ else 0

/-- **Katz's estimate** (N. M. Katz, *An estimate for character sums*, J. AMS 2 (1989)) for
`GF(2^(2^k)) ⊆ GF(2^D) = fixField D` with `D = lcm(d(α), 2^k)`, so `α` generates `GF(2^D)` over
`GF(2^(2^k))`, of degree `D / 2^k`: for a nontrivial multiplicative character `χ`,
`|Σ_{x < 2^(2^k)} χ(α + x)| ≤ (D/2^k - 1) √(2^(2^k))`. -/
def KatzBound : Prop :=
  ∀ (D k : ℕ) (α : Nimber.{0}) (χ : MulChar (fixField D) ℂ), 0 < D → χ ≠ 1 →
    D = Nat.lcm (deg α) (2 ^ k) →
    ‖∑ x ∈ Finset.range (2 ^ 2 ^ k), chiN χ (α + ∗((x : ℕ) : Ordinal))‖ ≤
      (((D / 2 ^ k : ℕ) : ℝ) - 1) * Real.sqrt (2 ^ 2 ^ k)

theorem nat_xor_eq_add {a x i : ℕ} (ha : 2 ^ i ∣ a) (hx : x < 2 ^ i) : a ^^^ x = a + x := by
  obtain ⟨c, rfl⟩ := ha
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add c hx,
    show 2 ^ i * c = 2 ^ i * c + 0 by rfl, Nat.testBit_two_pow_mul_add c (Nat.two_pow_pos i)]
  split_ifs with hj
  · simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
      (not_lt.mp hj)))]
    simp

/-- In a finite field, a character with `χ^p = 1` is `1` on every `y` with `y^((#F-1)/p) = 1`
(such `y` are `p`-th powers, the unit group being cyclic). -/
theorem mulChar_eq_one_of_pow_test {F : Type*} [Field F] [Fintype F] {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ Fintype.card F - 1) (χ : MulChar F ℂ) (hχ : χ ^ p = 1) {y : F} (hy0 : y ≠ 0)
    (hy : y ^ ((Fintype.card F - 1) / p) = 1) : χ y = 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_powers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨a, ha⟩ := Submonoid.mem_powers_iff _ _ |>.mp (hg (Units.mk0 y hy0))
  obtain ⟨M, hM⟩ := hpN
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · have : 1 < Fintype.card F := Fintype.one_lt_card
      rw [h, mul_zero] at hM; omega
    · exact h
  have hu : (g ^ a) ^ M = 1 := by
    rw [ha]; ext; simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [hM, Nat.mul_div_cancel_left _ hp.pos] at hy; exact hy
  have hdvd : p * M ∣ a * M := by
    rw [← hM, ← hord, ← pow_mul] at *; exact orderOf_dvd_of_pow_eq_one hu
  obtain ⟨b, rfl⟩ : p ∣ a := (Nat.mul_dvd_mul_iff_right hM0).mp hdvd
  have hyb : y = ((g ^ b : Fˣ) : F) ^ p := by
    have := congrArg Units.val ha
    simp only [Units.val_mk0] at this
    rw [← this, pow_mul, ← pow_mul, mul_comm, pow_mul]; simp
  rw [hyb, map_pow, ← MulChar.pow_apply_coe, hχ, MulChar.one_apply_coe]

/-- **Upper bound for the excess, assuming Katz's estimate.** If `q = 2^(2^k)` divides
`h + m` (`h` the finite tail of `κ_f`, so the candidates `m, …, m + q - 1` form a coset of
`GF(q)`), `f` divides `D = lcm(d(cand p m), 2^k)`, and `D/2^k - 1 < √q`, then the excess is
`< m + q`. With `m = 0` when `q ∣ h`, this is `e < q`. -/
theorem excess_lt_of_katz (hK : KatzBound) {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) {k m : ℕ}
    (hq : 2 ^ 2 ^ k ∣ headFin (kappaSet degKappaH (ordTwo p)) + m)
    (hfD : ordTwo p ∣ Nat.lcm (deg (cand p m)) (2 ^ k))
    (hsmall : (((Nat.lcm (deg (cand p m)) (2 ^ k) / 2 ^ k : ℕ) : ℝ) - 1) < Real.sqrt (2 ^ 2 ^ k)) :
    e < m + 2 ^ 2 ^ k := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set β := cand p m with hβ
  set D := Nat.lcm (deg β) (2 ^ k) with hD
  set q := 2 ^ 2 ^ k with hqdef
  have hβ0 : deg β ≠ 0 := deg_ne_zero_of_lt_kappa hp (cand_lt_kappa hp hp2 m)
  have hD0 : D ≠ 0 := Nat.lcm_ne_zero hβ0 (by positivity)
  have hkD : 2 ^ k ∣ D := Nat.dvd_lcm_right _ _
  have hβD : deg β ∣ D := Nat.dvd_lcm_left _ _
  by_contra hlt
  push Not at hlt
  -- the candidates `m + x` are `β + ∗x`
  have hcand : ∀ x < q, cand p (m + x) = β + ∗((x : ℕ) : Ordinal) := by
    intro x hx
    simp only [hβ, cand]
    rw [add_assoc, Nimber.add_nat, ← add_assoc, nat_xor_eq_add hq hx]
  -- `∗x ∈ GF(q)`
  have hxq : ∀ x < q, deg (∗((x : ℕ) : Ordinal) : Nimber.{0}) ∣ 2 ^ k := by
    intro x hx
    rw [← mem_fixField_iff_deg_dvd, mem_fixField]
    have hF := isField_two_two_pow.{0} k
    have := pow_eq_self_of_isField hF (y := ∗((x : ℕ) : Ordinal))
      (by rw [OrderIso.lt_iff_lt]; exact_mod_cast hx)
    simpa using this
  have hpD : p ∣ 2 ^ D - 1 := (dvd_two_pow_sub_one_iff _).mpr hfD
  -- each `β + ∗x` passes the test in `GF(2^D)`
  have htest : ∀ x < q, (β + ∗((x : ℕ) : Ordinal)) ^ ((2 ^ D - 1) / p) = 1 := by
    intro x hx
    set y := β + ∗((x : ℕ) : Ordinal) with hy
    have hyc : cand p (m + x) = y := hcand x hx
    have hpow : ∃ γ < kappa p, γ ^ p = y := by
      by_contra hn
      have := (isPthPower_cand_iff hp hp2 he (k := m + x) (by omega)).mp (hyc ▸ hn)
      omega
    have hy0 : y ≠ 0 := hyc ▸ cand_ne_zero hp hp2 _
    have hylt : y < kappa p := hyc ▸ cand_lt_kappa hp hp2 _
    have hdy : deg y ∣ D := by
      rw [← mem_fixField_iff_deg_dvd]
      exact add_mem ((mem_fixField_iff_deg_dvd).mpr hβD)
        ((mem_fixField_iff_deg_dvd).mpr ((hxq x hx).trans hkD))
    obtain ⟨r, hr⟩ := hdy
    have hβL : deg β ∣ Nat.lcm (deg y) (2 ^ k) := by
      rw [← mem_fixField_iff_deg_dvd]
      have : β = y + ∗((x : ℕ) : Ordinal) := by rw [hy, add_assoc, add_self, add_zero]
      rw [this]
      exact add_mem ((mem_fixField_iff_deg_dvd).mpr (Nat.dvd_lcm_left _ _))
        ((mem_fixField_iff_deg_dvd).mpr ((hxq x hx).trans (Nat.dvd_lcm_right _ _)))
    have hdy0 : deg y ≠ 0 := deg_ne_zero_of_lt_kappa hp hylt
    have hr2 : r ∣ 2 ^ k := by
      have h1 : deg y * r ∣ deg y * 2 ^ k := by
        rw [← hr]; exact (Nat.lcm_dvd hβL (Nat.dvd_lcm_right _ _)).trans (Nat.lcm_dvd_mul _ _)
      exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hdy0)).mp h1
    have hpr : ¬ p ∣ r := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (h.trans hr2)))
    have := (notPthPower_iff_pow_test hp hp2 hy0 hylt hr hpr hpD).not
    push Not at this
    exact this.mp hpow
  -- a character of order `p` on `GF(2^D)`
  have : Finite (fixField D) := fixField_finite hD0
  let _ : Fintype (fixField D) := Fintype.ofFinite _
  have hcard : Fintype.card (fixField D) = 2 ^ D := card_fixField hD0
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (fixField D) (n := p) (by rw [hcard]; exact hpD) hζ
  have hχ1 : χ ≠ 1 := by
    intro h; rw [h, orderOf_one] at hχ; exact hp.one_lt.ne hχ
  have hχp : χ ^ p = 1 := hχ ▸ pow_orderOf_eq_one χ
  -- every term of the sum is `1`
  have hterm : ∀ x ∈ Finset.range q, chiN χ (β + ∗((x : ℕ) : Ordinal)) = 1 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hmem : β + ∗((x : ℕ) : Ordinal) ∈ fixField D :=
      add_mem ((mem_fixField_iff_deg_dvd).mpr hβD)
        ((mem_fixField_iff_deg_dvd).mpr ((hxq x hx').trans hkD))
    simp only [chiN, hmem, ↓reduceDIte]
    refine mulChar_eq_one_of_pow_test hp (by rw [hcard]; exact hpD) χ hχp ?_ ?_
    · intro h0
      have := congrArg Subtype.val h0
      exact (hcand x hx' ▸ cand_ne_zero hp hp2 (m + x)) this
    · rw [hcard]; ext; simpa using htest x hx'
  have hsum : ‖∑ x ∈ Finset.range q, chiN χ (β + ∗((x : ℕ) : Ordinal))‖ = q := by
    rw [Finset.sum_congr rfl hterm]; simp
  have hkatz := hK D k β χ (Nat.pos_of_ne_zero hD0) hχ1 rfl
  rw [hsum] at hkatz
  have hqR : ((q : ℕ) : ℝ) = (2 : ℝ) ^ 2 ^ k := by rw [hqdef]; push_cast; ring
  rw [hqR] at hkatz
  have hsq : Real.sqrt ((2 : ℝ) ^ 2 ^ k) * Real.sqrt ((2 : ℝ) ^ 2 ^ k) = (2 : ℝ) ^ 2 ^ k :=
    Real.mul_self_sqrt (by positivity)
  have hsq0 : 0 < Real.sqrt ((2 : ℝ) ^ 2 ^ k) := Real.sqrt_pos.mpr (by positivity)
  have := mul_lt_mul_of_pos_right hsmall hsq0
  linarith

/-! ## Frobenius invariance of the candidate statuses

Being a `p`-th power below `κ_p` is invariant under squaring (the Frobenius is an automorphism
of the perfect field below `κ_p`). Writing `cand p m = O + ∗(h + m)` with `O` the odd part of
`κ_f`, the Frobenius `Frob^(d(O))` fixes `O`, so the status of `O + z` only depends on the orbit
of the finite nimber `z = h + m` under `z ↦ z^(2^(d(O)))`. In particular the excess `e` has
`h + e` least in its orbit. -/

theorem isPthPower_sq_iff {p : ℕ} (hp : p.Prime) {y : Nimber.{0}} :
    (∃ γ < kappa p, γ ^ p = y ^ 2) ↔ (∃ γ < kappa p, γ ^ p = y) := by
  have hF := isField_kappa (q := p) hp.isPrimePow
  constructor
  · rintro ⟨δ, hδ, hδp⟩
    have hd : deg δ ≠ 0 := deg_ne_zero_of_lt_kappa hp hδ
    obtain ⟨d, hd'⟩ : ∃ d, deg δ = d + 1 := ⟨deg δ - 1, by omega⟩
    refine ⟨δ ^ 2 ^ d, hF.toIsRing.pow_lt hδ, ?_⟩
    apply frob_inj (m := 1)
    rw [pow_one, ← hδp, ← pow_mul, ← pow_mul,
      show 2 ^ d * (p * 2) = 2 ^ deg δ * p by rw [hd', pow_succ]; ring, pow_mul,
      (pow_two_pow_eq_self_iff _ _).mpr dvd_rfl]
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ ^ 2, hF.toIsRing.pow_lt hγ, by rw [← pow_mul, ← pow_mul, mul_comm]⟩

theorem isPthPower_pow_two_pow_iff {p : ℕ} (hp : p.Prime) {y : Nimber.{0}} (j : ℕ) :
    (∃ γ < kappa p, γ ^ p = y ^ 2 ^ j) ↔ (∃ γ < kappa p, γ ^ p = y) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, isPthPower_sq_iff hp, ih]

/-- **Frobenius invariance.** If `O^(2^t) = O` (e.g. `t = d(O)`), then `O + z` and
`O + z^(2^t)` are `p`-th powers below `κ_p` together. -/
theorem isPthPower_frob_shift {p : ℕ} (hp : p.Prime) {O z : Nimber.{0}} {t : ℕ}
    (hO : O ^ 2 ^ t = O) :
    (∃ γ < kappa p, γ ^ p = O + z ^ 2 ^ t) ↔ (∃ γ < kappa p, γ ^ p = O + z) := by
  rw [← isPthPower_pow_two_pow_iff hp (y := O + z) t, pow_two_pow_add, hO]

/-- The candidates `cand p m = O + ∗(h + m)`: their statuses are invariant under
`∗(h + m) ↦ ∗(h + m)^(2^(d(O)))`. So `cand p m` and `cand p m'` are `p`-th powers together
whenever `∗(h + m') = ∗(h + m)^(2^(d(O)))`. -/
theorem cand_status_frob {p m m' : ℕ} (hp : p.Prime)
    (h : (∗((headFin (kappaSet degKappaH (ordTwo p)) + m' : ℕ) : Ordinal) : Nimber.{0}) =
      (∗((headFin (kappaSet degKappaH (ordTwo p)) + m : ℕ) : Ordinal)) ^
        2 ^ deg (oddSum (kappaSet degKappaH (ordTwo p)))) :
    (∃ γ < kappa p, γ ^ p = cand p m') ↔ (∃ γ < kappa p, γ ^ p = cand p m) := by
  simp only [cand]
  rw [h]
  exact isPthPower_frob_shift hp ((pow_two_pow_eq_self_iff _ _).mpr dvd_rfl)

end TransfiniteNim
