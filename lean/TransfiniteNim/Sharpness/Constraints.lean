import TransfiniteNim.Sharpness.Bounds

/-!
# Sharpness, part 8: what a counterexample must look like

Theorem A in torus form (`excess_eq_guess_iff_torus`) says the excess of `p` equals the guess iff
`w^(Φ_f(2)/p) ≠ 1`, where `f = f(p)` and `w = torusElt p` is the projection of the candidate's norm
to the torus of order `Φ_f(2)`. This file turns a failure (a *counterexample*, `e ≠ guess p`)
into conditions on `p` and on `w`.

* `torusElt_pow_phiTwo`, `torusElt_pow_two_pow`: `w^Φ_f(2) = 1` and `w ∈ GF(2^f)`.
* **`orderOf_torusElt_dvd`**: at a counterexample, `orderOf w ∣ Φ_f(2)/p`.
* **`orderOf_torusElt_dvd_two`**: two counterexamples `p₁ ≠ p₂` with the same `f` give
  `orderOf w ∣ Φ_f(2)/(p₁ p₂)`. Every extra counterexample at `f` divides the order of `w` out of
  `Φ_f(2)`.
* `orderOf_two_eq_of_dvd_phiTwo`: a prime `q ∤ f` dividing `Φ_f(2)` has `f(q) = f`, so `f < q`.
* `prime_dvd_of_dvd_phiTwo_of_dvd_two_pow`: a prime dividing both `Φ_f(2)` and `2^d - 1` with
  `0 < d < f` divides `f`.
* `prime_dvd_ordTwo_of_deg_lt`: if `w` lies in a proper subfield (`deg w < f`), every prime factor
  of `orderOf w` divides `f`.
* **`counterexample_dichotomy`**: at a counterexample, either every prime factor of `orderOf w`
  divides `f` (the degenerate case, which contains `w = 1` and `w` in a proper subfield), or
  `Φ_f(2)/p` has a prime factor `q` with `f(q) = f` (a second primitive prime divisor of
  `2^f - 1`), and then `f < q ≤ Φ_f(2)/p`.
* **`excess_ne_guess_of_degenerate`**: in the degenerate case every prime of order `f` is a
  counterexample. So if one prime of order `f` is known to be sharp, a counterexample at `f` has
  a second primitive prime factor of `Φ_f(2)` dividing `Φ_f(2)/p`.
* `deg_torusElt_eq_of_nondegenerate`: in the second case `w` generates `GF(2^f)`.
* **`excess_eq_guess_of_dvd_orderOf`**: a prime `q` of order `f` dividing `orderOf w` with
  `q² ∤ Φ_f(2)` is sharp, so in the second case `p` has a sharp sibling of the same order.
* **`excess_eq_guess_of_cofactor`**: so if every prime factor of `Φ_f(2)/p` divides `f` (`p` is
  the only primitive prime divisor of `2^f - 1`, counted with multiplicity) and `orderOf w` has a
  prime factor not dividing `f`, the excess is the guess. This is the shape of Theorems W₃, W₆
  and the Fermat-prime case, for every `f` at once.
* **`excess_eq_guess_iff_dvd_orderOf`**: for `p² ∤ Φ_f(2)`, `p` is sharp iff `p ∣ orderOf w`, so the
  counterexamples at `f` are exactly the primitive primes missing from `orderOf w`.
* **`two_mul_lt_of_counterexample_odd`**: for odd `f`, a primitive prime is `1 mod 2f`
  (`two_mul_lt_of_dvd_phiTwo`), so a non-degenerate counterexample has `2f < Φ_f(2)/p`.
* **`degenerate_iff_pow_fPart`**: degenerate iff `w ^ gcd(Φ_f(2), f^Φ_f(2)) = 1`, one equation.
* **`excess_eq_guess_iff_of_cofactor`**: if `p` is the only primitive prime of `2^f - 1`, the excess
  is the guess iff `w ^ gcd(Φ_f(2), f^Φ_f(2)) ≠ 1`.

By classical facts not formalized here (`gcd(f, Φ_f(2))` is `1` or the largest prime `r` of `f`,
and then `r ∥ Φ_f(2)`), the degenerate case is exactly `w^r = 1` (`w = 1` when `r ∤ Φ_f(2)`). In
that case every prime of order `f` is a counterexample at once (`excess_ne_guess_of_degenerate`).
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-! ## Prime factors of `Φ_f(2)` -/

/-- `Φ_f(2) ≠ 0`. -/
theorem phiTwo_pos {f : ℕ} (hf : 0 < f) : 0 < phiTwo f := by
  obtain ⟨a, ha⟩ := phiTwo_dvd f
  rcases Nat.eq_zero_or_pos (phiTwo f) with h | h
  · have h1 : 1 ≤ 2 ^ f - 1 := by have := Nat.one_lt_two_pow hf.ne'; omega
    rw [ha, h, zero_mul] at h1; omega
  · exact h

/-- A prime `q ∤ f` dividing `Φ_f(2)` is a primitive prime divisor: `2` has order `f` mod `q`. -/
theorem orderOf_two_eq_of_dvd_phiTwo {q f : ℕ} (hq : q.Prime) (hqf : ¬ q ∣ f)
    (hdvd : q ∣ phiTwo f) : orderOf (2 : ZMod q) = f := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (f : ZMod q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have hroot : (Polynomial.cyclotomic f (ZMod q)).IsRoot 2 := by
    rw [phiTwo, ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot, Polynomial.eval_map]
    have : (Int.castRingHom (ZMod q)) ((Polynomial.cyclotomic f ℤ).eval 2) = 0 := by simpa using hdvd
    rw [← this, ← Polynomial.eval₂_hom]; simp
  exact ((Polynomial.isRoot_cyclotomic_iff).mp hroot).eq_orderOf.symm

/-- A primitive prime divisor `q` of `2^f - 1` satisfies `f ∣ q - 1`, in particular `f < q`. -/
theorem lt_of_dvd_phiTwo {q f : ℕ} (hq : q.Prime) (hqf : ¬ q ∣ f) (hdvd : q ∣ phiTwo f) :
    f < q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hdvd hqf
    -- `Φ_f(2)` divides the odd number `2^f - 1` (`f ≠ 0`, as `2 ∤ f`)
    have hf : f ≠ 0 := by rintro rfl; exact hqf (dvd_zero 2)
    have h := hdvd.trans (phiTwo_dvd f)
    have h2 : 2 ∣ 2 ^ f := dvd_pow_self 2 hf
    have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    generalize 2 ^ f = N at h h1 h2
    omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hdv := ZMod.orderOf_dvd_card_sub_one h2
  rw [orderOf_two_eq_of_dvd_phiTwo hq hqf hdvd] at hdv
  have hq2' := hq.two_le
  have := Nat.le_of_dvd (by omega) hdv
  omega

/-- A prime dividing `Φ_f(2)` and `2^d - 1` for some `0 < d < f` divides `f`. -/
theorem prime_dvd_of_dvd_phiTwo_of_dvd_two_pow {q f d : ℕ} (hq : q.Prime) (hdvd : q ∣ phiTwo f)
    (hd0 : 0 < d) (hdf : d < f) (hqd : q ∣ 2 ^ d - 1) : q ∣ f := by
  have : Fact q.Prime := ⟨hq⟩
  by_contra hqf
  have hord := orderOf_two_eq_of_dvd_phiTwo hq hqf hdvd
  have h1 : (2 : ZMod q) ^ d = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow] at hqd
    push_cast at hqd
    exact sub_eq_zero.mp hqd
  have := Nat.le_of_dvd hd0 (hord ▸ orderOf_dvd_of_pow_eq_one h1)
  omega

/-! ## The torus element -/

/-- `w_f`: the norm of the candidate `[κ_f + guess]` down to `GF(2^f)`, projected to the torus of
order `Φ_f(2)`. It depends on `p` only through `f = f(p)` (`cand_congr`, `guess_congr`). -/
noncomputable def torusElt (p : ℕ) : Nimber.{0} :=
  (cand p (guess p) ^ ((2 ^ deg (cand p (guess p)) - 1) / (2 ^ ordTwo p - 1))) ^
    ((2 ^ ordTwo p - 1) / phiTwo (ordTwo p))

theorem torusElt_congr {p p' : ℕ} (h : ordTwo p = ordTwo p') : torusElt p = torusElt p' := by
  simp only [torusElt, cand_congr h, guess_congr h, h]

/-- `w^Φ_f(2) = 1`. -/
theorem torusElt_pow_phiTwo {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hfd : ordTwo p ∣ deg (cand p (guess p))) : torusElt p ^ phiTwo (ordTwo p) = 1 := by
  rw [torusElt]
  set c := cand p (guess p)
  set D := deg c
  set f := ordTwo p
  have hc0 : c ≠ 0 := cand_ne_zero hp hp2 _
  have hcD : c ^ 2 ^ D = c := (pow_two_pow_eq_self_iff _ _).mpr dvd_rfl
  have hc1 : c ^ (2 ^ D - 1) = 1 := by
    have : c ^ (2 ^ D - 1) * c = 1 * c := by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, hcD]
    exact mul_right_cancel₀ hc0 this
  have hA : (2 ^ D - 1) / (2 ^ f - 1) * (2 ^ f - 1) = 2 ^ D - 1 :=
    Nat.div_mul_cancel (two_pow_sub_one_dvd hfd)
  have hB : (2 ^ f - 1) / phiTwo f * phiTwo f = 2 ^ f - 1 := Nat.div_mul_cancel (phiTwo_dvd f)
  rw [← pow_mul, ← pow_mul, hB, hA, hc1]

theorem torusElt_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : torusElt p ≠ 0 :=
  pow_ne_zero _ (pow_ne_zero _ (cand_ne_zero hp hp2 _))

/-- `w ∈ GF(2^f)`. -/
theorem torusElt_pow_two_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hfd : ordTwo p ∣ deg (cand p (guess p))) : torusElt p ^ 2 ^ ordTwo p = torusElt p := by
  have h1 : torusElt p ^ (2 ^ ordTwo p - 1) = 1 := by
    obtain ⟨a, ha⟩ := phiTwo_dvd (ordTwo p)
    rw [ha, pow_mul, torusElt_pow_phiTwo hp hp2 hfd, one_pow]
  rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := ordTwo p)), pow_succ, h1, one_mul]

/-- `deg w ∣ f`. -/
theorem deg_torusElt_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hfd : ordTwo p ∣ deg (cand p (guess p))) : deg (torusElt p) ∣ ordTwo p :=
  (pow_two_pow_eq_self_iff _ _).mp (torusElt_pow_two_pow hp hp2 hfd)

/-! ## Counterexamples -/

/-- **At a counterexample, `w` is a `p`-th power in the torus:** `w^(Φ_f(2)/p) = 1`. -/
theorem torusElt_pow_div_eq_one {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p)))
    (hne : e ≠ guess p) : torusElt p ^ (phiTwo (ordTwo p) / p) = 1 := by
  by_contra h
  exact hne ((excess_eq_guess_iff_torus hp hp2 he hfd).mpr h)

/-- **`orderOf w ∣ Φ_f(2)/p`** at a counterexample `p`. -/
theorem orderOf_torusElt_dvd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p)))
    (hne : e ≠ guess p) : orderOf (torusElt p) ∣ phiTwo (ordTwo p) / p :=
  orderOf_dvd_of_pow_eq_one (torusElt_pow_div_eq_one hp hp2 he hfd hne)

/-- **Two counterexamples at one order.** If `p₁ ≠ p₂` have the same `f` and both fail, then
`orderOf w ∣ Φ_f(2)/(p₁ p₂)`, i.e. `orderOf w · p₁ · p₂ ∣ Φ_f(2)`. -/
theorem orderOf_torusElt_dvd_two {p₁ p₂ e₁ e₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h12 : p₁ ≠ p₂) (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hf : ordTwo p₁ = ordTwo p₂)
    (he₁ : alpha p₁ = ∗((kappaH (ordTwo p₁)).val + e₁))
    (he₂ : alpha p₂ = ∗((kappaH (ordTwo p₂)).val + e₂))
    (hfd₁ : ordTwo p₁ ∣ deg (cand p₁ (guess p₁))) (hfd₂ : ordTwo p₂ ∣ deg (cand p₂ (guess p₂)))
    (hne₁ : e₁ ≠ guess p₁) (hne₂ : e₂ ≠ guess p₂) :
    orderOf (torusElt p₁) * (p₁ * p₂) ∣ phiTwo (ordTwo p₁) := by
  have d1 := orderOf_torusElt_dvd hp₁ hp₁2 he₁ hfd₁ hne₁
  have d2 := orderOf_torusElt_dvd hp₂ hp₂2 he₂ hfd₂ hne₂
  rw [← torusElt_congr hf, ← hf] at d2
  have hP1 : p₁ ∣ phiTwo (ordTwo p₁) := dvd_phiTwo hp₁ hp₁2
  have hP2 : p₂ ∣ phiTwo (ordTwo p₁) := hf ▸ dvd_phiTwo hp₂ hp₂2
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr h12
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd hP1 hP2
  set Φ := phiTwo (ordTwo p₁)
  have e1 : Φ / p₁ = p₂ * m := by
    rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hp₁.pos]
  have e2 : Φ / p₂ = p₁ * m := by
    rw [hm, mul_comm p₁ p₂, mul_assoc, Nat.mul_div_cancel_left _ hp₂.pos]
  rw [e1] at d1
  rw [e2] at d2
  have hg : orderOf (torusElt p₁) ∣ Nat.gcd (p₂ * m) (p₁ * m) := Nat.dvd_gcd d1 d2
  rw [Nat.gcd_mul_right, Nat.coprime_comm.mp hcop, one_mul] at hg
  rw [hm, mul_comm (p₁ * p₂) m]
  exact Nat.mul_dvd_mul_right hg _

/-- If `w` lies in a proper subfield of `GF(2^f)`, every prime factor of its order divides `f`. -/
theorem prime_dvd_ordTwo_of_deg_lt {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hfd : ordTwo p ∣ deg (cand p (guess p))) (hlt : deg (torusElt p) < ordTwo p)
    (hq : q.Prime) (hqw : q ∣ orderOf (torusElt p)) : q ∣ ordTwo p := by
  have : Fact p.Prime := ⟨hp⟩
  set w := torusElt p
  have hd0 : 0 < deg w :=
    Nat.pos_of_dvd_of_pos (deg_torusElt_dvd hp hp2 hfd) (ordTwo_pos hp2)
  have hw0 : w ≠ 0 := torusElt_ne_zero hp hp2
  have hwd : w ^ (2 ^ deg w - 1) = 1 := by
    have h : w ^ 2 ^ deg w = w := (pow_two_pow_eq_self_iff _ _).mpr dvd_rfl
    have : w ^ (2 ^ deg w - 1) * w = 1 * w := by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, h]
    exact mul_right_cancel₀ hw0 this
  have hqΦ : q ∣ phiTwo (ordTwo p) :=
    hqw.trans (orderOf_dvd_of_pow_eq_one (torusElt_pow_phiTwo hp hp2 hfd))
  exact prime_dvd_of_dvd_phiTwo_of_dvd_two_pow hq hqΦ hd0 hlt
    (hqw.trans (orderOf_dvd_of_pow_eq_one hwd))

/-- **Dichotomy for a counterexample.** If the excess of `p` is not the guess, then either every
prime factor of `orderOf w` divides `f` (the degenerate case, which contains `w = 1` and, by
`prime_dvd_ordTwo_of_deg_lt`, every `w` in a proper subfield), or `Φ_f(2)/p` has a prime factor
`q` that is a second primitive prime divisor of `2^f - 1`: `f(q) = f`, `q ∤ f`, and
`f < q ≤ Φ_f(2)/p`. -/
theorem counterexample_dichotomy {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p)))
    (hne : e ≠ guess p) :
    (∀ q, q.Prime → q ∣ orderOf (torusElt p) → q ∣ ordTwo p) ∨
      ∃ q, q.Prime ∧ q ∣ phiTwo (ordTwo p) / p ∧ ¬ q ∣ ordTwo p ∧
        orderOf (2 : ZMod q) = ordTwo p ∧ ordTwo p < q ∧ q ≤ phiTwo (ordTwo p) / p := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h : ∀ q, q.Prime → q ∣ orderOf (torusElt p) → q ∣ ordTwo p
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨q, hq, hqw, hqf⟩ := h
  have hqc : q ∣ phiTwo (ordTwo p) / p := hqw.trans (orderOf_torusElt_dvd hp hp2 he hfd hne)
  have hqΦ : q ∣ phiTwo (ordTwo p) := hqc.trans (Nat.div_dvd_of_dvd (dvd_phiTwo hp hp2))
  have hpos : 0 < phiTwo (ordTwo p) / p := by
    obtain ⟨b, hb⟩ := dvd_phiTwo hp hp2
    have h0 := phiTwo_pos (ordTwo_pos (p := p) hp2)
    rw [hb, Nat.mul_div_cancel_left _ hp.pos]
    rw [hb] at h0
    exact Nat.pos_of_mul_pos_left h0
  exact ⟨q, hq, hqc, hqf, orderOf_two_eq_of_dvd_phiTwo hq hqf hqΦ, lt_of_dvd_phiTwo hq hqf hqΦ,
    Nat.le_of_dvd hpos hqc⟩

/-- **A degenerate `w` takes down the whole order.** If every prime factor of `orderOf w` divides
`f`, then every prime `p` with `f(p) = f` is a counterexample. Contrapositive: once one prime of
order `f` is known to have excess = guess, every counterexample at `f` is in the second case of
`counterexample_dichotomy`. -/
theorem excess_ne_guess_of_degenerate {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p)))
    (hdeg : ∀ q, q.Prime → q ∣ orderOf (torusElt p) → q ∣ ordTwo p) : e ≠ guess p := by
  have : Fact p.Prime := ⟨hp⟩
  intro heq
  have hw := (excess_eq_guess_iff_torus hp hp2 he hfd).mp heq
  have hpw : ¬ p ∣ orderOf (torusElt p) := by
    intro h
    have h0 : 0 < ordTwo p := ordTwo_pos hp2
    have h1 : p ≤ ordTwo p := Nat.le_of_dvd h0 (hdeg p hp h)
    have hp2' := hp.two_le
    have h2 : ordTwo p ≤ p - 1 := Nat.le_of_dvd (by omega) (ordTwo_dvd_sub_one (p := p) hp2)
    omega
  have hcop : Nat.Coprime p (orderOf (torusElt p)) := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpw
  have hΦ : orderOf (torusElt p) ∣ p * (phiTwo (ordTwo p) / p) := by
    rw [Nat.mul_div_cancel' (dvd_phiTwo hp hp2)]
    exact orderOf_dvd_of_pow_eq_one (torusElt_pow_phiTwo hp hp2 hfd)
  exact hw (orderOf_dvd_iff_pow_eq_one.mp (hcop.symm.dvd_of_dvd_mul_left hΦ))

/-- **Case 2 has full degree.** If some prime factor of `orderOf w` does not divide `f`, then `w`
generates `GF(2^f)`: `deg w = f`. -/
theorem deg_torusElt_eq_of_nondegenerate {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hfd : ordTwo p ∣ deg (cand p (guess p)))
    (h : ∃ q, q.Prime ∧ q ∣ orderOf (torusElt p) ∧ ¬ q ∣ ordTwo p) :
    deg (torusElt p) = ordTwo p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq, hqw, hqf⟩ := h
  have hd := deg_torusElt_dvd hp hp2 hfd
  by_contra hne
  have hlt : deg (torusElt p) < ordTwo p :=
    lt_of_le_of_ne (Nat.le_of_dvd (ordTwo_pos hp2) hd) hne
  exact hqf (prime_dvd_ordTwo_of_deg_lt hp hp2 hfd hlt hq hqw)

/-- **Primes in the order of `w` are sharp.** If a prime `q` of order `f` divides `orderOf w`
and `q² ∤ Φ_f(2)` (true unless `q` is a Wieferich prime), then the excess of `q` is its guess.
So in the second case of `counterexample_dichotomy` the counterexample `p` has a sharp sibling
`q ≠ p` of the same order (when `q` is not Wieferich). -/
theorem excess_eq_guess_of_dvd_orderOf {p q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hf : ordTwo q = ordTwo p) (he : alpha q = ∗((kappaH (ordTwo q)).val + e))
    (hfd : ordTwo q ∣ deg (cand q (guess q))) (hqw : q ∣ orderOf (torusElt p))
    (hsq : ¬ q ^ 2 ∣ phiTwo (ordTwo p)) : e = guess q := by
  by_contra hne
  have d := orderOf_torusElt_dvd hq hq2 he hfd hne
  rw [torusElt_congr hf, hf] at d
  obtain ⟨c, hc⟩ := hqw.trans d
  have hΦ : phiTwo (ordTwo p) / q * q = phiTwo (ordTwo p) :=
    Nat.div_mul_cancel (hf ▸ dvd_phiTwo hq hq2)
  exact hsq ⟨c, by rw [← hΦ, hc]; ring⟩

/-- **Single primitive prime divisor.** If every prime factor of `Φ_f(2)/p` divides `f` (so `p` is
the only primitive prime divisor of `2^f - 1`, with multiplicity) and `orderOf w` has a prime
factor not dividing `f`, then the excess of `p` is the guess. -/
theorem excess_eq_guess_of_cofactor {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p)))
    (hcof : ∀ q, q.Prime → q ∣ phiTwo (ordTwo p) / p → q ∣ ordTwo p)
    (hw : ∃ q, q.Prime ∧ q ∣ orderOf (torusElt p) ∧ ¬ q ∣ ordTwo p) : e = guess p := by
  by_contra hne
  rcases counterexample_dichotomy hp hp2 he hfd hne with h | ⟨q, hq, hqc, hqf, -⟩
  · obtain ⟨q, hq, hqw, hqf⟩ := hw
    exact hqf (h q hq hqw)
  · exact hqf (hcof q hq hqc)

/-! ## Sharper forms -/

/-- `Φ_f(2)` is odd for `f ≠ 0`: no prime factor is `2`. -/
theorem ne_two_of_dvd_phiTwo {q f : ℕ} (hf : f ≠ 0) (hdvd : q ∣ phiTwo f) : q ≠ 2 := by
  intro hq2
  rw [hq2] at hdvd
  have h := hdvd.trans (phiTwo_dvd f)
  have h2 : 2 ∣ 2 ^ f := dvd_pow_self 2 hf
  have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
  generalize 2 ^ f = N at h h1 h2
  omega

/-- For odd `f`, a primitive prime divisor `q` of `2^f - 1` has `q ≡ 1 (mod 2f)`, so `2f < q`. -/
theorem two_mul_lt_of_dvd_phiTwo {q f : ℕ} (hq : q.Prime) (hqf : ¬ q ∣ f) (hdvd : q ∣ phiTwo f)
    (hodd : Odd f) : 2 * f < q := by
  have : Fact q.Prime := ⟨hq⟩
  have hf0 : f ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hodd)
  have hq2 := ne_two_of_dvd_phiTwo hf0 hdvd
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hfq : f ∣ q - 1 := by
    have := ZMod.orderOf_dvd_card_sub_one h2
    rwa [orderOf_two_eq_of_dvd_phiTwo hq hqf hdvd] at this
  have h2q : 2 ∣ q - 1 := by
    rcases hq.eq_two_or_odd' with h | h
    · exact absurd h hq2
    · obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 f := (Nat.coprime_two_left).mpr hodd
  have := Nat.le_of_dvd (by have := hq.two_le; omega) (hcop.mul_dvd_of_dvd_of_dvd h2q hfq)
  omega

/-- **Size bound for odd `f`.** In the non-degenerate case, a counterexample `p` with `f` odd has
`2f < Φ_f(2)/p`, i.e. `p < Φ_f(2)/(2f)` (and `p ≤ Φ_f(2)/(2f + 1)`). -/
theorem two_mul_lt_of_counterexample_odd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p)))
    (hne : e ≠ guess p) (hodd : Odd (ordTwo p))
    (hw : ∃ q, q.Prime ∧ q ∣ orderOf (torusElt p) ∧ ¬ q ∣ ordTwo p) :
    2 * ordTwo p < phiTwo (ordTwo p) / p := by
  rcases counterexample_dichotomy hp hp2 he hfd hne with h | ⟨q, hq, hqc, hqf, -, -, hqle⟩
  · obtain ⟨q, hq, hqw, hqf⟩ := hw
    exact absurd (h q hq hqw) hqf
  · have hqΦ : q ∣ phiTwo (ordTwo p) := hqc.trans (Nat.div_dvd_of_dvd (dvd_phiTwo hp hp2))
    exact lt_of_lt_of_le (two_mul_lt_of_dvd_phiTwo hq hqf hqΦ hodd) hqle

/-- **Sharp iff `p` divides the order of `w`** (for non-Wieferich `p`, i.e. `p² ∤ Φ_f(2)`). The
forward direction holds for every `p`. So the counterexamples at `f` are exactly the primitive
primes missing from `orderOf w`. -/
theorem dvd_orderOf_of_excess_eq_guess {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p)))
    (heq : e = guess p) : p ∣ orderOf (torusElt p) := by
  by_contra hpw
  have hw := (excess_eq_guess_iff_torus hp hp2 he hfd).mp heq
  have hcop : Nat.Coprime p (orderOf (torusElt p)) := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpw
  have hΦ : orderOf (torusElt p) ∣ p * (phiTwo (ordTwo p) / p) := by
    rw [Nat.mul_div_cancel' (dvd_phiTwo hp hp2)]
    exact orderOf_dvd_of_pow_eq_one (torusElt_pow_phiTwo hp hp2 hfd)
  exact hw (orderOf_dvd_iff_pow_eq_one.mp (hcop.symm.dvd_of_dvd_mul_left hΦ))

theorem excess_eq_guess_iff_dvd_orderOf {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p)))
    (hsq : ¬ p ^ 2 ∣ phiTwo (ordTwo p)) : e = guess p ↔ p ∣ orderOf (torusElt p) :=
  ⟨dvd_orderOf_of_excess_eq_guess hp hp2 he hfd,
    fun h => excess_eq_guess_of_dvd_orderOf hp hp2 rfl he hfd h hsq⟩

/-- If every prime factor of `n ≠ 0` divides `m`, then `n ∣ m ^ n`. -/
theorem dvd_pow_of_prime_dvd {n m : ℕ} (hn : n ≠ 0) (h : ∀ q, q.Prime → q ∣ n → q ∣ m) :
    n ∣ m ^ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [zero_pow hn]; exact dvd_zero n
  rw [← Nat.factorization_le_iff_dvd hn (pow_ne_zero _ hm.ne')]
  intro q
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hq : n.factorization q = 0
  · rw [hq]; exact Nat.zero_le _
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hq)
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hq)
  have hqm : 1 ≤ m.factorization q :=
    Nat.one_le_iff_ne_zero.mpr (Nat.Prime.factorization_pos_of_dvd hqp hm.ne' (h q hqp hqn)).ne'
  have hlt : n.factorization q < n := Nat.factorization_lt q hn
  nlinarith

/-- The `f`-part of `Φ_f(2)`: `gcd(Φ_f(2), f^Φ_f(2))`. By a classical fact (not formalized here)
it is `1` or the largest prime factor `r` of `f`. -/
noncomputable def phiTwoFPart (f : ℕ) : ℕ := Nat.gcd (phiTwo f) (f ^ phiTwo f)

/-- **Degenerate is one equation:** every prime factor of `orderOf w` divides `f` iff
`w ^ gcd(Φ_f(2), f^Φ_f(2)) = 1`. -/
theorem degenerate_iff_pow_fPart {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hfd : ordTwo p ∣ deg (cand p (guess p))) :
    (∀ q, q.Prime → q ∣ orderOf (torusElt p) → q ∣ ordTwo p) ↔
      torusElt p ^ phiTwoFPart (ordTwo p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hΦ1 := torusElt_pow_phiTwo hp hp2 hfd
  have hoΦ : orderOf (torusElt p) ∣ phiTwo (ordTwo p) := orderOf_dvd_of_pow_eq_one hΦ1
  have hΦ0 := phiTwo_pos (ordTwo_pos (p := p) hp2)
  have ho0 : orderOf (torusElt p) ≠ 0 :=
    (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hΦ0, hΦ1⟩)).ne'
  constructor
  · intro h
    rw [← orderOf_dvd_iff_pow_eq_one]
    refine Nat.dvd_gcd hoΦ ((dvd_pow_of_prime_dvd ho0 h).trans ?_)
    exact pow_dvd_pow _ (Nat.le_of_dvd hΦ0 hoΦ)
  · intro h q hq hqw
    have h1 : orderOf (torusElt p) ∣ ordTwo p ^ phiTwo (ordTwo p) :=
      (orderOf_dvd_of_pow_eq_one h).trans (Nat.gcd_dvd_right _ _)
    exact hq.dvd_of_dvd_pow (hqw.trans h1)

/-- **Lone primitive prime: sharpness is one equation.** If every prime factor of `Φ_f(2)/p`
divides `f` (so `p` is the only prime of order `f`, e.g. Mersenne, Wagstaff and Fermat primes),
then the excess is the guess iff `w ^ gcd(Φ_f(2), f^Φ_f(2)) ≠ 1`, i.e. (by the classical fact)
`w^r ≠ 1`, or `w ≠ 1` when `r ∤ Φ_f(2)`. -/
theorem excess_eq_guess_iff_of_cofactor {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hfd : ordTwo p ∣ deg (cand p (guess p)))
    (hcof : ∀ q, q.Prime → q ∣ phiTwo (ordTwo p) / p → q ∣ ordTwo p) :
    e = guess p ↔ torusElt p ^ phiTwoFPart (ordTwo p) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [ne_eq, ← degenerate_iff_pow_fPart hp hp2 hfd]
  constructor
  · intro heq hdeg
    exact excess_ne_guess_of_degenerate hp hp2 he hfd hdeg heq
  · intro hdeg
    push Not at hdeg
    obtain ⟨q, hq, hqw, hqf⟩ := hdeg
    exact excess_eq_guess_of_cofactor hp hp2 he hfd hcof ⟨q, hq, hqw, hqf⟩

end TransfiniteNim
