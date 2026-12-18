import TransfiniteNim.Sharpness.ThreeAdic

/-!
# Sharpness, part 3b: Theorem W₆, sharpness at the primes `Φ_{2·3^k}(2)/3`

See `TransfiniteNim.Sharpness` for an overview.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-! ## Theorem W₆: sharpness at the primes `Φ_{2·3^k}(2)/3`

For `f(p) = 2·3^k` the torus of order `Φ_{2·3^k}(2) = 2^(2t) - 2^t + 1` (`t = 3^(k-1)`) has
order `3p` when `p = Φ/3` is prime, so `p`-sharpness says that the torus image of
`γ = κ² + κ + ∗2` is not a cube root of unity. With `σ = x ↦ x^(2^(3^k))` (`σκ = κ⁻¹`) and
`π = x ↦ x^(2^t)` (`πκ = ∗2/κ`), that image is `X/Y` with `X = ∗2 + κ + κ⁴` and
`Y = 1 + κ³ + ∗2²κ⁴`, and `X³ = Y³` would make `κ` a root of a nonzero polynomial of degree `≤ 4`
over `GF(4)`. That is impossible for `k ≥ 2`, because `κ, κ⁴, …, κ^(4^4)` are five distinct
conjugates (`κ` has order `3^(k+1) ≥ 27`). -/

theorem two_pow_two_pow_odd {m : ℕ} (hm : Odd m) : (∗2 : Nimber.{0}) ^ 2 ^ m = (∗2) ^ 2 := by
  obtain ⟨j, rfl⟩ := hm
  have hmod : 2 ^ (2 * j + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  rw [← Nat.div_add_mod (2 ^ (2 * j + 1)) 3, hmod, pow_add, pow_mul, two_pow_three, one_pow,
    one_mul]

/-- `κ_{3^k}` (`k ≥ 2`) is not a root of a nonzero polynomial of degree `≤ 4` over `GF(4)`. -/
theorem kappa_not_root_low {k : ℕ} (hk : 2 ≤ k) (a : Fin 5 → Nimber.{0})
    (ha : ∀ i, a i ^ 4 = a i) (hne : ∃ i, a i ≠ 0) :
    a 0 + a 1 * kappa (3 ^ k) + a 2 * kappa (3 ^ k) ^ 2 + a 3 * kappa (3 ^ k) ^ 3
      + a 4 * kappa (3 ^ k) ^ 4 ≠ 0 := by
  classical
  set κ : Nimber.{0} := kappa (3 ^ k) with hκ
  have hκ0 : κ ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) (by omega)
  intro h
  let P : Polynomial Nimber.{0} := Polynomial.C (a 0) + Polynomial.C (a 1) * Polynomial.X +
    Polynomial.C (a 2) * Polynomial.X ^ 2 + Polynomial.C (a 3) * Polynomial.X ^ 3 +
    Polynomial.C (a 4) * Polynomial.X ^ 4
  have hcoeff : ∀ i : Fin 5, P.coeff i = a i := by
    intro i; fin_cases i <;>
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have hP0 : P ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    intro h0; apply hi; rw [← hcoeff i, h0, Polynomial.coeff_zero]
  have hdeg : P.natDegree ≤ 4 := by
    apply Polynomial.natDegree_le_of_degree_le
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    have hm' : 4 < m := by exact_mod_cast hm
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
      show m ≠ 0 by omega, show m ≠ 2 by omega, show m ≠ 3 by omega, show m ≠ 4 by omega,
      show (1 : ℕ) ≠ m by omega]
  have hfrob : ∀ (i : ℕ) (x : Nimber.{0}), P.eval (x ^ 4 ^ i) = (P.eval x) ^ 4 ^ i := by
    intro i x
    have hai0 : ∀ j, a j ^ 4 ^ i = a j := by
      intro j
      induction i with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, ih, ha]
    set φ := iterateFrobenius Nimber.{0} 2 (2 * i)
    have key : ∀ y : Nimber.{0}, φ y = y ^ 4 ^ i := by
      intro y; rw [iterateFrobenius_def, pow_mul]; norm_num
    have hai : ∀ j, φ (a j) = a j := fun j => by rw [key, hai0]
    rw [← key, ← key]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_add, map_mul, map_pow, hai]
  have hroot : P.eval κ = 0 := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact h
  set S : Finset Nimber.{0} := (Finset.range 5).image fun i => κ ^ 4 ^ i
  have hinj : Set.InjOn (fun i => κ ^ 4 ^ i) (Finset.range 5) := by
    have hne' : ∀ i j, i < j → j < 5 → κ ^ 4 ^ i ≠ κ ^ 4 ^ j := by
      intro i j hij hj heq
      have hle : 4 ^ i ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hij.le
      have h1 : κ ^ (4 ^ j - 4 ^ i) = 1 := by
        rw [pow_sub₀ _ hκ0 hle, ← heq, mul_inv_cancel₀ (pow_ne_zero _ hκ0)]
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hκ, orderOf_kappa_three_pow (k := k) (by omega)] at hdvd
      have h27 : 27 ∣ 4 ^ j - 4 ^ i :=
        (show 27 ∣ 3 ^ (k + 1) from by
          rw [show 27 = 3 ^ 3 by rfl]; exact Nat.pow_dvd_pow 3 (by omega)).trans hdvd
      interval_cases j <;> interval_cases i <;> norm_num at h27
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hne' i j h hj)
    · exact h
    · exact absurd hij.symm (hne' j i h hi)
  have hcard : S.card = 5 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hfrob, hroot,
      zero_pow (by positivity)]
  have := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  omega

/-- **Theorem W₆.** If `f(p) = 2·3^k` with `k ≥ 2` and `3p = Φ_{2·3^k}(2) = 2^(2t) - 2^t + 1`
(`t = 3^(k-1)`), then the excess of `p` is `4` (the guess). Covers `19` (`k = 2`) and `87211`
(`k = 3`). -/
theorem excess_eq_four_of_cyclotomic_six {p e k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 2 ≤ k)
    (hf : ordTwo p = 2 * 3 ^ k) (hΦ : 3 * p = 2 ^ (2 * 3 ^ (k - 1)) - 2 ^ 3 ^ (k - 1) + 1)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) : e = 4 := by
  rw [excess_eq_four_iff hp hp2 (by omega) hf he]
  set t := 3 ^ (k - 1) with ht
  have hs : 3 ^ k = 3 * t := by rw [ht, ← pow_succ']; congr 1; omega
  have htodd : Odd t := Odd.pow (by decide)
  have hsodd : Odd (3 ^ k) := Odd.pow (by decide)
  -- the exponent
  have hexp : (2 ^ (2 * 3 ^ k) - 1) / p = 3 * (2 ^ t + 1) * (2 ^ 3 ^ k - 1) := by
    set a := 2 ^ t with ha
    have ha1 : 1 ≤ a := Nat.one_le_two_pow
    have h2t : 2 ^ (2 * t) = a ^ 2 := by rw [ha, ← pow_mul, mul_comm]
    have h3t : 2 ^ 3 ^ k = a ^ 3 := by rw [hs, ha, ← pow_mul, mul_comm]
    rw [h2t] at hΦ
    have haa : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    have hA : (a + 1) * (3 * p) = 2 ^ 3 ^ k + 1 := by
      rw [hΦ, h3t]; zify [haa]; ring
    rw [show 2 * 3 ^ k = 2 * (3 ^ k) from rfl, two_pow_two_mul_sub_one, ← hA,
      show (2 ^ 3 ^ k - 1) * ((a + 1) * (3 * p)) = p * (3 * (a + 1) * (2 ^ 3 ^ k - 1)) by ring,
      Nat.mul_div_cancel_left _ hp.pos]
  rw [hexp]
  set κ : Nimber.{0} := kappa (3 ^ k) with hκ
  have hκ0 : κ ≠ 0 := kappa_ne_zero_odd Nat.prime_three (by norm_num) (by omega)
  set w2 : Nimber.{0} := ∗2 with hw2
  have h22 : w2 ^ 2 = w2 + 1 := two_sq
  have h3 : w2 ^ 3 = 1 := two_pow_three
  have h2 : (2 : Nimber.{0}) = 0 := by
    have := add_self (1 : Nimber.{0}); rwa [one_add_one_eq_two] at this
  set γ : Nimber.{0} := κ ^ 2 + κ + w2 with hγ
  intro h1
  -- `σ`-fixed relation: `(γ^(2^s))^E = γ^E`, `E = 3(2^t + 1)`
  have hE : (γ ^ 2 ^ 3 ^ k) ^ (3 * (2 ^ t + 1)) = γ ^ (3 * (2 ^ t + 1)) := by
    have hs1 : 1 ≤ 2 ^ 3 ^ k := Nat.one_le_two_pow
    rw [← pow_mul, show 2 ^ 3 ^ k * (3 * (2 ^ t + 1)) =
        3 * (2 ^ t + 1) * (2 ^ 3 ^ k - 1) + 3 * (2 ^ t + 1) by
          rw [mul_comm]; zify [hs1]; ring,
      pow_add, h1, one_mul]
  -- Frobenius images
  have hσκ : κ ^ 2 ^ 3 ^ k = κ⁻¹ := kappa_three_pow_frob_full (by omega)
  have hπκ : κ ^ 2 ^ t = w2 * κ⁻¹ := kappa_pow_frob (by omega)
  have hσw2 : w2 ^ 2 ^ 3 ^ k = w2 ^ 2 := two_pow_two_pow_odd hsodd
  have hπw2 : w2 ^ 2 ^ t = w2 ^ 2 := two_pow_two_pow_odd htodd
  have hB : γ ^ 2 ^ 3 ^ k = κ⁻¹ ^ 2 + κ⁻¹ + w2 ^ 2 := by
    rw [hγ, pow_two_pow_add, pow_two_pow_add, ← pow_mul, mul_comm, pow_mul, hσκ, hσw2]
  have hA' : γ ^ 2 ^ t = (w2 * κ⁻¹) ^ 2 + w2 * κ⁻¹ + w2 ^ 2 := by
    rw [hγ, pow_two_pow_add, pow_two_pow_add, ← pow_mul, mul_comm, pow_mul, hπκ, hπw2]
  have hκi : κ⁻¹ ^ 2 ^ t = (w2 * κ⁻¹)⁻¹ := by rw [inv_pow, hπκ]
  have e1 : (κ⁻¹ ^ 2) ^ 2 ^ t = ((w2 * κ⁻¹)⁻¹) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, hκi]
  have e2 : (w2 ^ 2) ^ 2 ^ t = w2 ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul, hπw2, ← pow_mul]
  have hB' : (γ ^ 2 ^ 3 ^ k) ^ 2 ^ t = (w2 * κ⁻¹)⁻¹ ^ 2 + (w2 * κ⁻¹)⁻¹ + w2 ^ 4 := by
    rw [hB, pow_two_pow_add, pow_two_pow_add, e1, hκi, e2]
  have hpow : ∀ x : Nimber.{0}, x ^ (3 * (2 ^ t + 1)) = (x ^ 2 ^ t * x) ^ 3 := by
    intro x; rw [pow_mul', ← pow_succ]
  rw [hpow, hpow, hB', hB, hA'] at hE
  -- clear denominators
  have hwi : (w2 * κ⁻¹)⁻¹ = (w2 + 1) * κ := by rw [mul_inv, inv_inv, hw2, two_inv]
  rw [hwi] at hE
  set μ : Nimber.{0} := κ⁻¹ with hμdef
  have hμ : κ * μ = 1 := mul_inv_cancel₀ hκ0
  set X : Nimber.{0} := w2 + κ + κ ^ 4 with hX
  set Y : Nimber.{0} := 1 + κ ^ 3 + w2 ^ 2 * κ ^ 4 with hY
  have hXe : κ ^ 2 * ((((w2 + 1) * κ) ^ 2 + (w2 + 1) * κ + w2 ^ 4) * (μ ^ 2 + μ + w2 ^ 2)) =
      X := by
    rw [hX]
    linear_combination (κ^3*μ*w2^2 + 2*κ^3*μ*w2 + κ^3*μ + κ^3*w2^2 + 2*κ^3*w2 + κ^3 + κ^2*μ*w2 + κ^2*μ + κ^2*w2^2 + 3*κ^2*w2 + 2*κ^2 + κ*μ*w2^4 + κ*w2^4 + κ*w2 + κ + w2^4) * hμ + (κ^4*w2^2 + 3*κ^4*w2 + 5*κ^4 + κ^3*w2 + 3*κ^3 + κ^2*w2^4 + κ^2*w2^3 + 2*κ^2*w2^2 + 3*κ^2*w2 + 6*κ^2 + κ*w2^2 + κ*w2 + 2*κ + w2^2 + w2 + 2) * h22 + (4*κ^4*w2 + 2*κ^4 + 3*κ^3*w2 + 2*κ^3 + 6*κ^2*w2 + 4*κ^2 + 2*κ*w2 + κ + w2 + 1) * h2
  have hYe : κ ^ 2 * (((w2 * μ) ^ 2 + w2 * μ + w2 ^ 2) * γ) = Y := by
    rw [hY, hγ]
    linear_combination (κ^3*μ*w2^2 + κ^3*w2 + κ^2*μ*w2^2 + κ^2*w2^2 + κ^2*w2 + κ*μ*w2^3 + 2*κ*w2^2 + w2^3) * hμ + (κ^3 + κ^2*w2 + 2*κ^2 + 2*κ + w2 + 1) * h22 + (κ^3*w2 + 2*κ^2*w2 + κ^2 + κ*w2 + κ + w2) * h2
  have hXY : X ^ 3 = Y ^ 3 := by
    rw [← hXe, ← hYe, mul_pow, hE]; ring
  have hfac : (X + Y) * (X + w2 * Y) * (X + w2 ^ 2 * Y) = 0 := by
    linear_combination hXY + (X^2*Y + X*Y^2*w2 + 2*X*Y^2 + Y^3*w2 + Y^3) * h22 + (X^2*Y*w2 + X^2*Y + 2*X*Y^2*w2 + X*Y^2 + Y^3*w2 + Y^3) * h2
  have h4 : w2 ^ 4 = w2 := by rw [pow_succ, h3, one_mul]
  have h24 : (w2 ^ 2) ^ 4 = w2 ^ 2 := by rw [← pow_mul, show 2 * 4 = 3 * 2 + 2 by rfl, pow_add,
    pow_mul, h3, one_pow, one_mul]
  have hGF4 : ∀ c : Nimber.{0}, c = 0 ∨ c = 1 ∨ c = w2 ∨ c = w2 ^ 2 → c ^ 4 = c := by
    rintro c (rfl | rfl | rfl | rfl) <;> simp [h4, h24]
  rcases mul_eq_zero.mp hfac with hfac | hfac
  · rcases mul_eq_zero.mp hfac with hc | hc
    · rw [hX, hY] at hc
      exact kappa_not_root_low hk ![w2 ^ 2, 1, 0, 1, w2]
        (fun i => hGF4 _ (by fin_cases i <;> simp)) ⟨1, by simp⟩
        (by rw [← hκ]; simp only [Matrix.cons_val]
            linear_combination hc + (1 - κ^4) * h22 + (-κ^4) * h2)
    · rw [hX, hY] at hc
      exact kappa_not_root_low hk ![0, 1, 0, w2, 0]
        (fun i => hGF4 _ (by fin_cases i <;> simp)) ⟨1, by simp⟩
        (by rw [← hκ]; simp only [Matrix.cons_val]
            linear_combination hc + (-κ^4*w2 - κ^4) * h22 + (-κ^4*w2 - κ^4 - w2) * h2)
  · rw [hX, hY] at hfac
    exact kappa_not_root_low hk ![1, 1, 0, w2 ^ 2, w2 ^ 2]
      (fun i => hGF4 _ (by fin_cases i <;> simp)) ⟨0, by simp⟩
      (by rw [← hκ]; simp only [Matrix.cons_val]
          linear_combination hfac + (-κ^4*w2^2 - κ^4*w2 - κ^4 - 1) * h22 + (-κ^4*w2 - κ^4 - w2) * h2)

end TransfiniteNim
