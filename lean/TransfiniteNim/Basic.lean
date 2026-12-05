import Mathlib

/-!
# Number-theoretic helpers mirroring `src/number_theory/nt_funcs.cpp`

* `ordTwo p` — the multiplicative order of 2 modulo `p`, i.e. C++ `nt_funcs::f(p)`.
* `div_2_pow_min_1 p T` (C++) tests `p ∣ 2^T - 1`; `dvd_two_pow_sub_one_iff` shows this is exactly
  `ordTwo p ∣ T`.
* `maxPowMinPrimeDiv n` — C++ `max_pow_min_prime_div(n).second`: the largest power of the smallest
  prime factor of `n` dividing `n`.
-/

namespace TransfiniteNim

/-- C++ `nt_funcs::f(p)`: the multiplicative order of `2` in `ZMod p`. -/
noncomputable def ordTwo (p : ℕ) : ℕ := orderOf (2 : ZMod p)

section ordTwo

variable {p : ℕ} [hp : Fact p.Prime]

theorem two_ne_zero_of_ne_two (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : (p : ℕ) ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)

/-- `2 ^ ordTwo p = 1` in `ZMod p` (the C++ loop terminates on this condition). -/
theorem two_pow_ordTwo : (2 : ZMod p) ^ ordTwo p = 1 := pow_orderOf_eq_one _

/-- For odd `p`, `ordTwo p` is positive. -/
theorem ordTwo_pos (hp2 : p ≠ 2) : 0 < ordTwo p := by
  have := ZMod.orderOf_dvd_card_sub_one (two_ne_zero_of_ne_two (p := p) hp2)
  refine orderOf_pos_iff.mpr ?_
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by have := hp.out.two_le; omega,
    ZMod.pow_card_sub_one_eq_one (two_ne_zero_of_ne_two hp2)⟩

/-- `ordTwo p` is the *least* positive `h` with `2^h = 1`, matching the C++ loop exactly. -/
theorem two_pow_ne_one_of_lt {h : ℕ} (h0 : 0 < h) (hlt : h < ordTwo p) : (2 : ZMod p) ^ h ≠ 1 :=
  pow_ne_one_of_lt_orderOf h0.ne' hlt

/-- Fermat: `ordTwo p ∣ p - 1` for odd primes `p`. -/
theorem ordTwo_dvd_sub_one (hp2 : p ≠ 2) : ordTwo p ∣ p - 1 :=
  ZMod.orderOf_dvd_card_sub_one (two_ne_zero_of_ne_two hp2)

/-- C++ `div_2_pow_min_1(p, T)` (`p ∣ 2^T - 1`) holds iff `ordTwo p ∣ T`. -/
theorem dvd_two_pow_sub_one_iff (T : ℕ) : p ∣ 2 ^ T - 1 ↔ ordTwo p ∣ T := by
  rw [ordTwo, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff]
  have h1 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  push_cast [Nat.cast_sub h1]
  exact sub_eq_zero

end ordTwo

/-- C++ `max_pow_min_prime_div(n).second`: `minFac n ^ (multiplicity of minFac n in n)`. -/
def maxPowMinPrimeDiv (n : ℕ) : ℕ := n.minFac ^ n.factorization n.minFac

theorem maxPowMinPrimeDiv_dvd (n : ℕ) : maxPowMinPrimeDiv n ∣ n :=
  Nat.ordProj_dvd n n.minFac

/-- The cofactor `g = h / q` used by `kappa_set` is coprime to `q`. -/
theorem coprime_maxPowMinPrimeDiv {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (maxPowMinPrimeDiv n) (n / maxPowMinPrimeDiv n) := by
  unfold maxPowMinPrimeDiv
  rcases eq_or_ne n 1 with rfl | h1
  · simp
  exact (Nat.coprime_ordCompl (Nat.minFac_prime h1) hn).pow_left _ |>.symm.symm

end TransfiniteNim
