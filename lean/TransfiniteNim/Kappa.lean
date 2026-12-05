import CombinatorialGames.Nimber.Omega
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.NormNum.Prime

/-!
# Lenstra's `κ_q` as nimbers, matching `www_nim::kappa`

For a prime power `q = p ^ n` (`n ≥ 1`):

* `p = 2`: `κ_q = 2 ^ (2 ^ (n - 1))` (a Fermat 2-power; a finite nimber).
* `p` odd, the `k`-th odd prime (`3` is the 1st): `κ_q = ω ^ (ω ^ (k - 1) * p ^ (n - 1))`.

Here `k = π(p) - 1` with `π` the prime-counting function.

CombinatorialGames does not (yet) prove that `∗(2 ^ 2 ^ n)` is a field
(`IsField.two_two_pow` is a `proof_wanted` there) nor Lenstra's relation `κ_p ^ p = α_p`, so this
file currently fixes the definitions and checks them against the C++ on small cases.
-/

open Nimber Ordinal

namespace TransfiniteNim

/-- Index of an odd prime among odd primes: `3 ↦ 1`, `5 ↦ 2`, `7 ↦ 3`, … -/
def oddPrimeIndex (p : ℕ) : ℕ := Nat.primeCounting p - 1

/-- `κ_{p^n}` for a prime `p` and `n ≥ 1`. -/
noncomputable def kappaPP (p n : ℕ) : Nimber :=
  if p = 2 then ∗((2 ^ 2 ^ (n - 1) : ℕ) : Ordinal)
  else ∗(ω ^ (ω ^ (oddPrimeIndex p - 1 : ℕ) * ((p ^ (n - 1) : ℕ) : Ordinal)))

/-- `κ_q` for a prime power `q` (C++ `www_nim::kappa`). -/
noncomputable def kappa (q : ℕ) : Nimber := kappaPP q.minFac (q.factorization q.minFac)

/-- `kappa` on an explicit prime power `p ^ n` is `kappaPP p n`. -/
theorem kappa_prime_pow {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) : kappa (p ^ n) = kappaPP p n := by
  rw [kappa, hp.pow_minFac hn, hp.factorization_pow, Finsupp.single_eq_same]

theorem kappa_prime {p : ℕ} (hp : p.Prime) : kappa p = kappaPP p 1 := by
  simpa using kappa_prime_pow hp one_ne_zero

/-- `κ_{2^n} = 2^(2^(n-1))`: the C++ "finite summand" `1 << (q >> 1)` for `q = 2^n`. -/
theorem kappa_two_pow {n : ℕ} (hn : n ≠ 0) :
    kappa (2 ^ n) = ∗((2 ^ 2 ^ (n - 1) : ℕ) : Ordinal) := by
  rw [kappa_prime_pow Nat.prime_two hn, kappaPP]
  simp

/-- `κ_{p^n}` for odd `p`. -/
theorem kappa_odd_prime_pow {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : n ≠ 0) :
    kappa (p ^ n) = ∗(ω ^ (ω ^ (oddPrimeIndex p - 1 : ℕ) * ((p ^ (n - 1) : ℕ) : Ordinal))) := by
  rw [kappa_prime_pow hp hn, kappaPP]
  simp [hp2]

-- Sanity checks against `alpha_records.txt` (`α_13 = ω + 4`, `α_7 = ω + 1`, `α_11 = ω^ω + 1`,
-- `α_19 = ω^3 + 4`, `α_23 = ω^(ω^3) + 1`):

theorem primeCounting_three : Nat.primeCounting 3 = 2 := by decide
theorem primeCounting_five : Nat.primeCounting 5 = 3 := by decide
theorem primeCounting_eleven : Nat.primeCounting 11 = 5 := by decide

theorem kappa_four : kappa 4 = ∗(4 : Ordinal) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, kappa_two_pow (by norm_num)]
  simp

theorem kappa_three : kappa 3 = ∗ω := by
  have := kappa_odd_prime_pow Nat.prime_three (by norm_num) one_ne_zero
  exact this.trans (by simp [oddPrimeIndex, primeCounting_three])

theorem kappa_nine : kappa 9 = ∗(ω ^ (3 : Ordinal)) := by
  have := kappa_odd_prime_pow Nat.prime_three (by norm_num) (n := 2) (by norm_num)
  exact this.trans (by simp [oddPrimeIndex, primeCounting_three])

theorem kappa_five : kappa 5 = ∗(ω ^ ω) := by
  have := kappa_odd_prime_pow (p := 5) (by norm_num) (by norm_num) one_ne_zero
  exact this.trans (by simp [oddPrimeIndex, primeCounting_five])

theorem kappa_eleven : kappa 11 = ∗(ω ^ (ω ^ (3 : Ordinal))) := by
  have := kappa_odd_prime_pow (p := 11) (by norm_num) (by norm_num) one_ne_zero
  exact this.trans (by simp [oddPrimeIndex, primeCounting_eleven]; norm_cast)

/-! ## Ordering of the `κ_q` (pure ordinal arithmetic) -/

theorem primeCounting_eq_count_add_one {p : ℕ} (hp : p.Prime) :
    Nat.primeCounting p = Nat.count Nat.Prime p + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]; simp [hp]

theorem primeCounting_lt_of_lt {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) (hlt : ℓ < p) :
    Nat.primeCounting ℓ < Nat.primeCounting p := by
  have := Nat.count_strict_mono hℓ hlt
  rw [primeCounting_eq_count_add_one hℓ, primeCounting_eq_count_add_one hp]; omega

theorem two_le_primeCounting {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ≤ Nat.primeCounting p := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have := Nat.monotone_primeCounting h3
  rw [primeCounting_three] at this; exact this

theorem oddPrimeIndex_sub_one_lt {ℓ p : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hp : p.Prime)
    (hlt : ℓ < p) : oddPrimeIndex ℓ - 1 < oddPrimeIndex p - 1 := by
  have := primeCounting_lt_of_lt hℓ hp hlt
  have := two_le_primeCounting hℓ hℓ2
  unfold oddPrimeIndex; omega

/-- The exponent of `ω` in `κ_{p^n}`, `p` odd, is below `ω^ω`. -/
theorem kappa_exponent_lt (k m : ℕ) : ω ^ (k : Ordinal) * (m : Ordinal) < ω ^ ω :=
  opow_mul_lt_opow (natCast_lt_omega0 m) (natCast_lt_omega0 k)

/-- `κ_{p^n}` for odd `p` is at least `ω`. -/
theorem omega_le_kappa_odd {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : n ≠ 0) :
    ∗ω ≤ kappa (p ^ n) := by
  rw [kappa_odd_prime_pow hp hp2 hn, OrderIso.le_iff_le]
  calc ω = ω ^ (1 : Ordinal) := (opow_one ω).symm
    _ ≤ _ := by
      apply opow_le_opow_right omega0_pos
      rw [Order.one_le_iff_pos]
      apply mul_pos (pow_pos omega0_pos _)
      exact_mod_cast pow_pos hp.pos _

theorem kappa_two_pow_lt_omega {n : ℕ} (hn : n ≠ 0) : kappa (2 ^ n) < ∗ω := by
  rw [kappa_two_pow hn, OrderIso.lt_iff_lt]; exact natCast_lt_omega0 _

theorem kappa_odd_lt {ℓ p n : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hp : p.Prime)
    (hn : n ≠ 0) (hlt : ℓ < p) : kappa (ℓ ^ n) < kappa p := by
  have hp2 : p ≠ 2 := by have := hℓ.two_le; omega
  rw [kappa_odd_prime_pow hℓ hℓ2 hn, ← pow_one p, kappa_odd_prime_pow hp hp2 one_ne_zero,
    OrderIso.lt_iff_lt, opow_lt_opow_iff_right one_lt_omega0]
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one, ← opow_natCast]
  exact opow_mul_lt_opow (natCast_lt_omega0 _)
    (by exact_mod_cast oddPrimeIndex_sub_one_lt hℓ hℓ2 hp hlt)

/-- `L1977` after (1.3), one direction: `κ_{ℓ^n} < κ_p` for primes `ℓ < p`. -/
theorem kappa_lt_kappa_of_prime_lt {ℓ p n : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) (hn : n ≠ 0)
    (hlt : ℓ < p) : kappa (ℓ ^ n) < kappa p := by
  rcases eq_or_ne ℓ 2 with rfl | hℓ2
  · have hp2 : p ≠ 2 := by omega
    exact (kappa_two_pow_lt_omega hn).trans_le (by simpa using omega_le_kappa_odd hp hp2 one_ne_zero)
  · exact kappa_odd_lt hℓ hℓ2 hp hn hlt

/-- Every `κ_q` lies below `ω^(ω^ω)`. -/
theorem kappa_lt_omega_opow_omega_opow_omega {q : ℕ} (hq : IsPrimePow q) :
    kappa q < ∗(ω ^ ω ^ ω) := by
  obtain ⟨p, n, hp, hn, rfl⟩ := hq
  have hp : p.Prime := Nat.prime_iff.mpr hp
  rcases eq_or_ne p 2 with rfl | hp2
  · refine (kappa_two_pow_lt_omega hn.ne').trans ?_
    rw [OrderIso.lt_iff_lt]
    calc ω = ω ^ (1 : Ordinal) := (opow_one ω).symm
      _ < ω ^ ω ^ ω := (opow_lt_opow_iff_right one_lt_omega0).mpr
          (one_lt_omega0.trans_le (left_le_opow ω omega0_pos))
  · rw [kappa_odd_prime_pow hp hp2 hn.ne', OrderIso.lt_iff_lt,
      opow_lt_opow_iff_right one_lt_omega0, ← opow_natCast]
    exact kappa_exponent_lt _ _

end TransfiniteNim
