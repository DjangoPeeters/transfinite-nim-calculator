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

end TransfiniteNim
