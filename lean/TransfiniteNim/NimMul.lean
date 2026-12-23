import TransfiniteNim.FermatSquare

/-!
# Computable nim multiplication on `ℕ`

`nmul t x y` multiplies `x, y < 2^(2^t)` by the Fermat-power recursion
`(a F + b)(c F + d) = (ac + ad + bc) F + (ac) H + bd` with `F = ∗2^(2^t)`, `H = ∗2^(2^t - 1)`,
`F² = F + H` (`fermat_sq`), and `nmulHalf t x = x · H` by
`(a F + b)·(F H) = ((a + b) H) F + (a H) H`.

* **`nmul_spec`**: `∗(nmul t x y) = ∗x * ∗y` (and `nmul t x y < 2^(2^t)`).

Both functions recurse structurally on `t`, so statements about small nimbers can be checked
with `decide +kernel` and transported along `nmul_spec`.
-/

namespace TransfiniteNim

open Nimber Ordinal

/-- `x · ∗2^(2^t - 1)` for `x < 2^(2^t)`. -/
def nmulHalf : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x =>
    2 ^ 2 ^ t * nmulHalf t (x / 2 ^ 2 ^ t ^^^ x % 2 ^ 2 ^ t) +
      nmulHalf t (nmulHalf t (x / 2 ^ 2 ^ t))

/-- Nim multiplication of `x, y < 2^(2^t)`. -/
def nmul : ℕ → ℕ → ℕ → ℕ
  | 0, x, y => x * y
  | t + 1, x, y =>
    2 ^ 2 ^ t * (nmul t (x / 2 ^ 2 ^ t) (y / 2 ^ 2 ^ t) ^^^ nmul t (x / 2 ^ 2 ^ t) (y % 2 ^ 2 ^ t)
        ^^^ nmul t (x % 2 ^ 2 ^ t) (y / 2 ^ 2 ^ t)) +
      (nmulHalf t (nmul t (x / 2 ^ 2 ^ t) (y / 2 ^ 2 ^ t)) ^^^ nmul t (x % 2 ^ 2 ^ t) (y % 2 ^ 2 ^ t))

/-- `∗(2^(2^t) a + b) = F_t · ∗a + ∗b` for `a, b < 2^(2^t)`. -/
theorem of_fermat_mul_add {t a b : ℕ} (ha : a < 2 ^ 2 ^ t) (hb : b < 2 ^ 2 ^ t) :
    (∗((2 ^ 2 ^ t * a + b : ℕ) : Ordinal) : Nimber.{0}) =
      fermat.{0} t * ∗(a : Ordinal) + ∗(b : Ordinal) := by
  have hF : IsField (fermat.{0} t) := isField_two_two_pow t
  have hbF : (∗(b : Ordinal) : Nimber.{0}) < fermat t := by
    rw [fermat, OrderIso.lt_iff_lt]; exact_mod_cast hb
  have haF : (∗(a : Ordinal) : Nimber.{0}) < fermat t := by
    rw [fermat, OrderIso.lt_iff_lt]; exact_mod_cast ha
  have h1 := hF.toIsGroup.mul_add_eq_of_lt hbF (a : Ordinal)
  have h2 := IsField.mul_eq_of_lt hF.toIsRing hF le_rfl haF
  simp only [val_of] at h1 h2
  rw [← h2, ← h1]
  simp

theorem xor_lt {t x y : ℕ} (hx : x < 2 ^ 2 ^ t) (hy : y < 2 ^ 2 ^ t) : x ^^^ y < 2 ^ 2 ^ t :=
  Nat.xor_lt_two_pow hx hy

theorem fermat_mul_add_lt {N u v : ℕ} (hu : u < N) (hv : v < N) : N * u + v < N * N := by
  have : N * u + N ≤ N * N := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hu
  omega

theorem two_pow_two_pow_succ (t : ℕ) : 2 ^ 2 ^ (t + 1) = 2 ^ 2 ^ t * 2 ^ 2 ^ t := by
  rw [← pow_add, ← two_mul, ← pow_succ']

theorem nmulHalf_spec (t : ℕ) : ∀ x < 2 ^ 2 ^ t, nmulHalf t x < 2 ^ 2 ^ t ∧
    (∗((nmulHalf t x : ℕ) : Ordinal) : Nimber.{0}) = ∗(x : Ordinal) * fermatHalf.{0} t := by
  induction t with
  | zero =>
    intro x hx
    refine ⟨hx, ?_⟩
    simp [nmulHalf, fermatHalf]
  | succ t ih =>
    intro x hx
    set N := 2 ^ 2 ^ t with hN
    have hNpos : 0 < N := by positivity
    have hx' : x < N * N := by rw [hN, ← two_pow_two_pow_succ]; exact hx
    have ha : x / N < N := Nat.div_lt_of_lt_mul hx'
    have hb : x % N < N := Nat.mod_lt _ hNpos
    obtain ⟨hu, hu'⟩ := ih _ (xor_lt ha hb)
    obtain ⟨hw, hw'⟩ := ih _ ha
    obtain ⟨hv, hv'⟩ := ih _ hw
    have hdef : nmulHalf (t + 1) x = N * nmulHalf t (x / N ^^^ x % N) +
        nmulHalf t (nmulHalf t (x / N)) := rfl
    refine ⟨?_, ?_⟩
    · rw [hdef, two_pow_two_pow_succ, ← hN]; exact fermat_mul_add_lt hu hv
    · rw [hdef, of_fermat_mul_add hu hv, hu', hv', hw', ← add_nat]
      have hx'' : (∗(x : Ordinal) : Nimber.{0}) = fermat t * ∗((x / N : ℕ) : Ordinal) +
          ∗((x % N : ℕ) : Ordinal) := by
        rw [← of_fermat_mul_add ha hb, Nat.div_add_mod]
      rw [hx'', ← fermat_mul_fermatHalf]
      linear_combination (-(∗((x / N : ℕ) : Ordinal) * fermatHalf.{0} t)) * fermat_sq.{0} t

theorem nmul_spec (t : ℕ) : ∀ x < 2 ^ 2 ^ t, ∀ y < 2 ^ 2 ^ t, nmul t x y < 2 ^ 2 ^ t ∧
    (∗((nmul t x y : ℕ) : Ordinal) : Nimber.{0}) = ∗(x : Ordinal) * ∗(y : Ordinal) := by
  induction t with
  | zero =>
    intro x hx y hy
    simp only [pow_zero, pow_one] at hx hy
    interval_cases x <;> interval_cases y <;> simp [nmul]
  | succ t ih =>
    intro x hx y hy
    set N := 2 ^ 2 ^ t with hN
    have hNpos : 0 < N := by positivity
    have hx' : x < N * N := by rw [hN, ← two_pow_two_pow_succ]; exact hx
    have hy' : y < N * N := by rw [hN, ← two_pow_two_pow_succ]; exact hy
    have ha : x / N < N := Nat.div_lt_of_lt_mul hx'
    have hb : x % N < N := Nat.mod_lt _ hNpos
    have hc : y / N < N := Nat.div_lt_of_lt_mul hy'
    have hd : y % N < N := Nat.mod_lt _ hNpos
    obtain ⟨hz, hz'⟩ := ih _ ha _ hc
    obtain ⟨had, had'⟩ := ih _ ha _ hd
    obtain ⟨hbc, hbc'⟩ := ih _ hb _ hc
    obtain ⟨hbd, hbd'⟩ := ih _ hb _ hd
    obtain ⟨hh, hh'⟩ := nmulHalf_spec t _ hz
    have hdef : nmul (t + 1) x y =
        N * (nmul t (x / N) (y / N) ^^^ nmul t (x / N) (y % N) ^^^ nmul t (x % N) (y / N)) +
          (nmulHalf t (nmul t (x / N) (y / N)) ^^^ nmul t (x % N) (y % N)) := rfl
    have hhi := xor_lt (xor_lt hz had) hbc
    have hlo := xor_lt hh hbd
    refine ⟨?_, ?_⟩
    · rw [hdef, two_pow_two_pow_succ, ← hN]; exact fermat_mul_add_lt hhi hlo
    · rw [hdef, of_fermat_mul_add hhi hlo, ← add_nat, ← add_nat, ← add_nat, hz', had', hbc',
        hbd', hh', hz']
      have hdec : ∀ w < N * N, (∗(w : Ordinal) : Nimber.{0}) =
          fermat t * ∗((w / N : ℕ) : Ordinal) + ∗((w % N : ℕ) : Ordinal) := by
        intro w hw
        rw [← of_fermat_mul_add (Nat.div_lt_of_lt_mul hw) (Nat.mod_lt _ hNpos), Nat.div_add_mod]
      rw [hdec x hx', hdec y hy']
      linear_combination (-(∗((x / N : ℕ) : Ordinal) * ∗((y / N : ℕ) : Ordinal) : Nimber.{0})) *
        fermat_sq.{0} t

end TransfiniteNim
