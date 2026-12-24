import TransfiniteNim.Sharpness.Bounds
import TransfiniteNim.NimMul

/-!
# Sharpness, part 9: a residue constraint on the excess, and a sharper Weil-type upper bound

## A forbidden bit (`excess_frob_bit`)

Write `cand p m = O + ∗(h + m)` with `O` the odd part of `κ_f` and `t = d(O)`. The status of
`O + z` is invariant under `z ↦ z^(2^t)` (`cand_status_frob`). On the finite nimbers below
`M² = 2^(2^(j+1))`, with `M = 2^(2^j)`, the Frobenius `z ↦ z^M` is the involution
`∗(M a + b) ↦ ∗(M a + (a xor b))` (`natCast_fermat_frob`, from `F^M = F + 1`). When `2^(j+1) ∤ t`
some power of `z ↦ z^(2^t)` acts on these nimbers as `z ↦ z^M`. The excess `e` is the least
candidate that is not a `p`-th power, so `h + e = M a + b` (with `1 ≤ a < M`, `b < M`) must satisfy
`b < a xor b`, i.e. bit `log₂ a` of `b` is `0`. So in every dyadic block
`[2^s, 2^(s+1)) ⊆ [M, M²)`, half of the residues mod `2^(s - 2^j + 1)` are excluded.

## A sharper upper bound (`excess_lt_of_weil`)

`excess_lt_of_katz` sums over a whole subfield `GF(q)`, `q = 2^(2^k)`, so its bound jumps in
steps of `q`. Here the candidates `m < 2^j` (any `j ≤ 2^k`) are cut out of `GF(q)` with the
additive characters `x ↦ (-1)^(x·c)` of `GF(q) = 𝔽₂^(2^k)` (nim addition is xor). The trivial
character costs Katz's `(n - 1)√q`, every nontrivial one the Weil bound `n√q` for the mixed
sum `Σ χ(β + x) ψ(x)` (hypothesis `MixedWeilBound`). If `n√q < 2^j (1 + 1/√q)`, the excess is
below `c + 2^j`. On the recorded primes this improves Theorem J by a median factor of 32.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-! ## The forbidden bit -/

/-- On `∗(M a + b)`, `M = 2^(2^j)`, `a, b < M`, the Frobenius `y ↦ y^M` is
`∗(M a + b) ↦ ∗(M a + (a xor b))`. -/
theorem natCast_fermat_frob {j a b : ℕ} (ha : a < 2 ^ 2 ^ j) (hb : b < 2 ^ 2 ^ j) :
    (∗((2 ^ 2 ^ j * a + b : ℕ) : Ordinal) : Nimber.{0}) ^ 2 ^ 2 ^ j =
      ∗((2 ^ 2 ^ j * a + (a ^^^ b) : ℕ) : Ordinal) := by
  have hF := isField_two_two_pow.{0} j
  have haF : (∗(a : Ordinal) : Nimber.{0}) < ∗((2 ^ 2 ^ j : ℕ) : Ordinal) := by
    rw [OrderIso.lt_iff_lt]; exact_mod_cast ha
  have hbF : (∗(b : Ordinal) : Nimber.{0}) < ∗((2 ^ 2 ^ j : ℕ) : Ordinal) := by
    rw [OrderIso.lt_iff_lt]; exact_mod_cast hb
  rw [of_fermat_mul_add ha hb, of_fermat_mul_add ha (xor_lt ha hb), pow_two_pow_add, mul_pow,
    fermat_pow_self, pow_eq_self_of_isField hF haF, pow_eq_self_of_isField hF hbF, ← add_nat]
  ring

theorem pow_pow_iter_eq_self {y : Nimber.{0}} {N : ℕ} (h : y ^ N = y) (w : ℕ) :
    y ^ (N ^ w) = y := by
  induction w with
  | zero => simp
  | succ w ih => rw [pow_succ, pow_mul, ih, h]

/-- In `GF(2^(2^(j+1)))`, `y ↦ y^(2^(2^j u))` with `u` odd is `y ↦ y^(2^(2^j))`. -/
theorem pow_two_pow_odd_mul {j u : ℕ} (hu : Odd u) {z : Nimber.{0}}
    (hz : z < ∗((2 ^ 2 ^ (j + 1) : ℕ) : Ordinal)) :
    z ^ 2 ^ (2 ^ j * u) = z ^ 2 ^ 2 ^ j := by
  obtain ⟨w, rfl⟩ := hu
  have hF := isField_two_two_pow.{0} (j + 1)
  have hy : (z ^ 2 ^ 2 ^ j) ^ (2 ^ 2 ^ (j + 1)) = z ^ 2 ^ 2 ^ j :=
    pow_eq_self_of_isField hF (hF.toIsRing.pow_lt hz)
  have hexp : 2 ^ (2 ^ j * (2 * w + 1)) = 2 ^ 2 ^ j * (2 ^ 2 ^ (j + 1)) ^ w := by
    rw [← pow_mul, ← pow_add]; congr 1; rw [pow_succ]; ring
  rw [hexp, pow_mul, pow_pow_iter_eq_self hy]

theorem headFin_eq_zero_or_two_pow (Q : List ℕ) : headFin Q = 0 ∨ ∃ s, headFin Q = 2 ^ s := by
  cases Q with
  | nil => exact Or.inl rfl
  | cons q0 _ =>
    simp only [headFin]
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl

/-- A power of two (or `0`) that is at most `M a + b`, `b < M`, `1 ≤ a`, is at most `M a`. -/
theorem le_fermat_mul_of_two_pow {h j a b : ℕ} (hh : h = 0 ∨ ∃ s, h = 2 ^ s) (ha : 0 < a)
    (hb : b < 2 ^ 2 ^ j) (hle : h ≤ 2 ^ 2 ^ j * a + b) : h ≤ 2 ^ 2 ^ j * a := by
  rcases hh with rfl | ⟨s, rfl⟩
  · exact Nat.zero_le _
  by_contra hlt
  push Not at hlt
  have hM : 2 ^ 2 ^ j ≤ 2 ^ 2 ^ j * a := Nat.le_mul_of_pos_right _ ha
  have hs : 2 ^ j ≤ s := by
    by_contra hs; push Not at hs
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hs
    omega
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hs
  rw [hc] at hlt hle
  have h1 : a < c := Nat.lt_of_mul_lt_mul_left hlt
  have h2 : 2 ^ 2 ^ j * c < 2 ^ 2 ^ j * (a + 1) := by rw [mul_add, mul_one]; omega
  have h3 : c < a + 1 := Nat.lt_of_mul_lt_mul_left h2
  omega

/-- **The forbidden bit.** Let `t = d(O)` be the degree of the odd part of `κ_f` and suppose
`2^(j+1) ∤ t`. If `h + e = M a + b` with `M = 2^(2^j)`, `1 ≤ a < M` and `b < M`, then
`b < a xor b`: bit `log₂ a` of `b` is `0`. The Frobenius `y ↦ y^M` pairs `M a + b` with
`M a + (a xor b)`, and the excess is the least of the pair. -/
theorem excess_frob_bit {p e j a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e))
    (hv : ¬ 2 ^ (j + 1) ∣ deg (oddSum (kappaSet degKappaH (ordTwo p))))
    (hab : headFin (kappaSet degKappaH (ordTwo p)) + e = 2 ^ 2 ^ j * a + b)
    (ha0 : 0 < a) (ha : a < 2 ^ 2 ^ j) (hb : b < 2 ^ 2 ^ j) : b < a ^^^ b := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : a ^^^ b ≠ b := by
    intro h'
    have := congrArg (· ^^^ b) h'
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    omega
  by_contra hlt
  push Not at hlt
  have hlt' : a ^^^ b < b := lt_of_le_of_ne hlt hne
  set h := headFin (kappaSet degKappaH (ordTwo p)) with hhdef
  set t := deg (oddSum (kappaSet degKappaH (ordTwo p))) with htdef
  have hhle : h ≤ 2 ^ 2 ^ j * a :=
    le_fermat_mul_of_two_pow (headFin_eq_zero_or_two_pow _) ha0 hb (by omega)
  set e' := 2 ^ 2 ^ j * a + (a ^^^ b) - h with he'def
  have hhe' : h + e' = 2 ^ 2 ^ j * a + (a ^^^ b) := by omega
  have he'e : e' < e := by omega
  -- `t = 2^v u` with `u` odd and `v ≤ j`
  have ht0 : t ≠ 0 := by rintro h0; exact hv (h0 ▸ dvd_zero _)
  obtain ⟨v, u, hu, htu⟩ := Nat.exists_eq_two_pow_mul_odd ht0
  have hvj : v ≤ j := by
    by_contra hvj; push Not at hvj
    exact hv (htu ▸ (Nat.pow_dvd_pow 2 hvj).mul_right u)
  have hexp : t * 2 ^ (j - v) = 2 ^ j * u := by
    rw [htu, mul_comm (2 ^ v), mul_assoc, ← pow_add, Nat.add_sub_cancel' hvj, mul_comm]
  -- the Frobenius `y ↦ y^(2^(t 2^(j-v)))` fixes `O`
  have hO : oddSum (kappaSet degKappaH (ordTwo p)) ^ 2 ^ (t * 2 ^ (j - v)) =
      oddSum (kappaSet degKappaH (ordTwo p)) := by
    rw [pow_mul]
    exact pow_pow_iter_eq_self ((pow_two_pow_eq_self_iff _ _).mpr dvd_rfl) _
  -- and sends `∗(h + e)` to `∗(h + e')`
  have hz : (∗((h + e' : ℕ) : Ordinal) : Nimber.{0}) =
      (∗((h + e : ℕ) : Ordinal)) ^ 2 ^ (t * 2 ^ (j - v)) := by
    have hlt2 : (∗((h + e : ℕ) : Ordinal) : Nimber.{0}) < ∗((2 ^ 2 ^ (j + 1) : ℕ) : Ordinal) := by
      rw [OrderIso.lt_iff_lt]
      have := fermat_mul_add_lt ha hb
      rw [two_pow_two_pow_succ]; exact_mod_cast (by omega : h + e < 2 ^ 2 ^ j * 2 ^ 2 ^ j)
    rw [hexp, pow_two_pow_odd_mul hu hlt2, hab, natCast_fermat_frob ha hb, hhe']
  have hstat : (∃ γ < kappa p, γ ^ p = cand p e') ↔ (∃ γ < kappa p, γ ^ p = cand p e) := by
    simp only [cand]
    rw [← hhdef, hz]
    exact isPthPower_frob_shift hp hO
  have hpe' : ∃ γ < kappa p, γ ^ p = cand p e' := by
    by_contra hn
    have := (isPthPower_cand_iff hp hp2 he (k := e') he'e.le).mp hn
    omega
  exact (isPthPower_cand_iff hp hp2 he (k := e) le_rfl).mpr rfl (hstat.mp hpe')

/-! ## Sign characters of `GF(2^(2^k)) = 𝔽₂^(2^k)` -/

/-- The number of common `1`-bits of `x` and `c` (the dot product over `𝔽₂`, as a natural). -/
def bitDot : ℕ → ℕ → ℕ
  | 0, _ => 0
  | x + 1, c => (x + 1) % 2 * (c % 2) + bitDot ((x + 1) / 2) (c / 2)
termination_by x => x
decreasing_by omega

theorem bitDot_zero_left (c : ℕ) : bitDot 0 c = 0 := by simp [bitDot]

theorem bitDot_eq (x c : ℕ) : bitDot x c = x % 2 * (c % 2) + bitDot (x / 2) (c / 2) := by
  rcases x with _ | x
  · simp [bitDot]
  · rw [bitDot]

theorem bitDot_zero_right (x : ℕ) : bitDot x 0 = 0 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact bitDot_zero_left 0
    · rw [bitDot_eq, Nat.zero_mod, mul_zero, zero_add, Nat.zero_div]; exact ih _ (by omega)

theorem bitDot_two_mul (x c : ℕ) : bitDot x (2 * c) = bitDot (x / 2) c := by
  rw [bitDot_eq]; simp [Nat.mul_mod_right, Nat.mul_div_cancel_left c (by norm_num : 0 < 2)]

theorem bitDot_two_pow_mul (j x c : ℕ) : bitDot x (2 ^ j * c) = bitDot (x / 2 ^ j) c := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, bitDot_two_mul, ih, Nat.div_div_eq_div_mul]

theorem bitDot_two_mul_add_one (x c : ℕ) :
    bitDot x (2 * c + 1) = x % 2 + bitDot (x / 2) c := by
  rw [bitDot_eq]
  have h1 : (2 * c + 1) % 2 = 1 := by omega
  have h2 : (2 * c + 1) / 2 = c := by omega
  rw [h1, h2, mul_one]

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ c ∈ Finset.range (2 * N), f c = ∑ c ∈ Finset.range N, (f (2 * c) + f (2 * c + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- **Orthogonality.** `Σ_{c < 2^r} (-1)^(y·c) = 2^r [y = 0]` for `y < 2^r`. -/
theorem sum_sign_bitDot (r : ℕ) : ∀ y < 2 ^ r,
    ∑ c ∈ Finset.range (2 ^ r), ((-1 : ℂ) ^ bitDot y c) = if y = 0 then (2 ^ r : ℂ) else 0 := by
  induction r with
  | zero =>
    intro y hy
    have : y = 0 := by simpa using hy
    subst this; simp [bitDot_zero_left]
  | succ r ih =>
    intro y hy
    rw [pow_succ', sum_range_two_mul]
    have hterm : ∀ c, (-1 : ℂ) ^ bitDot y (2 * c) + (-1 : ℂ) ^ bitDot y (2 * c + 1) =
        (1 + (-1 : ℂ) ^ (y % 2)) * (-1 : ℂ) ^ bitDot (y / 2) c := by
      intro c; rw [bitDot_two_mul, bitDot_two_mul_add_one, pow_add]; ring
    simp only [hterm, ← Finset.mul_sum]
    rw [ih (y / 2) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
    · rw [h0]
      by_cases hy0 : y = 0
      · subst hy0; simp; ring
      · have : y / 2 ≠ 0 := by omega
        simp [hy0, this]
    · rw [h1]
      have : y ≠ 0 := by omega
      simp [this]

/-- The indicator of `x < 2^j` among `x < 2^R`, as an average of sign characters. -/
theorem indicator_lt_two_pow {j R x : ℕ} (hjR : j ≤ R) (hx : x < 2 ^ R) :
    (if x < 2 ^ j then (1 : ℂ) else 0) =
      (2 ^ (R - j) : ℂ)⁻¹ * ∑ c ∈ Finset.range (2 ^ (R - j)), (-1 : ℂ) ^ bitDot x (2 ^ j * c) := by
  simp only [bitDot_two_pow_mul]
  have hy : x / 2 ^ j < 2 ^ (R - j) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hjR]; exact hx
  rw [sum_sign_bitDot _ _ hy]
  have h2 : (2 ^ (R - j) : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases hxj : x < 2 ^ j
  · have : x / 2 ^ j = 0 := Nat.div_eq_of_lt hxj
    simp [hxj, this, h2]
  · have : x / 2 ^ j ≠ 0 := by
      rw [Ne, Nat.div_eq_zero_iff]; push Not; exact ⟨by positivity, not_lt.mp hxj⟩
    simp [hxj, this]

/-! ## The mixed Weil bound and the sharper upper bound -/

/-- **Weil's bound for mixed sums** over `GF(q) ⊆ GF(2^D)`, `q = 2^(2^k)`,
`D = lcm(d(α), 2^k)`, `n = D / 2^k`: for a nontrivial multiplicative character `χ` of `GF(2^D)`
and a nontrivial additive character `ψ` of `GF(q)`, `|Σ_{x ∈ GF(q)} χ(α + x) ψ(x)| ≤ n √q`.
The additive characters of `GF(q) = (𝔽₂^(2^k), xor)` are `x ↦ (-1)^(x·c)`, `c < q`, nontrivial
iff `c ≠ 0`. (`χ(α + x)` is a Dirichlet character modulo the minimal polynomial `P` of `α` over
`GF(q)`, of degree `n`, at the monic linear polynomial `X + x`, and `ψ(x)` a character of the
second coefficient; the `L`-function of the product has conductor `P·∞²` and degree `n`, and the
Riemann hypothesis for curves bounds each of its `n` inverse roots by `√q`. See D. Wan,
*Generators and irreducible polynomials over finite fields*, Math. Comp. 66 (1997), §2.)
Not in Mathlib; taken as a hypothesis, like `KatzBound`. -/
def MixedWeilBound : Prop :=
  ∀ (D k : ℕ) (α : Nimber.{0}) (χ : MulChar (fixField D) ℂ) (c : ℕ), 0 < D → χ ≠ 1 →
    D = Nat.lcm (deg α) (2 ^ k) → 0 < c → c < 2 ^ 2 ^ k →
    ‖∑ x ∈ Finset.range (2 ^ 2 ^ k),
        chiN χ (α + ∗((x : ℕ) : Ordinal)) * (-1 : ℂ) ^ bitDot x c‖ ≤
      ((D / 2 ^ k : ℕ) : ℝ) * Real.sqrt (2 ^ 2 ^ k)

/-- **Upper bound for the excess from the Katz and Weil bounds, at any dyadic length.** Let
`q = 2^(2^k)`, `j ≤ 2^k`, `2^j ∣ h + c` (so the candidates `c, …, c + 2^j - 1` are
`β + ∗x`, `x < 2^j`, with `β = cand p c`), `f ∣ D = lcm(d(β), 2^k)` and `n = D/2^k`. If
`n √q < 2^j (1 + 1/√q)`, then the excess is `< c + 2^j`. -/
theorem excess_lt_of_weil (hK : KatzBound) (hW : MixedWeilBound) {p e : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) {k j c : ℕ} (hjk : j ≤ 2 ^ k)
    (hq : 2 ^ j ∣ headFin (kappaSet degKappaH (ordTwo p)) + c)
    (hfD : ordTwo p ∣ Nat.lcm (deg (cand p c)) (2 ^ k))
    (hsmall : ((Nat.lcm (deg (cand p c)) (2 ^ k) / 2 ^ k : ℕ) : ℝ) * Real.sqrt (2 ^ 2 ^ k) <
      2 ^ j * (1 + 1 / Real.sqrt (2 ^ 2 ^ k))) :
    e < c + 2 ^ j := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set β := cand p c with hβ
  set D := Nat.lcm (deg β) (2 ^ k) with hD
  set q := 2 ^ 2 ^ k with hqdef
  set n := D / 2 ^ k with hn
  have hβ0 : deg β ≠ 0 := deg_ne_zero_of_lt_kappa hp (cand_lt_kappa hp hp2 c)
  have hD0 : D ≠ 0 := Nat.lcm_ne_zero hβ0 (by positivity)
  have hkD : 2 ^ k ∣ D := Nat.dvd_lcm_right _ _
  have hβD : deg β ∣ D := Nat.dvd_lcm_left _ _
  have hjq : 2 ^ j ≤ q := Nat.pow_le_pow_right (by norm_num) hjk
  by_contra hlt
  push Not at hlt
  have hcand : ∀ x < 2 ^ j, cand p (c + x) = β + ∗((x : ℕ) : Ordinal) := by
    intro x hx
    simp only [hβ, cand]
    rw [add_assoc, Nimber.add_nat, ← add_assoc, nat_xor_eq_add hq hx]
  have hxq : ∀ x < q, deg (∗((x : ℕ) : Ordinal) : Nimber.{0}) ∣ 2 ^ k := by
    intro x hx
    rw [← mem_fixField_iff_deg_dvd, mem_fixField]
    have hF := isField_two_two_pow.{0} k
    have := pow_eq_self_of_isField hF (y := ∗((x : ℕ) : Ordinal))
      (by rw [OrderIso.lt_iff_lt]; exact_mod_cast hx)
    simpa using this
  have hpD : p ∣ 2 ^ D - 1 := (dvd_two_pow_sub_one_iff _).mpr hfD
  have hmemD : ∀ x < q, β + ∗((x : ℕ) : Ordinal) ∈ fixField D := fun x hx =>
    add_mem ((mem_fixField_iff_deg_dvd).mpr hβD) ((mem_fixField_iff_deg_dvd).mpr ((hxq x hx).trans hkD))
  -- each candidate `β + ∗x`, `x < 2^j`, passes the test in `GF(2^D)`
  have htest : ∀ x < 2 ^ j, (β + ∗((x : ℕ) : Ordinal)) ^ ((2 ^ D - 1) / p) = 1 := by
    intro x hx
    have hxq' : x < q := lt_of_lt_of_le hx hjq
    set y := β + ∗((x : ℕ) : Ordinal) with hy
    have hyc : cand p (c + x) = y := hcand x hx
    have hpow : ∃ γ < kappa p, γ ^ p = y := by
      by_contra hn'
      have := (isPthPower_cand_iff hp hp2 he (k := c + x) (by omega)).mp (hyc ▸ hn')
      omega
    have hy0 : y ≠ 0 := hyc ▸ cand_ne_zero hp hp2 _
    have hylt : y < kappa p := hyc ▸ cand_lt_kappa hp hp2 _
    have hdy : deg y ∣ D := (mem_fixField_iff_deg_dvd).mp (hmemD x hxq')
    obtain ⟨r, hr⟩ := hdy
    have hβL : deg β ∣ Nat.lcm (deg y) (2 ^ k) := by
      rw [← mem_fixField_iff_deg_dvd]
      have : β = y + ∗((x : ℕ) : Ordinal) := by rw [hy, add_assoc, add_self, add_zero]
      rw [this]
      exact add_mem ((mem_fixField_iff_deg_dvd).mpr (Nat.dvd_lcm_left _ _))
        ((mem_fixField_iff_deg_dvd).mpr ((hxq x hxq').trans (Nat.dvd_lcm_right _ _)))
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
  set g : ℕ → ℂ := fun x => chiN χ (β + ∗((x : ℕ) : Ordinal)) with hg
  have hterm : ∀ x < 2 ^ j, g x = 1 := by
    intro x hx
    have hx' : x < q := lt_of_lt_of_le hx hjq
    simp only [hg, chiN, hmemD x hx', ↓reduceDIte]
    refine mulChar_eq_one_of_pow_test hp (by rw [hcard]; exact hpD) χ hχp ?_ ?_
    · intro h0
      have := congrArg Subtype.val h0
      exact (hcand x hx ▸ cand_ne_zero hp hp2 (c + x)) this
    · rw [hcard]; ext; simpa using htest x hx
  -- the sum over `x < 2^j`, through the sign characters
  set R := 2 ^ k with hR
  set S : ℕ → ℂ := fun c' => ∑ x ∈ Finset.range q, g x * (-1 : ℂ) ^ bitDot x (2 ^ j * c') with hS
  have hsum : ((2 ^ j : ℕ) : ℂ) = (2 ^ (R - j) : ℂ)⁻¹ * ∑ c' ∈ Finset.range (2 ^ (R - j)), S c' := by
    have h1 : ((2 ^ j : ℕ) : ℂ) = ∑ x ∈ Finset.range q, g x * (if x < 2 ^ j then 1 else 0) := by
      rw [show q = 2 ^ j + (q - 2 ^ j) by omega, Finset.sum_range_add]
      have hA : ∑ x ∈ Finset.range (2 ^ j), g x * (if x < 2 ^ j then (1 : ℂ) else 0) = 2 ^ j := by
        rw [Finset.sum_congr rfl (fun x hx => by
          rw [if_pos (Finset.mem_range.mp hx), hterm x (Finset.mem_range.mp hx), mul_one])]
        simp
      have hB : ∑ x ∈ Finset.range (q - 2 ^ j), g (2 ^ j + x) *
          (if 2 ^ j + x < 2 ^ j then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero (fun x _ => by rw [if_neg (by omega), mul_zero])
      rw [hA, hB, add_zero]; push_cast; ring
    rw [h1]
    symm
    calc (2 ^ (R - j) : ℂ)⁻¹ * ∑ c' ∈ Finset.range (2 ^ (R - j)), S c'
        = ∑ x ∈ Finset.range q, g x * ((2 ^ (R - j) : ℂ)⁻¹ *
            ∑ c' ∈ Finset.range (2 ^ (R - j)), (-1 : ℂ) ^ bitDot x (2 ^ j * c')) := by
          simp only [hS]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun c' _ => by ring)
      _ = ∑ x ∈ Finset.range q, g x * (if x < 2 ^ j then 1 else 0) :=
          Finset.sum_congr rfl (fun x hx => by
            rw [indicator_lt_two_pow hjk (Finset.mem_range.mp hx)])
  -- bounds on each `S c'`
  have hsq0 : 0 < Real.sqrt (2 ^ 2 ^ k) := Real.sqrt_pos.mpr (by positivity)
  have hK0 : ‖S 0‖ ≤ (((n : ℕ) : ℝ) - 1) * Real.sqrt (2 ^ 2 ^ k) := by
    have : S 0 = ∑ x ∈ Finset.range (2 ^ 2 ^ k), chiN χ (β + ∗((x : ℕ) : Ordinal)) := by
      simp only [hS, hg, mul_zero, bitDot_zero_right, pow_zero, mul_one]
      rfl
    rw [this]; exact hK D k β χ (Nat.pos_of_ne_zero hD0) hχ1 rfl
  have hW' : ∀ c' ∈ Finset.range (2 ^ (R - j)), c' ≠ 0 →
      ‖S c'‖ ≤ ((n : ℕ) : ℝ) * Real.sqrt (2 ^ 2 ^ k) := by
    intro c' hc' hc0
    have hlt' : 2 ^ j * c' < 2 ^ 2 ^ k := by
      have := Finset.mem_range.mp hc'
      calc 2 ^ j * c' < 2 ^ j * 2 ^ (R - j) := Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = 2 ^ 2 ^ k := by rw [← pow_add, Nat.add_sub_cancel' hjk]
    exact hW D k β χ (2 ^ j * c') (Nat.pos_of_ne_zero hD0) hχ1 rfl
      (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hc0)) hlt'
  have hnorm : ‖∑ c' ∈ Finset.range (2 ^ (R - j)), S c'‖ ≤
      (((n : ℕ) : ℝ) - 1) * Real.sqrt (2 ^ 2 ^ k) +
        ((2 ^ (R - j) : ℕ) - 1 : ℝ) * (((n : ℕ) : ℝ) * Real.sqrt (2 ^ 2 ^ k)) := by
    have hpos : 0 < 2 ^ (R - j) := by positivity
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hpos)]
    refine (norm_add_le _ _).trans (add_le_add hK0 ?_)
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum (fun c' hc' => hW' c' (Finset.mem_of_mem_erase hc')
      (Finset.ne_of_mem_erase hc'))
    refine this.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hpos), Finset.card_range,
      _root_.nsmul_eq_mul]
    push_cast [Nat.one_le_two_pow]; ring
  -- combine
  have hmain := congrArg norm hsum
  rw [norm_mul, norm_inv] at hmain
  have h2pos : (0 : ℝ) < 2 ^ (R - j) := by positivity
  have hn2 : ‖(2 ^ (R - j) : ℂ)‖ = 2 ^ (R - j) := by simp
  rw [hn2] at hmain
  have hlhs : ‖((2 ^ j : ℕ) : ℂ)‖ = 2 ^ j := by simp
  rw [hlhs] at hmain
  have key : (2 : ℝ) ^ j * 2 ^ (R - j) ≤ (((n : ℕ) : ℝ) - 1) * Real.sqrt (2 ^ 2 ^ k) +
      ((2 ^ (R - j) : ℕ) - 1 : ℝ) * (((n : ℕ) : ℝ) * Real.sqrt (2 ^ 2 ^ k)) := by
    rw [hmain, inv_mul_eq_div, div_mul_cancel₀ _ h2pos.ne']; exact hnorm
  -- `2^j · 2^(R-j) = q = √q · √q`
  have hq2 : (2 : ℝ) ^ j * 2 ^ (R - j) = Real.sqrt (2 ^ 2 ^ k) * Real.sqrt (2 ^ 2 ^ k) := by
    rw [Real.mul_self_sqrt (by positivity), ← pow_add, Nat.add_sub_cancel' hjk]
  have hcast : (((2 ^ (R - j) : ℕ) : ℝ)) = 2 ^ (R - j) := by push_cast; ring
  rw [hcast] at key
  -- `2^j (1 + 1/√q) ≤ n √q`, against `hsmall`
  set s := Real.sqrt (2 ^ 2 ^ k) with hs
  set A : ℝ := 2 ^ (R - j) with hA
  have h1 : s * s + s ≤ ((n : ℕ) : ℝ) * s * A := by
    rw [hq2] at key; nlinarith [key]
  have h2 : (2 : ℝ) ^ j * (1 + 1 / s) * A = s * s + s := by
    have : (2 : ℝ) ^ j * (1 + 1 / s) * A = 2 ^ j * A + (2 ^ j * A) / s := by ring
    rw [this, hq2, mul_self_div_self]
  have h3 := mul_lt_mul_of_pos_right hsmall h2pos
  linarith

end TransfiniteNim
