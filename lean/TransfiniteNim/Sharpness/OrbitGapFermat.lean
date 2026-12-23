import TransfiniteNim.Sharpness.OrbitGapFive

/-!
# Sharpness: an orbit gap for `f(p) = ℓ^n`, `ℓ` a Fermat prime

Let `ℓ = q + 1` be a Fermat prime, `q = 2^(2^k)`, and put `Q = q² = 2^(2^(k+1))`. By (4.2)
(`alpha_fermat`) `α_ℓ = ∗q`, so `κ = κ_{ℓ^n}` has `κ^(ℓ^n) = ∗q` and degree `2^(k+1)·ℓ^n`; the
candidates for `f(p) = ℓ^n` are `κ + ∗m` and the guess is `1`.

Lifting the exponent gives `E := Q^(ℓ^(n-1)) ≡ 1 (mod ℓ^n)`, so the Frobenius `τ = x ↦ x^E`
fixes `GF(Q)` and sends `κ` to `β·κ` with `β ∈ GF(Q)`. Since `τ^ℓ` is the identity on
`GF(2^(2^(k+1)·ℓ^n))` and `τ` moves `κ`, `β` is a primitive `ℓ`-th root of unity. As `β` passes the
`p`-th power test, `κ + β·y` and `κ + y` are `p`-th powers together for every `y ∈ GF(Q)`.

Now `GF(Q)* = GF(q)* × μ_ℓ`, because `Q - 1 = (q - 1)·ℓ` with coprime factors. So every
`∗m ∈ GF(Q)*` is `β^j·a` with `a ∈ GF(q)*`, i.e. `a = ∗m'` with `m' < q`. If all candidates below
`q` pass, then all candidates below `Q` pass:

* **`excess_gap_fermat_pow`**: for `f(p) = ℓ^n` the excess is below `q` or at least `q²`.

For `ℓ = 5` this is the `1, 2, 3 or ≥ 16` of `excess_gap_five_pow`; for `ℓ = 17` it says the excess
is at most `15` or at least `256` (`excess_gap_seventeen_pow`), for `ℓ = 257` at most `255` or at
least `65536` (`excess_gap_two_five_seven_pow`), and for `ℓ = 65537` at most `65535` or at least
`2^32` (`excess_gap_six_five_five_three_seven_pow`).
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-- In the finite field `∗(2^(2^k))`: `a^(2^(2^k)) = a` forces `a < ∗(2^(2^k))`. -/
theorem lt_of_pow_two_pow_two_pow_eq {k : ℕ} {a : Nimber.{0}} (ha : a ^ 2 ^ 2 ^ k = a) :
    a < ∗((2 ^ 2 ^ k : ℕ) : Ordinal) := by
  have h := (lt_kappa_two_pow_iff (n := k + 1) (by omega) a).mpr (by
    rw [goodDeg_two_iff (by omega), ← pow_two_pow_eq_self_iff]; simpa using ha)
  rwa [kappa_two_pow (by omega)] at h

/-- Lifting the exponent: `ℓ ∣ Q - 1` gives `ℓ^(j+1) ∣ Q^(ℓ^j) - 1`. -/
theorem pow_succ_dvd_pow_pow_sub_one {ℓ Q : ℕ} (hQ : 1 ≤ Q) (h : ℓ ∣ Q - 1) (j : ℕ) :
    ℓ ^ (j + 1) ∣ Q ^ ℓ ^ j - 1 := by
  have h' : (ℓ : ℤ) ∣ (Q : ℤ) - 1 := by
    have := Int.natCast_dvd_natCast.mpr h
    rwa [Nat.cast_sub hQ, Nat.cast_one] at this
  have := dvd_sub_pow_of_dvd_sub h' j
  rw [one_pow] at this
  have h1 : 1 ≤ Q ^ ℓ ^ j := Nat.one_le_pow _ _ hQ
  exact Int.natCast_dvd_natCast.mp (by push_cast [Nat.cast_sub h1]; exact this)

/-- The `p`-th power test in `GF(2^D)`. -/
noncomputable def chiD (p D : ℕ) (x : Nimber.{0}) : Nimber.{0} := x ^ ((2 ^ D - 1) / p)

theorem chiD_mul {p D : ℕ} (x y : Nimber.{0}) : chiD p D (x * y) = chiD p D x * chiD p D y :=
  mul_pow _ _ _

/-- In `GF(2^D)`, the `p`-th power status below `κ_p` is the test `chiD`, as long as `p` does not
divide `D / deg β`. -/
theorem status_iff_chiD {p D : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpD : p ∣ 2 ^ D - 1)
    {β : Nimber.{0}} (hβ0 : β ≠ 0) (hβlt : β < kappa p) (hβD : β ^ 2 ^ D = β)
    (hpr : ¬ p ∣ D) : (∃ γ < kappa p, γ ^ p = β) ↔ chiD p D β = 1 := by
  have hdvd : deg β ∣ D := (pow_two_pow_eq_self_iff _ _).mp hβD
  have hr : D = deg β * (D / deg β) := (Nat.mul_div_cancel' hdvd).symm
  have hpr' : ¬ p ∣ D / deg β := fun h => hpr (h.trans (Nat.div_dvd_of_dvd hdvd))
  have := notPthPower_iff_pow_test hp hp2 hβ0 hβlt hr hpr' hpD
  rw [chiD]
  constructor
  · intro h; by_contra h'; exact (this.mpr h') h
  · intro h; by_contra h'; exact this.mp h' h

/-- `GF(Q)* = GF(q)* × μ_ℓ`: with `β` a primitive `ℓ`-th root of unity, every `y ∈ GF(Q)*` is
`β^j·a` with `a ∈ GF(q)*` (`q = 2^(2^k)`, `ℓ = q + 1`, `Q = q²`). -/
theorem exists_root_mul_of_fix {k : ℕ} (hk : 1 ≤ k) {β : Nimber.{0}}
    (hβ : IsPrimitiveRoot β (2 ^ 2 ^ k + 1)) {y : Nimber.{0}} (hy0 : y ≠ 0)
    (hyQ : y ^ 2 ^ 2 ^ (k + 1) = y) :
    ∃ j : ℕ, ∃ a : Nimber.{0}, a ≠ 0 ∧ a ^ 2 ^ 2 ^ k = a ∧ y = β ^ j * a := by
  set q := 2 ^ 2 ^ k with hq
  have hq4 : 4 ≤ q := by
    calc 4 = 2 ^ 2 ^ 1 := by norm_num
      _ ≤ q := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
  have hqe : Even q := by
    rw [hq, Nat.even_pow]; exact ⟨even_two, (pow_pos two_pos _).ne'⟩
  have hcop : Nat.Coprime (q + 1) (q - 1) := coprime_add_one_sub_one hqe (by omega)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  have hQ1 : y ^ ((q - 1) * (q + 1)) = 1 := by
    rw [hq, ← two_pow_two_pow_succ_sub_one]; exact pow_two_pow_sub_one_eq_one hy0 hyQ
  set w := y ^ (q + 1) with hw
  have hw0 : w ≠ 0 := pow_ne_zero _ hy0
  have hwq : w ^ (q - 1) = 1 := by rw [hw, ← pow_mul, mul_comm, hQ1]
  set a := w ^ m with ha
  have ha0 : a ≠ 0 := pow_ne_zero _ hw0
  have haq : a ^ (q - 1) = 1 := by rw [ha, ← pow_mul, mul_comm, pow_mul, hwq, one_pow]
  have haq' : a ^ q = a := by
    rw [show q = (q - 1) + 1 by omega, pow_succ, haq, one_mul]
  have haℓ : a ^ (q + 1) = w := by
    rw [ha, ← pow_mul, mul_comm, ← Nat.mod_add_div ((q + 1) * m) (q - 1), hm, pow_add,
      pow_mul, hwq, one_pow, pow_one, mul_one]
  have hz : (y * a⁻¹) ^ (q + 1) = 1 := by
    rw [mul_pow, inv_pow, haℓ, hw, mul_inv_cancel₀ (pow_ne_zero _ hy0)]
  obtain ⟨j, -, hj⟩ := hβ.eq_pow_of_pow_eq_one hz
  refine ⟨j, a, ha0, haq', ?_⟩
  rw [hj, mul_assoc, inv_mul_cancel₀ ha0, mul_one]

section Fermat

variable {p n k : ℕ} (hk : 1 ≤ k) (hℓ : (2 ^ 2 ^ k + 1).Prime) (hp : p.Prime) (hp2 : p ≠ 2)
  (hn : 1 ≤ n) (hf : ordTwo p = (2 ^ 2 ^ k + 1) ^ n)

include hℓ hp hn hf in
/-- `p ∤ Q - 1`: the order of `2` mod `p` is the odd `ℓ^n`, which does not divide `2^(k+1)`. -/
theorem not_dvd_two_pow_two_pow_succ_sub_one : ¬ p ∣ 2 ^ 2 ^ (k + 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  rw [dvd_two_pow_sub_one_iff, hf] at h
  have h2 : 2 ^ 2 ^ k + 1 ∣ 2 ^ (k + 1) := (dvd_pow_self _ (by omega)).trans h
  have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h2)
  have : 2 ≤ 2 ^ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  omega

include hp hf in
theorem dvd_two_pow_fermat : p ∣ 2 ^ (2 ^ (k + 1) * (2 ^ 2 ^ k + 1) ^ n) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [dvd_two_pow_sub_one_iff, hf]; exact dvd_mul_left _ _

include hℓ hp hn hf in
/-- Elements of `GF(Q)*` pass the `p`-th power test. -/
theorem chiD_of_fix {y : Nimber.{0}} (hy0 : y ≠ 0) (hyQ : y ^ 2 ^ 2 ^ (k + 1) = y) :
    chiD p (2 ^ (k + 1) * (2 ^ 2 ^ k + 1) ^ n) y = 1 := by
  set D := 2 ^ (k + 1) * (2 ^ 2 ^ k + 1) ^ n
  have hQD : 2 ^ 2 ^ (k + 1) - 1 ∣ 2 ^ D - 1 := two_pow_sub_one_dvd (dvd_mul_right _ _)
  have hcop : Nat.Coprime (2 ^ 2 ^ (k + 1) - 1) p :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (not_dvd_two_pow_two_pow_succ_sub_one hℓ hp hn hf))
  obtain ⟨c, hc⟩ : 2 ^ 2 ^ (k + 1) - 1 ∣ (2 ^ D - 1) / p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rwa [Nat.mul_div_cancel' (dvd_two_pow_fermat hp hf)]
  rw [chiD, hc, pow_mul, pow_two_pow_sub_one_eq_one hy0 hyQ, one_pow]

include hℓ in
theorem deg_kappa_fermat_pow (hn : 1 ≤ n) :
    deg (kappa ((2 ^ 2 ^ k + 1) ^ n) : Nimber.{0}) = 2 ^ (k + 1) * (2 ^ 2 ^ k + 1) ^ n := by
  have hℓ2 : 2 ^ 2 ^ k + 1 ≠ 2 := by have := Nat.one_lt_two_pow (n := 2 ^ k) (pow_ne_zero _ two_ne_zero); omega
  rw [deg_kappa_odd hℓ hℓ2 hn, alpha_fermat hℓ rfl, Nat.add_sub_cancel, mul_comm]
  congr 1
  exact deg_natCast (j := k + 1) (by omega) (by simp)
    (Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega)))

include hℓ in
theorem kappa_pow_fermat_pow (hn : 1 ≤ n) :
    (kappa ((2 ^ 2 ^ k + 1) ^ n) : Nimber.{0}) ^ (2 ^ 2 ^ k + 1) ^ n =
      ∗((2 ^ 2 ^ k : ℕ) : Ordinal) := by
  have hℓ2 : 2 ^ 2 ^ k + 1 ≠ 2 := by have := Nat.one_lt_two_pow (n := 2 ^ k) (pow_ne_zero _ two_ne_zero); omega
  rw [kappa_pow_self hℓ hℓ2 hn, alpha_fermat hℓ rfl, Nat.add_sub_cancel]

/-- The field `GF(Q)`: `y < ∗Q` iff `y^Q = y`. -/
theorem fix_of_lt_Q {k : ℕ} {y : Nimber.{0}} (hy : y < ∗((2 ^ 2 ^ (k + 1) : ℕ) : Ordinal)) :
    y ^ 2 ^ 2 ^ (k + 1) = y :=
  pow_eq_self_of_isField (isField_two_two_pow (k + 1)) hy

theorem fix_pow_of_fix {Q : ℕ} {y : Nimber.{0}} (h : y ^ Q = y) (m : ℕ) : y ^ Q ^ m = y := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ih, h]

include hℓ hn in
/-- **The root of unity.** There is a primitive `ℓ`-th root of unity `β ∈ GF(Q)` with
`κ^E = β·κ`, `E = Q^(ℓ^(n-1)) = 2^(2^(k+1)·ℓ^(n-1))`. -/
theorem exists_frob_root :
    ∃ β : Nimber.{0}, IsPrimitiveRoot β (2 ^ 2 ^ k + 1) ∧ β ^ 2 ^ 2 ^ (k + 1) = β ∧
      (kappa ((2 ^ 2 ^ k + 1) ^ n) : Nimber.{0}) ^ 2 ^ (2 ^ (k + 1) * (2 ^ 2 ^ k + 1) ^ (n - 1)) =
        β * kappa ((2 ^ 2 ^ k + 1) ^ n) := by
  set ℓ := 2 ^ 2 ^ k + 1 with hℓdef
  set q := 2 ^ 2 ^ k with hqdef
  set Q := 2 ^ 2 ^ (k + 1) with hQdef
  set κ : Nimber.{0} := kappa (ℓ ^ n) with hκ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have hℓQ : ℓ ∣ Q - 1 := by
    rw [hQdef, two_pow_two_pow_succ_sub_one]; exact dvd_mul_left _ _
  obtain ⟨u, hu⟩ := pow_succ_dvd_pow_pow_sub_one hQ1 hℓQ (n - 1)
  rw [show n - 1 + 1 = n by omega] at hu
  have hE1 : 1 ≤ Q ^ ℓ ^ (n - 1) := Nat.one_le_pow _ _ hQ1
  have hE : Q ^ ℓ ^ (n - 1) = 1 + ℓ ^ n * u := by omega
  have hE2 : (2 : ℕ) ^ (2 ^ (k + 1) * ℓ ^ (n - 1)) = Q ^ ℓ ^ (n - 1) := by rw [pow_mul]
  set α : Nimber.{0} := ∗((q : ℕ) : Ordinal) with hα
  have hαQ : α ^ Q = α := fix_of_lt_Q (by
    rw [hα, OrderIso.lt_iff_lt]; exact_mod_cast
      Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  set β := α ^ u with hβ
  have hβQ : β ^ Q = β := by rw [hβ, ← pow_mul, mul_comm, pow_mul, hαQ]
  have hκE : κ ^ Q ^ ℓ ^ (n - 1) = β * κ := by
    rw [hE, pow_add, pow_one, pow_mul, hκ, kappa_pow_fermat_pow hℓ hn, mul_comm]
  have hℓ2 : ℓ ≠ 2 := by have := Nat.one_lt_two_pow (n := 2 ^ k) (pow_ne_zero _ two_ne_zero); omega
  have hκ0 : κ ≠ 0 := by
    have := omega_le_kappa_odd hℓ hℓ2 (show n ≠ 0 by omega)
    intro h; have h' : (kappa (ℓ ^ n) : Nimber.{0}) = 0 := h
    rw [h'] at this; exact absurd this (by simp)
  refine ⟨β, ?_, hβQ, by rw [hE2, hκE]⟩
  -- `β^ℓ = 1`: iterate `τ`
  have hβE : ∀ j : ℕ, (β ^ j) ^ Q ^ ℓ ^ (n - 1) = β ^ j := fun j =>
    fix_pow_of_fix (y := β ^ j) (by rw [← pow_mul, mul_comm, pow_mul, hβQ]) _
  have hiter : ∀ j, κ ^ (Q ^ ℓ ^ (n - 1)) ^ j = β ^ j * κ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_mul, ih, mul_pow, hκE, hβE]
      ring
  have hκD : κ ^ Q ^ ℓ ^ n = κ := by
    have h := (pow_two_pow_eq_self_iff (2 ^ (k + 1) * ℓ ^ n) κ).mpr
      (by rw [hκ, deg_kappa_fermat_pow hℓ hn])
    rwa [pow_mul] at h
  have hβℓ : β ^ ℓ = 1 := by
    have h := hiter ℓ
    rw [← pow_mul, ← pow_succ, show n - 1 + 1 = n by omega, hκD] at h
    have h2 : (β ^ ℓ - 1) * κ = 0 := by rw [sub_mul, ← h]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hκ0)
  have hβ1 : β ≠ 1 := by
    intro h1
    rw [h1, one_mul, ← hE2] at hκE
    have hd := (pow_two_pow_eq_self_iff _ _).mp hκE
    rw [hκ, deg_kappa_fermat_pow hℓ hn] at hd
    have hd' := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
    have := (Nat.pow_dvd_pow_iff_le_right hℓ.one_lt).mp hd'
    omega
  rw [← orderOf_eq_prime hβℓ hβ1]
  exact IsPrimitiveRoot.orderOf β

include hℓ hp hn hf in
/-- **The orbit relation.** `κ + β·y` and `κ + y` pass the `p`-th power test together, for
`y ∈ GF(Q)`. -/
theorem chiD_root_mul_iff {β y : Nimber.{0}} (hβ : IsPrimitiveRoot β (2 ^ 2 ^ k + 1))
    (hβQ : β ^ 2 ^ 2 ^ (k + 1) = β)
    (hκE : (kappa ((2 ^ 2 ^ k + 1) ^ n) : Nimber.{0}) ^ 2 ^ (2 ^ (k + 1) * (2 ^ 2 ^ k + 1) ^ (n - 1)) =
        β * kappa ((2 ^ 2 ^ k + 1) ^ n))
    (hyQ : y ^ 2 ^ 2 ^ (k + 1) = y) (j : ℕ) :
    chiD p (2 ^ (k + 1) * (2 ^ 2 ^ k + 1) ^ n) (kappa ((2 ^ 2 ^ k + 1) ^ n) + β ^ j * y) = 1 ↔
      chiD p (2 ^ (k + 1) * (2 ^ 2 ^ k + 1) ^ n) (kappa ((2 ^ 2 ^ k + 1) ^ n) + y) = 1 := by
  set κ : Nimber.{0} := kappa ((2 ^ 2 ^ k + 1) ^ n)
  set D := 2 ^ (k + 1) * (2 ^ 2 ^ k + 1) ^ n
  set m := 2 ^ (k + 1) * (2 ^ 2 ^ k + 1) ^ (n - 1)
  have hβ0 : β ≠ 0 := hβ.ne_zero (Nat.succ_ne_zero _)
  have hfixE : ∀ x : Nimber.{0}, x ^ 2 ^ 2 ^ (k + 1) = x → x ^ 2 ^ m = x := by
    intro x hx
    rw [pow_mul]; exact fix_pow_of_fix hx _
  have hstep : ∀ x : Nimber.{0}, x ^ 2 ^ 2 ^ (k + 1) = x →
      (chiD p D (κ + β * x) = 1 ↔ chiD p D (κ + x) = 1) := by
    intro x hx
    have hβx : (β * x) ^ 2 ^ 2 ^ (k + 1) = β * x := by rw [mul_pow, hβQ, hx]
    have hsplit : (κ + β * x) ^ 2 ^ m = β * (κ + x) := by
      rw [pow_two_pow_add, hκE, hfixE _ hβx, mul_add]
    have hrel : chiD p D (κ + β * x) ^ 2 ^ m = chiD p D (κ + x) := by
      have hc : chiD p D (κ + β * x) ^ 2 ^ m = chiD p D ((κ + β * x) ^ 2 ^ m) := by
        simp only [chiD]; rw [← pow_mul, ← pow_mul, mul_comm (2 ^ m)]
      rw [hc, hsplit, chiD_mul, chiD_of_fix hℓ hp hn hf hβ0 hβQ, one_mul]
    exact eq_one_iff_of_pow_two_pow hrel
  induction j with
  | zero => simp
  | succ j ih =>
    have hβj : (β ^ j) ^ 2 ^ 2 ^ (k + 1) = β ^ j := by rw [← pow_mul, mul_comm, pow_mul, hβQ]
    have hfix : (β ^ j * y) ^ 2 ^ 2 ^ (k + 1) = β ^ j * y := by rw [mul_pow, hβj, hyQ]
    rw [pow_succ', mul_assoc, hstep _ hfix]; exact ih

end Fermat

/-- **Gap for `f(p) = ℓ^n`, `ℓ = 2^(2^k) + 1` a Fermat prime (`k ≥ 1`).** The excess is below
`2^(2^k)` or at least `2^(2^(k+1))`. -/
theorem excess_gap_fermat_pow {p e n k : ℕ} (hk : 1 ≤ k) (hℓ : (2 ^ 2 ^ k + 1).Prime)
    (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) (hf : ordTwo p = (2 ^ 2 ^ k + 1) ^ n)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e < 2 ^ 2 ^ k ∨ 2 ^ 2 ^ (k + 1) ≤ e := by
  have : Fact p.Prime := ⟨hp⟩
  set ℓ := 2 ^ 2 ^ k + 1 with hℓdef
  set D := 2 ^ (k + 1) * ℓ ^ n with hD
  have hℓ2 : ℓ ≠ 2 := by
    have := Nat.one_lt_two_pow (n := 2 ^ k) (pow_ne_zero _ two_ne_zero); omega
  have hpD : p ∣ 2 ^ D - 1 := dvd_two_pow_fermat hp hf
  have hpnD : ¬ p ∣ D := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h2 | hl
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
    · have hpl := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow hl)
      apply not_dvd_two_pow_two_pow_succ_sub_one hℓ hp hn hf
      rw [two_pow_two_pow_succ_sub_one, hpl]; exact dvd_mul_left _ _
  have hQ : kappaSet degKappaH (ℓ ^ n) = [ℓ ^ n] :=
    kappaSet_prime_pow _ (hℓ.isPrimePow.pow (by omega))
  have hodd : ℓ ^ n % 2 = 1 := Nat.odd_iff.mp (Odd.pow (hℓ.odd_of_ne_two hℓ2))
  have hcand : ∀ m : ℕ, cand p m = kappa (ℓ ^ n) + ∗((m : ℕ) : Ordinal) := by
    intro m
    simp [cand, hf, hQ, oddSum, headFin, hodd]
  have hfixκ : (kappa (ℓ ^ n) : Nimber.{0}) ^ 2 ^ D = kappa (ℓ ^ n) :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_kappa_fermat_pow hℓ hn])
  -- the status of a candidate below `Q` is `chiD` of `κ + ∗m`
  have hstat : ∀ m : ℕ, m < 2 ^ 2 ^ (k + 1) →
      ((∃ γ < kappa p, γ ^ p = cand p m) ↔ chiD p D (kappa (ℓ ^ n) + ∗((m : ℕ) : Ordinal)) = 1) := by
    intro m hm
    have hyQ : (∗((m : ℕ) : Ordinal) : Nimber.{0}) ^ 2 ^ 2 ^ (k + 1) = ∗((m : ℕ) : Ordinal) :=
      fix_of_lt_Q (by rw [OrderIso.lt_iff_lt]; exact_mod_cast hm)
    have hD' : (∗((m : ℕ) : Ordinal) : Nimber.{0}) ^ 2 ^ D = ∗((m : ℕ) : Ordinal) := by
      rw [hD, pow_mul]; exact fix_pow_of_fix hyQ _
    have := status_iff_chiD hp hp2 hpD (cand_ne_zero hp hp2 m) (cand_lt_kappa hp hp2 m)
      (by rw [hcand, pow_two_pow_add, hfixκ, hD']) hpnD
    rw [hcand] at this ⊢; exact this
  have hpow : ∀ m : ℕ, m < e → ∃ γ < kappa p, γ ^ p = cand p m := by
    intro m hm
    by_contra hn'
    have := (isPthPower_cand_iff hp hp2 he (k := m) hm.le).mp hn'
    omega
  have he' : ¬ ∃ γ < kappa p, γ ^ p = cand p e :=
    (isPthPower_cand_iff hp hp2 he (k := e) le_rfl).mpr rfl
  by_contra hcon
  push Not at hcon
  obtain ⟨hlo, hhi⟩ := hcon
  obtain ⟨β, hβ, hβQ, hκE⟩ := exists_frob_root hℓ hn
  have hy0 : (∗((e : ℕ) : Ordinal) : Nimber.{0}) ≠ 0 := by
    intro h
    have := congrArg Nimber.val h
    simp at this
    have := Nat.one_le_two_pow (n := 2 ^ k)
    omega
  have hyQ : (∗((e : ℕ) : Ordinal) : Nimber.{0}) ^ 2 ^ 2 ^ (k + 1) = ∗((e : ℕ) : Ordinal) :=
    fix_of_lt_Q (by rw [OrderIso.lt_iff_lt]; exact_mod_cast hhi)
  obtain ⟨j, a, ha0, haq, hya⟩ := exists_root_mul_of_fix hk hβ hy0 hyQ
  have halt := lt_of_pow_two_pow_two_pow_eq haq
  have hv : a.val < (2 ^ 2 ^ k : ℕ) := by
    have := (OrderIso.lt_iff_lt Nimber.val).mpr halt
    simpa using this
  obtain ⟨m', hm'⟩ := Ordinal.lt_omega0.mp (hv.trans (natCast_lt_omega0 _))
  have hm'q : m' < 2 ^ 2 ^ k := by rw [hm'] at hv; exact_mod_cast hv
  have ha' : a = ∗((m' : ℕ) : Ordinal) := by rw [← hm']; simp
  have haQ : a ^ 2 ^ 2 ^ (k + 1) = a := by
    rw [pow_succ, pow_mul, pow_two (2 ^ 2 ^ k), pow_mul, haq, haq]
  have hQq : 2 ^ 2 ^ k < 2 ^ 2 ^ (k + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  apply he'
  rw [hstat e hhi, hya, chiD_root_mul_iff hℓ hp hn hf hβ hβQ hκE haQ j, ha',
    ← hstat m' (hm'q.trans hQq)]
  exact hpow m' (by omega)

/-- **`f(p) = 17^n`:** the excess is at most `15` or at least `256`. -/
theorem excess_gap_seventeen_pow {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hf : ordTwo p = 17 ^ n) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e ≤ 15 ∨ 256 ≤ e := by
  have h := excess_gap_fermat_pow (k := 2) (by norm_num) (by norm_num) hp hp2 hn (by simpa using hf) he
  norm_num at h
  omega

/-- **`f(p) = 257^n`:** the excess is at most `255` or at least `65536`. -/
theorem excess_gap_two_five_seven_pow {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hf : ordTwo p = 257 ^ n) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e ≤ 255 ∨ 65536 ≤ e := by
  have h := excess_gap_fermat_pow (k := 3) (by norm_num) (by norm_num) hp hp2 hn (by simpa using hf) he
  norm_num at h
  omega

/-- **`f(p) = 65537^n`:** the excess is at most `65535` or at least `2^32`. -/
theorem excess_gap_six_five_five_three_seven_pow {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 1 ≤ n) (hf : ordTwo p = 65537 ^ n) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e ≤ 65535 ∨ 2 ^ 32 ≤ e := by
  have h := excess_gap_fermat_pow (k := 4) (by norm_num) (by norm_num) hp hp2 hn (by simpa using hf) he
  norm_num at h
  omega

end TransfiniteNim
