import TransfiniteNim.Kappa
import TransfiniteNim.KappaSet
import TransfiniteNim.Degree
import TransfiniteNim.Excess
import TransfiniteNim.KappaDegree
import TransfiniteNim.FiniteNimber
import TransfiniteNim.FermatSquare
import TransfiniteNim.AlphaDegree
import TransfiniteNim.KummerRoot
import TransfiniteNim.KappaField
import TransfiniteNim.Kornblum.NimberSplit

/-!
# Skeleton of Lenstra, "On the algebraic closure of two" (Indag. Math. 39, 1977, 389–396)

Numbering follows the paper (`L1977 (2.1)` = Theorem (2.1)). Everything in this file is now
proved: the last `sorry`, Lemma (3.4), is discharged by `lemma_3_4_proof`, which rests on
Kornblum's theorem for `F_q[X]` (formalized in `Kornblum/`). `scripts/SkeletonAxioms.lean` checks
that no theorem here depends on `sorryAx`.

The second paper, Lenstra, "Nim multiplication" (IHES/M/78/211, 1978), §4 eq. (4.1), is the
source for the finite fields `2^(2^n)` used in `isField_kappa`/`kappa_two_pow_sq`.

The modules `Basic`, `PthPower`, `Degree`, `Kappa`, `KappaSet`, `Excess` do not import this file.

Conventions: Lenstra's `d(α)` (degree of the minimal polynomial of `α` over `2 = {0, 1}`) is
our `deg α` (least `m ≥ 1` with `α^(2^m) = α`). The two agree for algebraic `α`. For
transcendental `α`, `deg α = 0`. The paper's ordinal-arithmetic brackets `[ ]` are written with
`∗` / `Nimber.val`.
-/

open Nimber Ordinal

namespace TransfiniteNim.Lenstra

/-! ## Definitions -/

/-- `[ω^(ω^ω)]`: Conway's algebraic closure of `2` inside the nimbers. -/
noncomputable def closure : Nimber.{0} := ∗(ω ^ ω ^ ω)

/-- `L1977` after (1.7): `α_p` is the smallest ordinal `< κ_p` which cannot be written as
`β^p` with `β < κ_p`. -/
noncomputable def alpha (p : ℕ) : Nimber.{0} :=
  sInf {a | a < kappa p ∧ ∀ b < kappa p, b ^ p ≠ a}

/-- `L1977` §2: `κ_h = min {α : d(α) is divisible by h}` (minimum over algebraic `α`). -/
noncomputable def kappaH (h : ℕ) : Nimber.{0} := sInf {a | deg a ≠ 0 ∧ h ∣ deg a}

/-- The degree oracle that makes our `kappaSet` *be* Lenstra's `Q(h)`. -/
noncomputable def degKappaH (g : ℕ) : ℕ := deg (kappaH g)

/-! ## §1: The field `[ω^(ω^ω)]` (proved in `KappaField`) -/

/-- Conway: the elements of `[ω^(ω^ω)]` are exactly the algebraic nimbers. **Proved** in
`KappaField` from (1.8). -/
theorem deg_ne_zero_iff_lt_closure (a : Nimber) : deg a ≠ 0 ↔ a < closure :=
  TransfiniteNim.deg_ne_zero_iff_lt a

/-- Conway (ONAG ch. 6): `∗(2^(2^n))` is a field. This is CombinatorialGames'
`proof_wanted IsField.two_two_pow`. **Proved** in `FiniteNimber` (least root-free polynomial over a
finite field is quadratic). -/
theorem isField_two_two_pow (n : ℕ) : IsField (∗((2 ^ 2 ^ n : ℕ) : Ordinal.{0})) :=
  TransfiniteNim.isField_two_two_pow n

/-- `L1977` p. 391, odd case: `κ_{p^n}` (`p` odd) is a field. **Proved** in `KappaField`. -/
theorem isField_kappa_odd {p n : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) (hn : n ≠ 0) :
    IsField (kappa (p ^ n) : Nimber.{0}) :=
  isField_kappa_of_prime_pow hp hn

/-- `L1977` p. 391: the subfields of `[ω^(ω^ω)]` that are beginning segments are exactly the
`κ_q`. (For `q = 2^n` this is `IsField (∗(2^(2^(n-1))))`, a `proof_wanted` in
CombinatorialGames; see also `L1978` §4, eq. (4.1).) **Proved** from `isField_two_two_pow` and
`isField_kappa_odd`. -/
theorem isField_kappa {q : ℕ} (hq : IsPrimePow q) : IsField (kappa q : Nimber.{0}) := by
  obtain ⟨p, n, hp, hn, rfl⟩ := hq
  have hp : p.Prime := Nat.prime_iff.mpr hp
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [kappa_two_pow hn.ne']; exact isField_two_two_pow (n - 1)
  · exact isField_kappa_odd hp hp2 hn.ne'

/-- **Proved** (ordinal arithmetic, `Kappa.kappa_lt_omega_opow_omega_opow_omega`). -/
theorem kappa_lt_closure {q : ℕ} (hq : IsPrimePow q) : kappa q < closure :=
  kappa_lt_omega_opow_omega_opow_omega hq

/-- `L1977` after (1.3): `κ_q < κ_q'` iff `p < p'`, or `p = p'` and `n < n'`. Only the
direction we need is stated. **Proved** (ordinal arithmetic,
`Kappa.kappa_lt_kappa_of_prime_lt`). -/
theorem kappa_lt_kappa_of_lt {ℓ p n : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) (hn : n ≠ 0)
    (hlt : ℓ < p) : kappa (ℓ ^ n) < kappa p :=
  kappa_lt_kappa_of_prime_lt hℓ hp hn hlt

/-- `L1977 (1.5)`: the Artin–Schreier equation for `κ_{2^n}`. **Proved** (`FermatSquare`):
`F² = F + ∗(2^(2^m - 1))` for `F = ∗(2^(2^m))`, and `∗(2^(2^m - 1)) = ∏_{i<m} F_i`. -/
theorem kappa_two_pow_sq {n : ℕ} (hn : 1 ≤ n) :
    kappa (2 ^ n) ^ 2 = kappa (2 ^ n) + ∏ i ∈ Finset.Ico 1 n, kappa (2 ^ i) := by
  have hk : ∀ i, 1 ≤ i → kappa (2 ^ i) = fermat (i - 1) := fun i hi =>
    kappa_two_pow (by omega)
  have hprod : ∏ i ∈ Finset.Ico 1 n, kappa (2 ^ i) = fermatHalf (n - 1) := by
    rw [Finset.prod_Ico_eq_prod_range, ← prod_fermat]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hk (1 + k) (by omega)]; congr 1; omega
  rw [hprod, hk n hn]
  exact fermat_sq (n - 1)

/-- `L1977 (1.8)`: for `q = p^n`, `κ_q = {α algebraic : every prime dividing d(α) is ≤ p, and
`q ∤ d(α)`}`. (In the scan `≤` looks like `<`; `≤` is confirmed against the paper.) **Proved** in
`KappaField` (`lt_kappa_iff_goodDeg`) by one induction over prime powers in `κ` order, which proves
the field property along the way. -/
theorem lt_kappa_iff {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {a : Nimber.{0}} (ha : deg a ≠ 0) :
    a < kappa (p ^ n) ↔ (∀ ℓ, ℓ.Prime → ℓ ∣ deg a → ℓ ≤ p) ∧ ¬ p ^ n ∣ deg a := by
  rw [lt_kappa_iff_goodDeg hp hn, GoodDeg]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

/-- `(1.8)` for `n = 1`, with `deg a ≠ 0` from `a < κ_p`. -/
theorem lt_kappa_prime_iff {p : ℕ} (hp : p.Prime) {a : Nimber.{0}} (ha : deg a ≠ 0) :
    a < kappa p ↔ (∀ ℓ, ℓ.Prime → ℓ ∣ deg a → ℓ ≤ p) ∧ ¬ p ∣ deg a := by
  simpa using lt_kappa_iff hp one_ne_zero ha

theorem deg_ne_zero_of_lt_kappa {p : ℕ} (hp : p.Prime) {a : Nimber.{0}} (ha : a < kappa p) :
    deg a ≠ 0 :=
  (deg_ne_zero_iff_lt_closure _).mpr (ha.trans (kappa_lt_closure hp.isPrimePow))

/-- `L1977 (3.6)`: inside `κ_p`, being a `p`-th power can be tested in the field `2(β)`.
**Proved** from (1.8) and `deg_ne_zero_iff_lt_closure`, using that `Nimber` is algebraically
closed. (←): any `p`-th root `γ` of `β` has `γ^(q-1) = β^((q-1)/p) = 1` (`q = 2^d(β)`), so
`d(γ) ∣ d(β)` and (1.8) puts `γ` below `κ_p`. (→): `ζ = γ^(q-1)` is a `p`-th root of unity with
`γ^(q^j) = γ ζ^j`; if `ζ ≠ 1` then `p ∣ d(γ)`, contradicting (1.8). -/
theorem isPthPower_iff {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) {β : Nimber.{0}} (hβ : β < kappa p)
    (hβ0 : β ≠ 0) (hpd : p ∣ 2 ^ deg β - 1) :
    (∃ γ < kappa p, γ ^ p = β) ↔ β ^ ((2 ^ deg β - 1) / p) = 1 := by
  set d := deg β with hd
  set q := 2 ^ d with hq
  have hd0 : d ≠ 0 := deg_ne_zero_of_lt_kappa hp hβ
  have hβq : β ^ q = β := (pow_two_pow_eq_self_iff _ _).mpr dvd_rfl
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  obtain ⟨hβl, hβp⟩ := (lt_kappa_prime_iff hp hd0).mp hβ
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have hγ0 : γ ≠ 0 := by rintro rfl; exact hβ0 (zero_pow hp.ne_zero)
    set D := deg γ with hD
    have hD0 : D ≠ 0 := deg_ne_zero_of_lt_kappa hp hγ
    have hpD : ¬ p ∣ D := ((lt_kappa_prime_iff hp hD0).mp hγ).2
    -- `d ∣ D`
    have hdD : d ∣ D := by
      rw [hd, ← pow_two_pow_eq_self_iff, ← pow_mul, mul_comm, pow_mul,
        (pow_two_pow_eq_self_iff _ _).mpr dvd_rfl]
    obtain ⟨j, hj⟩ := hdD
    -- `ζ = γ^(q-1)` is a `p`-th root of unity with `ζ^q = ζ`
    set ζ := γ ^ (q - 1) with hζ
    have hγq : γ ^ q = γ * ζ := by rw [hζ, ← pow_succ', Nat.sub_add_cancel hq1]
    have hζp : ζ ^ p = 1 := by
      have h1 : (γ ^ p) ^ (q - 1) = 1 := pow_two_pow_sub_one_eq_one (pow_ne_zero _ hγ0) hβq
      rw [hζ, ← pow_mul, mul_comm, pow_mul, h1]
    have hζq : ζ ^ q = ζ := by
      obtain ⟨s, hs⟩ := hpd
      rw [← Nat.sub_add_cancel hq1, pow_succ, hs, pow_mul, hζp, one_pow, one_mul]
    -- `γ^(q^i) = γ ζ^i`
    have hiter : ∀ i : ℕ, γ ^ q ^ i = γ * ζ ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, pow_mul, ih, mul_pow, hγq, ← pow_mul, mul_comm i q, pow_mul, hζq,
          mul_assoc, ← pow_succ']
    have hζj : ζ ^ j = 1 := by
      have h := hiter j
      rw [hq, ← pow_mul, ← hj, (pow_two_pow_eq_self_iff _ _).mpr dvd_rfl] at h
      exact (mul_eq_left₀ hγ0).mp h.symm
    have hζ1 : ζ = 1 := by
      have := Fact.mk hp
      by_contra hne
      have hord : orderOf ζ = p := orderOf_eq_prime hζp hne
      have : p ∣ j := hord ▸ orderOf_dvd_of_pow_eq_one hζj
      exact hpD (hj ▸ dvd_mul_of_dvd_right this d)
    rw [← pow_mul, Nat.mul_div_cancel' hpd, ← hζ, hζ1]
  · intro h
    obtain ⟨γ, hγp⟩ := IsAlgClosed.exists_pow_nat_eq β hp.pos
    have hγ0 : γ ≠ 0 := by rintro rfl; exact hβ0 (by rw [← hγp, zero_pow hp.ne_zero])
    have hγq1 : γ ^ (q - 1) = 1 := by
      rw [← Nat.mul_div_cancel' hpd, pow_mul, hγp, h]
    have hγq : γ ^ q = γ := by
      rw [← Nat.sub_add_cancel hq1, pow_succ, hγq1, one_mul]
    have hDd : deg γ ∣ d := (pow_two_pow_eq_self_iff _ _).mp hγq
    have hD0 : deg γ ≠ 0 := by rintro h0; rw [h0, zero_dvd_iff] at hDd; exact hd0 hDd
    refine ⟨γ, (lt_kappa_prime_iff hp hD0).mpr ⟨fun ℓ hℓ hℓD => hβl ℓ hℓ (hℓD.trans hDd),
      fun hpD => hβp (hpD.trans hDd)⟩, hγp⟩

/-- **`exists_non_pthPower` — proved from (1.8) and (3.6).** Let `f = f(p)` and `g` a primitive
`(2^f - 1)`-th root of unity (`Nimber` is algebraically closed, `2^f - 1` is odd). Then
`d(g) = f`, every prime factor of `f ∣ p - 1` is `< p`, so `g < κ_p` by (1.8); and
`g^((2^f - 1)/p) ≠ 1`, so `g` fails the (3.6) test. -/
theorem exists_non_pthPower {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ a < (kappa p : Nimber.{0}), ∀ b < kappa p, b ^ p ≠ a := by
  have : Fact p.Prime := ⟨hp⟩
  set f := ordTwo p with hfdef
  have hf0 : 0 < f := ordTwo_pos hp2
  set N := 2 ^ f - 1 with hNdef
  have hN1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
  have hNodd : ¬ 2 ∣ N := by
    have : 2 ∣ 2 ^ f := dvd_pow_self 2 hf0.ne'
    omega
  have : NeZero ((N : ℕ) : Nimber.{0}) :=
    ⟨fun h => hNodd ((CharP.cast_eq_zero_iff Nimber.{0} 2 N).mp h)⟩
  obtain ⟨g, hg⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Nimber.{0} N
  have hpN : p ∣ N := (dvd_two_pow_sub_one_iff f).mpr dvd_rfl
  have hN0 : N ≠ 0 := by rintro h; rw [h] at hpN; exact hNodd (h ▸ dvd_zero 2)
  have hg0 : g ≠ 0 := hg.ne_zero hN0
  -- `g^(2^m) = g ↔ f ∣ m`
  have hiff : ∀ m, g ^ 2 ^ m = g ↔ f ∣ m := by
    intro m
    have h1 : g ^ 2 ^ m = g ↔ g ^ (2 ^ m - 1) = 1 := by
      constructor
      · intro h
        have : g ^ (2 ^ m - 1) * g = 1 * g := by
          rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, h, one_mul]
        exact mul_right_cancel₀ hg0 this
      · intro h
        rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := m)), pow_succ, h, one_mul]
    rw [h1, hg.pow_eq_one_iff_dvd, hNdef, Nat.pow_sub_one_dvd_pow_sub_one_iff (by norm_num)]
  have hdeg : deg g = f := by
    apply Nat.dvd_antisymm
    · exact (pow_two_pow_eq_self_iff _ _).mp ((hiff f).mpr dvd_rfl)
    · exact (hiff _).mp ((pow_two_pow_eq_self_iff _ _).mpr dvd_rfl)
  -- `g < κ_p`
  have hfp : f ∣ p - 1 := ordTwo_dvd_sub_one hp2
  have hflt : f < p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hfp; omega
  have hgκ : g < kappa p := by
    refine (lt_kappa_prime_iff hp (by rw [hdeg]; exact hf0.ne')).mpr ⟨?_, ?_⟩
    · intro ℓ _ hℓ
      rw [hdeg] at hℓ
      exact (Nat.le_of_dvd hf0 hℓ).trans hflt.le
    · rw [hdeg]; intro h; exact absurd (Nat.le_of_dvd hf0 h) (by omega)
  refine ⟨g, hgκ, fun b hb hbg => ?_⟩
  have hpd : p ∣ 2 ^ deg g - 1 := by rw [hdeg]; exact hpN
  have h1 := (isPthPower_iff hp hp2 hgκ hg0 hpd).mp ⟨b, hb, hbg⟩
  rw [hdeg, hg.pow_eq_one_iff_dvd] at h1
  have hpos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpN) hp.pos
  have := Nat.le_of_dvd hpos h1
  have : N / p < N := Nat.div_lt_self (by omega) hp.one_lt
  omega

/-- `α_p` is a non-`p`-th power below `κ_p` (from the definition and `exists_non_pthPower`). -/
theorem alpha_spec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    alpha p < kappa p ∧ ∀ b < kappa p, b ^ p ≠ alpha p := by
  obtain ⟨a, ha, hna⟩ := exists_non_pthPower hp hp2
  unfold alpha
  exact csInf_mem (s := {a | a < kappa p ∧ ∀ b < kappa p, b ^ p ≠ a}) ⟨a, ha, hna⟩

/-- `α_p ≠ 0`, since `0 = 0^p`. -/
theorem alpha_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : alpha p ≠ 0 := by
  intro h0
  obtain ⟨hlt, hnot⟩ := alpha_spec hp hp2
  rw [h0] at hlt hnot
  exact hnot 0 hlt (zero_pow hp.ne_zero)

/-- `p ∣ 2^(d(α_p)) - 1`, i.e. `f(p) ∣ d(α_p)`. Otherwise `p` is coprime to the order of `α_p`,
so `α_p` is the `p`-th power of one of its own powers, which lies below `κ_p` because `κ_p` is a
field. That contradicts the definition of `α_p`. -/
theorem dvd_two_pow_deg_alpha_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ 2 ^ deg (alpha p) - 1 := by
  obtain ⟨hlt, hnot⟩ := alpha_spec hp hp2
  by_contra hpd
  have h1 : alpha p ^ (2 ^ deg (alpha p) - 1) = 1 :=
    pow_two_pow_sub_one_eq_one (alpha_ne_zero hp hp2) ((pow_two_pow_eq_self_iff _ _).mpr dvd_rfl)
  obtain ⟨k, hk⟩ :=
    exists_pow_pow_eq_of_pow_eq_one h1 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
  exact hnot _ ((isField_kappa hp.isPrimePow).toIsRing.pow_lt hlt) hk

/-! ### The Kummer equations (1.6) and (1.7)

Both follow from CombinatorialGames' simplest-extension theorem via `KummerRoot.pow_eq_of_least`:
over the field `κ = κ_{p^N}`, the least polynomial without roots is `X^p + a`. Polynomials of
degree `< p` have roots below `κ` by (1.8) and a Frobenius-orbit count
(`exists_root_lt_of_natDegree_lt`); `X^p + c` for `c < a` too; and `X^p + a` has none. -/

theorem lt_kappa_pow_iff_goodDeg {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (a : Nimber.{0})
    (ha : deg a ≠ 0) : a < kappa (p ^ N) ↔ GoodDeg p N (deg a) := by
  rw [lt_kappa_iff hp hN ha, GoodDeg]
  exact ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩

theorem deg_ne_zero_of_lt_kappa_pow {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) {a : Nimber.{0}}
    (ha : a < kappa (p ^ N)) : deg a ≠ 0 :=
  (deg_ne_zero_iff_lt_closure _).mpr (ha.trans (kappa_lt_closure (hp.isPrimePow.pow hN)))

theorem exists_root_lt_kappa {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (q : Polynomial Nimber.{0})
    (hq0 : 0 < q.natDegree) (hqp : q.natDegree < p) (hc : ∀ k, q.coeff k < kappa (p ^ N)) :
    ∃ r < kappa (p ^ N), q.IsRoot r :=
  exists_root_lt_of_natDegree_lt hp hN (lt_kappa_pow_iff_goodDeg hp hN)
    (fun _ ha => deg_ne_zero_of_lt_kappa_pow hp hN ha) hq0 hqp hc

/-- **`L1977 (1.7)`: `κ_p^p = α_p`** (`p` odd). **Proved** from (1.8), the field property and
the definition of `α_p`: `X^p + α_p` is the least polynomial without roots below `κ_p`. -/
theorem kappa_prime_pow_self {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (kappa p : Nimber.{0}) ^ p = alpha p := by
  obtain ⟨hlt, hnot⟩ := alpha_spec hp hp2
  refine pow_eq_of_least hp.ne_zero (isField_kappa hp.isPrimePow) hlt hnot ?_ ?_
  · intro c hc
    by_contra h
    simp only [not_exists, not_and] at h
    have hmem : c ∈ {a | a < kappa p ∧ ∀ b < kappa p, b ^ p ≠ a} := ⟨hc.trans hlt, h⟩
    exact absurd (csInf_le' hmem) (not_le.mpr hc)
  · intro q hq0 hqp hc
    have := exists_root_lt_kappa hp one_ne_zero q hq0 hqp (by simpa using hc)
    simpa using this

theorem kappa_prime_pow_lt_succ {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    (kappa (p ^ n) : Nimber.{0}) < kappa (p ^ (n + 1)) := by
  rw [kappa_odd_prime_pow hp hp2 (by omega), kappa_odd_prime_pow hp hp2 (by omega),
    OrderIso.lt_iff_lt, opow_lt_opow_iff_right one_lt_omega0]
  have h : ((p ^ (n - 1) : ℕ) : Ordinal.{0}) < ((p ^ (n + 1 - 1) : ℕ) : Ordinal.{0}) := by
    exact_mod_cast Nat.pow_lt_pow_right hp.one_lt (by omega)
  exact mul_lt_mul_of_pos_left h (pow_pos omega0_pos _)

theorem GoodDeg.prime_mul {p n d : ℕ} (hp : p.Prime) (hd : GoodDeg p n d) :
    GoodDeg p (n + 1) (p * d) := by
  refine ⟨mul_ne_zero hp.ne_zero hd.1, fun ℓ hℓ h => ?_, fun h => ?_⟩
  · rcases hℓ.dvd_mul.mp h with h | h
    · exact Nat.le_of_dvd hp.pos h
    · exact hd.2.1 ℓ hℓ h
  · rw [pow_succ'] at h
    exact hd.2.2 (Nat.dvd_of_mul_dvd_mul_left hp.pos h)

/-- `(1.6)` at level `n`, given `κ_{p^n}^(p^n) = α_p`. -/
theorem kappa_pow_prime_of {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hS : (kappa (p ^ n) : Nimber.{0}) ^ (p ^ n) = alpha p) :
    (kappa (p ^ (n + 1)) : Nimber.{0}) ^ p = kappa (p ^ n) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := by omega
  have hlt := kappa_prime_pow_lt_succ hp hp2 hn
  refine pow_eq_of_least hp.ne_zero (isField_kappa (hp.isPrimePow.pow (Nat.succ_ne_zero n))) hlt
    ?_ ?_ ?_
  · -- no root: a `p`-th root of `κ_{p^n}` has degree divisible by `p^(n+1)`
    intro r hr hrp
    obtain ⟨hαlt, hαnot⟩ := alpha_spec hp hp2
    have hα0 := alpha_ne_zero hp hp2
    have hpd := dvd_two_pow_deg_alpha_sub_one hp hp2
    have hr' : r ^ p ^ (n + 1) = alpha p := by rw [pow_succ', pow_mul, hrp, hS]
    have hdeg := deg_kappa_eq (K := Nimber) (hp.odd_of_ne_two hp2) hr' hα0
      ((pow_two_pow_eq_self_iff _ _).mpr dvd_rfl) hpd (by
        intro h1
        obtain ⟨γ, hγ, hγp⟩ := (isPthPower_iff hp hp2 hαlt hα0 hpd).mpr h1
        exact hαnot γ hγ hγp)
    have hr0 := deg_ne_zero_of_lt_kappa_pow hp (by omega) hr
    exact ((lt_kappa_iff hp (by omega) hr0).mp hr).2 (hdeg ▸ dvd_mul_right _ _)
  · -- `X^p + c`, `c < κ_{p^n}`: any `p`-th root of `c` lies below `κ_{p^(n+1)}`
    intro c hc
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
    refine ⟨r, ?_, hr⟩
    have hc0 := deg_ne_zero_of_lt_kappa_pow hp hn0 hc
    have hgc : GoodDeg p n (deg c) := (lt_kappa_pow_iff_goodDeg hp hn0 c hc0).mp hc
    have h1 : GoodDeg p n (deg c * (p - 1)) :=
      GoodDeg.mul_of_lt (m := p - 1) hp hgc (by have := hp.two_le; omega)
        (by have := hp.two_le; omega)
    have hgood : GoodDeg p (n + 1) (p ^ 1 * deg c * (p - 1)) := by
      rw [pow_one, mul_assoc]; exact GoodDeg.prime_mul hp h1
    have hdvd := deg_dvd_of_pow_eq (ℓ := p) (n := 1) hp2 (by simpa using hr)
    have hgr := hgood.of_dvd hdvd
    exact (lt_kappa_pow_iff_goodDeg hp (by omega) r hgr.1).mpr hgr
  · intro q hq0 hqp hc
    exact exists_root_lt_kappa hp (by omega) q hq0 hqp hc

/-- `κ_{p^n}^(p^n) = α_p`, from (1.7) and (1.6) by induction. -/
theorem kappa_pow_self {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    (kappa (p ^ n) : Nimber.{0}) ^ (p ^ n) = alpha p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa using kappa_prime_pow_self hp hp2
    · calc kappa (p ^ (n + 1)) ^ p ^ (n + 1)
          = (kappa (p ^ (n + 1)) ^ p) ^ p ^ n := by rw [← pow_mul, ← pow_succ']
        _ = alpha p := by rw [kappa_pow_prime_of hp hp2 hn' (ih hn'), ih hn']

/-- **`L1977 (1.6)`: the Kummer equation `κ_{p^(n+1)}^p = κ_{p^n}`** (`p` odd, `n ≥ 1`).
**Proved** from (1.7), (1.8) and the field property (`kappa_pow_prime_of`). -/
theorem kappa_pow_prime {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    (kappa (p ^ (n + 1)) : Nimber.{0}) ^ p = kappa (p ^ n) :=
  kappa_pow_prime_of hp hp2 hn (kappa_pow_self hp hp2 hn)

/-! ## Degree formulas behind `scripts/check_conjectures.py` (not stated in the paper)

These are what the Phase 1 "lcm model" assumes. C++ `kappa_set` uses them to skip the
brute-force `degree()` when a valuation is decided by arithmetic, using `deg_add_eq_lcm` /
`lemma_2_5` for the sums. -/

/-- The degree of a finite nimber `x ≥ 2` is `2^j` for the least `j` with `x < 2^(2^j)`
(C++/script `nim_finite_degree`).
**Proved** from `isField_two_two_pow` (`FiniteNimber.deg_natCast_of_isField`). -/
theorem deg_natCast {x j : ℕ} (hj : 1 ≤ j) (hlo : 2 ^ 2 ^ (j - 1) ≤ x) (hhi : x < 2 ^ 2 ^ j) :
    deg (∗(x : Ordinal) : Nimber.{0}) = 2 ^ j :=
  deg_natCast_of_isField isField_two_two_pow hj hlo hhi

/-- `d(κ_{2^n}) = 2^n`: `κ_{2^n} = 2^(2^(n-1))` generates the field `2^(2^n)` over `2^(2^(n-1))`.
**Proved** from `deg_natCast`. -/
theorem deg_kappa_two_pow {n : ℕ} (hn : 1 ≤ n) : deg (kappa (2 ^ n) : Nimber.{0}) = 2 ^ n := by
  rw [kappa_two_pow (by omega)]
  exact deg_natCast hn le_rfl
    (Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega)))

/-- **`d(κ_{p^n}) = p^n · d(α_p)` for odd `p` — proved from (1.6), (1.7), (3.6)** and
`KappaDegree.deg_kappa_eq`, which needs `α_p` to fail the `p`-th-power test in `2^(d(α_p))`:
that is `alpha_spec` read through `isPthPower_iff`. -/
theorem deg_kappa_odd {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    deg (kappa (p ^ n) : Nimber.{0}) = p ^ n * deg (alpha p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hlt, hnot⟩ := alpha_spec hp hp2
  have hα0 := alpha_ne_zero hp hp2
  have hpd := dvd_two_pow_deg_alpha_sub_one hp hp2
  refine deg_kappa_eq (hp.odd_of_ne_two hp2) (kappa_pow_self hp hp2 hn) hα0
    ((pow_two_pow_eq_self_iff _ _).mpr dvd_rfl) hpd ?_
  intro h1
  obtain ⟨γ, hγ, hγp⟩ := (isPthPower_iff hp hp2 hlt hα0 hpd).mpr h1
  exact hnot γ hγ hγp

/-- `L1977` start of §2 ("from (1.8) it is clear that"): `κ_q` is the least nimber whose degree
is divisible by `q`. **Proved** from (1.8), `deg_kappa_two_pow`, `deg_kappa_odd` and
`deg_ne_zero_iff_lt_closure`. -/
theorem kappaH_prime_pow {q : ℕ} (hq : IsPrimePow q) : kappaH q = kappa q := by
  obtain ⟨p, n, hp, hn, rfl⟩ := hq
  have hp : p.Prime := Nat.prime_iff.mpr hp
  have hmem : deg (kappa (p ^ n) : Nimber.{0}) ≠ 0 ∧ p ^ n ∣ deg (kappa (p ^ n) : Nimber.{0}) := by
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [deg_kappa_two_pow hn]; exact ⟨pow_ne_zero _ two_ne_zero, dvd_rfl⟩
    · rw [deg_kappa_odd hp hp2 hn]
      refine ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) ?_, dvd_mul_right _ _⟩
      exact (deg_ne_zero_iff_lt_closure _).mpr
        ((alpha_spec hp hp2).1.trans (kappa_lt_closure hp.isPrimePow))
  refine le_antisymm (csInf_le' hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro a ⟨ha0, hqa⟩
  by_contra hlt
  exact ((lt_kappa_iff hp hn.ne' ha0).mp (not_le.mp hlt)).2 hqa

/-! ## §2: The numbers `κ_h` -/

/-- **`L1977 (2.5)` — proved.** A prime power dividing `d(β)` but not `d(γ)` divides
`d(β + γ)` (in any commutative ring of characteristic 2, for elements of nonzero degree). -/
theorem lemma_2_5 {K : Type*} [CommRing K] [CharP K 2] {β γ : K} (hβ : deg β ≠ 0)
    (hγ : deg γ ≠ 0) {q : ℕ} (hq : IsPrimePow q) (hqβ : q ∣ deg β) (hqγ : ¬ q ∣ deg γ) :
    q ∣ deg (β + γ) := by
  obtain ⟨ℓ, e, hℓ, he, rfl⟩ := hq
  have hℓ' : ℓ.Prime := Nat.prime_iff.mpr hℓ
  have hsum : deg (β + γ) ≠ 0 := by
    intro h0
    have := deg_add_dvd_lcm β γ
    rw [h0, zero_dvd_iff] at this
    exact Nat.lcm_ne_zero hβ hγ this
  -- `d(β) ∣ lcm(d(β+γ), d(γ))`, so compare ℓ-adic valuations
  have hdvd : deg β ∣ Nat.lcm (deg (β + γ)) (deg γ) := by
    have := deg_dvd_lcm_deg_add β γ
    exact this
  have hle := (Nat.factorization_le_iff_dvd hβ (Nat.lcm_ne_zero hsum hγ)).mpr hdvd ℓ
  rw [Nat.factorization_lcm hsum hγ, Finsupp.sup_apply] at hle
  have h1 : e ≤ (deg β).factorization ℓ := (hℓ'.pow_dvd_iff_le_factorization hβ).mp hqβ
  have h2 : (deg γ).factorization ℓ < e := by
    by_contra h; exact hqγ ((hℓ'.pow_dvd_iff_le_factorization hγ).mpr (by omega))
  exact (hℓ'.pow_dvd_iff_le_factorization hsum).mpr (by
    rcases le_total ((deg (β + γ)).factorization ℓ) ((deg γ).factorization ℓ) with h | h
    · rw [max_eq_right h] at hle; omega
    · rw [max_eq_left h] at hle; omega)

/-! ### Proof of (2.1)

Lenstra's proof: write `h = q g` with `q` the full power of the smallest prime `p` of `h`.
`κ_g` is an ordinal multiple of the field `Γ = κ_r` (`r` the smallest prime of `g`), so
`κ_g + α = [κ_g + α]` for `α < κ_q < Γ` (Lenstra's (2.4)). If `q ∣ d(κ_g)` then `κ_h = κ_g`.
Otherwise `h ∣ d(κ_g + κ_q)` by (2.5), and an element `[κ_g + α]`, `α < κ_q`, below it has
`q ∤ d` by (1.8). -/

/-- `κ_g` is algebraic with `g ∣ d(κ_g)`. -/
theorem kappaH_spec {g : ℕ} (hg : g ≠ 0) : deg (kappaH g) ≠ 0 ∧ g ∣ deg (kappaH g) := by
  obtain ⟨a, -, ha⟩ := exists_primitive_deg hg
  exact csInf_mem (s := {a : Nimber.{0} | deg a ≠ 0 ∧ g ∣ deg a})
    ⟨a, by rw [ha]; exact hg, by rw [ha]⟩

theorem kappaH_le {g : ℕ} {a : Nimber.{0}} (ha : deg a ≠ 0) (hga : g ∣ deg a) : kappaH g ≤ a :=
  csInf_le' ⟨ha, hga⟩

/-- Below `κ_r`, `r` the smallest prime of `g`, degrees are coprime to `g` (by (1.8)). -/
theorem coprime_deg_of_lt_kappa {g r : ℕ} (hr : r.Prime)
    (hgr : ∀ ℓ, ℓ.Prime → ℓ ∣ g → r ≤ ℓ) {Z : Nimber.{0}} (hZ : Z < kappa r) :
    Nat.Coprime g (deg Z) := by
  have hZ' := (lt_kappa_iff_goodDeg hr one_ne_zero Z).mp (by rwa [pow_one])
  apply Nat.coprime_of_dvd
  intro k hk hkg hkZ
  have : k = r := le_antisymm (hZ'.2.1 k hk hkZ) (hgr k hk hkg)
  subst this
  exact hZ'.2.2 (by simpa using hkZ)

theorem prime_pow_dvd_lcm {p e x y : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : p ^ e ∣ Nat.lcm x y) : p ^ e ∣ x ∨ p ^ e ∣ y := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hx hy), Nat.factorization_lcm hx hy,
    Finsupp.sup_apply] at h
  rcases le_max_iff.mp h with h | h
  · exact Or.inl ((hp.pow_dvd_iff_le_factorization hx).mpr h)
  · exact Or.inr ((hp.pow_dvd_iff_le_factorization hy).mpr h)

theorem dvd_of_dvd_lcm_of_coprime {g x y : ℕ} (h : g ∣ Nat.lcm x y) (hc : Nat.Coprime g y) :
    g ∣ x :=
  hc.dvd_of_dvd_mul_right (h.trans (Nat.lcm_dvd (dvd_mul_right x y) (dvd_mul_left y x)))

/-- **`L1977 (2.1)`**, with `h = q g`, `q = p^e`, all primes of `g` larger than `p`. -/
theorem kappaH_mul_eq {p e g q : ℕ} (hp : p.Prime) (he : e ≠ 0) (hqe : q = p ^ e) (hg : 2 ≤ g)
    (hgp : ∀ ℓ, ℓ.Prime → ℓ ∣ g → p < ℓ) :
    kappaH (q * g) = if q ∣ degKappaH g then kappaH g else kappaH g + kappa q := by
  subst hqe
  set q := p ^ e with hqdef
  set G := kappaH g with hGdef
  have hG := kappaH_spec (g := g) (by omega)
  have hcop : Nat.Coprime q g := Nat.Coprime.pow_left e
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => lt_irrefl p (hgp p hp h))
  have hqg0 : q * g ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by omega)
  have hGle : ∀ a : Nimber.{0}, deg a ≠ 0 → q * g ∣ deg a → G ≤ a :=
    fun a h0 h => kappaH_le h0 ((dvd_mul_left g q).trans h)
  have hlow : G ≤ kappaH (q * g) := by
    obtain ⟨a, -, ha⟩ := exists_primitive_deg hqg0
    exact le_csInf ⟨a, by rw [ha]; exact hqg0, by rw [ha]⟩ fun a ⟨h0, h⟩ => hGle a h0 h
  unfold degKappaH
  split_ifs with hqd
  · exact le_antisymm (kappaH_le hG.1 (hcop.mul_dvd_of_dvd_of_dvd hqd hG.2)) hlow
  have hg1 : g ≠ 1 := by omega
  set r := g.minFac
  have hr : r.Prime := Nat.minFac_prime hg1
  have hgr : ∀ ℓ, ℓ.Prime → ℓ ∣ g → r ≤ ℓ := fun ℓ hℓ h => Nat.minFac_le_of_dvd hℓ.two_le h
  have hpr : p < r := hgp r hr (Nat.minFac_dvd g)
  set Γ : Nimber.{0} := kappa r with hΓdef
  have hΓ : IsField Γ := isField_kappa hr.isPrimePow
  set K : Nimber.{0} := kappa q with hKdef
  have hKΓ : K < Γ := kappa_lt_kappa_of_prime_lt hp hr he hpr
  have hcopZ : ∀ Z < Γ, Nat.Coprime g (deg Z) := fun Z hZ => coprime_deg_of_lt_kappa hr hgr hZ
  have hK : deg K ≠ 0 ∧ q ∣ deg K := by
    have := kappaH_spec (g := q) (pow_ne_zero _ hp.ne_zero)
    rwa [kappaH_prime_pow (hp.isPrimePow.pow he)] at this
  have hGcl : G < closure := (deg_ne_zero_iff_lt_closure G).mp hG.1
  -- (2.4): `κ_g` is an ordinal multiple of `Γ`
  have hΓ0 : Γ.val ≠ 0 := by
    intro h
    exact hΓ.toIsRing.toIsGroup.ne_zero (by rw [← of_val Γ, h]; rfl)
  set y := G.val / Γ.val with hydef
  have hmul : ∗(Γ.val * y) = G := by
    set z := G.val % Γ.val with hzdef
    have hz : ∗z < Γ := by
      rw [← OrderIso.lt_iff_lt Nimber.val, val_of]; exact Ordinal.mod_lt _ hΓ0
    have hdec : G = ∗(Γ.val * y) + ∗z := by
      rw [← hΓ.toIsRing.toIsGroup.mul_add_eq_of_lt hz y, val_of, hydef, hzdef,
        Ordinal.div_add_mod, of_val]
    by_contra hne
    set G' := ∗(Γ.val * y) with hG'def
    have hG'le : G' ≤ G := by
      rw [← OrderIso.le_iff_le Nimber.val, hG'def, val_of]
      calc Γ.val * y ≤ Γ.val * y + z := le_self_add
        _ = G.val := Ordinal.div_add_mod _ _
    have hG'lt : G' < G := lt_of_le_of_ne hG'le hne
    have hsum : G + ∗z = G' := by rw [hdec, add_assoc, add_self, add_zero]
    have h1 : g ∣ Nat.lcm (deg G') (deg (∗z)) := by
      rw [← hsum]; exact hG.2.trans (deg_dvd_lcm_deg_add G (∗z))
    have hg' : g ∣ deg G' := dvd_of_dvd_lcm_of_coprime h1 (hcopZ _ hz)
    have hG'0 : deg G' ≠ 0 := (deg_ne_zero_iff_lt_closure G').mpr (hG'lt.trans hGcl)
    exact absurd (kappaH_le hG'0 hg') (not_le.mpr hG'lt)
  have hadd : ∀ c < Γ, G + c = ∗(G.val + c.val) := by
    intro c hc
    rw [← hmul, val_of, hΓ.toIsRing.toIsGroup.mul_add_eq_of_lt hc y]
  -- `h ∣ d(κ_g + κ_q)` by (2.5)
  have hGK0 : deg (G + K) ≠ 0 := fun h =>
    Nat.lcm_ne_zero hG.1 hK.1 (zero_dvd_iff.mp (h ▸ deg_add_dvd_lcm G K))
  have hqGK : q ∣ deg (G + K) := by
    have := lemma_2_5 hK.1 hG.1 (hp.isPrimePow.pow he) hK.2 hqd
    rwa [add_comm] at this
  have hgGK : g ∣ deg (G + K) :=
    dvd_of_dvd_lcm_of_coprime (hG.2.trans (deg_dvd_lcm_deg_add G K)) (hcopZ K hKΓ)
  have hhGK := hcop.mul_dvd_of_dvd_of_dvd hqGK hgGK
  refine le_antisymm (kappaH_le hGK0 hhGK) (le_csInf ⟨_, hGK0, hhGK⟩ ?_)
  rintro a ⟨ha0, hha⟩
  by_contra hlt
  push Not at hlt
  rcases lt_or_ge a G with haG | haG
  · exact absurd (hGle a ha0 hha) (not_le.mpr haG)
  -- `a = [κ_g + α]` with `α < κ_q`
  have hGa : G.val ≤ a.val := (OrderIso.le_iff_le Nimber.val).mpr haG
  have haK : a.val < G.val + K.val := by
    have := (OrderIso.lt_iff_lt Nimber.val).mpr hlt
    rwa [hadd K hKΓ, val_of] at this
  set c : Nimber.{0} := ∗(a.val - G.val) with hcdef
  have hcK : c < K := by
    rw [← OrderIso.lt_iff_lt Nimber.val, hcdef, val_of]
    exact (add_lt_add_iff_left G.val).mp (by rw [Ordinal.add_sub_cancel_of_le hGa]; exact haK)
  have hac : a = G + c := by
    rw [hadd c (hcK.trans hKΓ), hcdef, val_of, Ordinal.add_sub_cancel_of_le hGa, of_val]
  have hc := (lt_kappa_iff_goodDeg hp he c).mp hcK
  have hqa : q ∣ Nat.lcm (deg G) (deg c) := by
    have h1 : q ∣ deg a := (dvd_mul_right q g).trans hha
    rw [hac] at h1
    exact h1.trans (deg_add_dvd_lcm G c)
  rcases prime_pow_dvd_lcm hp hG.1 hc.1 hqa with h | h
  · exact hqd h
  · exact hc.2.2 h

/-- `L1977 (2.1)`, for `h` not a prime power (the prime-power case is `kappaH_prime_pow`).
**Proved** (`kappaH_mul_eq`). -/
theorem kappaH_eq {h : ℕ} (hh : 2 ≤ h) (hq : maxPowMinPrimeDiv h ≠ h) :
    kappaH h = if maxPowMinPrimeDiv h ∣ degKappaH (h / maxPowMinPrimeDiv h)
      then kappaH (h / maxPowMinPrimeDiv h)
      else kappaH (h / maxPowMinPrimeDiv h) + kappa (maxPowMinPrimeDiv h) := by
  have hh0 : h ≠ 0 := by omega
  have hp : h.minFac.Prime := Nat.minFac_prime (by omega)
  have he : h.factorization h.minFac ≠ 0 :=
    (hp.factorization_pos_of_dvd hh0 (Nat.minFac_dvd h)).ne'
  have hqh : maxPowMinPrimeDiv h * (h / maxPowMinPrimeDiv h) = h :=
    Nat.mul_div_cancel' (maxPowMinPrimeDiv_dvd h)
  have hg : 2 ≤ h / maxPowMinPrimeDiv h := mem_kappaSet.two_le_div_of_ne ⟨hh, hq⟩
  have hcop := coprime_maxPowMinPrimeDiv hh0
  have hgp : ∀ ℓ, ℓ.Prime → ℓ ∣ h / maxPowMinPrimeDiv h → h.minFac < ℓ := by
    intro ℓ hℓ hℓg
    have h1 : h.minFac ≤ ℓ := Nat.minFac_le_of_dvd hℓ.two_le
      (hℓg.trans (Nat.div_dvd_of_dvd (maxPowMinPrimeDiv_dvd h)))
    refine lt_of_le_of_ne h1 fun heq => ?_
    have hdq : h.minFac ∣ maxPowMinPrimeDiv h := by
      unfold maxPowMinPrimeDiv; exact dvd_pow_self _ he
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp (Nat.Coprime.coprime_dvd_left hdq hcop)
      (heq ▸ hℓg)
  have key := kappaH_mul_eq hp he rfl hg hgp
  rw [show h.minFac ^ h.factorization h.minFac = maxPowMinPrimeDiv h from rfl, hqh] at key
  exact key

/-- **`L1977 (2.2)` — proved from (2.1).** `κ_h = Σ_{q ∈ Q(h)} κ_q`, where `Q(h)` is exactly
what C++ `kappa_set(h)` computes when `degree()` returns `d(κ_g)`. -/
theorem kappaH_eq_sum {h : ℕ} (hh : 2 ≤ h) :
    kappaH h = ((kappaSet degKappaH h).map kappa).sum := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rw [kappaSet]
    split_ifs with hc hdvd
    · have hg := mem_kappaSet.two_le_div_of_ne hc
      have hlt : h / maxPowMinPrimeDiv h < h :=
        Nat.div_lt_self (by omega) (one_lt_maxPowMinPrimeDiv hc.1)
      rw [kappaH_eq hc.1 hc.2, ite_eq_left hdvd, ih _ hlt hg]
    · have hg := mem_kappaSet.two_le_div_of_ne hc
      have hlt : h / maxPowMinPrimeDiv h < h :=
        Nat.div_lt_self (by omega) (one_lt_maxPowMinPrimeDiv hc.1)
      rw [kappaH_eq hc.1 hc.2, ite_eq_right hdvd, ih _ hlt hg, List.map_cons, List.sum_cons, add_comm]
    · have hqh : maxPowMinPrimeDiv h = h := by
        by_contra hne; exact hc ⟨hh, hne⟩
      have hpp : IsPrimePow h := hqh ▸ isPrimePow_maxPowMinPrimeDiv hh
      simp [kappaH_prime_pow hpp]

/-! ## §3: The numbers `α_p` -/

/-- **`L1977 (3.4)`**: the multiplicative group of `ω(κ)` is generated by the `κ + m`, `m ∈ ω`
(in the form used: every nonzero element is a finite product of them).

**Proved** (`TransfiniteNim.lemma_3_4_proof`, in `Kornblum/NimberSplit.lean`), following
Lenstra: `β` lies in `F⟮x⟯ ≅ F[X]/(P)` for a finite field `F` of size `2^(2^k)`; by Kornblum's
theorem for `F[X]` (`Kornblum.mem_closure_twoPowSet`, formalized in `Kornblum/`) `β` is a
product of values `H(x)` of monic irreducible `H` of 2-power degree, and each such `H` splits
over the finite nimbers. -/
theorem lemma_3_4 {x β : Nimber.{0}} (hx : deg x ≠ 0)
    (hβ : β ∈ Subfield.closure (insert x (Set.Iio (∗ω)))) (hβ0 : β ≠ 0) :
    ∃ l : List ℕ, β = (l.map fun m : ℕ => x + ∗(m : Ordinal)).prod :=
  lemma_3_4_proof hx hβ hβ0

/-- `L1977 (3.1)`: `α_p = [κ_{f(p)} + m]` for some finite `m` (the **excess**, as stored in
`logs/excess_records.txt`). **Proved** from (3.4), following Lenstra:
`f(p) ∣ d(α_p)` gives `α_p ≥ κ_{f(p)}` (3.2). A primitive `(2^D − 1)`-th root of unity
`β ∈ 2(κ_{f(p)})`, `D = d(κ_{f(p)})`, is not a `p`-th power in `κ_p`, so by (3.4) some factor
`κ_{f(p)} + m₀` is not either, and `α_p ≤ κ_{f(p)} + m₀` (3.3). -/
theorem exists_excess {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ m : ℕ, alpha p = ∗((kappaH (ordTwo p)).val + m) := by
  have : Fact p.Prime := ⟨hp⟩
  set f := ordTwo p with hfdef
  set K := kappaH f with hKdef
  have hf0 : f ≠ 0 := (ordTwo_pos hp2).ne'
  have hK := kappaH_spec hf0
  have IH1 : ∀ a : Nimber.{0}, a < kappa (p ^ 1) ↔ GoodDeg p 1 (deg a) :=
    lt_kappa_iff_goodDeg hp one_ne_zero
  have hκ : IsField (kappa p : Nimber.{0}) := isField_kappa hp.isPrimePow
  have hflt : f < p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) (ordTwo_dvd_sub_one hp2); omega
  have hfgood : GoodDeg p 1 f := ⟨hf0,
    fun r _ hr => (Nat.le_of_dvd (Nat.pos_of_ne_zero hf0) hr).trans hflt.le,
    fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hf0) (by simpa using h)) (by omega)⟩
  -- `κ_{f(p)} < κ_p`
  obtain ⟨g0, -, hg0⟩ := exists_primitive_deg hf0
  have hKlt : K < kappa p := by
    have : g0 < kappa (p ^ 1) := (IH1 g0).mpr (hg0 ▸ hfgood)
    rw [pow_one] at this
    exact (kappaH_le (by rw [hg0]; exact hf0) (by rw [hg0])).trans_lt this
  -- a non-`p`-th power `β ∈ 2(κ_{f(p)})`
  set D := deg K with hDdef
  have hDgood : GoodDeg p 1 D := (IH1 K).mp (by rwa [pow_one])
  have hpD : p ∣ 2 ^ D - 1 := (dvd_two_pow_sub_one_iff D).mpr hK.2
  obtain ⟨β, hβprim, hβdeg⟩ := exists_primitive_deg hDgood.1
  have hβnot : ∀ γ < kappa p, γ ^ p ≠ β := by
    have := not_pthPower_of_primitive hp IH1 hDgood hpD (by simp) hβprim
    simpa using this
  have hβmem : β ∈ Subfield.closure (insert K (Set.Iio (∗ω))) :=
    mem_of_deg_dvd_lcm (Subfield.subset_closure (Set.mem_insert _ _))
      (Subfield.subset_closure (Set.mem_insert _ _)) hK.1 hK.1 (by rw [hβdeg, Nat.lcm_self])
  have hN0 : 2 ^ D - 1 ≠ 0 := by have := Nat.one_lt_two_pow hDgood.1; omega
  obtain ⟨l, hl⟩ := lemma_3_4 hK.1 hβmem (hβprim.ne_zero hN0)
  -- (3.3): some `κ_{f(p)} + m₀` is not a `p`-th power
  have hω : ∗ω ≤ kappa p := by simpa using omega_le_kappa_odd hp hp2 one_ne_zero
  have hfin : ∀ m : ℕ, K + ∗(m : Ordinal) < kappa p := fun m =>
    hκ.toIsRing.toIsGroup.add_lt hKlt
      ((by rw [OrderIso.lt_iff_lt]; exact natCast_lt_omega0 m : ∗(m : Ordinal) < ∗ω).trans_le hω)
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, ∀ γ < kappa p, γ ^ p ≠ K + ∗(m0 : Ordinal) := by
    by_contra hall
    push Not at hall
    choose γ hγlt hγ using hall
    have key : ∀ l : List ℕ, ∃ δ < kappa p,
        δ ^ p = (l.map fun m : ℕ => K + ∗(m : Ordinal)).prod := by
      intro l
      induction l with
      | nil => exact ⟨1, hκ.toIsRing.one_lt, by simp⟩
      | cons m l ih =>
        obtain ⟨δ, hδ, hδp⟩ := ih
        exact ⟨γ m * δ, hκ.toIsRing.mul_lt (hγlt m) hδ,
          by rw [List.map_cons, List.prod_cons, mul_pow, hγ, hδp]⟩
    obtain ⟨δ, hδ, hδp⟩ := key l
    exact hβnot δ hδ (hδp.trans hl.symm)
  have hαle : alpha p ≤ K + ∗(m0 : Ordinal) := csInf_le' ⟨hfin m0, hm0⟩
  -- (3.2): `κ_{f(p)} ≤ α_p`
  have hαge : K ≤ alpha p := kappaH_le
    (deg_ne_zero_of_lt_kappa hp (alpha_spec hp hp2).1)
    ((dvd_two_pow_sub_one_iff _).mp (dvd_two_pow_deg_alpha_sub_one hp hp2))
  -- ordinal arithmetic: `κ_{f(p)} = [λ + m₁]` with `λ` a multiple of `ω`
  have hωg : IsGroup (∗ω) := by
    have := isField_kappa (q := 3) Nat.prime_three.isPrimePow
    rw [kappa_three] at this
    exact this.toIsRing.toIsGroup
  set z := K.val / ω with hzdef
  obtain ⟨k1, hk1⟩ := lt_omega0.mp (Ordinal.mod_lt K.val omega0_ne_zero)
  have hKval : K.val = ω * z + k1 := by rw [← hk1, hzdef, Ordinal.div_add_mod]
  have hKdec : K = ∗(ω * z) + ∗(k1 : Ordinal) := by
    rw [← hωg.mul_add_eq_of_lt' (natCast_lt_omega0 k1) z, ← hKval, of_val]
  have hu : ∗(k1 : Ordinal) + ∗(m0 : Ordinal) < ∗ω := by
    apply hωg.add_lt <;> rw [OrderIso.lt_iff_lt] <;> exact natCast_lt_omega0 _
  obtain ⟨k2, hk2⟩ := lt_omega0.mp ((OrderIso.lt_iff_lt Nimber.val).mpr hu)
  have hKm : K + ∗(m0 : Ordinal) = ∗(ω * z + k2) := by
    rw [hKdec, add_assoc, hωg.mul_add_eq_of_lt' (natCast_lt_omega0 k2) z, ← hk2, of_val]
  have h1 : K.val ≤ (alpha p).val := (OrderIso.le_iff_le Nimber.val).mpr hαge
  have h2 : (alpha p).val ≤ ω * z + k2 := by
    have := (OrderIso.le_iff_le Nimber.val).mpr hαle
    rwa [hKm, val_of] at this
  set t := (alpha p).val - K.val with htdef
  have ht : (alpha p).val = K.val + t := (Ordinal.add_sub_cancel_of_le h1).symm
  have htω : t < ω := by
    have h3 : ω * z + (k1 + t) ≤ ω * z + k2 := by rw [← add_assoc, ← hKval, ← ht]; exact h2
    have h4 := (add_le_add_iff_left _).mp h3
    calc t ≤ k1 + t := le_add_self
      _ ≤ k2 := h4
      _ < ω := natCast_lt_omega0 k2
  obtain ⟨m, hm⟩ := lt_omega0.mp htω
  exact ⟨m, by rw [← hm, ← ht, of_val]⟩

/-! ## Phase 4: the encoding of `α_p` used by C++ `excess()`

`excess(p)` represents `α_p = [κ_{f(p)} + m]` in the term algebra as the sum of the odd `κ_q`,
`q ∈ Q(f(p))`, plus the finite nimber `finite_summand(p, m) = 2^(q₀/2) + m` (the first element
`q₀` of `Q(f(p))` when it is even, i.e. `κ_{q₀}`, plus the excess), written in binary. The
theorem below shows this nim-sum is `α_p`: the odd part is an ordinal multiple of `ω`, so the
ordinal sum `[κ_{f(p)} + m]` splits off the finite part. -/

/-- C++ `finite_summand(p, m) - m`: `2^(q₀/2)` (`= κ_{q₀}`) if the first element `q₀` of the
Q-set is even, else `0`. -/
def headFin : List ℕ → ℕ
  | q0 :: _ => if q0 % 2 = 0 then 2 ^ (q0 / 2) else 0
  | [] => 0

/-- The sum of `κ_q` over the odd elements `q` of a Q-set. -/
noncomputable def oddSum (Q : List ℕ) : Nimber.{0} :=
  ((Q.filter fun q => decide (q % 2 = 1)).map kappa).sum

theorem isGroup_omega : IsGroup (∗ω : Nimber.{0}) := by
  have := isField_kappa (q := 3) Nat.prime_three.isPrimePow
  rw [kappa_three] at this
  exact this.toIsRing.toIsGroup

/-- `κ_g` is an ordinal multiple of the field `κ_r`, `r` the smallest prime of `g` (Lenstra's
(2.4), first half). -/
theorem kappaH_eq_mul_kappa_minFac {g : ℕ} (hg : 2 ≤ g) :
    ∃ y, kappaH g = ∗((kappa g.minFac : Nimber.{0}).val * y) := by
  set G := kappaH g with hGdef
  have hG := kappaH_spec (g := g) (by omega)
  set r := g.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hgr : ∀ ℓ, ℓ.Prime → ℓ ∣ g → r ≤ ℓ := fun ℓ hℓ h => Nat.minFac_le_of_dvd hℓ.two_le h
  set Γ : Nimber.{0} := kappa r with hΓdef
  have hΓ : IsField Γ := isField_kappa hr.isPrimePow
  have hcopZ : ∀ Z < Γ, Nat.Coprime g (deg Z) := fun Z hZ => coprime_deg_of_lt_kappa hr hgr hZ
  have hGcl : G < closure := (deg_ne_zero_iff_lt_closure G).mp hG.1
  have hΓ0 : Γ.val ≠ 0 := by
    intro h
    exact hΓ.toIsRing.toIsGroup.ne_zero (by rw [← of_val Γ, h]; rfl)
  set y := G.val / Γ.val with hydef
  refine ⟨y, ?_⟩
  set z := G.val % Γ.val with hzdef
  have hz : ∗z < Γ := by
    rw [← OrderIso.lt_iff_lt Nimber.val, val_of]; exact Ordinal.mod_lt _ hΓ0
  have hdec : G = ∗(Γ.val * y) + ∗z := by
    rw [← hΓ.toIsRing.toIsGroup.mul_add_eq_of_lt hz y, val_of, hydef, hzdef,
      Ordinal.div_add_mod, of_val]
  by_contra hne
  have hne : ∗(Γ.val * y) ≠ G := Ne.symm hne
  set G' := ∗(Γ.val * y) with hG'def
  have hG'le : G' ≤ G := by
    rw [← OrderIso.le_iff_le Nimber.val, hG'def, val_of]
    calc Γ.val * y ≤ Γ.val * y + z := le_self_add
      _ = G.val := Ordinal.div_add_mod _ _
  have hG'lt : G' < G := lt_of_le_of_ne hG'le hne
  have hsum : G + ∗z = G' := by rw [hdec, add_assoc, add_self, add_zero]
  have h1 : g ∣ Nat.lcm (deg G') (deg (∗z)) := by
    rw [← hsum]; exact hG.2.trans (deg_dvd_lcm_deg_add G (∗z))
  have hg' : g ∣ deg G' := dvd_of_dvd_lcm_of_coprime h1 (hcopZ _ hz)
  have hG'0 : deg G' ≠ 0 := (deg_ne_zero_iff_lt_closure G').mpr (hG'lt.trans hGcl)
  exact absurd (kappaH_le hG'0 hg') (not_le.mpr hG'lt)

/-- `κ_r` (`r` an odd prime) is an ordinal multiple of `ω`. -/
theorem omega_dvd_kappa_odd_prime {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∃ w, (kappa r : Nimber.{0}).val = ω * w := by
  rw [← pow_one r, kappa_odd_prime_pow hr hr2 one_ne_zero, val_of]
  set b : Ordinal.{0} := ω ^ (oddPrimeIndex r - 1) * ((r ^ (1 - 1) : ℕ) : Ordinal) with hbdef
  have hb : 1 ≤ b := by
    rw [hbdef, Order.one_le_iff_pos]
    exact mul_pos (pow_pos omega0_pos _) (by simp)
  refine ⟨ω ^ (b - 1), ?_⟩
  rw [← opow_one_add, Ordinal.add_sub_cancel_of_le hb]

/-- For odd `g ≥ 2`, `κ_g` is an ordinal multiple of `ω`. -/
theorem omega_dvd_kappaH_odd {g : ℕ} (hg : 2 ≤ g) (hodd : g % 2 = 1) :
    ∃ z, (kappaH g).val = ω * z := by
  obtain ⟨y, hy⟩ := kappaH_eq_mul_kappa_minFac hg
  have hr2 : g.minFac ≠ 2 := by
    intro h
    have := Nat.minFac_dvd g
    rw [h] at this
    omega
  obtain ⟨w, hw⟩ := omega_dvd_kappa_odd_prime (Nat.minFac_prime (by omega)) hr2
  exact ⟨w * y, by rw [hy, val_of, hw, mul_assoc]⟩

theorem odd_of_mem_kappaSet {h x : ℕ} (hodd : h % 2 = 1) (hx : x ∈ kappaSet degKappaH h) :
    x % 2 = 1 := by
  obtain ⟨k, hk⟩ := (mem_kappaSet degKappaH hx).1
  subst hk
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · rw [Nat.mul_mod, h0, zero_mul] at hodd; simp at hodd
  · exact h1

theorem oddSum_of_odd {Q : List ℕ} (hQ : ∀ x ∈ Q, x % 2 = 1) : oddSum Q = (Q.map kappa).sum := by
  rw [oddSum, List.filter_eq_self.mpr (fun x hx => by simpa using hQ x hx)]

theorem headFin_of_odd {Q : List ℕ} (hQ : ∀ x ∈ Q, x % 2 = 1) : headFin Q = 0 := by
  cases Q with
  | nil => rfl
  | cons q0 Q =>
    have := hQ q0 (List.mem_cons_self ..)
    simp [headFin, this]

/-- **`κ_h` = (sum of the odd `κ_q`, `q ∈ Q(h)`) `+` `headFin Q(h)`, as an ordinal sum**, and the
odd part is an ordinal multiple of `ω`. -/
theorem kappaH_eq_oddSum_add {h : ℕ} (hh : 2 ≤ h) :
    kappaH h = ∗((oddSum (kappaSet degKappaH h)).val + headFin (kappaSet degKappaH h)) ∧
      ∃ z, (oddSum (kappaSet degKappaH h)).val = ω * z := by
  rcases Nat.mod_two_eq_zero_or_one h with heven | hodd
  swap
  · -- `h` odd: everything is odd
    have hQ := fun x (hx : x ∈ kappaSet degKappaH h) => odd_of_mem_kappaSet hodd hx
    rw [oddSum_of_odd hQ, headFin_of_odd hQ, ← kappaH_eq_sum hh]
    exact ⟨by simp, omega_dvd_kappaH_odd hh hodd⟩
  have hmin : h.minFac = 2 := (Nat.minFac_eq_two_iff h).mpr (Nat.dvd_of_mod_eq_zero heven)
  set e := h.factorization 2 with hedef
  have hqe : maxPowMinPrimeDiv h = 2 ^ e := by rw [maxPowMinPrimeDiv, hmin]
  have he : e ≠ 0 := by
    have := Nat.prime_two.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero heven)
    omega
  have hfin : (2 ^ e / 2 : ℕ) = 2 ^ (e - 1) := by
    rw [← Nat.pow_div (by omega) (by norm_num), pow_one]
  have hκq : (kappa (2 ^ e) : Nimber.{0}) = ∗((2 ^ (2 ^ e / 2) : ℕ) : Ordinal) := by
    rw [hfin, kappa_two_pow he]
  by_cases hqh : maxPowMinPrimeDiv h = h
  · -- `h = 2^e`
    have hQ : kappaSet degKappaH h = [h] := by
      rw [kappaSet, dite_eq_right (by rintro ⟨-, h'⟩; exact h' hqh)]
    have hh2 : h = 2 ^ e := hqh.symm.trans hqe
    rw [hQ, kappaH_prime_pow (hqh ▸ isPrimePow_maxPowMinPrimeDiv hh)]
    have hodd : oddSum [h] = 0 := by simp [oddSum, heven]
    refine ⟨?_, 0, by rw [hodd]; simp⟩
    rw [hodd, headFin, ite_eq_left heven]
    conv_lhs => rw [hh2, hκq]
    simp [hh2]
  · -- `h = 2^e g`, `g` odd
    set g := h / maxPowMinPrimeDiv h with hgdef
    have hg : 2 ≤ g := mem_kappaSet.two_le_div_of_ne ⟨hh, hqh⟩
    have hgodd : g % 2 = 1 := by
      have hcop : Nat.Coprime (maxPowMinPrimeDiv h) g := coprime_maxPowMinPrimeDiv (by omega)
      rw [hqe] at hcop
      exact Nat.odd_iff.mp (Nat.coprime_two_left.mp
        (Nat.Coprime.coprime_dvd_left (dvd_pow_self 2 he) hcop))
    have hS := fun x (hx : x ∈ kappaSet degKappaH g) => odd_of_mem_kappaSet hgodd hx
    have hsumS : oddSum (kappaSet degKappaH g) = kappaH g := by
      rw [oddSum_of_odd hS, ← kappaH_eq_sum hg]
    obtain ⟨z, hz⟩ := omega_dvd_kappaH_odd hg hgodd
    have hKS : kappaSet degKappaH h = if maxPowMinPrimeDiv h ∣ degKappaH g
        then kappaSet degKappaH g else maxPowMinPrimeDiv h :: kappaSet degKappaH g := by
      rw [kappaSet, dite_eq_left ⟨hh, hqh⟩]
    rw [hKS, kappaH_eq hh hqh]
    split_ifs with hd
    · refine ⟨?_, z, by rw [hsumS, hz]⟩
      rw [hsumS, headFin_of_odd hS]; simp [hgdef]
    · have hoddq : oddSum (maxPowMinPrimeDiv h :: kappaSet degKappaH g) = kappaH g := by
        rw [← hsumS, oddSum, oddSum, List.filter_cons_of_neg (by rw [hqe]; simp [he])]
      refine ⟨?_, z, by rw [hoddq, hz]⟩
      have he0 : 0 < e := Nat.pos_of_ne_zero he
      rw [hoddq, headFin, ite_eq_left (by rw [hqe]; simp [he0]), hqe]
      have hg' : h / 2 ^ e = g := by rw [hgdef, hqe]
      rw [hg', hκq, hz, isGroup_omega.mul_add_eq_of_lt' (natCast_lt_omega0 _) z, ← hz, of_val]

/-- **Phase 4: the `α_p` that C++ `excess()` tests is `α_p`.** If `α_p = [κ_{f(p)} + m]`, then
`α_p` is the nim-sum of the odd `κ_q` (`q ∈ Q(f(p))`) and the finite nimber
`finite_summand(p, m) = headFin Q(f(p)) + m`. -/
theorem alpha_eq_oddSum_add_finiteSummand {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : alpha p = ∗((kappaH (ordTwo p)).val + m)) :
    alpha p = oddSum (kappaSet degKappaH (ordTwo p)) +
      ∗((headFin (kappaSet degKappaH (ordTwo p)) + m : ℕ) : Ordinal) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1, z, hz⟩ := kappaH_eq_oddSum_add (two_le_ordTwo hp2)
  rw [hm, h1, val_of, add_assoc, ← Nat.cast_add, hz,
    isGroup_omega.mul_add_eq_of_lt' (natCast_lt_omega0 _) z, ← hz, of_val]

/-! ## §4: Rules (4.2)–(4.4) ("We leave the reader the pleasure of finding the proofs") -/

/-- `Q + 1` and `Q - 1` are coprime for even `Q ≥ 2`. -/
theorem coprime_add_one_sub_one {Q : ℕ} (hQ : Even Q) (hQ2 : 2 ≤ Q) :
    Nat.Coprime (Q + 1) (Q - 1) := by
  obtain ⟨m, rfl⟩ := hQ
  have h : m + m + 1 = 2 + 1 * (m + m - 1) := by omega
  rw [h, Nat.coprime_add_mul_right_left, Nat.coprime_two_left]
  exact ⟨m - 1, by omega⟩

theorem sq_sub_one_eq {Q : ℕ} (hQ : 1 ≤ Q) : Q ^ 2 - 1 = (Q + 1) * (Q - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, Q = r + 1 := ⟨Q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply Nat.sub_eq_of_eq_add; ring

/-- **`L1977 (4.2)` — proved from (3.6) and `isField_two_two_pow`.** For a Fermat prime
`p = Q + 1`, `Q = 2^(2^k)`, the excess is 0 and `α_p = [p - 1] = ∗Q`. Everything below `∗Q` lies in
the field of size `Q`, where `x ↦ x^p` is bijective since `gcd(p, Q - 1) = 1`. And `∗Q` fails the
`p`-th power test: `(∗Q)^(Q-1) = 1` would mean `deg ∗Q ∣ 2^k`, but `deg ∗Q = 2^(k+1)`.
(Also covers `k = 0`, i.e. `α_3 = ∗2`.) -/
theorem alpha_fermat {p k : ℕ} (hp : p.Prime) (hpk : p = 2 ^ 2 ^ k + 1) :
    alpha p = ∗((p - 1 : ℕ) : Ordinal) := by
  set Q : ℕ := 2 ^ 2 ^ k with hQdef
  have hQ2 : 2 ≤ Q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ Q := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hQe : Even Q := by
    rw [hQdef, Nat.even_pow]; exact ⟨even_two, (pow_pos two_pos _).ne'⟩
  have hp2 : p ≠ 2 := by omega
  have hp1 : p - 1 = Q := by omega
  rw [hp1]
  set β : Nimber.{0} := ∗(Q : Ordinal)
  have hF : IsField β := isField_two_two_pow k
  -- `∗Q` is finite, so below `κ_p ≥ ω`
  have hβκ : β < kappa p := by
    have hω := omega_le_kappa_odd hp hp2 one_ne_zero
    rw [pow_one] at hω
    refine lt_of_lt_of_le ?_ hω
    rw [OrderIso.lt_iff_lt]; exact natCast_lt_omega0 _
  have hβ0 : β ≠ 0 := by
    intro h
    have := congrArg Nimber.val h
    simp [β] at this; omega
  have hQQ : Q * Q = 2 ^ 2 ^ (k + 1) := by
    rw [hQdef, ← pow_add, pow_succ]; ring_nf
  have hdeg : deg β = 2 ^ (k + 1) :=
    deg_natCast (by omega) (by simp [hQdef]) (by rw [← hQQ]; nlinarith)
  have hsq : 2 ^ deg β - 1 = p * (Q - 1) := by
    rw [hdeg, ← hQQ, (by ring : Q * Q = Q ^ 2), sq_sub_one_eq (by omega), hpk]
  have hpd : p ∣ 2 ^ deg β - 1 := by rw [hsq]; exact dvd_mul_right _ _
  have hdiv : (2 ^ deg β - 1) / p = Q - 1 := by rw [hsq, Nat.mul_div_cancel_left _ hp.pos]
  -- `∗Q` is not a `p`-th power: `(∗Q)^(Q-1) = 1` would give `deg ∗Q ∣ 2^k`
  have hnot : ∀ b < kappa p, b ^ p ≠ β := by
    intro b hb hbp
    have h1 := (isPthPower_iff hp hp2 hβκ hβ0 hpd).mp ⟨b, hb, hbp⟩
    rw [hdiv] at h1
    have h2 : β ^ 2 ^ 2 ^ k = β := by
      rw [← hQdef, ← Nat.sub_add_cancel (by omega : 1 ≤ Q), pow_succ, h1, one_mul]
    have h3 := (pow_two_pow_eq_self_iff _ β).mp h2
    rw [hdeg, Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h3
    omega
  have hmem : β ∈ {a | a < kappa p ∧ ∀ b < kappa p, b ^ p ≠ a} := ⟨hβκ, hnot⟩
  refine le_antisymm (csInf_le' hmem) (le_csInf ⟨_, hmem⟩ ?_)
  -- everything below `∗Q` is a `p`-th power, since `gcd(p, Q - 1) = 1`
  rintro a ⟨ha, hna⟩
  by_contra hlt
  have haβ : a < β := not_le.mp hlt
  rcases eq_or_ne a 0 with rfl | ha0
  · exact hna 0 ha (zero_pow hp.ne_zero)
  have haQ : a ^ 2 ^ 2 ^ k = a := pow_eq_self_of_isField hF haβ
  have h1 := pow_two_pow_sub_one_eq_one ha0 haQ
  have hcop : Nat.Coprime p (2 ^ 2 ^ k - 1) := by
    rw [hpk, ← hQdef]; exact coprime_add_one_sub_one hQe hQ2
  obtain ⟨m, hm⟩ := exists_pow_pow_eq_of_pow_eq_one h1 hcop
  exact hna _ ((hF.toIsRing.pow_lt haβ).trans hβκ) hm

/-- **`L1977 (4.3)` — proved from (1.6)–(1.8), (2.1) and the C++-facing lemmas.**
If `Q(f(p)) = {q}` with `q` odd, then `κ_{f(p)}` is a `p`-th power in `κ_p`, i.e. the excess
is `≥ 1`. This is exactly the soundness of `excess()`'s starting guess 1. -/
theorem rule_4_3 {p q : ℕ} [hpF : Fact p.Prime] (hp2 : p ≠ 2)
    (hQ : kappaSet degKappaH (ordTwo p) = [q]) (hq : Odd q) :
    ∃ b < kappa p, b ^ p = kappaH (ordTwo p) := by
  have hp : p.Prime := hpF.out
  have hf2 := two_le_ordTwo (p := p) hp2
  have hqmem : q ∈ kappaSet degKappaH (ordTwo p) := by simp [hQ]
  have hpp : IsPrimePow q := (mem_kappaSet degKappaH hqmem).2 hf2
  set ℓ := q.minFac with hℓdef
  set n := q.factorization ℓ with hndef
  have hqe : ℓ ^ n = q := hpp.minFac_pow_factorization_eq
  have hℓ : ℓ.Prime := Nat.minFac_prime hpp.ne_one
  have hn : n ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hqe; exact hpp.ne_one hqe.symm
  have hℓ2 : ℓ ≠ 2 := by
    intro h2
    have : 2 ∣ q := h2 ▸ Nat.minFac_dvd q
    exact (Nat.not_even_iff_odd.mpr hq) (even_iff_two_dvd.mpr this)
  -- κ_{f(p)} = κ_q
  have hK : kappaH (ordTwo p) = kappa q := by
    rw [kappaH_eq_sum hf2, hQ]; simp
  -- ℓ < p, since ℓ ∣ f(p) ∣ p - 1
  have hℓp : ℓ < p := by
    have h1 : ℓ ∣ p - 1 := (minFac_dvd_of_mem_kappaSet degKappaH hqmem).trans
      (ordTwo_dvd_sub_one hp2)
    have h2 := hp.two_le
    have := Nat.le_of_dvd (by omega) h1
    omega
  -- facts about α_ℓ from (1.7)/(1.8)
  obtain ⟨hαlt, -⟩ := alpha_spec hℓ hℓ2
  have hαdeg : deg (alpha ℓ) ≠ 0 :=
    (deg_ne_zero_iff_lt_closure _).mpr (hαlt.trans (kappa_lt_closure hℓ.isPrimePow))
  have hℓd : ¬ ℓ ∣ deg (alpha ℓ) := by
    have := ((lt_kappa_iff hℓ one_ne_zero hαdeg).mp (by simpa using hαlt)).2
    simpa using this
  have hκpow : kappa q ^ q = alpha ℓ := by
    rw [← hqe]; exact kappa_pow_self hℓ hℓ2 (Nat.one_le_iff_ne_zero.mpr hn)
  have hκ0 : kappa q ≠ 0 := by
    intro h0
    rw [h0, zero_pow hpp.ne_zero] at hκpow
    exact alpha_ne_zero hℓ hℓ2 hκpow.symm
  -- the proved C++-facing theorem does the rest
  obtain ⟨k, hk⟩ := excess_guess_one_sound (K := Nimber) hp2 degKappaH hqmem hκ0 hκpow hℓd
  refine ⟨kappa q ^ k, ?_, by rw [hk, hK]⟩
  have hqp : kappa q < kappa p := by
    rw [← hqe]; exact kappa_lt_kappa_of_lt hℓ hp hn hℓp
  exact (isField_kappa hp.isPrimePow).toIsRing.pow_lt hqp

/-! ### Consequences for `p = 3` and `f(p) = 2·3^k` -/

/-- `d(∗2) = 2`. -/
theorem deg_two : deg (∗2 : Nimber.{0}) = 2 := by
  have := deg_natCast (x := 2) (j := 1) le_rfl (by norm_num) (by norm_num)
  simpa using this

theorem two_lt_kappa_three : (∗2 : Nimber.{0}) < kappa 3 := by
  rw [kappa_three, OrderIso.lt_iff_lt]; exact_mod_cast natCast_lt_omega0 2

/-- `α_3 = ∗2` (`alpha_records.txt`: `α_3 = 2`). **Proved from (3.6) and `deg_natCast`**:
`0` and `1` are cubes, and `∗2` fails the cube test in `2^2`: `(∗2)^((4-1)/3) = ∗2 ≠ 1`. -/
theorem alpha_three : alpha 3 = ∗2 := by
  have hnot : ∀ b < kappa 3, b ^ 3 ≠ (∗2 : Nimber.{0}) := by
    intro b hb hb3
    have h := (isPthPower_iff Nat.prime_three (by norm_num) two_lt_kappa_three
      (by simp) (by rw [deg_two]; norm_num)).mp ⟨b, hb, hb3⟩
    rw [deg_two] at h
    norm_num at h
  have hmem : (∗2 : Nimber.{0}) ∈ {a | a < kappa 3 ∧ ∀ b < kappa 3, b ^ 3 ≠ a} :=
    ⟨two_lt_kappa_three, hnot⟩
  refine le_antisymm (csInf_le' hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro a ⟨ha, hna⟩
  by_contra hlt
  rcases lt_two_iff.mp (not_le.mp hlt) with rfl | rfl
  · exact hna 0 ha (by simp)
  · exact hna 1 ha (by simp)

theorem deg_alpha_three : deg (alpha 3) = 2 := by rw [alpha_three, deg_two]

theorem maxPowMinPrimeDiv_two_mul_three_pow {k : ℕ} :
    maxPowMinPrimeDiv (2 * 3 ^ k) = 2 := by
  have hmin : (2 * 3 ^ k).minFac = 2 := Nat.minFac_eq_two_iff _ |>.mpr (dvd_mul_right 2 _)
  rw [maxPowMinPrimeDiv, hmin, Nat.factorization_mul two_ne_zero (pow_ne_zero _ (by norm_num)),
    Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
  simp

theorem maxPowMinPrimeDiv_three_pow {k : ℕ} (hk : k ≠ 0) :
    maxPowMinPrimeDiv (3 ^ k) = 3 ^ k := by
  rw [maxPowMinPrimeDiv, Nat.prime_three.pow_minFac hk, Nat.prime_three.factorization_pow]
  simp

/-- `Q(2·3^k) = {3^k}`, because `2 ∣ d(κ_{3^k}) = 3^k · d(α_3) = 3^k · 2`. -/
theorem kappaSet_two_mul_three_pow {k : ℕ} (hk : 1 ≤ k) :
    kappaSet degKappaH (2 * 3 ^ k) = [3 ^ k] := by
  have hk0 : k ≠ 0 := by omega
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hdiv : 2 * 3 ^ k / 2 = 3 ^ k := by omega
  have hdeg : 2 ∣ degKappaH (3 ^ k) := by
    rw [degKappaH, kappaH_prime_pow (Nat.prime_three.isPrimePow.pow hk0),
      deg_kappa_odd Nat.prime_three (by norm_num) hk, deg_alpha_three]
    exact dvd_mul_left 2 _
  rw [kappaSet, dite_eq_left ⟨by omega, by rw [maxPowMinPrimeDiv_two_mul_three_pow]; omega⟩]
  simp only [maxPowMinPrimeDiv_two_mul_three_pow, hdiv, ite_eq_left hdeg]
  rw [kappaSet, dite_eq_right (by rw [maxPowMinPrimeDiv_three_pow hk0]; simp)]

/-- `L1977 (4.4)`, case `m = 0`: if `f(p) = 2·3^k`, `κ_{f(p)}` is a `p`-th power in `κ_p`.
**Proved** from `rule_4_3`, since `Q(2·3^k) = {3^k}`. -/
theorem rule_4_4_zero {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hf : ordTwo p = 2 * 3 ^ k) :
    ∃ b < kappa p, b ^ p = kappaH (ordTwo p) := by
  have : Fact p.Prime := ⟨hp⟩
  refine rule_4_3 hp2 (q := 3 ^ k) ?_ (Odd.pow (by decide))
  rw [hf]; exact kappaSet_two_mul_three_pow hk

/-- `3^(j+1) ∣ 2^(3^j) + 1`, i.e. `2^(3^j) ≡ -1 (mod 3^(j+1))`. -/
theorem three_pow_dvd_two_pow_add_one (j : ℕ) : 3 ^ (j + 1) ∣ 2 ^ 3 ^ j + 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    have ha : ((2 : ℤ) ^ 3 ^ j) = 3 ^ (j + 1) * t - 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) ht
      push_cast at this; linarith
    have h : ((2 ^ 3 ^ (j + 1) + 1 : ℕ) : ℤ) =
        ((3 ^ (j + 1 + 1) : ℕ) : ℤ) * (3 ^ (2 * j + 1) * t ^ 3 - 3 ^ (j + 1) * t ^ 2 + t) := by
      push_cast
      rw [pow_succ 3 j, pow_mul, ha]; ring
    exact Int.natCast_dvd_natCast.mp ⟨_, h⟩

/-- Bezout for `p`-th powers: if `x^e = w^p` with `gcd(p, e) = 1` and `x ≠ 0`, then `x` is the
`p`-th power of `w^u / x^v` for some `u, v`. -/
theorem exists_pow_eq_of_pow_eq {K : Type*} [Field K] {x w : K} {p e : ℕ} (hp : 1 < p)
    (hcop : Nat.Coprime e p) (hx : x ≠ 0) (he : x ^ e = w ^ p) :
    ∃ u v : ℕ, (w ^ u / x ^ v) ^ p = x := by
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp
  obtain ⟨v, hv⟩ : ∃ v, e * u = p * v + 1 :=
    ⟨e * u / p, by have := Nat.div_add_mod (e * u) p; rw [hu] at this; omega⟩
  refine ⟨u, v, ?_⟩
  rw [div_pow, ← pow_mul, ← pow_mul, mul_comm u p, pow_mul, ← he, ← pow_mul,
    mul_comm v p, div_eq_iff (pow_ne_zero _ hx), hv, pow_succ, mul_comm]

/-- The small nonzero nimbers `1, 2, 3` (the field `2^2`) are cube roots of unity. -/
theorem natCast_pow_three {m : ℕ} (hm0 : m ≠ 0) (hm : m < 4) :
    (∗(m : Ordinal) : Nimber.{0}) ^ 3 = 1 := by
  have h0 : (∗(m : Ordinal) : Nimber.{0}) ≠ 0 := by
    intro h; have := congrArg Nimber.val h; simp at this; omega
  rcases eq_or_ne m 1 with rfl | hm1
  · simp
  have hdeg : deg (∗(m : Ordinal) : Nimber.{0}) = 2 ^ 1 :=
    deg_natCast le_rfl (by norm_num; omega) (by norm_num; omega)
  have h4 : (∗(m : Ordinal) : Nimber.{0}) ^ 2 ^ 2 = ∗(m : Ordinal) :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [hdeg]; norm_num)
  simpa using pow_two_pow_sub_one_eq_one h0 h4

/-- `L1977 (4.4)`, cases `m = 1, 2, 3`. With `κ = κ_{3^k}`, `κ^(3^k) = α_3 = ∗2` and
`2^(3^k) ≡ -1 (mod 3^(k+1))` give `κ^(2^(3^k)) = κ⁻¹`, so the automorphism `x ↦ x^(2^(3^k))`
sends `x = κ + m` to `κ⁻¹ + m² = x · m² / κ`. Hence `x^(2^(3^k) - 1) = m² / κ`, a `p`-th power
(`κ` by the `m = 0` case, `m²` since `m³ = 1`), and `p ∤ 2^(3^k) - 1` because `f(p) = 2·3^k`. -/
theorem rule_4_4_pos {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hf : ordTwo p = 2 * 3 ^ k) (hm0 : m ≠ 0) (hm : m < 4) :
    ∃ b < kappa p, b ^ p = ∗((kappaH (ordTwo p)).val + m) := by
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : k ≠ 0 := by omega
  have hF := isField_kappa hp.isPrimePow
  set κ : Nimber := kappa (3 ^ k) with hκdef
  -- `κ_{f(p)} = κ_{3^k}`
  have hK : kappaH (ordTwo p) = κ := by
    rw [kappaH_eq_sum (by rw [hf]; have := Nat.one_le_pow k 3 (by norm_num); omega), hf,
      kappaSet_two_mul_three_pow hk]
    simp [hκdef]
  -- `∗(κ.val + m) = κ + ∗m`
  have hsum : ∗((kappaH (ordTwo p)).val + m) = κ + ∗(m : Ordinal) := by
    rw [hK, hκdef, kappa_odd_prime_pow Nat.prime_three (by norm_num) hk0]
    simp only [val_of]
    refine of_omega0_opow_add ?_
    refine lt_of_lt_of_le (natCast_lt_omega0 m) (left_le_opow _ ?_)
    exact mul_pos (pow_pos omega0_pos _) (by exact_mod_cast pow_pos (by norm_num) _)
  rw [hsum]
  set x : Nimber := κ + ∗(m : Ordinal) with hxdef
  set c : Nimber := ∗(m : Ordinal) with hcdef
  -- 3 < p, since `f(3) = 2`
  have hp3 : 3 < p := by
    have h1 := Nat.le_of_dvd (by have := hp.two_le; omega) (hf ▸ ordTwo_dvd_sub_one hp2)
    have h2 : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  -- facts about κ
  have hκ3 : κ ^ 3 ^ k = ∗2 := by
    rw [hκdef, kappa_pow_self Nat.prime_three (by norm_num) hk, alpha_three]
  have h23 : (∗2 : Nimber.{0}) ^ 3 = 1 := by
    simp
  have hc3 : c ^ 3 = 1 := natCast_pow_three hm0 hm
  set N : ℕ := 2 ^ 3 ^ k with hNdef
  obtain ⟨t, ht⟩ := three_pow_dvd_two_pow_add_one k
  have hκN : κ ^ N * κ = 1 := by
    rw [← pow_succ, ht, pow_mul, pow_succ, pow_mul, hκ3, h23, one_pow]
  have ht0 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp at ht
    · exact h
  have hcN : c ^ N = c ^ 2 := by
    have : N = 3 * (3 ^ k * t - 1) + 2 := by
      have h1 : 1 ≤ 3 ^ k * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [pow_succ] at ht
      have : N + 1 = 3 * (3 ^ k * t) := by rw [ht]; ring
      omega
    rw [this, pow_add, pow_mul, hc3, one_pow, one_mul]
  -- `x ≠ 0`, since `κ ≥ ω > ∗m`
  have hκω : ∗ω ≤ κ := omega_le_kappa_odd Nat.prime_three (by norm_num) hk0
  have hcω : c < ∗ω := by rw [hcdef, OrderIso.lt_iff_lt]; exact natCast_lt_omega0 m
  have hx0 : x ≠ 0 := by
    intro h
    have : κ = c := by rw [← add_add_cancel κ c, ← hxdef, h, zero_add]
    exact absurd (this ▸ hκω) (not_le.mpr hcω)
  -- the key identity `x^N · κ = x · c²`
  have hxN : x ^ N = κ ^ N + c ^ N := pow_two_pow_add (3 ^ k) κ c
  have hkey : x ^ N * κ = x * c ^ 2 := by
    rw [hxN, hcN, hxdef]; linear_combination hκN - hc3
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hkey' : x ^ (N - 1) * κ = c ^ 2 := by
    have : x * (x ^ (N - 1) * κ) = x * c ^ 2 := by
      rw [← hkey, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hN1]
    exact mul_left_cancel₀ hx0 this
  -- `κ = b^p` (case `m = 0`) and `c² = d^p` (`c⁶ = 1`, `3 ∤ p`)
  obtain ⟨b, hbp, hb⟩ := rule_4_4_zero hp hp2 hk hf
  rw [hK] at hb
  have hκ0 : κ ≠ 0 := by
    intro h; rw [h] at hκω; exact absurd hκω (not_le.mpr (by simp [hcω.trans_le']))
  have hb0 : b ≠ 0 := by rintro rfl; exact hκ0 (by rw [← hb, zero_pow hp.ne_zero])
  have hc6 : (c ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hc3, one_pow]
  have hcop3 : Nat.Coprime p 3 :=
    (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  obtain ⟨j, hj⟩ := exists_pow_pow_eq_of_pow_eq_one hc6 hcop3
  have hxe : x ^ (N - 1) = ((c ^ 2) ^ j / b) ^ p := by
    rw [div_pow, hj, hb, eq_div_iff hκ0, hkey']
  -- `p ∤ 2^(3^k) - 1`
  have hcopN : Nat.Coprime (N - 1) p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_)
    rw [hNdef, dvd_two_pow_sub_one_iff, hf]
    intro h
    have := Nat.le_of_dvd (by positivity) h
    have : 0 < 3 ^ k := by positivity
    omega
  obtain ⟨u, v, huv⟩ := exists_pow_eq_of_pow_eq hp.one_lt hcopN hx0 hxe
  refine ⟨_, ?_, huv⟩
  -- everything lies below the field `κ_p`
  have hωp : ∗ω ≤ kappa p := by
    simpa using omega_le_kappa_odd hp hp2 one_ne_zero
  have hcp : c < kappa p := hcω.trans_le hωp
  have hκp : κ < kappa p := kappa_lt_kappa_of_lt Nat.prime_three hp hk0 hp3
  have hxp : x < kappa p := hF.toIsRing.toIsGroup.add_lt hκp hcp
  have hbp' : b < kappa p := hbp
  exact hF.div_lt (hF.toIsRing.pow_lt (hF.div_lt (hF.toIsRing.pow_lt
    (hF.toIsRing.pow_lt hcp)) hbp')) (hF.toIsRing.pow_lt hxp)

/-- `L1977 (4.4)`: if `f(p) = 2·3^k` (`k ≥ 1`), the excess is `≥ 4`: `[κ_{f(p)} + m]` is a
`p`-th power in `κ_p` for `m = 0, 1, 2, 3`. **Proved**: `m = 0` is `rule_4_4_zero`, and
`m = 1, 2, 3` is `rule_4_4_pos`. -/
theorem rule_4_4 {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hf : ordTwo p = 2 * 3 ^ k) :
    ∀ m < 4, ∃ b < kappa p, b ^ p = ∗((kappaH (ordTwo p)).val + m) := by
  intro m hm
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (hm.trans (by exact_mod_cast natCast_lt_omega0 4))
  have hn : n < 4 := by exact_mod_cast hm
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using rule_4_4_zero hp hp2 hk hf
  · exact rule_4_4_pos hp hp2 hk hf hn0 hn

end TransfiniteNim.Lenstra
