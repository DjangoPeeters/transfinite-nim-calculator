import TransfiniteNim.FiniteNimber

/-!
# The square of a Fermat 2-power: `F² = F + F/2`

For `F = ∗(2^(2^m))` (Conway, ONAG ch. 6; Lenstra 1977 eq. (1.5)):

* `fermat_sq`: `F_m ^ 2 = F_m + ∗(2^(2^m - 1))`, i.e. in ordinary arithmetic `F^2 = 3F/2`;
* `prod_fermat`: `∗(2^(2^m - 1)) = ∏_{i < m} F_i` (nim product).

**Proof.** Write `℘ r = r² + r` (the Artin–Schreier map).

1. `sq_eq_add_of_asData`: if `c < F` is the least value missed by `℘` on the finite field
   `F`, then CombinatorialGames' least root-free polynomial of `F` is `X² + X + c`, and the
   simplest-extension theorem (`IsRing.isRoot_leastNoRoots_of_eq`) gives `F² + F + c = 0`.
2. `asData_sq`: with `G² = G + c`, every `x < ∗(G·G)` is `G·a + b` (`a, b < G`, ordinal =
   nim arithmetic), and `℘(G·a + b) = G·℘(a) + (a²c + ℘(b))`. Carrying along "every `w < G`
   has `w` or `w + c` in the image of `℘`" (`ASData.cover`), the least missed value of the
   next field is `G·c`.

Starting from `F_0 = ∗2`, `c = 1`, this gives `c_m = ∗(2^(2^m - 1))`. Everything here is
`sorry`-free and only uses CombinatorialGames' `leastNoRoots` API plus `isField_two_two_pow`.
-/

open Nimber Ordinal Polynomial Order

namespace TransfiniteNim

universe u

/-- `c` is the least value missed by `r ↦ r² + r` on `Iio G`, and `w` or `w + c` is always hit. -/
structure ASData (G c : Nimber.{u}) : Prop where
  lt : c < G
  not_mem : ∀ r < G, r ^ 2 + r ≠ c
  least : ∀ d < c, ∃ r < G, r ^ 2 + r = d
  cover : ∀ w < G, (∃ r < G, r ^ 2 + r = w) ∨ (∃ r < G, r ^ 2 + r = w + c)

/-- Finite nimber fields are perfect: every `y < ∗N` is a square of some `r < ∗N`. -/
theorem exists_sq_eq {N : ℕ} (h : IsField (∗(N : Ordinal.{u}))) {y : Nimber.{u}}
    (hy : y < ∗(N : Ordinal.{u})) : ∃ r < ∗(N : Ordinal.{u}), r ^ 2 = y := by
  set F := ∗(N : Ordinal.{u}) with hFdef
  have hN : N ≠ 0 := by
    rintro rfl; exact h.toIsRing.toIsGroup.ne_zero (by simp [hFdef])
  have : Finite (Set.Iio F) :=
    Nat.finite_of_card_ne_zero (by rw [hFdef, natCard_Iio_natCast]; exact hN)
  let g : Set.Iio F → Set.Iio F := fun r => ⟨r.1 ^ 2, h.toIsRing.pow_lt r.2⟩
  have hinj : Function.Injective g := by
    intro r s hrs
    have hrs' : r.1 ^ 2 = s.1 ^ 2 := congrArg Subtype.val hrs
    apply Subtype.ext
    have h2 : (r.1 + s.1) ^ 2 = 0 := by rw [CharTwo.add_sq, hrs', add_self]
    exact add_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  obtain ⟨r, hr⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨y, hy⟩
  exact ⟨r.1, r.2, congrArg Subtype.val hr⟩

/-- **Step 1.** If `c` is the least value missed by `℘` on the finite field `F`, then
`F² = F + c`. -/
theorem sq_eq_add_of_asData {N : ℕ} (h : IsField (∗(N : Ordinal.{u}))) {c : Nimber.{u}}
    (hc : ASData (∗(N : Ordinal.{u})) c) :
    (∗(N : Ordinal.{u})) ^ 2 = ∗(N : Ordinal.{u}) + c := by
  set F := ∗(N : Ordinal.{u}) with hFdef
  have h0 : (0 : Nimber) < F := h.toIsRing.toIsGroup.zero_lt
  have h1 : (1 : Nimber) < F := h.toIsRing.one_lt
  set p : Nimber.{u}[X] := C 1 * X ^ 2 + C 1 * X + C c with hpdef
  have hdeg : p.degree = 2 := degree_quadratic one_ne_zero
  have hcoeff : ∀ k, p.coeff k < F := by
    intro k
    simp only [hpdef, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, one_mul]
    refine h.toIsRing.toIsGroup.add_lt (h.toIsRing.toIsGroup.add_lt ?_ ?_) ?_ <;>
      split_ifs <;> first | exact h0 | exact h1 | exact hc.lt
  have hnr : ∀ r < F, ¬ p.IsRoot r := by
    intro r hr hpr
    apply hc.not_mem r hr
    rw [IsRoot, hpdef] at hpr
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul] at hpr
    exact add_eq_zero.mp hpr
  have hle := leastNoRoots_le_of_not_isRoot (x := F) (by rw [hdeg]; norm_num) hcoeff hnr
  have hge : (p : WithTop Nimber.{u}[X]) ≤ leastNoRoots F := by
    apply h.le_leastNoRoots_of_exists_isRoot
    rw [hpdef, Lex.forall_lt_quadratic]
    refine ⟨fun d hd _ _ => ?_, fun b hb d _ hcf => ?_, fun a ha _ _ hdeg' _ => ?_⟩
    · obtain ⟨r, hr, hrd⟩ := hc.least d hd
      refine ⟨r, hr, ?_⟩
      rw [IsRoot]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul]
      rw [hrd, add_self]
    · obtain rfl : b = 0 := Nimber.lt_one_iff.1 hb
      have hdF : d < F := by simpa using hcf 0
      obtain ⟨r, hr, hrd⟩ := exists_sq_eq h hdF
      refine ⟨r, hr, ?_⟩
      rw [IsRoot]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul, zero_mul, add_zero]
      rw [hrd, add_self]
    · obtain rfl : a = 0 := Nimber.lt_one_iff.1 ha
      absurd hdeg'.not_ge
      rw [map_zero, zero_mul, zero_add]
      exact degree_linear_le
  have heq : leastNoRoots F = p := le_antisymm hle hge
  have hroot := h.toIsRing.isRoot_leastNoRoots_of_eq heq
  rw [IsRoot, hpdef] at hroot
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul] at hroot
  have hFc : F ^ 2 + F = c := add_eq_zero.mp hroot
  calc F ^ 2 = F ^ 2 + F + F := by rw [add_assoc, add_self, add_zero]
    _ = F + c := by rw [hFc, add_comm]

/-- `x + y + (v + x + y) = v` in characteristic 2. -/
private theorem add_add_add_cancel (x y v : Nimber.{u}) : x + y + (v + x + y) = v := by
  calc x + y + (v + x + y) = v + (x + x) + (y + y) := by ring
    _ = v := by simp [add_self]

/-- **Step 2.** If `G` is a field with `G² = G + c` and `c` is the least value missed by `℘`
on `G`, then `G·c` is the least value missed by `℘` on the field `∗(G·G)`. -/
theorem asData_sq {G c : Nimber.{u}} (hG : IsField G) (hc : ASData G c)
    (hsq : G ^ 2 = G + c) : ASData (∗(G.val * G.val)) (G * c) := by
  set F := ∗(G.val * G.val) with hFdef
  have hG0 : G.val ≠ 0 := by
    intro h0; exact hG.toIsRing.toIsGroup.ne_zero (by rw [← of_val G, h0]; rfl)
  have h1 : (1 : Nimber) < G := hG.toIsRing.one_lt
  have hadd := hG.toIsRing.toIsGroup.add_lt
  have hmulG := hG.toIsRing.mul_lt
  have hpowG : ∀ {a : Nimber}, a < G → a ^ 2 < G := fun ha => hG.toIsRing.pow_lt ha
  -- `G·a + b` is ordinal arithmetic
  have hrep : ∀ {a b : Nimber}, a < G → b < G → ∗(G.val * a.val + b.val) = G * a + b := by
    intro a b ha hb
    rw [hG.toIsRing.toIsGroup.mul_add_eq_of_lt hb, IsField.mul_eq_of_lt hG.toIsRing hG le_rfl ha]
  have hlt : ∀ {a b : Nimber}, a < G → b < G → G * a + b < F := by
    intro a b ha hb
    rw [← hrep ha hb, hFdef, OrderIso.lt_iff_lt]
    exact mul_add_lt hb ha
  have hdecomp : ∀ x < F, ∃ a < G, ∃ b < G, x = G * a + b := by
    intro x hx
    have hxv : x.val < G.val * G.val := by
      rwa [hFdef, ← OrderIso.lt_iff_lt val, val_of] at hx
    have ha : ∗(x.val / G.val) < G := by
      rw [← of_val G, OrderIso.lt_iff_lt]; exact (Ordinal.lt_mul_iff_div_lt hG0).mp hxv
    have hb : ∗(x.val % G.val) < G := by
      rw [← of_val G, OrderIso.lt_iff_lt]; exact Ordinal.mod_lt _ hG0
    refine ⟨_, ha, _, hb, ?_⟩
    rw [← hrep ha hb]
    simp only [val_of]
    rw [Ordinal.div_add_mod, of_val]
  have hinj : ∀ {a b a' b' : Nimber}, a < G → b < G → a' < G → b' < G →
      G * a + b = G * a' + b' → a = a' ∧ b = b' := by
    intro a b a' b' ha hb ha' hb' h
    rw [← hrep ha hb, ← hrep ha' hb'] at h
    have h' := congrArg val h
    simp only [val_of] at h'
    have hb0 : b.val < G.val := val.lt_iff_lt.2 hb
    have hb0' : b'.val < G.val := val.lt_iff_lt.2 hb'
    have hdiv := congrArg (· / G.val) h'
    have hmod := congrArg (· % G.val) h'
    simp only [Ordinal.mul_add_div _ hG0, Ordinal.div_eq_zero_of_lt hb0,
      Ordinal.div_eq_zero_of_lt hb0', add_zero] at hdiv
    simp only [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hb0,
      Ordinal.mod_eq_of_lt hb0'] at hmod
    exact ⟨val.injective hdiv, val.injective hmod⟩
  -- the Artin–Schreier map on `G·a + b`
  have hwp : ∀ a b : Nimber, (G * a + b) ^ 2 + (G * a + b) =
      G * (a ^ 2 + a) + (a ^ 2 * c + (b ^ 2 + b)) := by
    intro a b
    rw [CharTwo.add_sq, mul_pow, hsq]; ring
  have hwp1 : ∀ a : Nimber, (a + 1) ^ 2 + (a + 1) = a ^ 2 + a := by
    intro a
    rw [CharTwo.add_sq, one_pow]
    calc a ^ 2 + 1 + (a + 1) = a ^ 2 + a + (1 + 1) := by ring
      _ = a ^ 2 + a := by rw [add_self, add_zero]
  have hsq1 : ∀ a : Nimber, (a + 1) ^ 2 * c = a ^ 2 * c + c := by
    intro a; rw [CharTwo.add_sq, one_pow]; ring
  -- every `G·℘(a) + v` is hit
  have hL : ∀ a < G, ∀ v < G, ∃ r < F, r ^ 2 + r = G * (a ^ 2 + a) + v := by
    intro a ha v hv
    have hw : v + a ^ 2 * c < G := hadd hv (hmulG (hpowG ha) hc.lt)
    rcases hc.cover _ hw with ⟨b, hb, hbw⟩ | ⟨b, hb, hbw⟩
    · refine ⟨G * a + b, hlt ha hb, ?_⟩
      rw [hwp, hbw]
      congr 1
      rw [add_comm v, ← add_assoc, add_self, zero_add]
    · refine ⟨G * (a + 1) + b, hlt (hadd ha h1) hb, ?_⟩
      rw [hwp, hwp1, hsq1, hbw]
      congr 1
      exact add_add_add_cancel _ _ _
  have hC : G * c < F := by simpa using hlt hc.lt hG.toIsRing.toIsGroup.zero_lt
  refine ⟨hC, ?_, ?_, ?_⟩
  · intro r hr hrc
    obtain ⟨a, ha, b, hb, rfl⟩ := hdecomp r hr
    rw [hwp] at hrc
    have := (hinj (hadd (hpowG ha) ha) (hadd (hmulG (hpowG ha) hc.lt) (hadd (hpowG hb) hb))
      hc.lt hG.toIsRing.toIsGroup.zero_lt (by rw [hrc, add_zero])).1
    exact hc.not_mem a ha this
  · intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ := hdecomp d (hd.trans hC)
    have huc : u < c := by
      by_contra hcu
      replace hcu := not_lt.mp hcu
      rw [← hrep hu hv, ← add_zero (G * c), ← hrep hc.lt hG.toIsRing.toIsGroup.zero_lt,
        OrderIso.lt_iff_lt] at hd
      rw [show val (0 : Nimber) = 0 from rfl, add_zero] at hd
      have hcu' : c.val ≤ u.val := val.le_iff_le.2 hcu
      exact absurd hd (not_lt.mpr ((by gcongr : G.val * c.val ≤ G.val * u.val).trans le_self_add))
    obtain ⟨a, ha, hau⟩ := hc.least u huc
    obtain ⟨r, hr, hrr⟩ := hL a ha v hv
    exact ⟨r, hr, by rw [hrr, hau]⟩
  · intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hdecomp x hx
    rcases hc.cover u hu with ⟨a, ha, hau⟩ | ⟨a, ha, hau⟩
    · obtain ⟨r, hr, hrr⟩ := hL a ha v hv
      exact Or.inl ⟨r, hr, by rw [hrr, hau]⟩
    · obtain ⟨r, hr, hrr⟩ := hL a ha v hv
      refine Or.inr ⟨r, hr, ?_⟩
      rw [hrr, hau]; ring

/-- `F_m = ∗(2^(2^m))`. -/
noncomputable abbrev fermat (m : ℕ) : Nimber.{u} := ∗((2 ^ 2 ^ m : ℕ) : Ordinal.{u})

/-- `∗(2^(2^m - 1))`, half of `F_m`. -/
noncomputable abbrev fermatHalf (m : ℕ) : Nimber.{u} := ∗((2 ^ (2 ^ m - 1) : ℕ) : Ordinal.{u})

theorem fermatHalf_lt (m : ℕ) : fermatHalf.{u} m < fermat.{u} m := by
  rw [OrderIso.lt_iff_lt]
  exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by have := Nat.one_le_two_pow (n := m); omega)

/-- `F_m · ∗(2^(2^m - 1)) = ∗(2^(2^(m+1) - 1))`: a product below a field is ordinal. -/
theorem fermat_mul_fermatHalf (m : ℕ) :
    fermat.{u} m * fermatHalf.{u} m = fermatHalf.{u} (m + 1) := by
  have hF : IsField (fermat.{u} m) := isField_two_two_pow m
  rw [← IsField.mul_eq_of_lt hF.toIsRing hF le_rfl (fermatHalf_lt m)]
  simp only [val_of, fermatHalf]
  congr 1
  have h : (2 ^ 2 ^ m * 2 ^ (2 ^ m - 1) : ℕ) = 2 ^ (2 ^ (m + 1) - 1) := by
    rw [← pow_add]
    congr 1
    have := Nat.one_le_two_pow (n := m)
    rw [pow_succ]; omega
  exact_mod_cast h

theorem fermat_succ (m : ℕ) :
    fermat.{u} (m + 1) = ∗((fermat.{u} m).val * (fermat.{u} m).val) := by
  simp only [fermat, val_of]
  congr 1
  have h : (2 ^ 2 ^ (m + 1) : ℕ) = 2 ^ 2 ^ m * 2 ^ 2 ^ m := by
    rw [← pow_add, ← two_mul, ← pow_succ']
  exact_mod_cast h

theorem asData_fermat (m : ℕ) : ASData (fermat.{u} m) (fermatHalf.{u} m) := by
  induction m with
  | zero =>
    have h2 : fermat.{u} 0 = ∗2 := by simp [fermat]
    have h1 : fermatHalf.{u} 0 = 1 := by simp [fermatHalf]
    rw [h2, h1]
    have hlt2 : ∀ r : Nimber.{u}, r < ∗2 → r ^ 2 + r = 0 := by
      intro r hr
      rcases lt_two_iff.mp hr with rfl | rfl <;> simp [add_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · intro r hr h; rw [hlt2 r hr] at h; exact zero_ne_one h
    · intro d hd
      obtain rfl := Nimber.lt_one_iff.1 hd
      exact ⟨0, by simp, by simp⟩
    · intro w hw
      have h0 : (0 : Nimber.{u}) < ∗2 := by simp
      rcases lt_two_iff.mp hw with rfl | rfl
      · exact Or.inl ⟨0, h0, by simp⟩
      · exact Or.inr ⟨0, h0, by simp [add_self]⟩
  | succ m ih =>
    have hF : IsField (fermat.{u} m) := isField_two_two_pow m
    have hsq := sq_eq_add_of_asData hF ih
    rw [fermat_succ, ← fermat_mul_fermatHalf]
    exact asData_sq hF ih hsq

/-- **`F_m² = F_m + ∗(2^(2^m - 1))`** (Conway: the nim-square of `F = 2^(2^m)` is `3F/2`). -/
theorem fermat_sq (m : ℕ) : fermat.{u} m ^ 2 = fermat.{u} m + fermatHalf.{u} m :=
  sq_eq_add_of_asData (isField_two_two_pow m) (asData_fermat m)

/-- **`∗(2^(2^m - 1)) = ∏_{i < m} F_i`** (nim product). -/
theorem prod_fermat (m : ℕ) : ∏ i ∈ Finset.range m, fermat.{u} i = fermatHalf.{u} m := by
  induction m with
  | zero => simp [fermatHalf]
  | succ m ih => rw [Finset.prod_range_succ, ih, mul_comm, fermat_mul_fermatHalf]

end TransfiniteNim
