import TransfiniteNim.DegreeShortcut

/-!
# Ties never cancel: `deg (z + y) = lcm` across a Kummer step

`impartial_term_algebra` represents its field as a tower: its basis is the monomials
`∏ κ_c^(e_c)` (`e_c` below the prime of component `c`). So for `q = ℓ^n`, the powers
`1, κ_q, …, κ_q^(q-1)` are independent over the subfield `E` spanned by the monomials in
smaller-prime components, and `κ_q^q = α_ℓ ∈ E` (`KummerStep`). The sums whose degrees
`kappa_set` needs, `κ(g) = κ_{q₁} + κ_{q₂} + …` and `α_p = F + κ_{q₁} + …` (ascending primes),
are built by such steps (`TowerSteps`).

* `pow_two_pow_add_kummer`: if Frobenius^m fixes `z + y`, it fixes `z` and `y`. Write
  `y^(2^m) = b^k · y^s` (`2^m = kr + s`) and compare coefficients of `1, y, y^s` over `E`.
* `deg_add_kummer`: hence `deg (z + y) = lcm (deg z) (deg y)`, so the `ℓ`-adic valuation of
  the degree is exactly the maximum, **even when several summands attain it**.
* `combine2_sound`: `combine_deg_vals` without its "exactly one part at the maximum"
  condition is sound for tower sums. This is what lets the C++ settle ties without `degree()`.

The hypothesis `KummerStep` is about the algebra, not the recursion. It is **proved** for the
sums the C++ forms in `TermAlgebra` (`towerSteps_kappaSet`, `towerSteps_alpha`), so `combine2`
is sound for them with no assumption (`combine2_sound_kappaH`, `combine2_sound_alpha`).
-/

namespace TransfiniteNim

variable {K : Type*} [Field K] [CharP K 2]

/-- One Kummer step of the tower `impartial_term_algebra` is built on: `y` has `r ≥ 2`
independent powers `1, y, …, y^(r-1)` over a subfield `E`, `y^r ∈ E`, and `z ∈ E`. -/
def KummerStep (z y : K) : Prop :=
  ∃ (E : Subfield K) (r : ℕ), 2 ≤ r ∧ z ∈ E ∧ y ^ r ∈ E ∧
    LinearIndependent E (fun i : Fin r => y ^ (i : ℕ))

/-- **Frobenius fixes `z + y` only if it fixes both.** -/
theorem pow_two_pow_add_kummer {z y : K} (h : KummerStep z y) (m : ℕ)
    (hfix : (z + y) ^ 2 ^ m = z + y) : z ^ 2 ^ m = z ∧ y ^ 2 ^ m = y := by
  obtain ⟨E, r, hr, hz, hb, hind⟩ := h
  set b := y ^ r
  set k := 2 ^ m / r
  set s := 2 ^ m % r
  have hs : s < r := Nat.mod_lt _ (by omega)
  have hy : y ^ 2 ^ m = b ^ k * y ^ s := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hZ : z ^ 2 ^ m ∈ E := E.pow_mem hz _
  have hB : b ^ k ∈ E := E.pow_mem hb _
  rw [add_pow_char_pow, hy] at hfix
  -- the relation `(Z - z)·y^0 + B·y^s - 1·y^1 = 0` over `E`
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let is : Fin r := ⟨s, hs⟩
  let Z : E := ⟨z ^ 2 ^ m, hZ⟩ - ⟨z, hz⟩
  let B : E := ⟨b ^ k, hB⟩
  let g : Fin r → E := fun i =>
    (if i = i0 then Z else 0) + (if i = is then B else 0) - (if i = i1 then 1 else 0)
  have hsum : ∑ i, g i • y ^ (i : ℕ) = 0 := by
    simp only [Subfield.smul_def, smul_eq_mul, g]
    have e : ∀ i : Fin r, (((if i = i0 then Z else 0) + (if i = is then B else 0) -
        (if i = i1 then 1 else 0) : E) : K) * y ^ (i : ℕ) =
        (if i = i0 then (Z : K) * y ^ (i : ℕ) else 0) + (if i = is then (B : K) * y ^ (i : ℕ) else 0)
          - (if i = i1 then y ^ (i : ℕ) else 0) := by
      intro i; split_ifs <;> simp [add_mul, sub_mul]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [Z, B, i0, i1, is, Subfield.coe_sub, pow_zero, mul_one, pow_one]
    rw [sub_eq_zero]
    linear_combination hfix
  have hall := (Fintype.linearIndependent_iff.mp hind) g hsum
  have hg1 := hall i1
  have hs1 : s = 1 := by
    by_contra hne
    have h1s : i1 ≠ is := fun h => hne (congrArg Fin.val h).symm
    have h10 : i1 ≠ i0 := fun h => by simp [i1, i0, Fin.ext_iff] at h
    simp [g, h1s, h10] at hg1
  have his : is = i1 := Fin.ext hs1
  have hB1 : b ^ k = 1 := by
    have : B - 1 = 0 := by simpa [g, his, show i1 ≠ i0 from fun h => by simp [i1, i0, Fin.ext_iff] at h] using hg1
    have := congrArg Subtype.val (sub_eq_zero.mp this)
    simpa [B] using this
  have hg0 := hall i0
  have hZ0 : z ^ 2 ^ m = z := by
    have h0s : i0 ≠ is := by rw [his]; exact fun h => by simp [i1, i0, Fin.ext_iff] at h
    have h01 : i0 ≠ i1 := fun h => by simp [i1, i0, Fin.ext_iff] at h
    have : Z = 0 := by simpa [g, h0s, h01] using hg0
    have := congrArg Subtype.val this
    simpa [Z, sub_eq_zero] using this
  refine ⟨hZ0, ?_⟩
  rw [hy, hB1, hs1, one_mul, pow_one]

/-- **`deg (z + y) = lcm (deg z) (deg y)`** across a Kummer step: ties never cancel. -/
theorem deg_add_kummer {z y : K} (h : KummerStep z y) : deg (z + y) = Nat.lcm (deg z) (deg y) := by
  refine Nat.dvd_antisymm (deg_add_dvd_lcm z y) ?_
  obtain ⟨h1, h2⟩ := pow_two_pow_add_kummer h _ ((pow_two_pow_eq_self_iff _ _).mpr dvd_rfl)
  exact Nat.lcm_dvd ((pow_two_pow_eq_self_iff _ _).mp h1) ((pow_two_pow_eq_self_iff _ _).mp h2)

theorem factorization_deg_add_kummer' {z y : K} (h : KummerStep z y) (hz : deg z ≠ 0)
    (hy : deg y ≠ 0) (ℓ : ℕ) :
    (deg (z + y)).factorization ℓ = max ((deg z).factorization ℓ) ((deg y).factorization ℓ) := by
  rw [deg_add_kummer h, Nat.factorization_lcm hz hy, Finsupp.sup_apply]

theorem factorization_deg_add_kummer [Finite K] {z y : K} (h : KummerStep z y) (ℓ : ℕ) :
    (deg (z + y)).factorization ℓ = max ((deg z).factorization ℓ) ((deg y).factorization ℓ) :=
  factorization_deg_add_kummer' h (deg_ne_zero z) (deg_ne_zero y) ℓ

/-- A sum built by successive Kummer steps, as `κ(g) = κ_{q₁} + κ_{q₂} + …` (ascending primes)
and `α_p = F + κ_{q₁} + …` are in `impartial_term_algebra`. -/
def TowerSteps : K → List K → Prop
  | _, [] => True
  | s, y :: L => KummerStep s y ∧ TowerSteps (s + y) L

/-- `combine_deg_vals` **without** the "exactly one part attains the maximum" condition:
the result is exact iff every part attaining the maximum is exact. -/
def combineStep2 (st : ℕ × Bool) (x : DegVal) : ℕ × Bool :=
  if st.1 < x.v then (x.v, x.exact)
  else if x.v = st.1 then (st.1, st.2 && x.exact)
  else st

def combine2 (L : List DegVal) : DegVal :=
  if L.all (·.ok) then
    let st := L.foldl combineStep2 (0, true)
    ⟨true, st.1, st.1 == 0 || st.2⟩
  else ⟨false, 0, false⟩

def Inv2 (ℓ : ℕ) (st : ℕ × Bool) (s : K) : Prop :=
  (deg s).factorization ℓ ≤ st.1 ∧ (st.2 = true → (deg s).factorization ℓ = st.1)

omit [CharP K 2] in
theorem inv2_step {ℓ : ℕ} {st : ℕ × Bool} {s y : K} {x : DegVal} (hinv : Inv2 ℓ st s)
    (hok : x.ok = true) (hsd : x.Sound ℓ (deg y))
    (hmax : (deg (s + y)).factorization ℓ =
      max ((deg s).factorization ℓ) ((deg y).factorization ℓ)) :
    Inv2 ℓ (combineStep2 st x) (s + y) := by
  obtain ⟨V, e⟩ := st
  obtain ⟨h1, h2⟩ := hinv
  obtain ⟨hy1, hy2⟩ := hsd hok
  simp only at h1 h2
  unfold combineStep2
  split_ifs with hlt heq
  · refine ⟨by rw [hmax]; omega, fun he => ?_⟩
    have := hy2 he; rw [hmax]; dsimp only; omega
  · refine ⟨by rw [hmax]; dsimp only; omega, fun he => ?_⟩
    simp only [Bool.and_eq_true] at he
    have a := h2 he.1; have b := hy2 he.2
    rw [hmax]; dsimp only; omega
  · refine ⟨by rw [hmax]; omega, fun he => ?_⟩
    have a := h2 he; rw [hmax]; omega

theorem inv2_foldl' {ℓ : ℕ} :
    ∀ (L : List (DegVal × K)) (st : ℕ × Bool) (s : K), Inv2 ℓ st s → deg s ≠ 0 →
      TowerSteps s (L.map Prod.snd) →
      (∀ y ∈ L, y.1.ok = true ∧ y.1.Sound ℓ (deg y.2) ∧ deg y.2 ≠ 0) →
      Inv2 ℓ ((L.map Prod.fst).foldl combineStep2 st) (s + (L.map Prod.snd).sum)
  | [], st, s, h, _, _, _ => by simpa using h
  | y :: L, st, s, h, hs0, hT, hL => by
    obtain ⟨hok, hsd, hy0⟩ := hL y (by simp)
    obtain ⟨hK, hT'⟩ := hT
    have hsy : deg (s + y.2) ≠ 0 := by
      rw [deg_add_kummer hK]; exact Nat.lcm_ne_zero hs0 hy0
    have := inv2_foldl' L _ _
      (inv2_step h hok hsd (factorization_deg_add_kummer' hK hs0 hy0 ℓ)) hsy hT'
      (fun z hz => hL z (by simp [hz]))
    simpa [add_assoc] using this

/-- **The tie-free `combine_deg_vals` is sound for tower sums.** Parts `(x₀, z) :: L`, where
the summands after the first are added by Kummer steps and all have nonzero degree (automatic
in a finite field: `combine2_sound`). -/
theorem combine2_sound' {ℓ : ℕ} (x0 : DegVal) (z : K) (L : List (DegVal × K))
    (hT : TowerSteps z (L.map Prod.snd)) (h0 : x0.Sound ℓ (deg z))
    (hL : ∀ y ∈ L, y.1.Sound ℓ (deg y.2)) (hz0 : deg z ≠ 0) (hL0 : ∀ y ∈ L, deg y.2 ≠ 0) :
    (combine2 (x0 :: L.map Prod.fst)).Sound ℓ (deg (z + (L.map Prod.snd).sum)) := by
  intro hok
  unfold combine2 at hok ⊢
  split_ifs at hok ⊢ with hall
  dsimp only at hok ⊢
  simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true, List.mem_map] at hall
  obtain ⟨hok0, hall⟩ := hall
  have hinit : Inv2 ℓ (combineStep2 (0, true) x0) z := by
    obtain ⟨a, b⟩ := h0 hok0
    unfold combineStep2; split_ifs with h1 h2
    · exact ⟨a, b⟩
    · refine ⟨by dsimp only; omega, fun _ => by dsimp only; omega⟩
    · omega
  have := inv2_foldl' L _ _ hinit hz0 hT
    (fun y hy => ⟨hall _ ⟨y, hy, rfl⟩, hL y hy, hL0 y hy⟩)
  rw [List.foldl_cons]
  obtain ⟨hle, hex⟩ := this
  refine ⟨hle, fun he => ?_⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at he
  rcases he with h0' | he
  · rw [h0'] at hle ⊢; omega
  · exact hex he

/-- `combine2_sound'` in a finite field, where every degree is nonzero. -/
theorem combine2_sound [Finite K] {ℓ : ℕ} (x0 : DegVal) (z : K) (L : List (DegVal × K))
    (hT : TowerSteps z (L.map Prod.snd)) (h0 : x0.Sound ℓ (deg z))
    (hL : ∀ y ∈ L, y.1.Sound ℓ (deg y.2)) :
    (combine2 (x0 :: L.map Prod.fst)).Sound ℓ (deg (z + (L.map Prod.snd).sum)) :=
  combine2_sound' x0 z L hT h0 hL (deg_ne_zero z) (fun y _ => deg_ne_zero y.2)

end TransfiniteNim
