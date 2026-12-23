import TransfiniteNim.Sharpness.ThreeAdic
import TransfiniteNim.Sharpness.Constraints

/-!
# Sharpness, part 9: a lower bound for the order of `w` when `f(p) = 3^n`

For `f(p) = 3^n` the excess is `1` iff `w^(Φ/p) ≠ 1`, where `Φ = Φ_{3^n}(2)` and
`w = ∗2·(1 + ∗2·η)/(1 + η)`, `η = κ_{3^n}²` a primitive `3^(n+1)`-th root of unity
(`excess_eq_one_iff_torus3`, `nuH_three_torus`). So any lower bound `B ≤ orderOf w` makes every
prime `p` of order `3^n` with `Φ/p < B` sharp.

The bound comes from a Gao-style counting argument. The Frobenius conjugates of `w` are
`w^(2^i) = c·(1 + c·η^j)/(1 + η^j)` with `j ≡ 2^i (mod 3^(n+1))` and `c ∈ {∗2, ∗3}`, and every
`j` prime to `3` occurs (`exists_two_pow_eq`). For a set `J` of integers prime to `6` with
`2·Σ J < 3^n`, the products over the subsets of `J` are `2^|J|` powers of `w`, and they are
pairwise distinct:

* `eval_ne_zero_of_map_eq`: `η` is not a root of a nonzero polynomial over `GF(4)` of degree
  `< 3^n` (its conjugates `η^(4^i)`, `i < 3^n`, are distinct);
* so two equal products give equal polynomials `∏ (1 + c X^j) · ∏ (1 + X^j)`, and comparing the
  multiplicity of a primitive `j*`-th root of unity, `j*` the largest element where the subsets
  differ, gives a contradiction.

* **`two_pow_card_le_of_pow_eq_one`**: if `w^N = 1` with `N > 0`, then `2^|J| ≤ N`.
* **`excess_eq_one_of_lt_two_pow`**: if `f(p) = 3^n` and `Φ_{3^n}(2)/p < 2^|J|`, the excess of `p`
  is `1`. Taking `J = {j ≡ ±1 mod 6, j ≤ L}` with `L ≈ √(3^(n+1))` gives `|J| ≈ 0.58·√(3^n)`.

The same argument works with exponents in place of subsets (`prod_pow_injective`): the products
`∏ g_j^{a_j}` with `2 ∑ j·a_j < 3^n` are pairwise distinct, because the multiplicity comparison
only needs the largest `j` where two exponent vectors differ.

* **`card_le_of_pow_eq_one`**: for any finite set `S` of such exponent vectors, `ord(w) ≥ |S|`.
* **`excess_eq_one_of_lt_card`**: if `f(p) = 3^n` and `Φ_{3^n}(2)/p < |S|`, the excess is `1`.

Taking `S` to be all vectors on `{j ≤ (3^n − 1)/2 : gcd(j, 6) = 1}`, `|S|` is the number of
partitions of integers `< 3^n/2` into parts prime to `6`, about `2^((π/(3 ln 2))·√(3^n))`
`≈ 2^(1.5·√f)` (for `n = 4, …, 9`: `2^10.7, 2^20.2, 2^37.1, 2^66.5, 2^117.8, 2^207`).
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal Polynomial

/-- Squaring preserves the degree. -/
theorem deg_sq_of_ne_zero {a : Nimber.{0}} (h : deg a ≠ 0) : deg (a ^ 2) = deg a := by
  have hp : a ∈ Function.periodicPts (sq (K := Nimber.{0})) :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.mp (Nat.pos_of_ne_zero h)
  exact Function.minimalPeriod_apply hp

/-- Conjugates `a^(2^i)`, `i < deg a`, are distinct. -/
theorem pow_two_pow_injOn (a : Nimber.{0}) :
    Set.InjOn (fun i : ℕ => a ^ 2 ^ i) (Set.Iio (deg a)) := by
  intro i hi j hj hij
  apply Function.iterate_injOn_Iio_minimalPeriod (f := sq (K := Nimber.{0})) (x := a) hi hj
  simp only [sq_iterate]
  exact hij

/-- The Frobenius `x ↦ x^4`. -/
noncomputable abbrev frob4 : Nimber.{0} →+* Nimber.{0} := iterateFrobenius Nimber.{0} 2 2

theorem frob4_apply (x : Nimber.{0}) : frob4 x = x ^ 4 := by
  rw [iterateFrobenius_def]; norm_num

/-- A polynomial with coefficients in `GF(4)` commutes with `x ↦ x^4`. -/
theorem eval_frob4 {R : Nimber.{0}[X]} (hR : R.map frob4 = R) (x : Nimber.{0}) :
    R.eval (x ^ 4) = (R.eval x) ^ 4 := by
  rw [← frob4_apply, ← frob4_apply]
  conv_lhs => rw [← hR]
  rw [eval_map, eval₂_at_apply]

section ThreePow

variable {n : ℕ} (hn : 1 ≤ n)
include hn

/-- `η = κ_{3^n}²`. -/
noncomputable abbrev etaT (n : ℕ) : Nimber.{0} := (kappa (3 ^ n) : Nimber.{0}) ^ 2

theorem etaT_ne_zero : etaT n ≠ 0 :=
  pow_ne_zero _ (kappa_ne_zero_odd Nat.prime_three (by norm_num) hn)

theorem deg_etaT : deg (etaT n) = 2 * 3 ^ n := by
  rw [etaT, deg_sq_of_ne_zero, deg_kappa_three_pow hn]
  rw [deg_kappa_three_pow hn]; positivity

theorem orderOf_etaT : orderOf (etaT n) = 3 ^ (n + 1) := by
  have hc : (orderOf (kappa (3 ^ n) : Nimber.{0})).Coprime 2 := by
    rw [orderOf_kappa_three_pow (k := n) hn]; exact Nat.Coprime.pow_left _ (by norm_num)
  rw [etaT, hc.orderOf_pow, orderOf_kappa_three_pow (k := n) hn]

/-- `η^(3^n) = ∗3 = ∗2²`, so `η^(1 + 2·3^n) = ∗2·η`. -/
theorem etaT_pow_a : etaT n ^ (1 + 2 * 3 ^ n) = ∗2 * etaT n := by
  have h3 := kappa_pow_three_pow (k := n) hn
  have : etaT n ^ (2 * 3 ^ n) = ∗2 := by
    rw [etaT, ← pow_mul, show 2 * (2 * 3 ^ n) = 3 ^ n * 4 by ring, pow_mul, h3,
      show (4 : ℕ) = 3 + 1 by rfl, pow_succ, two_pow_three, one_mul]
  rw [pow_add, pow_one, this, mul_comm]

/-- **Discrete logarithm.** Every power `η^j` with `3 ∤ j` is a conjugate `η^(2^i)`. -/
theorem exists_two_pow_eq {j : ℕ} (hj : ¬ 3 ∣ j) : ∃ i, etaT n ^ 2 ^ i = etaT n ^ j := by
  classical
  set η := etaT n
  set M := 3 ^ (n + 1)
  have hord : orderOf η = M := orderOf_etaT hn
  set S1 := (Finset.range (2 * 3 ^ n)).image fun i => η ^ 2 ^ i
  set S2 := ((Finset.range M).filter (Nat.Coprime M)).image fun j => η ^ j
  have hdη : deg η = 2 * 3 ^ n := deg_etaT hn
  have hS1 : S1.card = 2 * 3 ^ n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    apply pow_two_pow_injOn η _ _ hab
    · rw [Set.mem_Iio, hdη]; simpa using ha
    · rw [Set.mem_Iio, hdη]; simpa using hb
  have hS2 : S2.card ≤ 2 * 3 ^ n := by
    refine (Finset.card_image_le).trans ?_
    rw [← Nat.totient, Nat.totient_prime_pow Nat.prime_three (by omega)]
    simp only [Nat.add_sub_cancel]; omega
  have hsub : S1 ⊆ S2 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨2 ^ i % M, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    · have : Nat.Coprime M (2 ^ i) := Nat.Coprime.pow _ _ (by norm_num)
      show Nat.gcd M (2 ^ i % M) = 1
      rw [Nat.gcd_comm, ← Nat.gcd_rec]; exact this
    · rw [← hord, pow_mod_orderOf]
  have heq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : η ^ (j % M) ∈ S1 := by
    rw [heq]
    refine Finset.mem_image.mpr ⟨j % M, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    · have : Nat.Coprime M j :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hj)
      show Nat.gcd M (j % M) = 1
      rw [Nat.gcd_comm, ← Nat.gcd_rec]; exact this
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, by rw [hi, ← hord, pow_mod_orderOf]⟩

/-- **`η` has degree `3^n` over `GF(4)`.** -/
theorem eval_ne_zero_of_map_eq {R : Nimber.{0}[X]} (hR : R.map frob4 = R) (h0 : R ≠ 0)
    (hdeg : R.natDegree < 3 ^ n) : R.eval (etaT n) ≠ 0 := by
  classical
  intro hroot
  set η := etaT n
  have hall : ∀ i, R.eval (η ^ 4 ^ i) = 0 := by
    intro i
    induction i with
    | zero => simpa using hroot
    | succ i ih => rw [pow_succ, pow_mul, eval_frob4 hR, ih, zero_pow (by norm_num)]
  set Z := (Finset.range (3 ^ n)).image fun i => η ^ 4 ^ i
  have hZ : Z.card = 3 ^ n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have ha' : 2 * a < 2 * 3 ^ n := by simp at ha; omega
    have hb' : 2 * b < 2 * 3 ^ n := by simp at hb; omega
    have hdη : deg η = 2 * 3 ^ n := deg_etaT hn
    have h := pow_two_pow_injOn η (by rw [Set.mem_Iio, hdη]; exact ha')
      (by rw [Set.mem_Iio, hdη]; exact hb')
      (by simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] using hab)
    omega
  have hsub : Z.val ⊆ R.roots := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
    exact (mem_roots h0).mpr (hall i)
  have := card_le_degree_of_subset_roots hsub
  omega

end ThreePow

/-! ## Root multiplicities -/

theorem rootMultiplicity_C_mul_prod {ι : Type*} (s : Finset ι) (f : ι → Nimber.{0}[X])
    {a ξ : Nimber.{0}} (ha : a ≠ 0) (hf : ∀ i ∈ s, f i ≠ 0) :
    rootMultiplicity ξ (C a * ∏ i ∈ s, f i) = ∑ i ∈ s, rootMultiplicity ξ (f i) := by
  classical
  have hprod : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hprod), rootMultiplicity_C, zero_add]
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfx : f x ≠ 0 := hf x (Finset.mem_insert_self _ _)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hx, rootMultiplicity_mul (mul_ne_zero hfx (Finset.prod_ne_zero_iff.mpr hs)),
      Finset.sum_insert hx, ih hs (Finset.prod_ne_zero_iff.mpr hs)]

/-- `1 + X^j` for odd `j` has simple roots: multiplicity `1` at a `j`-th root of unity. -/
theorem rootMultiplicity_one_add_X_pow {j : ℕ} (hj : ¬ 2 ∣ j) (ξ : Nimber.{0}) :
    rootMultiplicity ξ (1 + X ^ j) = if ξ ^ j = 1 then 1 else 0 := by
  have hj0 : j ≠ 0 := by rintro rfl; exact hj (dvd_zero 2)
  have hcast : (j : Nimber.{0}) ≠ 0 := by
    rw [CharP.cast_eq_mod Nimber.{0} 2, Nat.two_dvd_ne_zero.mp hj]; simp
  have hform : (1 : Nimber.{0}[X]) + X ^ j = X ^ j - C 1 := by
    rw [C_1, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hsep : (X ^ j - C (1 : Nimber.{0})).Separable := separable_X_pow_sub_C 1 hcast one_ne_zero
  have hne : (X ^ j - C (1 : Nimber.{0})) ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hj0) 1
  rw [hform]
  have hle := rootMultiplicity_le_one_of_separable hsep ξ
  split_ifs with h
  · have hpos : 0 < rootMultiplicity ξ (X ^ j - C 1) :=
      (rootMultiplicity_pos hne).mpr (by simp [h])
    omega
  · rw [rootMultiplicity_eq_zero]
    simp [sub_eq_zero, h]

/-- `1 + c X^j` has no root of order prime to `3` when `c³ = 1 ≠ c`. -/
theorem rootMultiplicity_one_add_C_mul_X_pow {j m : ℕ} {c ξ : Nimber.{0}} (hc3 : c ^ 3 = 1)
    (hc1 : c ≠ 1) (hξ : ξ ^ m = 1) (hm : ¬ 3 ∣ m) :
    rootMultiplicity ξ (1 + C c * X ^ j) = 0 := by
  rw [rootMultiplicity_eq_zero]
  simp only [IsRoot, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  intro h
  have hcx : c * ξ ^ j = 1 := by
    have := congrArg (· + 1) h
    simpa [add_comm (1 : Nimber), add_assoc, add_self] using this
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc3
  have hx3 : (ξ ^ j) ^ 3 = 1 := by
    have : ξ ^ j = c⁻¹ := eq_inv_of_mul_eq_one_right hcx
    rw [this, inv_pow, hc3, inv_one]
  have hxm : (ξ ^ j) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hξ, one_pow]
  have hg : Nat.gcd 3 m = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm
  have h1 : ξ ^ j = 1 := by
    have := (pow_gcd_eq_one (a := ξ ^ j) (m := 3) (n := m)).mpr ⟨hx3, hxm⟩
    rwa [hg, pow_one] at this
  apply hc1
  rw [h1, mul_one] at hcx
  exact hcx

/-! ## Counting -/

/-- The bookkeeping behind the multiplicity comparison. -/
theorem sum_dvd_indicator_aux (A B : Finset ℕ) (hpos : ∀ j ∈ A ∪ B, 0 < j) {js : ℕ}
    (hjs : js ∈ A \ B) (hmax : ∀ j ∈ A \ B ∪ B \ A, j ≤ js) :
    (∑ j ∈ A, if js ∣ j then 1 else 0) = (∑ j ∈ B, if js ∣ j then 1 else 0) + 1 := by
  classical
  have key : ∀ j ∈ A \ B ∪ B \ A, js ∣ j → j = js := by
    intro j hj hd
    have hj0 : 0 < j := hpos j (by
      rcases Finset.mem_union.mp hj with h | h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
    exact le_antisymm (hmax j hj) (Nat.le_of_dvd hj0 hd)
  rw [← Finset.sum_inter_add_sum_sdiff A B, ← Finset.sum_inter_add_sum_sdiff B A,
    Finset.inter_comm B A]
  have h1 : (∑ j ∈ A \ B, if js ∣ j then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single js]
    · simp
    · intro j hj hne
      rw [if_neg]
      intro hd; exact hne (key j (Finset.mem_union_left _ hj) hd)
    · intro h; exact absurd hjs h
  have h2 : (∑ j ∈ B \ A, if js ∣ j then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    intro hd
    have := key j (Finset.mem_union_right _ hj) hd
    exact (Finset.mem_sdiff.mp hj).2 (this ▸ (Finset.mem_sdiff.mp hjs).1)
  rw [h1, h2]

theorem exists_primitiveRoot_nimber {m : ℕ} (hm : ¬ 2 ∣ m) :
    ∃ ξ : Nimber.{0}, IsPrimitiveRoot ξ m := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 2)
  have : NeZero (m : Nimber.{0}) := ⟨by
    rw [CharP.cast_eq_mod Nimber.{0} 2, Nat.two_dvd_ne_zero.mp hm]; simp⟩
  have hdeg : (cyclotomic m Nimber.{0}).degree ≠ 0 := by
    rw [degree_cyclotomic, Nat.cast_ne_zero]
    exact (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)).ne'
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨ξ, (isRoot_cyclotomic_iff).mp hξ⟩

section Counting

variable {n : ℕ} (hn : 1 ≤ n)
include hn

theorem one_add_etaT_pow_ne_zero {j : ℕ} (hj0 : 0 < j) (hjM : j < 3 ^ (n + 1)) :
    1 + etaT n ^ j ≠ 0 := by
  intro h
  have h1 : etaT n ^ j = 1 := by
    have := congrArg (· + 1) h
    simpa [add_comm (1 : Nimber), add_assoc, add_self] using this
  have := Nat.le_of_dvd hj0 (orderOf_dvd_of_pow_eq_one h1)
  rw [orderOf_etaT hn] at this
  omega

/-- The product `∏_{j ∈ A} c_j (1 + c_j η^j)/(1 + η^j)` determines `A`. -/
theorem prod_injective {J : Finset ℕ} (hJ : ∀ j ∈ J, 0 < j ∧ ¬ 2 ∣ j ∧ ¬ 3 ∣ j)
    (hsum : 2 * ∑ j ∈ J, j < 3 ^ n) (c : ℕ → Nimber.{0}) (hc : ∀ j, c j ^ 3 = 1 ∧ c j ≠ 1)
    {A B : Finset ℕ} (hA : A ⊆ J) (hB : B ⊆ J)
    (h : ∏ j ∈ A, (c j * (1 + c j * etaT n ^ j) / (1 + etaT n ^ j)) =
      ∏ j ∈ B, (c j * (1 + c j * etaT n ^ j) / (1 + etaT n ^ j))) : A = B := by
  classical
  set η := etaT n
  -- basic facts on `J`
  have hJlt : ∀ j ∈ J, j < 3 ^ n := by
    intro j hj
    have := Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hj
    omega
  have hden : ∀ j ∈ J, 1 + η ^ j ≠ 0 := fun j hj =>
    one_add_etaT_pow_ne_zero hn (hJ j hj).1 (by have := hJlt j hj; rw [pow_succ]; omega)
  have hc0 : ∀ j ∈ J, c j ≠ 0 := by
    intro j _ h0; have := (hc j).1; rw [h0] at this; simp at this
  have hc4 : ∀ j, frob4 (c j) = c j := by
    intro j; rw [frob4_apply, show (4 : ℕ) = 3 + 1 by rfl, pow_succ, (hc j).1, one_mul]
  -- the polynomial form of a cross product
  let G : ℕ → Nimber.{0}[X] := fun j => 1 + C (c j) * X ^ j
  let H : ℕ → Nimber.{0}[X] := fun j => 1 + X ^ j
  let P : Finset ℕ → Finset ℕ → Nimber.{0}[X] := fun A B =>
    C (∏ j ∈ A, c j) * (∏ j ∈ A, G j) * ∏ j ∈ B, H j
  have hG0 : ∀ j, 0 < j → G j ≠ 0 := by
    intro j hj h0
    have := congrArg (eval 0) h0
    simp [G, zero_pow hj.ne'] at this
  have hH0 : ∀ j, 0 < j → H j ≠ 0 := by
    intro j hj h0
    have := congrArg (eval 0) h0
    simp [H, zero_pow hj.ne'] at this
  have hPeval : ∀ {A B}, A ⊆ J → B ⊆ J → (P A B).eval η =
      (∏ j ∈ A, (c j * (1 + c j * η ^ j))) * ∏ j ∈ B, (1 + η ^ j) := by
    intro A B _ _
    simp only [P, G, H, eval_mul, eval_C, eval_prod, eval_add, eval_one, eval_pow, eval_X,
      Finset.prod_mul_distrib]
  have hPmap : ∀ {A B}, A ⊆ J → B ⊆ J → (P A B).map frob4 = P A B := by
    intro A B _ _
    simp only [P, G, H, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_pow, map_X, map_C, map_prod, hc4]
  have hPdeg : ∀ {A B}, A ⊆ J → B ⊆ J →
      (P A B).natDegree ≤ (∑ j ∈ A, j) + ∑ j ∈ B, j := by
    intro A B _ _
    refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans ?_) ?_)
    · rw [natDegree_C, zero_add]
      refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (natDegree_add_le _ _).trans ?_
      rw [natDegree_one, zero_max]; exact natDegree_C_mul_X_pow_le _ _
    · refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (natDegree_add_le _ _).trans ?_
      rw [natDegree_one, zero_max, natDegree_X_pow]
  -- equal products give equal polynomials
  have hpoly : P A B = P B A := by
    have hnumden : (∏ j ∈ A, (c j * (1 + c j * η ^ j))) * ∏ j ∈ B, (1 + η ^ j) =
        (∏ j ∈ B, (c j * (1 + c j * η ^ j))) * ∏ j ∈ A, (1 + η ^ j) := by
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib] at h
      rwa [div_eq_div_iff (Finset.prod_ne_zero_iff.mpr fun j hj => hden j (hA hj))
        (Finset.prod_ne_zero_iff.mpr fun j hj => hden j (hB hj))] at h
    by_contra hne
    have hR0 : P A B - P B A ≠ 0 := sub_ne_zero.mpr hne
    have hRmap : (P A B - P B A).map frob4 = P A B - P B A := by
      rw [Polynomial.map_sub, hPmap hA hB, hPmap hB hA]
    have hsA := Finset.sum_le_sum_of_subset (f := fun j => j) hA
    have hsB := Finset.sum_le_sum_of_subset (f := fun j => j) hB
    have hRdeg : (P A B - P B A).natDegree < 3 ^ n := by
      refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
      have h1 := hPdeg hA hB
      have h2 := hPdeg hB hA
      rw [max_lt_iff]; constructor <;> omega
    apply eval_ne_zero_of_map_eq hn hRmap hR0 hRdeg
    rw [eval_sub, hPeval hA hB, hPeval hB hA, hnumden, _root_.sub_self]
  -- compare multiplicities at a primitive root of unity
  have key : ∀ {A B : Finset ℕ}, A ⊆ J → B ⊆ J → P A B = P B A → ∀ js ∈ A \ B,
      (∀ j ∈ A \ B ∪ B \ A, j ≤ js) → False := by
    intro A B hA hB hAB js hjs hmax
    have hjsJ := hJ js (hA (Finset.mem_sdiff.mp hjs).1)
    obtain ⟨ξ, hξ⟩ := exists_primitiveRoot_nimber hjsJ.2.1
    have hmult : ∀ {A B : Finset ℕ}, A ⊆ J → B ⊆ J → rootMultiplicity ξ (P A B) =
        ∑ j ∈ B, if js ∣ j then 1 else 0 := by
      intro A B hA hB
      have hprodA : C (∏ j ∈ A, c j) * ∏ j ∈ A, G j ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j hj => hc0 j (hA hj)))
          (Finset.prod_ne_zero_iff.mpr fun j hj => hG0 j (hJ j (hA hj)).1)
      have hprodB : ∏ j ∈ B, H j ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj => hH0 j (hJ j (hB hj)).1
      simp only [P]
      rw [rootMultiplicity_mul (mul_ne_zero hprodA hprodB),
        rootMultiplicity_C_mul_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j hj => hc0 j (hA hj))
          (fun j hj => hG0 j (hJ j (hA hj)).1)]
      have hzero : ∑ j ∈ A, rootMultiplicity ξ (G j) = 0 := Finset.sum_eq_zero fun j hj =>
        rootMultiplicity_one_add_C_mul_X_pow (hc j).1 (hc j).2 hξ.pow_eq_one
          hjsJ.2.2
      rw [hzero, zero_add, ← one_mul (∏ j ∈ B, H j), ← C_1,
        rootMultiplicity_C_mul_prod _ _ one_ne_zero (fun j hj => hH0 j (hJ j (hB hj)).1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [rootMultiplicity_one_add_X_pow (hJ j (hB hj)).2.1]
      exact if_congr (hξ.pow_eq_one_iff_dvd j) rfl rfl
    have e1 := hmult hA hB
    have e2 := hmult hB hA
    rw [hAB, e2] at e1
    have := sum_dvd_indicator_aux A B (fun j hj => by
      rcases Finset.mem_union.mp hj with h | h
      · exact (hJ j (hA h)).1
      · exact (hJ j (hB h)).1) hjs hmax
    omega
  by_contra hne
  have hD : (A \ B ∪ B \ A).Nonempty := by
    by_contra hD
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hD
    exact hne (Finset.Subset.antisymm hD.1 hD.2)
  set js := (A \ B ∪ B \ A).max' hD
  have hmem := Finset.max'_mem _ hD
  have hmax : ∀ j ∈ A \ B ∪ B \ A, j ≤ js := fun j hj => Finset.le_max' _ j hj
  rcases Finset.mem_union.mp hmem with h1 | h1
  · exact key hA hB hpoly js h1 hmax
  · exact key hB hA hpoly.symm js h1 (by rwa [Finset.union_comm])

end Counting

/-! ## The order bound for `f = 3^n` -/

theorem two_ne_one_nimber : (∗2 : Nimber.{0}) ≠ 1 := by
  intro h
  have h1 := two_sq
  rw [h, one_pow, add_self] at h1
  exact one_ne_zero h1

theorem orderOf_two_nimber : orderOf (∗2 : Nimber.{0}) = 3 :=
  orderOf_eq_prime two_pow_three two_ne_one_nimber

theorem two_pow_two_pow_ne_one (i : ℕ) : (∗2 : Nimber.{0}) ^ 2 ^ i ≠ 1 := by
  intro h
  have h3 := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_two_nimber] at h3
  have := Nat.prime_three.dvd_of_dvd_pow h3
  omega

section Bound

variable {n : ℕ} (hn : 1 ≤ n)
include hn

/-- The torus element `w = ∗2 (1 + ∗2 η) / (1 + η)` at `f = 3^n`, with `η = κ_{3^n}²`. -/
noncomputable abbrev torusW (n : ℕ) : Nimber.{0} := ∗2 * (1 + ∗2 * etaT n) / (1 + etaT n)

omit hn in
theorem torusW_pow_two_pow (i : ℕ) :
    torusW n ^ 2 ^ i = (∗2) ^ 2 ^ i * (1 + (∗2) ^ 2 ^ i * etaT n ^ 2 ^ i) /
      (1 + etaT n ^ 2 ^ i) := by
  rw [torusW, div_pow, mul_pow, pow_two_pow_add, pow_two_pow_add, mul_pow, one_pow]

/-- **Gao-style order bound.** For a set `J` of positive integers prime to `6` with
`2 ∑ J < 3^n`, if `w^N = 1` with `N > 0` then `2^|J| ≤ N`. In other words
`ord(w) ≥ 2^|J|`. -/
theorem two_pow_card_le_of_pow_eq_one {J : Finset ℕ} (hJ : ∀ j ∈ J, 0 < j ∧ ¬ 2 ∣ j ∧ ¬ 3 ∣ j)
    (hsum : 2 * ∑ j ∈ J, j < 3 ^ n) {N : ℕ} (hN : 0 < N) (hW : torusW n ^ N = 1) :
    2 ^ J.card ≤ N := by
  classical
  have hex : ∀ j : ℕ, ∃ i : ℕ, ¬ 3 ∣ j → etaT n ^ 2 ^ i = etaT n ^ j := by
    intro j
    by_cases h : 3 ∣ j
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨i, hi⟩ := exists_two_pow_eq hn h
      exact ⟨i, fun _ => hi⟩
  choose e he using hex
  set c : ℕ → Nimber.{0} := fun j => (∗2) ^ 2 ^ e j with hcdef
  have hc : ∀ j, c j ^ 3 = 1 ∧ c j ≠ 1 := fun j =>
    ⟨by rw [hcdef, ← pow_mul, mul_comm, pow_mul, two_pow_three, one_pow],
      two_pow_two_pow_ne_one _⟩
  have hWj : ∀ j ∈ J, torusW n ^ 2 ^ e j =
      c j * (1 + c j * etaT n ^ j) / (1 + etaT n ^ j) := by
    intro j hj
    rw [torusW_pow_two_pow, he j (hJ j hj).2.2]
  have hmod : ∀ k, torusW n ^ k = torusW n ^ (k % N) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, hW, one_pow, one_mul]
  let φ : Finset ℕ → ℕ := fun A => (∑ j ∈ A, 2 ^ e j) % N
  have hφ : ∀ A ⊆ J, torusW n ^ φ A =
      ∏ j ∈ A, (c j * (1 + c j * etaT n ^ j) / (1 + etaT n ^ j)) := by
    intro A hA
    rw [← hmod, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun j hj => hWj j (hA hj)
  have hinj : Set.InjOn φ (J.powerset : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    have hA' : A ⊆ J := Finset.mem_powerset.mp hA
    have hB' : B ⊆ J := Finset.mem_powerset.mp hB
    have := congrArg (torusW n ^ ·) hAB
    rw [hφ A hA', hφ B hB'] at this
    exact prod_injective hn hJ hsum c hc hA' hB' this
  have hmaps : Set.MapsTo φ (J.powerset : Set (Finset ℕ)) (Finset.range N : Set ℕ) := by
    intro A _
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.mod_lt _ hN
  have := Finset.card_le_card_of_injOn φ hmaps hinj
  rwa [Finset.card_powerset, Finset.card_range] at this

/-- **Sharpness from the order bound.** Let `p` be a prime with `ord_p(2) = 3^n`, and `J` as
above. If the cofactor `Φ_{3^n}(2)/p` is below `2^|J|`, then the excess at `p` equals its guess
`1`. -/
theorem excess_eq_one_of_lt_two_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : ordTwo p = 3 ^ n) (he : alpha p = ∗((kappaH (ordTwo p)).val + e))
    {J : Finset ℕ} (hJ : ∀ j ∈ J, 0 < j ∧ ¬ 2 ∣ j ∧ ¬ 3 ∣ j) (hsum : 2 * ∑ j ∈ J, j < 3 ^ n)
    (hlt : ((2 ^ 3 ^ n - 1) / (2 ^ 3 ^ (n - 1) - 1)) / p < 2 ^ J.card) : e = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [excess_eq_one_iff_torus3 hp hp2 hn hf he, nuH_three_torus hn]
  have ha : ((kappa (3 ^ n) : Nimber.{0}) ^ 2) ^ (1 + 2 * 3 ^ n) = ∗2 * etaT n :=
    etaT_pow_a hn
  rw [ha]
  intro h
  obtain ⟨Φ, hΦ⟩ := two_pow_sub_one_dvd (e := 3 ^ (n - 1)) (D := 3 ^ n)
    (Nat.pow_dvd_pow 3 (by omega))
  have hA : 0 < 2 ^ 3 ^ (n - 1) - 1 := by
    have := Nat.one_lt_two_pow (n := 3 ^ (n - 1)) (by positivity); omega
  have hpN : p ∣ 2 ^ 3 ^ n - 1 := by rw [dvd_two_pow_sub_one_iff, hf]
  have hpA : ¬ p ∣ 2 ^ 3 ^ (n - 1) - 1 := by
    rw [dvd_two_pow_sub_one_iff, hf]
    intro h'
    have := Nat.le_of_dvd (by positivity) h'
    have : 3 ^ n ≤ 3 ^ (n - 1) := this
    have := Nat.pow_le_pow_iff_right (by norm_num : 1 < 3) |>.mp this
    omega
  have hpΦ : p ∣ Φ := by
    rw [hΦ] at hpN
    exact ((Nat.Prime.dvd_mul hp).mp hpN).resolve_left hpA
  have hΦpos : 0 < Φ := by
    rcases Nat.eq_zero_or_pos Φ with h0 | h0
    · have h2 : 1 < 2 ^ 3 ^ n := Nat.one_lt_two_pow (by positivity)
      rw [h0, mul_zero] at hΦ
      omega
    · exact h0
  have hT : (2 ^ 3 ^ n - 1) / (2 ^ 3 ^ (n - 1) - 1) = Φ := by
    rw [hΦ, Nat.mul_div_cancel_left _ hA]
  rw [hT] at hlt h
  have hpos : 0 < Φ / p := Nat.div_pos (Nat.le_of_dvd hΦpos hpΦ) hp.pos
  exact absurd (two_pow_card_le_of_pow_eq_one hn hJ hsum hpos h) (not_le.mpr hlt)

end Bound

/-! ## The stronger bound: products with exponents

Allowing exponents instead of subsets, the products `∏ g_j^{a_j}` over all `a` with
`2 ∑ j a_j < 3^n` are still pairwise distinct. Their number is the number of partitions of
integers `< 3^n/2` into parts prime to `6`, about `2^(1.5·√(3^n))`. -/

theorem rootMultiplicity_pow' {p : Nimber.{0}[X]} (hp : p ≠ 0) (ξ : Nimber.{0}) (k : ℕ) :
    rootMultiplicity ξ (p ^ k) = k * rootMultiplicity ξ p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih]
    ring

section Exponents

variable {n : ℕ} (hn : 1 ≤ n)
include hn

/-- The product `∏_{j ∈ J} (c_j (1 + c_j η^j)/(1 + η^j))^{a_j}` determines the exponents `a_j`,
as long as `2 ∑ j a_j < 3^n`. -/
theorem prod_pow_injective {J : Finset ℕ}
    (hJ : ∀ j ∈ J, 0 < j ∧ ¬ 2 ∣ j ∧ ¬ 3 ∣ j ∧ j < 3 ^ n)
    (c : ℕ → Nimber.{0}) (hc : ∀ j, c j ^ 3 = 1 ∧ c j ≠ 1) {a b : ℕ → ℕ}
    (ha : 2 * ∑ j ∈ J, j * a j < 3 ^ n) (hb : 2 * ∑ j ∈ J, j * b j < 3 ^ n)
    (h : ∏ j ∈ J, (c j * (1 + c j * etaT n ^ j) / (1 + etaT n ^ j)) ^ a j =
      ∏ j ∈ J, (c j * (1 + c j * etaT n ^ j) / (1 + etaT n ^ j)) ^ b j) :
    ∀ j ∈ J, a j = b j := by
  classical
  set η := etaT n
  have hden : ∀ j ∈ J, 1 + η ^ j ≠ 0 := fun j hj =>
    one_add_etaT_pow_ne_zero hn (hJ j hj).1
      (by have := (hJ j hj).2.2.2; rw [pow_succ]; omega)
  have hc0 : ∀ j, c j ≠ 0 := by
    intro j h0; have := (hc j).1; rw [h0] at this; simp at this
  have hc4 : ∀ j, frob4 (c j) = c j := by
    intro j; rw [frob4_apply, show (4 : ℕ) = 3 + 1 by rfl, pow_succ, (hc j).1, one_mul]
  let G : ℕ → Nimber.{0}[X] := fun j => 1 + C (c j) * X ^ j
  let H : ℕ → Nimber.{0}[X] := fun j => 1 + X ^ j
  let P : (ℕ → ℕ) → (ℕ → ℕ) → Nimber.{0}[X] := fun a b =>
    C (∏ j ∈ J, c j ^ a j) * (∏ j ∈ J, G j ^ a j) * ∏ j ∈ J, H j ^ b j
  have hG0 : ∀ j, 0 < j → G j ≠ 0 := by
    intro j hj h0
    have := congrArg (eval 0) h0
    simp [G, zero_pow hj.ne'] at this
  have hH0 : ∀ j, 0 < j → H j ≠ 0 := by
    intro j hj h0
    have := congrArg (eval 0) h0
    simp [H, zero_pow hj.ne'] at this
  have hPeval : ∀ a b, (P a b).eval η =
      (∏ j ∈ J, (c j * (1 + c j * η ^ j)) ^ a j) * ∏ j ∈ J, (1 + η ^ j) ^ b j := by
    intro a b
    simp only [P, G, H, eval_mul, eval_C, eval_prod, eval_add, eval_one, eval_pow, eval_X,
      mul_pow, Finset.prod_mul_distrib]
  have hPmap : ∀ a b, (P a b).map frob4 = P a b := by
    intro a b
    simp only [P, G, H, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_pow, map_X, map_C, map_prod, map_pow, hc4]
  have hGdeg : ∀ j, (G j).natDegree ≤ j := by
    intro j
    refine (natDegree_add_le _ _).trans ?_
    rw [natDegree_one, zero_max]; exact natDegree_C_mul_X_pow_le _ _
  have hHdeg : ∀ j, (H j).natDegree ≤ j := by
    intro j
    refine (natDegree_add_le _ _).trans ?_
    rw [natDegree_one, zero_max, natDegree_X_pow]
  have hPdeg : ∀ a b, (P a b).natDegree ≤ (∑ j ∈ J, j * a j) + ∑ j ∈ J, j * b j := by
    intro a b
    refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans ?_) ?_)
    · rw [natDegree_C, zero_add]
      refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine natDegree_pow_le.trans ?_
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (hGdeg j)
    · refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine natDegree_pow_le.trans ?_
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (hHdeg j)
  -- equal products give equal polynomials
  have hpoly : P a b = P b a := by
    have hnumden : (∏ j ∈ J, (c j * (1 + c j * η ^ j)) ^ a j) * ∏ j ∈ J, (1 + η ^ j) ^ b j =
        (∏ j ∈ J, (c j * (1 + c j * η ^ j)) ^ b j) * ∏ j ∈ J, (1 + η ^ j) ^ a j := by
      simp only [div_pow] at h
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib] at h
      rwa [div_eq_div_iff (Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hden j hj))
        (Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hden j hj))] at h
    by_contra hne
    have hR0 : P a b - P b a ≠ 0 := sub_ne_zero.mpr hne
    have hRmap : (P a b - P b a).map frob4 = P a b - P b a := by
      rw [Polynomial.map_sub, hPmap a b, hPmap b a]
    have hRdeg : (P a b - P b a).natDegree < 3 ^ n := by
      refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
      have h1 := hPdeg a b
      have h2 := hPdeg b a
      rw [max_lt_iff]; constructor <;> omega
    apply eval_ne_zero_of_map_eq hn hRmap hR0 hRdeg
    rw [eval_sub, hPeval a b, hPeval b a, hnumden, _root_.sub_self]
  -- multiplicity at a primitive `js`-th root of unity
  have hmult : ∀ {js : ℕ} {ξ : Nimber.{0}}, js ∈ J → IsPrimitiveRoot ξ js → ∀ a b,
      rootMultiplicity ξ (P a b) = ∑ j ∈ J, if js ∣ j then b j else 0 := by
    intro js ξ hjs hξ a b
    have hjsJ := hJ js hjs
    have hprodA : C (∏ j ∈ J, c j ^ a j) * ∏ j ∈ J, G j ^ a j ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc0 j)))
        (Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hG0 j (hJ j hj).1))
    have hprodB : ∏ j ∈ J, H j ^ b j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hH0 j (hJ j hj).1)
    simp only [P]
    rw [rootMultiplicity_mul (mul_ne_zero hprodA hprodB),
      rootMultiplicity_C_mul_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc0 j))
        (fun j hj => pow_ne_zero _ (hG0 j (hJ j hj).1))]
    have hzero : ∑ j ∈ J, rootMultiplicity ξ (G j ^ a j) = 0 := Finset.sum_eq_zero fun j hj => by
      rw [rootMultiplicity_pow' (hG0 j (hJ j hj).1),
        rootMultiplicity_one_add_C_mul_X_pow (hc j).1 (hc j).2 hξ.pow_eq_one hjsJ.2.2.1,
        mul_zero]
    rw [hzero, zero_add, ← one_mul (∏ j ∈ J, H j ^ b j), ← C_1,
      rootMultiplicity_C_mul_prod _ _ one_ne_zero
        (fun j hj => pow_ne_zero _ (hH0 j (hJ j hj).1))]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [rootMultiplicity_pow' (hH0 j (hJ j hj).1), rootMultiplicity_one_add_X_pow (hJ j hj).2.1]
    by_cases hd : js ∣ j
    · rw [if_pos ((hξ.pow_eq_one_iff_dvd j).mpr hd), if_pos hd, mul_one]
    · rw [if_neg (fun h' => hd ((hξ.pow_eq_one_iff_dvd j).mp h')), if_neg hd, mul_zero]
  -- the largest index where `a` and `b` differ
  by_contra hne
  push Not at hne
  set D := J.filter (fun j => a j ≠ b j)
  have hD : D.Nonempty := by
    obtain ⟨j, hj, hab⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hab⟩⟩
  set js := D.max' hD
  have hjsD := Finset.max'_mem _ hD
  have hjsJ : js ∈ J := (Finset.mem_filter.mp hjsD).1
  have hjsab : a js ≠ b js := (Finset.mem_filter.mp hjsD).2
  have hmax : ∀ j ∈ J, js < j → a j = b j := by
    intro j hj hlt
    by_contra hab
    have := Finset.le_max' D j (Finset.mem_filter.mpr ⟨hj, hab⟩)
    omega
  obtain ⟨ξ, hξ⟩ := exists_primitiveRoot_nimber (hJ js hjsJ).2.1
  have e := congrArg (rootMultiplicity ξ) hpoly
  rw [hmult hjsJ hξ a b, hmult hjsJ hξ b a, ← Finset.add_sum_erase _ _ hjsJ,
    ← Finset.add_sum_erase _ _ hjsJ, if_pos dvd_rfl, if_pos dvd_rfl] at e
  have hrest : (∑ j ∈ J.erase js, if js ∣ j then b j else 0) =
      ∑ j ∈ J.erase js, if js ∣ j then a j else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hne', hjJ⟩ := Finset.mem_erase.mp hj
    by_cases hd : js ∣ j
    · rw [if_pos hd, if_pos hd]
      have hle := Nat.le_of_dvd (hJ j hjJ).1 hd
      exact (hmax j hjJ (lt_of_le_of_ne hle (Ne.symm hne'))).symm
    · rw [if_neg hd, if_neg hd]
  rw [hrest] at e
  exact hjsab (by omega)

/-- **Stronger order bound.** Let `S` be a finite set of exponent vectors supported on `J`, each
with `2 ∑ j a_j < 3^n`. If `w^N = 1` with `N > 0`, then `|S| ≤ N`. -/
theorem card_le_of_pow_eq_one {J : Finset ℕ}
    (hJ : ∀ j ∈ J, 0 < j ∧ ¬ 2 ∣ j ∧ ¬ 3 ∣ j ∧ j < 3 ^ n) (S : Finset (ℕ → ℕ))
    (hS : ∀ a ∈ S, 2 * ∑ j ∈ J, j * a j < 3 ^ n) (hsupp : ∀ a ∈ S, ∀ j ∉ J, a j = 0)
    {N : ℕ} (hN : 0 < N) (hW : torusW n ^ N = 1) : S.card ≤ N := by
  classical
  have hex : ∀ j : ℕ, ∃ i : ℕ, ¬ 3 ∣ j → etaT n ^ 2 ^ i = etaT n ^ j := by
    intro j
    by_cases h : 3 ∣ j
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨i, hi⟩ := exists_two_pow_eq hn h
      exact ⟨i, fun _ => hi⟩
  choose e he using hex
  set c : ℕ → Nimber.{0} := fun j => (∗2) ^ 2 ^ e j with hcdef
  have hc : ∀ j, c j ^ 3 = 1 ∧ c j ≠ 1 := fun j =>
    ⟨by rw [hcdef, ← pow_mul, mul_comm, pow_mul, two_pow_three, one_pow],
      two_pow_two_pow_ne_one _⟩
  have hWj : ∀ j ∈ J, torusW n ^ 2 ^ e j =
      c j * (1 + c j * etaT n ^ j) / (1 + etaT n ^ j) := by
    intro j hj
    rw [torusW_pow_two_pow, he j (hJ j hj).2.2.1]
  have hmod : ∀ k, torusW n ^ k = torusW n ^ (k % N) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, hW, one_pow, one_mul]
  let φ : (ℕ → ℕ) → ℕ := fun a => (∑ j ∈ J, 2 ^ e j * a j) % N
  have hφ : ∀ a, torusW n ^ φ a =
      ∏ j ∈ J, (c j * (1 + c j * etaT n ^ j) / (1 + etaT n ^ j)) ^ a j := by
    intro a
    rw [← hmod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [pow_mul, hWj j hj]
  have hinj : Set.InjOn φ (S : Set (ℕ → ℕ)) := by
    intro a ha b hb hab
    have := congrArg (torusW n ^ ·) hab
    rw [hφ a, hφ b] at this
    have hJab := prod_pow_injective hn hJ c hc (hS a ha) (hS b hb) this
    funext j
    by_cases hj : j ∈ J
    · exact hJab j hj
    · rw [hsupp a ha j hj, hsupp b hb j hj]
  have hmaps : Set.MapsTo φ (S : Set (ℕ → ℕ)) (Finset.range N : Set ℕ) := by
    intro a _
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.mod_lt _ hN
  have := Finset.card_le_card_of_injOn φ hmaps hinj
  rwa [Finset.card_range] at this

/-- **Sharpness from the stronger bound.** If `f(p) = 3^n` and `Φ_{3^n}(2)/p < |S|` for a set
`S` of exponent vectors as in `card_le_of_pow_eq_one`, the excess of `p` is `1`. -/
theorem excess_eq_one_of_lt_card {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : ordTwo p = 3 ^ n) (he : alpha p = ∗((kappaH (ordTwo p)).val + e))
    {J : Finset ℕ} (hJ : ∀ j ∈ J, 0 < j ∧ ¬ 2 ∣ j ∧ ¬ 3 ∣ j ∧ j < 3 ^ n) (S : Finset (ℕ → ℕ))
    (hS : ∀ a ∈ S, 2 * ∑ j ∈ J, j * a j < 3 ^ n) (hsupp : ∀ a ∈ S, ∀ j ∉ J, a j = 0)
    (hlt : ((2 ^ 3 ^ n - 1) / (2 ^ 3 ^ (n - 1) - 1)) / p < S.card) : e = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h0 : ((2 ^ 3 ^ n - 1) / (2 ^ 3 ^ (n - 1) - 1)) / p = 0
  · exact excess_eq_one_of_lt_two_pow hn hp hp2 hf he (J := ∅) (by simp) (by simp)
      (by rw [h0]; simp)
  have hpos := Nat.pos_of_ne_zero h0
  rw [excess_eq_one_iff_torus3 hp hp2 hn hf he, nuH_three_torus hn]
  have ha : ((kappa (3 ^ n) : Nimber.{0}) ^ 2) ^ (1 + 2 * 3 ^ n) = ∗2 * etaT n :=
    etaT_pow_a hn
  rw [ha]
  intro h
  exact absurd (card_le_of_pow_eq_one hn hJ S hS hsupp hpos h) (not_le.mpr hlt)

end Exponents

end TransfiniteNim
