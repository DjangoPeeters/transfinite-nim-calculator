import TransfiniteNim.Kappa
import TransfiniteNim.Degree
import TransfiniteNim.Basic
import TransfiniteNim.FiniteNimber
import TransfiniteNim.KummerRoot
import TransfiniteNim.Excess

/-!
# `L1977 (1.8)`: the beginning segments `κ_q` are fields of known degrees

The main theorem `lt_kappa_iff_goodDeg` says that for `q = p^n`,

  `a < κ_q ↔ GoodDeg p n (deg a)`,

i.e. `a` is algebraic, every prime dividing `d(a)` is `≤ p`, and `p^n ∤ d(a)`. It is proved by a
single induction over prime powers in the order of the `κ_q` (Lenstra's proof structure):

* `p = 2`: `κ_{2^n} = ∗(2^(2^(n-1)))` is a finite field (`isField_two_two_pow`); counting roots of
  `X^(2^M) - X` identifies it with `{a | a^(2^M) = a}` (`lt_kappa_two_pow_iff`).
* limit step `κ_ℓ` (`ℓ` an odd prime): `κ_ℓ` is the supremum of the `κ_{P^n}` for the previous
  prime `P` (`lt_kappa_prime_iff_of`).
* successor step `κ_{p^n} → κ_{p^(n+1)}`: by the CGT simplest-extension theory the next field is
  `κ_{p^n}^p` as soon as the least root-free polynomial is `X^p + β`. Low degrees have roots
  (`KummerRoot.exists_root_lt_of_natDegree_lt`), and a non-`p`-th power exists (a primitive
  `(2^D - 1)`-th root of unity). Degrees in the new field are controlled by the Kummer equation
  `κ^p = β` (`pow_two_pow_mul_eq_of_pow_eq`) and by finite subfields (`mem_of_deg_dvd_lcm`).

As corollaries every `κ_q` is a field (`isField_kappa_of_prime_pow`) and the algebraic nimbers
are exactly the nimbers below `ω^(ω^ω)` (`deg_ne_zero_iff_lt`).
-/

open Nimber Ordinal Polynomial Order

namespace TransfiniteNim

/-! ## Degrees under the field operations -/

theorem deg_mul_dvd_lcm (a b : Nimber) : deg (a * b) ∣ Nat.lcm (deg a) (deg b) := by
  rw [← pow_two_pow_eq_self_iff, mul_pow,
    (pow_two_pow_eq_self_iff _ _).mpr (Nat.dvd_lcm_left _ _),
    (pow_two_pow_eq_self_iff _ _).mpr (Nat.dvd_lcm_right _ _)]

theorem deg_inv_dvd (a : Nimber) : deg a⁻¹ ∣ deg a := by
  rw [← pow_two_pow_eq_self_iff, inv_pow, (pow_two_pow_eq_self_iff _ _).mpr dvd_rfl]

theorem deg_one : deg (1 : Nimber) = 1 := by
  apply Nat.dvd_one.mp
  rw [← pow_two_pow_eq_self_iff]; simp

/-! ## Good degrees form a subfield -/

/-- The algebraic nimbers whose degree is good for `p^N`. -/
def goodField {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) : Subfield Nimber where
  carrier := {y | GoodDeg p N (deg y)}
  mul_mem' {a b} ha hb := (GoodDeg.lcm hp ha hb).of_dvd (deg_mul_dvd_lcm a b)
  one_mem' := by
    show GoodDeg p N (deg 1); rw [deg_one]; exact GoodDeg.one hp.one_lt hN
  add_mem' {a b} ha hb := (GoodDeg.lcm hp ha hb).of_dvd (deg_add_dvd_lcm a b)
  zero_mem' := by
    show GoodDeg p N (deg 0); rw [deg_zero]; exact GoodDeg.one hp.one_lt hN
  neg_mem' {a} ha := by
    show GoodDeg p N (deg (-a)); rw [Nimber.neg_eq]; exact ha
  inv_mem' a ha := GoodDeg.of_dvd ha (deg_inv_dvd a)

theorem mem_goodField {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) {y : Nimber} :
    y ∈ goodField hp hN ↔ GoodDeg p N (deg y) := Iff.rfl

/-- A beginning segment characterized by good degrees is a field. -/
theorem isField_of_goodDeg {κ : Nimber} {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (h : ∀ a, a < κ ↔ GoodDeg p N (deg a)) : IsField κ := by
  have hmem : ∀ a, a < κ ↔ a ∈ goodField hp hN := h
  have h1 : (1 : Nimber) < κ := (hmem 1).mpr (one_mem _)
  exact
    { add_lt := fun y z hy hz => (hmem _).mpr (add_mem ((hmem y).mp hy) ((hmem z).mp hz))
      ne_zero := (zero_lt_one.trans h1).ne'
      mul_lt := fun y z hy hz => (hmem _).mpr (mul_mem ((hmem y).mp hy) ((hmem z).mp hz))
      ne_one := h1.ne'
      inv_lt' := fun y _ hy => (hmem _).mpr (inv_mem ((hmem y).mp hy)) }

theorem GoodDeg.succ {p N d : ℕ} (hd : GoodDeg p N d) : GoodDeg p (N + 1) d :=
  ⟨hd.1, hd.2.1, fun h => hd.2.2 ((pow_dvd_pow p N.le_succ).trans h)⟩

theorem GoodDeg.mul_self {p N d : ℕ} (hp : p.Prime) (hd : GoodDeg p N d) :
    GoodDeg p (N + 1) (d * p) := by
  refine ⟨mul_ne_zero hd.1 hp.ne_zero, fun ℓ hℓ hℓd => ?_, fun h => hd.2.2 ?_⟩
  · rcases (Nat.Prime.dvd_mul hℓ).mp hℓd with h | h
    · exact hd.2.1 ℓ hℓ h
    · exact Nat.le_of_dvd hp.pos h
  · rw [pow_succ] at h
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos h

/-! ## Finite subfields `{y | y^(2^M) = y}` -/

theorem finite_ncard_fix {t : ℕ} (ht : t ≠ 0) :
    {y : Nimber.{0} | y ^ 2 ^ t = y}.Finite ∧ {y : Nimber.{0} | y ^ 2 ^ t = y}.ncard ≤ 2 ^ t := by
  classical
  have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
  set P : Nimber.{0}[X] := X ^ 2 ^ t - X with hPdef
  have hP : P ≠ 0 := X_pow_sub_X_ne_zero h1
  have hset : {y : Nimber.{0} | y ^ 2 ^ t = y} = (P.roots.toFinset : Set Nimber.{0}) := by
    ext y
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP]
    simp [hPdef, sub_eq_zero]
  refine ⟨hset ▸ Finset.finite_toSet _, ?_⟩
  rw [hset, Set.ncard_coe_finset]
  calc _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ = 2 ^ t := natDegree_X_pow_sub_X h1

/-- `{y | y^(2^L) = y}` as a subfield (fixed points of the `L`-th Frobenius iterate). -/
noncomputable def fixField (L : ℕ) : Subfield Nimber.{0} :=
  RingHom.eqLocusField (iterateFrobenius Nimber.{0} 2 L) (RingHom.id _)

theorem mem_fixField {L : ℕ} {y : Nimber.{0}} : y ∈ fixField L ↔ y ^ 2 ^ L = y := Iff.rfl

/-- **Finite subfields.** A subfield containing `x` and `w` contains every `y` whose degree
divides `lcm(d(x), d(w))`: the subfield generated by `x, w` is finite, of size `2^t` with
`lcm(d(x), d(w)) ∣ t`, so by counting it is all of `{y | y^(2^t) = y}`. -/
theorem mem_of_deg_dvd_lcm {S : Subfield Nimber.{0}} {x w y : Nimber.{0}} (hxS : x ∈ S) (hwS : w ∈ S)
    (hx : deg x ≠ 0) (hw : deg w ≠ 0) (hy : deg y ∣ Nat.lcm (deg x) (deg w)) : y ∈ S := by
  classical
  set L := Nat.lcm (deg x) (deg w)
  have hL : L ≠ 0 := Nat.lcm_ne_zero hx hw
  set T := Subfield.closure ({x, w} : Set Nimber.{0}) with hTdef
  have hxT : x ∈ T := Subfield.subset_closure (by simp)
  have hwT : w ∈ T := Subfield.subset_closure (by simp)
  have hTR : T ≤ fixField L := by
    rw [hTdef, Subfield.closure_le]
    rintro z hz
    rcases hz with rfl | hz
    · exact (pow_two_pow_eq_self_iff _ _).mpr (Nat.dvd_lcm_left _ _)
    · rw [Set.mem_singleton_iff.mp hz]
      exact (pow_two_pow_eq_self_iff _ _).mpr (Nat.dvd_lcm_right _ _)
  have hfin : (T : Set Nimber.{0}).Finite :=
    (finite_ncard_fix hL).1.subset fun z hz => hTR hz
  have : Finite T := hfin.to_subtype
  have : Fintype T := Fintype.ofFinite _
  obtain ⟨t, -, hcard⟩ := FiniteField.card T 2
  have hpow : ∀ z ∈ T, z ^ 2 ^ (t : ℕ) = z := fun z hz => by
    have := FiniteField.pow_card (⟨z, hz⟩ : T)
    rw [hcard] at this
    exact congrArg Subtype.val this
  have hLt : L ∣ t := Nat.lcm_dvd ((pow_two_pow_eq_self_iff _ _).mp (hpow x hxT))
    ((pow_two_pow_eq_self_iff _ _).mp (hpow w hwT))
  have hyt : y ^ 2 ^ (t : ℕ) = y := (pow_two_pow_eq_self_iff _ _).mpr (hy.trans hLt)
  obtain ⟨hRfin, hRcard⟩ := finite_ncard_fix (t := t) t.ne_zero
  have hTcard : (T : Set Nimber.{0}).ncard = 2 ^ (t : ℕ) := by
    rw [← hcard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; rfl
  have heq : (T : Set Nimber.{0}) = {z | z ^ 2 ^ (t : ℕ) = z} :=
    Set.eq_of_subset_of_ncard_le (fun z hz => hpow z hz) (hRcard.trans hTcard.ge) hRfin
  have hyT : y ∈ T := by
    change y ∈ (T : Set Nimber.{0}); rw [heq]; exact hyt
  exact (Subfield.closure_le.mpr (by
    rintro z hz
    rcases hz with rfl | hz
    · exact hxS
    · rw [Set.mem_singleton_iff.mp hz]; exact hwS)) hyT

/-- A primitive `(2^m - 1)`-th root of unity has degree exactly `m`. -/
theorem exists_primitive_deg {m : ℕ} (hm : m ≠ 0) :
    ∃ g : Nimber.{0}, IsPrimitiveRoot g (2 ^ m - 1) ∧ deg g = m := by
  set N := 2 ^ m - 1 with hNdef
  have hN1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hNodd : ¬ 2 ∣ N := by
    have : 2 ∣ 2 ^ m := dvd_pow_self 2 hm
    omega
  have : NeZero ((N : ℕ) : Nimber.{0}) :=
    ⟨fun h => hNodd ((CharP.cast_eq_zero_iff Nimber.{0} 2 N).mp h)⟩
  obtain ⟨g, hg⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Nimber.{0} N
  have hN0 : N ≠ 0 := by rintro h; exact hNodd (h ▸ dvd_zero 2)
  have hg0 : g ≠ 0 := hg.ne_zero hN0
  have hiff : ∀ k, g ^ 2 ^ k = g ↔ m ∣ k := by
    intro k
    have h1 : g ^ 2 ^ k = g ↔ g ^ (2 ^ k - 1) = 1 := by
      constructor
      · intro h
        have : g ^ (2 ^ k - 1) * g = 1 * g := by
          rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, h, one_mul]
        exact mul_right_cancel₀ hg0 this
      · intro h
        rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := k)), pow_succ, h, one_mul]
    rw [h1, hg.pow_eq_one_iff_dvd, hNdef, Nat.pow_sub_one_dvd_pow_sub_one_iff (by norm_num)]
  refine ⟨g, hg, Nat.dvd_antisymm ?_ ?_⟩
  · exact (pow_two_pow_eq_self_iff _ _).mp ((hiff m).mpr dvd_rfl)
  · exact (hiff _).mp ((pow_two_pow_eq_self_iff _ _).mpr dvd_rfl)

/-! ## The Kummer equation `γ^p = β` -/

/-- If `γ^p = β`, `β^(2^D) = β` and `p ∣ 2^D - 1`, then `γ^(2^(D p)) = γ`: with
`η = γ^(2^D - 1)` (a `p`-th root of unity fixed by `2^D`), `γ^(2^(D j)) = γ η^j`. -/
theorem pow_two_pow_mul_eq_of_pow_eq {p D : ℕ} {γ β : Nimber} (hpD : p ∣ 2 ^ D - 1)
    (hβ : β ^ 2 ^ D = β) (hγ : γ ^ p = β) : γ ^ 2 ^ (D * p) = γ := by
  rcases eq_or_ne γ 0 with rfl | hγ0
  · simp
  have hβ0 : β ≠ 0 := hγ ▸ pow_ne_zero p hγ0
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have hβ1 : β ^ (2 ^ D - 1) = 1 := by
    have : β ^ (2 ^ D - 1) * β = 1 * β := by
      rw [← pow_succ, Nat.sub_add_cancel h1, hβ, one_mul]
    exact mul_right_cancel₀ hβ0 this
  set η := γ ^ (2 ^ D - 1) with hηdef
  have hηp : η ^ p = 1 := by rw [hηdef, ← pow_mul, mul_comm, pow_mul, hγ, hβ1]
  have hγD : γ ^ 2 ^ D = γ * η := by
    rw [hηdef, ← pow_succ', Nat.sub_add_cancel h1]
  obtain ⟨k, hk⟩ := hpD
  have hηD : η ^ 2 ^ D = η := by
    rw [← Nat.sub_add_cancel h1, pow_succ, hk, pow_mul, hηp, one_pow, one_mul]
  have hj : ∀ j, γ ^ 2 ^ (D * j) = γ * η ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, mul_pow, hγD, ← pow_mul, mul_comm j, pow_mul, hηD,
        pow_succ, mul_assoc, mul_comm η]
  rw [hj, hηp, mul_one]

/-- If `e ∣ D p`, `p^(n-1) ∣ D` and `p^n ∤ e`, then `e ∣ D`. -/
theorem dvd_of_dvd_mul_prime {p D e n : ℕ} (hp : p.Prime) (hD : D ≠ 0) (he : e ∣ D * p)
    (hne : ¬ p ^ n ∣ e) (hpD : p ^ (n - 1) ∣ D) : e ∣ D := by
  have hDp : D * p ≠ 0 := mul_ne_zero hD hp.ne_zero
  have he0 : e ≠ 0 := by rintro rfl; exact hDp (zero_dvd_iff.mp he)
  rw [← Nat.factorization_le_iff_dvd he0 hD]
  have hle := (Nat.factorization_le_iff_dvd he0 hDp).mpr he
  intro r
  have hr := hle r
  rw [Nat.factorization_mul hD hp.ne_zero, Finsupp.add_apply] at hr
  by_cases hrp : r = p
  · subst hrp
    have h1 : e.factorization r < n := by
      by_contra h
      exact hne ((hp.pow_dvd_iff_le_factorization he0).mpr (not_lt.mp h))
    have h2 : n - 1 ≤ D.factorization r := (hp.pow_dvd_iff_le_factorization hD).mp hpD
    omega
  · simpa [hp.factorization, Finsupp.single_apply, Ne.symm hrp] using hr

/-! ## Base case `p = 2` -/

theorem goodDeg_two_iff {n d : ℕ} (hn : n ≠ 0) : GoodDeg 2 n d ↔ d ∣ 2 ^ (n - 1) := by
  constructor
  · rintro ⟨hd0, hpr, hnd⟩
    obtain ⟨e, hd⟩ : ∃ e, d = 2 ^ e := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hd0
      (fun {r} hr hrd => le_antisymm (hpr r hr hrd) hr.two_le)⟩
    rw [hd] at hnd ⊢
    apply Nat.pow_dvd_pow 2
    by_contra h
    exact hnd (Nat.pow_dvd_pow 2 (by omega))
  · intro h
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
    refine ⟨pow_ne_zero _ two_ne_zero, fun r hr hrd =>
      ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hrd)).le, fun h' => ?_⟩
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h'
    omega

/-- `L1977 (1.8)` for `p = 2`: `∗(2^(2^(n-1)))` is exactly `{a | a^(2^(2^(n-1))) = a}`. -/
theorem lt_kappa_two_pow_iff {n : ℕ} (hn : n ≠ 0) (a : Nimber.{0}) :
    a < kappa (2 ^ n) ↔ GoodDeg 2 n (deg a) := by
  rw [goodDeg_two_iff hn, ← pow_two_pow_eq_self_iff, kappa_two_pow hn]
  have hF := isField_two_two_pow.{0} (n - 1)
  constructor
  · exact pow_eq_self_of_isField hF
  · intro ha
    obtain ⟨hfin, hcard⟩ := finite_ncard_fix (t := 2 ^ (n - 1)) (pow_ne_zero _ two_ne_zero)
    have hsub : Set.Iio (∗((2 ^ 2 ^ (n - 1) : ℕ) : Ordinal.{0})) ⊆
        {y | y ^ 2 ^ 2 ^ (n - 1) = y} := fun y hy => pow_eq_self_of_isField hF hy
    have hIcard : (Set.Iio (∗((2 ^ 2 ^ (n - 1) : ℕ) : Ordinal.{0}))).ncard = 2 ^ 2 ^ (n - 1) := by
      rw [← Nat.card_coe_set_eq, natCard_Iio_natCast]
    have heq := Set.eq_of_subset_of_ncard_le hsub (hcard.trans hIcard.ge) hfin
    have : a ∈ Set.Iio (∗((2 ^ 2 ^ (n - 1) : ℕ) : Ordinal.{0})) := heq ▸ ha
    exact this

/-! ## Limit step `κ_ℓ = sup κ_{P^n}` (`P` the prime before `ℓ`) -/

theorem exists_prev_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) :
    ∃ P, P.Prime ∧ P < ℓ ∧ (∀ r, r.Prime → r < ℓ → r ≤ P) ∧
      Nat.primeCounting P + 1 = Nat.primeCounting ℓ := by
  have hinf := Nat.infinite_setOfPred_prime
  set c := Nat.count Nat.Prime ℓ with hcdef
  have hc : 1 ≤ c := by
    have := Nat.count_strict_mono Nat.prime_two (show 2 < ℓ by have := hℓ.two_le; omega)
    omega
  have hnc : Nat.nth Nat.Prime c = ℓ := Nat.nth_count hℓ
  have hcP : Nat.count Nat.Prime (Nat.nth Nat.Prime (c - 1)) = c - 1 :=
    Nat.count_nth_of_infinite hinf _
  refine ⟨Nat.nth Nat.Prime (c - 1), Nat.prime_nth_prime _, ?_, ?_, ?_⟩
  · rw [← hnc]; exact Nat.nth_strictMono hinf (by omega)
  · intro r hr hrℓ
    have h1 := Nat.count_strict_mono hr hrℓ
    by_contra h
    have h2 := Nat.count_strict_mono (Nat.prime_nth_prime _) (not_le.mp h)
    omega
  · rw [primeCounting_eq_count_add_one (Nat.prime_nth_prime _), primeCounting_eq_count_add_one hℓ,
      hcP]
    omega

/-- Ordinal core of the limit step: below `ω^(ω^c * m)`-type bounds we land under some
`κ_{P^n}`. -/
theorem lt_kappa_odd_of {P j m m' : ℕ} {c : Ordinal.{0}} (hP : P.Prime) (hP2 : P ≠ 2)
    (hj : j ≤ oddPrimeIndex P - 1) (hc : c < ω ^ (j : Ordinal) * m') {a : Nimber.{0}}
    (hv : val a < ω ^ c * m) : a < kappa (P ^ (m' + 1)) := by
  rw [kappa_odd_prime_pow hP hP2 (by omega : m' + 1 ≠ 0), ← OrderIso.lt_iff_lt Nimber.val, val_of,
    Nat.add_sub_cancel, ← opow_natCast ω (oddPrimeIndex P - 1)]
  calc val a < ω ^ c * m := hv
    _ < ω ^ c * ω := (mul_lt_mul_iff_right₀ (opow_pos c omega0_pos)).mpr (natCast_lt_omega0 m)
    _ = ω ^ (c + 1) := (opow_add_one ω c).symm
    _ ≤ ω ^ (ω ^ (j : Ordinal) * m') := opow_le_opow_right omega0_pos (add_one_le_of_lt hc)
    _ ≤ _ := by
      apply opow_le_opow_right omega0_pos
      apply mul_le_mul'
      · exact opow_le_opow_right omega0_pos (by exact_mod_cast hj)
      · exact_mod_cast (Nat.lt_pow_self hP.one_lt).le

theorem exists_lt_kappa_prev {ℓ P : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hP : P.Prime)
    (hmax : ∀ r, r.Prime → r < ℓ → r ≤ P) (hcount : Nat.primeCounting P + 1 = Nat.primeCounting ℓ)
    {a : Nimber.{0}} (ha : a < kappa ℓ) : ∃ n ≠ 0, a < kappa (P ^ n) := by
  rcases eq_or_ne P 2 with rfl | hP2
  · have hℓ3 : ℓ = 3 := by
      by_contra h
      have := hmax 3 Nat.prime_three (by have := hℓ.two_le; omega)
      omega
    subst hℓ3
    rw [kappa_three, ← OrderIso.lt_iff_lt Nimber.val, val_of] at ha
    obtain ⟨k, hk⟩ := lt_omega0.mp ha
    refine ⟨k + 1, Nat.succ_ne_zero k, ?_⟩
    rw [kappa_two_pow (by omega : k + 1 ≠ 0), Nat.add_sub_cancel, ← OrderIso.lt_iff_lt Nimber.val,
      val_of, hk, Nat.cast_lt]
    exact Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self)
  · have h2P := two_le_primeCounting hP hP2
    set j := oddPrimeIndex P - 1
    have hjℓ : oddPrimeIndex ℓ - 1 = j + 1 := by unfold j oddPrimeIndex; omega
    rw [← pow_one ℓ, kappa_odd_prime_pow hℓ hℓ2 one_ne_zero, ← OrderIso.lt_iff_lt Nimber.val,
      val_of, hjℓ, ← opow_natCast ω (j + 1)] at ha
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one] at ha
    obtain ⟨c, hc, m, hm⟩ := (lt_omega0_opow (opow_ne_zero _ omega0_ne_zero)).mp ha
    obtain ⟨c', hc', m', hm'⟩ := (lt_omega0_opow (by exact_mod_cast Nat.succ_ne_zero j)).mp hc
    have hc'j : c' ≤ j := by
      rw [Nat.cast_succ] at hc'; exact lt_add_one_iff.mp hc'
    have hcj : c < ω ^ (j : Ordinal) * m' :=
      hm'.trans_le (mul_le_mul' (opow_le_opow_right omega0_pos hc'j) le_rfl)
    exact ⟨m' + 1, Nat.succ_ne_zero m', lt_kappa_odd_of hP hP2 le_rfl hcj hm⟩

/-- **Limit step.** If `(1.8)` holds for all primes `< ℓ`, it holds for `κ_ℓ`. -/
theorem lt_kappa_prime_iff_of {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (IH : ∀ r < ℓ, r.Prime → ∀ n ≠ 0, ∀ a : Nimber.{0}, a < kappa (r ^ n) ↔ GoodDeg r n (deg a))
    (a : Nimber.{0}) : a < kappa ℓ ↔ GoodDeg ℓ 1 (deg a) := by
  obtain ⟨P, hP, hPℓ, hmax, hcount⟩ := exists_prev_prime hℓ hℓ2
  constructor
  · intro ha
    obtain ⟨n, hn, han⟩ := exists_lt_kappa_prev hℓ hℓ2 hP hmax hcount ha
    obtain ⟨hd0, hpr, -⟩ := (IH P hPℓ hP n hn a).mp han
    refine ⟨hd0, fun r hr hrd => (hpr r hr hrd).trans hPℓ.le, fun h => ?_⟩
    have := hpr ℓ hℓ (by simpa using h)
    omega
  · rintro ⟨hd0, hpr, hnd⟩
    have hpr' : ∀ r, r.Prime → r ∣ deg a → r ≤ P := fun r hr hrd =>
      hmax r hr (lt_of_le_of_ne (hpr r hr hrd) (by rintro rfl; exact hnd (by simpa using hrd)))
    have hgood : GoodDeg P ((deg a).factorization P + 1) (deg a) :=
      ⟨hd0, hpr', Nat.pow_succ_factorization_not_dvd hd0 hP⟩
    exact ((IH P hPℓ hP _ (Nat.succ_ne_zero _) a).mpr hgood).trans
      (kappa_lt_kappa_of_prime_lt hP hℓ (Nat.succ_ne_zero _) hPℓ)

/-- A primitive `(2^D - 1)`-th root of unity (`D` good for `p^n`, `p ∣ 2^D - 1`,
`p^(n-1) ∣ D`) is not a `p`-th power below `κ_{p^n}`: a `p`-th root `γ` below `κ_{p^n}` would have
`d(γ) ∣ D`, so `g^((2^D-1)/p) = γ^(2^D-1) = 1`. -/
theorem not_pthPower_of_primitive {p n D : ℕ} (hp : p.Prime)
    (IH : ∀ a : Nimber.{0}, a < kappa (p ^ n) ↔ GoodDeg p n (deg a)) (hDgood : GoodDeg p n D)
    (hpD : p ∣ 2 ^ D - 1) (hpD' : p ^ (n - 1) ∣ D) {g : Nimber.{0}}
    (hg : IsPrimitiveRoot g (2 ^ D - 1)) : ∀ γ < kappa (p ^ n), γ ^ p ≠ g := by
  intro γ hγ hγg
  have hN0 : 2 ^ D - 1 ≠ 0 := by
    have := Nat.one_lt_two_pow hDgood.1; omega
  have hgfix : g ^ 2 ^ D = g := by
    rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := D)), pow_succ, hg.pow_eq_one, one_mul]
  have hγD : deg γ ∣ D := dvd_of_dvd_mul_prime hp hDgood.1
    ((pow_two_pow_eq_self_iff _ _).mp (pow_two_pow_mul_eq_of_pow_eq hpD hgfix hγg))
    ((IH γ).mp hγ).2.2 hpD'
  have hγ0 : γ ≠ 0 := by
    rintro rfl; exact hg.ne_zero hN0 (by rw [← hγg, zero_pow hp.ne_zero])
  have hγ1 := pow_two_pow_sub_one_eq_one hγ0 ((pow_two_pow_eq_self_iff _ _).mpr hγD)
  have h1 : g ^ ((2 ^ D - 1) / p) = 1 := by
    rw [← hγg, ← pow_mul, Nat.mul_div_cancel' hpD, hγ1]
  rw [hg.pow_eq_one_iff_dvd] at h1
  have hpos : 0 < (2 ^ D - 1) / p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hpD) hp.pos
  have := Nat.le_of_dvd hpos h1
  have : (2 ^ D - 1) / p < 2 ^ D - 1 := Nat.div_lt_self (Nat.pos_of_ne_zero hN0) hp.one_lt
  omega

/-! ## Successor step `κ_{p^n} → κ_{p^(n+1)}` -/

theorem kappa_pow_succ_eq {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : n ≠ 0) :
    ∗(val (kappa (p ^ n) : Nimber.{0}) ^ p) = kappa (p ^ (n + 1)) := by
  have h : p ^ (n - 1) * p = p ^ (n + 1 - 1) := by
    rw [← pow_succ]; congr 1; omega
  rw [kappa_odd_prime_pow hp hp2 hn, kappa_odd_prime_pow hp hp2 (by omega : n + 1 ≠ 0), val_of,
    ← opow_natCast, ← opow_mul, mul_assoc,
    show ((p ^ (n - 1) : ℕ) : Ordinal) * (p : Ordinal) = ((p ^ (n + 1 - 1) : ℕ) : Ordinal) by
      exact_mod_cast h]

/-- **Successor step.** `(1.8)` for `κ_{p^n}` (`p` odd) implies `(1.8)` for `κ_{p^(n+1)}`. -/
theorem kappa_succ_spec {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : n ≠ 0)
    (IH : ∀ a : Nimber.{0}, a < kappa (p ^ n) ↔ GoodDeg p n (deg a)) (a : Nimber.{0}) :
    a < kappa (p ^ (n + 1)) ↔ GoodDeg p (n + 1) (deg a) := by
  have : Fact p.Prime := ⟨hp⟩
  set F : Nimber.{0} := kappa (p ^ n) with hFdef
  have hF : IsField F := isField_of_goodDeg hp hn IH
  have hdeg0 : ∀ b < F, deg b ≠ 0 := fun b hb => ((IH b).mp hb).1
  have hiff : ∀ b : Nimber, deg b ≠ 0 → (b < F ↔ GoodDeg p n (deg b)) := fun b _ => IH b
  have hpow : p ^ n = p ^ (n - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  -- the order `f` of `2` mod `p`
  set f := ordTwo p with hfdef
  have hf0 : 0 < f := ordTwo_pos hp2
  have hflt : f < p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) (ordTwo_dvd_sub_one hp2); omega
  have hfgood : GoodDeg p n f := ⟨hf0.ne', fun r _ hr => (Nat.le_of_dvd hf0 hr).trans hflt.le,
    fun h => absurd (Nat.le_of_dvd hf0 ((dvd_pow_self p hn).trans h)) (by omega)⟩
  have hpgood : GoodDeg p n (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero,
    fun r hr hrd => ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrd)).le,
    fun h => by have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h; omega⟩
  -- (a) a primitive `(2^D - 1)`-th root of unity is not a `p`-th power below `F`
  have hnon : ∃ b < F, ∀ γ < F, γ ^ p ≠ b := by
    set D := Nat.lcm f (p ^ (n - 1))
    have hDgood : GoodDeg p n D := GoodDeg.lcm hp hfgood hpgood
    have hpD : p ∣ 2 ^ D - 1 := (dvd_two_pow_sub_one_iff D).mpr (Nat.dvd_lcm_left _ _)
    obtain ⟨g, hg, hgdeg⟩ := exists_primitive_deg hDgood.1
    exact ⟨g, (IH g).mpr (hgdeg ▸ hDgood),
      not_pthPower_of_primitive hp IH hDgood hpD (Nat.dvd_lcm_right _ _) hg⟩
  -- (b) the least non-`p`-th power `β`, and `leastNoRoots F = X^p + β`
  set B := {b | b < F ∧ ∀ γ < F, γ ^ p ≠ b} with hBdef
  have hBne : B.Nonempty := let ⟨b, hb, hb'⟩ := hnon; ⟨b, hb, hb'⟩
  set β := sInf B with hβdef
  obtain ⟨hβF, hβno⟩ : β ∈ B := csInf_mem hBne
  have hsmall : ∀ c < β, ∃ r < F, r ^ p = c := by
    intro c hc
    by_contra h
    push Not at h
    exact notMem_of_lt_csInf hc (OrderBot.bddBelow _) ⟨hc.trans hβF, h⟩
  have hlow := fun (q : Nimber[X]) (hq0 : 0 < q.natDegree) (hqp : q.natDegree < p)
    (hc : ∀ k, q.coeff k < F) => exists_root_lt_of_natDegree_lt hp hn hiff hdeg0 hq0 hqp hc
  have hlnr := leastNoRoots_eq_of_least hp.ne_zero hF hβF hβno hsmall hlow
  have hFp : F ^ p = β := pow_eq_of_least hp.ne_zero hF hβF hβno hsmall hlow
  have ht : leastNoRoots F ≠ ⊤ := by rw [hlnr]; exact WithTop.coe_ne_top
  have hnat : ((leastNoRoots F).untop ht).natDegree = p := by
    rw [(WithTop.untop_eq_iff ht).mpr hlnr, natDegree_X_pow_add_C]
  have hE : fieldClosure (succ F) = kappa (p ^ (n + 1)) := by
    rw [hF.fieldClosure_succ_eq_pow_natDegree_leastNoRoots ht, hnat, kappa_pow_succ_eq hp hp2 hn]
  set E : Nimber.{0} := kappa (p ^ (n + 1)) with hEdef
  have hEf : IsField E := hE ▸ IsField.fieldClosure _
  have hFE : F < E := hE ▸ (lt_succ F).trans_le (le_fieldClosure _)
  have hβgood : GoodDeg p n (deg β) := (IH β).mp hβF
  have hFdeg : ∀ D, f ∣ D → deg β ∣ D → deg F ∣ D * p := fun D hfD hβD =>
    (pow_two_pow_eq_self_iff _ _).mp (pow_two_pow_mul_eq_of_pow_eq
      ((dvd_two_pow_sub_one_iff D).mpr hfD) ((pow_two_pow_eq_self_iff _ _).mpr hβD) hFp)
  constructor
  · -- (c) `E = 2(Iio F, F)` has only good degrees
    intro ha
    have hcl : Subfield.closure (Set.Iio (succ F)) ≤ goodField hp (Nat.succ_ne_zero n) := by
      rw [Subfield.closure_le]
      intro y hy
      rcases (Order.lt_succ_iff.mp (Set.mem_Iio.mp hy)).lt_or_eq with hyF | rfl
      · exact ((IH y).mp hyF).succ
      · have hD' : GoodDeg p n (Nat.lcm (deg β) f) := GoodDeg.lcm hp hβgood hfgood
        exact (hD'.mul_self hp).of_dvd (hFdeg _ (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _))
    have haE : a ∈ (Subfield.closure (Set.Iio (succ F)) : Set Nimber.{0}) := by
      rw [coe_subfieldClosure_Iio, hE]; exact ha
    exact hcl haE
  · -- (d) every good degree occurs in `E`
    intro hgood
    by_cases hpn : p ^ n ∣ deg a
    swap
    · exact ((IH a).mpr ⟨hgood.1, hgood.2.1, hpn⟩).trans hFE
    obtain ⟨d0, hd0⟩ : p ∣ deg a := (dvd_pow_self p hn).trans hpn
    have hd0good : GoodDeg p n d0 :=
      ⟨by rintro rfl; exact hgood.1 (by simp [hd0]),
        fun r hr hrd => hgood.2.1 r hr (hd0 ▸ dvd_mul_of_dvd_right hrd p),
        fun h => hgood.2.2 (by rw [hd0, pow_succ']; exact mul_dvd_mul_left p h)⟩
    have hpd0 : p ^ (n - 1) ∣ d0 := by
      rw [hd0, hpow, mul_comm] at hpn
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hpn
    set D := Nat.lcm d0 (Nat.lcm (deg β) f) with hDdef
    have hDgood : GoodDeg p n D := GoodDeg.lcm hp hd0good (GoodDeg.lcm hp hβgood hfgood)
    have hpD : p ^ (n - 1) ∣ D := hpd0.trans (Nat.dvd_lcm_left _ _)
    obtain ⟨w, -, hwdeg⟩ := exists_primitive_deg hDgood.1
    have hwF : w < F := (IH w).mpr (hwdeg ▸ hDgood)
    have hFD : deg F ∣ D * p := hFdeg D ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))
      ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))
    have hFdeg0 : deg F ≠ 0 := by
      intro h
      rw [h, zero_dvd_iff] at hFD
      exact mul_ne_zero hDgood.1 hp.ne_zero hFD
    have hpnF : p ^ n ∣ deg F := by
      by_contra h
      exact lt_irrefl F ((IH F).mpr (hDgood.of_dvd (dvd_of_dvd_mul_prime hp hDgood.1 hFD h hpD)))
    obtain ⟨v, hv⟩ := hpD
    have hpv : ¬ p ∣ v := fun h => hDgood.2.2 (by rw [hv, hpow]; exact mul_dvd_mul_left _ h)
    have hdL : deg a ∣ Nat.lcm (deg F) (deg w) := by
      have h1 : deg a ∣ p ^ n * v := by
        have : p ^ n * v = p * D := by rw [hv, hpow]; ring
        rw [this, hd0]; exact mul_dvd_mul_left p (Nat.dvd_lcm_left _ _)
      refine h1.trans (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpv))
        (hpnF.trans (Nat.dvd_lcm_left _ _)) ?_)
      rw [hwdeg]
      exact (Dvd.intro_left _ hv.symm).trans (Nat.dvd_lcm_right _ _)
    exact mem_of_deg_dvd_lcm (S := hEf.toSubfield) hFE (hwF.trans hFE) hFdeg0
      (by rw [hwdeg]; exact hDgood.1) hdL

/-! ## The induction -/

/-- **`L1977 (1.8)`.** For `q = p^n`: `a < κ_q` iff `a` is algebraic, every prime dividing
`d(a)` is `≤ p`, and `p^n ∤ d(a)`. -/
theorem lt_kappa_iff_goodDeg {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (a : Nimber.{0}) :
    a < kappa (p ^ n) ↔ GoodDeg p n (deg a) := by
  induction p using Nat.strong_induction_on generalizing n a with
  | _ p IHp =>
    rcases eq_or_ne p 2 with rfl | hp2
    · exact lt_kappa_two_pow_iff hn a
    induction n generalizing a with
    | zero => exact absurd rfl hn
    | succ n IHn =>
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simpa using lt_kappa_prime_iff_of hp hp2 (fun r hr hrp m hm b => IHp r hr hrp hm b) a
      · exact kappa_succ_spec hp hp2 hn0.ne' (fun b => IHn hn0.ne' b) a

/-- `L1977` p. 391: every `κ_q` is a field. -/
theorem isField_kappa_of_prime_pow {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    IsField (kappa (p ^ n) : Nimber.{0}) :=
  isField_of_goodDeg hp hn (lt_kappa_iff_goodDeg hp hn)

/-- Conway: the algebraic nimbers are exactly those below `ω^(ω^ω)`. -/
theorem deg_ne_zero_iff_lt (a : Nimber.{0}) : deg a ≠ 0 ↔ a < ∗(ω ^ ω ^ ω) := by
  constructor
  · intro hd
    obtain ⟨P, hdP, hP⟩ := Nat.exists_infinite_primes (deg a + 1)
    have hgood : GoodDeg P 1 (deg a) :=
      ⟨hd, fun r _ hrd => (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hrd).trans (by omega),
        fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (by simpa using h); omega⟩
    have ha := (lt_kappa_iff_goodDeg hP one_ne_zero a).mpr hgood
    rw [pow_one] at ha
    exact ha.trans (kappa_lt_omega_opow_omega_opow_omega hP.isPrimePow)
  · intro ha
    rw [← OrderIso.lt_iff_lt Nimber.val, val_of] at ha
    obtain ⟨c, hc, m, hm⟩ := (lt_omega0_opow (opow_ne_zero _ omega0_ne_zero)).mp ha
    obtain ⟨c', hc', m', hm'⟩ := (lt_omega0_opow omega0_ne_zero).mp hc
    obtain ⟨k, rfl⟩ := lt_omega0.mp hc'
    set ℓ := Nat.nth Nat.Prime (k + 3)
    have hℓ : ℓ.Prime := Nat.prime_nth_prime _
    have hcount : Nat.primeCounting ℓ = k + 4 := by
      rw [primeCounting_eq_count_add_one hℓ, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    have hℓ2 : ℓ ≠ 2 := by
      intro h; rw [h] at hcount; have : Nat.primeCounting 2 = 1 := by decide
      omega
    have hlt := lt_kappa_odd_of (j := k) hℓ hℓ2 (by unfold oddPrimeIndex; omega) hm' hm
    exact ((lt_kappa_iff_goodDeg hℓ (Nat.succ_ne_zero _) a).mp hlt).1

end TransfiniteNim
