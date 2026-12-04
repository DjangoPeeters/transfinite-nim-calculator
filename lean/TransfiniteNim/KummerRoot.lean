import TransfiniteNim.Degree
import CombinatorialGames.Nimber.SimplestExtension.Algebraic

/-!
# Kummer equations from the simplest-extension theorem

Generic tools for Lenstra's (1.6) `κ_{p^(n+1)}^p = κ_{p^n}` and (1.7) `κ_p^p = α_p`:

* `exists_pow_two_pow_mul_eq_self`: if every coefficient of `q` is fixed by `x ↦ x^(2^D)`, a root
  `r` of `q` satisfies `r^(2^(D m)) = r` for some `1 ≤ m ≤ deg q` (Frobenius permutes the roots).
* `GoodDeg p N d`: every prime factor of `d` is `≤ p` and `p^N ∤ d` (the right side of (1.8)).
* `exists_root_lt_of_natDegree_lt`: if membership in `κ` is `GoodDeg p N` of the degree, every
  polynomial of degree `< p` with coefficients below `κ` has a root below `κ`.
* `pow_eq_of_least`: if `X^p + a` has no root below the field `κ`, while every `X^p + c` with
  `c < a` and every polynomial of degree `< p` does, then `X^p + a` is CombinatorialGames'
  `leastNoRoots κ`, so `κ^p = a` by the simplest-extension theorem.
-/

open Nimber Polynomial

namespace TransfiniteNim

/-! ### Frobenius orbits of roots -/

theorem isRoot_pow_two_pow {q : Nimber[X]} {D : ℕ} (hc : ∀ k, q.coeff k ^ 2 ^ D = q.coeff k)
    {x : Nimber} (hx : q.IsRoot x) : q.IsRoot (x ^ 2 ^ D) := by
  let φ := iterateFrobenius Nimber 2 D
  have hφ : ∀ y, φ y = y ^ 2 ^ D := fun y => iterateFrobenius_def 2 D y
  have hmap : q.map φ = q := by ext k; rw [coeff_map, hφ, hc]
  have h : eval (φ x) q = φ (eval x q) := by
    conv_lhs => rw [← hmap]
    rw [eval_map, eval₂_at_apply]
  rw [IsRoot.def, ← hφ, h, hx.eq_zero, map_zero]

theorem exists_pow_two_pow_mul_eq_self {q : Nimber[X]} (hq : q ≠ 0) {D : ℕ}
    (hc : ∀ k, q.coeff k ^ 2 ^ D = q.coeff k) {r : Nimber} (hr : q.IsRoot r) :
    ∃ m, 1 ≤ m ∧ m ≤ q.natDegree ∧ r ^ 2 ^ (D * m) = r := by
  classical
  have hit : ∀ i, q.IsRoot (r ^ 2 ^ (D * i)) := by
    intro i
    induction i with
    | zero => simpa using hr
    | succ i ih =>
      have := isRoot_pow_two_pow hc ih
      rwa [← pow_mul, ← pow_add, ← mul_add_one] at this
  let f : Fin (q.natDegree + 1) → q.roots.toFinset := fun i =>
    ⟨r ^ 2 ^ (D * i), by rw [Multiset.mem_toFinset, mem_roots hq]; exact hit i⟩
  have hcard : Fintype.card q.roots.toFinset < Fintype.card (Fin (q.natDegree + 1)) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact Nat.lt_succ_of_le ((Multiset.toFinset_card_le _).trans (card_roots' q))
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hf' : r ^ 2 ^ (D * (i : ℕ)) = r ^ 2 ^ (D * (j : ℕ)) := congrArg Subtype.val hf
  -- from `i < j` and equal orbit points, get the period
  have key : ∀ a b : ℕ, a < b → b ≤ q.natDegree → r ^ 2 ^ (D * a) = r ^ 2 ^ (D * b) →
      ∃ m, 1 ≤ m ∧ m ≤ q.natDegree ∧ r ^ 2 ^ (D * m) = r := by
    intro a b hab hb h
    refine ⟨b - a, by omega, by omega, ?_⟩
    have hb' : D * b = D * (b - a) + D * a := by rw [← mul_add]; congr 1; omega
    rw [hb', pow_add, pow_mul r (2 ^ (D * (b - a))) (2 ^ (D * a))] at h
    exact ((iterateFrobenius Nimber 2 (D * a)).injective.eq_iff.mp
      (by simp only [iterateFrobenius_def]; exact h.symm))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key _ _ h (Nat.lt_succ_iff.mp j.2) hf'
  · exact key _ _ h (Nat.lt_succ_iff.mp i.2) hf'.symm

/-! ### Degrees allowed below `κ_{p^N}` -/

/-- The right-hand side of Lenstra's (1.8) for `κ_{p^N}`. -/
def GoodDeg (p N d : ℕ) : Prop := d ≠ 0 ∧ (∀ ℓ, ℓ.Prime → ℓ ∣ d → ℓ ≤ p) ∧ ¬ p ^ N ∣ d

theorem GoodDeg.of_dvd {p N d e : ℕ} (hd : GoodDeg p N d) (he : e ∣ d) : GoodDeg p N e :=
  ⟨ne_zero_of_dvd_ne_zero hd.1 he, fun ℓ hℓ h => hd.2.1 ℓ hℓ (h.trans he),
    fun h => hd.2.2 (h.trans he)⟩

theorem GoodDeg.one {p N : ℕ} (hp : 1 < p) (hN : N ≠ 0) : GoodDeg p N 1 :=
  ⟨one_ne_zero, fun ℓ hℓ h => absurd (Nat.eq_one_of_dvd_one h) hℓ.ne_one,
    fun h => by
      have := Nat.eq_one_of_dvd_one h
      rcases Nat.pow_eq_one.mp this with h | h <;> omega⟩

theorem GoodDeg.lcm {p N a b : ℕ} (hp : p.Prime) (ha : GoodDeg p N a) (hb : GoodDeg p N b) :
    GoodDeg p N (Nat.lcm a b) := by
  refine ⟨Nat.lcm_ne_zero ha.1 hb.1, fun ℓ hℓ h => ?_, fun h => ?_⟩
  · rcases hℓ.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul a b)) with h | h
    · exact ha.2.1 ℓ hℓ h
    · exact hb.2.1 ℓ hℓ h
  · rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha.1 hb.1),
      Nat.factorization_lcm ha.1 hb.1, Finsupp.sup_apply, le_max_iff] at h
    rcases h with h | h
    · exact ha.2.2 ((hp.pow_dvd_iff_le_factorization ha.1).mpr h)
    · exact hb.2.2 ((hp.pow_dvd_iff_le_factorization hb.1).mpr h)

theorem GoodDeg.finset_lcm {ι : Type*} [DecidableEq ι] {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, GoodDeg p N (f i)) : GoodDeg p N (s.lcm f) := by
  induction s using Finset.induction_on with
  | empty => simpa using GoodDeg.one hp.one_lt hN
  | insert i s hi ih =>
    rw [Finset.lcm_insert]
    exact GoodDeg.lcm hp (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem GoodDeg.mul_of_lt {p N d m : ℕ} (hp : p.Prime) (hd : GoodDeg p N d) (hm1 : 1 ≤ m)
    (hmp : m < p) : GoodDeg p N (d * m) := by
  have hpm : ¬ p ∣ m := fun h => absurd (Nat.le_of_dvd hm1 h) (by omega)
  refine ⟨mul_ne_zero hd.1 (by omega), fun ℓ hℓ h => ?_, fun h => ?_⟩
  · rcases hℓ.dvd_mul.mp h with h | h
    · exact hd.2.1 ℓ hℓ h
    · exact (Nat.le_of_dvd hm1 h).trans hmp.le
  · have hcop : Nat.Coprime (p ^ N) m :=
      Nat.Coprime.pow_left N ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
    exact hd.2.2 (hcop.dvd_of_dvd_mul_right h)

/-! ### Low-degree polynomials have roots below `κ` -/

/-- If `a < κ ↔ GoodDeg p N (deg a)` for algebraic `a`, every polynomial of degree `< p` with
coefficients below `κ` has a root below `κ`. -/
theorem exists_root_lt_of_natDegree_lt {κ : Nimber} {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (hiff : ∀ a : Nimber, deg a ≠ 0 → (a < κ ↔ GoodDeg p N (deg a)))
    (hdeg : ∀ a < κ, deg a ≠ 0) {q : Nimber[X]} (hq0 : 0 < q.natDegree) (hqp : q.natDegree < p)
    (hc : ∀ k, q.coeff k < κ) : ∃ r < κ, q.IsRoot r := by
  classical
  have hq : q ≠ 0 := by rintro rfl; simp at hq0
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (by
    rw [degree_eq_natDegree hq]; exact_mod_cast hq0.ne')
  set D := q.support.lcm (fun k => deg (q.coeff k)) with hD
  have hDgood : GoodDeg p N D :=
    GoodDeg.finset_lcm hp hN _ _ fun k _ => (hiff _ (hdeg _ (hc k))).mp (hc k)
  have hfix : ∀ k, q.coeff k ^ 2 ^ D = q.coeff k := by
    intro k
    by_cases hk : k ∈ q.support
    · exact (pow_two_pow_eq_self_iff _ _).mpr (Finset.dvd_lcm hk)
    · rw [notMem_support_iff.mp hk]; simp
  obtain ⟨m, hm1, hmq, hrm⟩ := exists_pow_two_pow_mul_eq_self hq hfix hr
  have hgood : GoodDeg p N (deg r) :=
    (hDgood.mul_of_lt hp hm1 (hmq.trans_lt hqp)).of_dvd ((pow_two_pow_eq_self_iff _ _).mp hrm)
  exact ⟨r, (hiff r hgood.1).mpr hgood, hr⟩

/-! ### `κ^p = a` from the least root-free polynomial -/

theorem coeff_X_pow_add_C {p : ℕ} (_hp : p ≠ 0) (a : Nimber) (k : ℕ) :
    ((X : Nimber[X]) ^ p + C a).coeff k = (if k = p then 1 else 0) + (if k = 0 then a else 0) := by
  rw [coeff_add, coeff_X_pow, coeff_C]

/-- `X^p + a` is the least polynomial without roots below the field `κ` when it has no root,
while every `X^p + c` (`c < a`) and every polynomial of degree `< p` has one. -/
theorem leastNoRoots_eq_of_least {κ a : Nimber} {p : ℕ} (hp0 : p ≠ 0) (hκ : IsField κ)
    (ha : a < κ) (hno : ∀ r < κ, r ^ p ≠ a) (hsmall : ∀ c < a, ∃ r < κ, r ^ p = c)
    (hlow : ∀ q : Nimber[X], 0 < q.natDegree → q.natDegree < p → (∀ k, q.coeff k < κ) →
      ∃ r < κ, q.IsRoot r) :
    leastNoRoots κ = ((X ^ p + C a : Nimber[X]) : WithTop Nimber[X]) := by
  have h0 : (0 : Nimber) < κ := hκ.toIsRing.toIsGroup.zero_lt
  have h1 : (1 : Nimber) < κ := hκ.toIsRing.one_lt
  set P : Nimber[X] := X ^ p + C a with hPdef
  have hPc : ∀ k, P.coeff k = (if k = p then 1 else 0) + (if k = 0 then a else 0) :=
    coeff_X_pow_add_C hp0 a
  have hdeg : P.degree = p := by rw [hPdef, degree_X_pow_add_C (by omega)]
  have hcoeff : ∀ k, P.coeff k < κ := by
    intro k; rw [hPc]
    refine hκ.toIsRing.toIsGroup.add_lt ?_ ?_ <;> split_ifs <;> assumption
  have hnr : ∀ r < κ, ¬ P.IsRoot r := by
    intro r hr hPr
    apply hno r hr
    rw [IsRoot, hPdef, eval_add, eval_pow, eval_X, eval_C] at hPr
    exact add_eq_zero.mp hPr
  have hle := leastNoRoots_le_of_not_isRoot (x := κ) (by rw [hdeg]; exact_mod_cast hp0.bot_lt)
    hcoeff hnr
  have hge : (P : WithTop Nimber[X]) ≤ leastNoRoots κ := by
    apply le_leastNoRoots_of_exists_isRoot
    intro q hq hqdeg hqc
    obtain ⟨n, hn, hlt⟩ := Lex.lt_def.mp hq
    rw [hPc] at hlt
    rcases lt_trichotomy n p with hnp | rfl | hnp
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · -- `q = X^p + C c` with `c < a`
        simp only [ite_eq_right hp0.symm, zero_add] at hlt
        have hqe : q = X ^ p + C (q.coeff 0) := by
          ext k
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · rw [coeff_X_pow_add_C hp0]; simp [hp0.symm]
          · rw [hn k hk, hPc, coeff_X_pow_add_C hp0]; simp [hk.ne']
        obtain ⟨r, hr, hrc⟩ := hsmall _ hlt
        refine ⟨r, hr, ?_⟩
        rw [hqe, IsRoot, eval_add, eval_pow, eval_X, eval_C, hrc, add_self]
      · simp [hnp.ne, hn0.ne'] at hlt
    · -- leading coefficient `< 1`: degree `< p`
      simp only [ite_eq_right hp0] at hlt
      have hqn : q.coeff n = 0 := Nimber.lt_one_iff.mp (by simpa using hlt)
      have hzero : ∀ k, n ≤ k → q.coeff k = 0 := by
        intro k hk
        rcases hk.eq_or_lt with rfl | hk
        · exact hqn
        · rw [hn k hk, hPc, ite_eq_right hk.ne', ite_eq_right (by omega : k ≠ 0), add_zero]
      have hnat : q.natDegree < n := by
        have hq0 : q ≠ 0 := by rintro rfl; simp at hqdeg
        by_contra h
        replace h := not_lt.mp h
        exact leadingCoeff_ne_zero.mpr hq0 (hzero _ h)
      exact hlow q (natDegree_pos_iff_degree_pos.mpr hqdeg) hnat hqc
    · simp only [ite_eq_right hnp.ne', ite_eq_right (by omega : n ≠ 0), add_zero] at hlt
      exact absurd hlt (not_lt.mpr bot_le)
  exact le_antisymm hle hge

/-- **`κ^p = a`** when `X^p + a` is the least polynomial without roots below the field `κ`:
it has no root, while every `X^p + c` (`c < a`) and every polynomial of degree `< p` has one. -/
theorem pow_eq_of_least {κ a : Nimber} {p : ℕ} (hp0 : p ≠ 0) (hκ : IsField κ) (ha : a < κ)
    (hno : ∀ r < κ, r ^ p ≠ a) (hsmall : ∀ c < a, ∃ r < κ, r ^ p = c)
    (hlow : ∀ q : Nimber[X], 0 < q.natDegree → q.natDegree < p → (∀ k, q.coeff k < κ) →
      ∃ r < κ, q.IsRoot r) :
    κ ^ p = a := by
  have hroot := hκ.toIsRing.isRoot_leastNoRoots_of_eq
    (leastNoRoots_eq_of_least hp0 hκ ha hno hsmall hlow)
  rw [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hroot
  exact add_eq_zero.mp hroot

end TransfiniteNim
