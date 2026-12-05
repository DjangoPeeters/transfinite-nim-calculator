import TransfiniteNim.KappaSet
import TransfiniteNim.FieldSize

/-!
# Component primes and `term_count`, modeled after `important_funcs.cpp`

The C++ builds the algebra for `excess(p)` from a list of prime-power *components*:

```
q_set(p)                 = (p == 2) ? {} : kappa_set(f(p))
primitive_components(q)  = {ℓ, ℓ², …, q}                      (q = ℓ^n, ℓ = prime_pow(q).first)
                           ∪ ⋃_{q1 ∈ q_set(ℓ)} primitive_components(q1)
                           ∪ finite_components(ℓ, excess(ℓ))
finite_components(p, m)  = {2, 4, …, 2^(K+1)}                 (some K, or {})
excess(p) components     = ⋃_{q ∈ q_set(p)} primitive_components(q) ∪ finite_components(p, m)
term_count_calc(C)       = ∏_{c ∈ C, deduplicated} prime_pow(c).first
```

`PrimComp D F q c` is the least relation closed under the three clauses of
`primitive_components`, so it is exactly the set the recursion returns (whenever it returns).
As in `KappaSet`, `D` stands for `degree(κ(g))` and is arbitrary. `F ℓ` stands for whatever
`finite_components(ℓ, ·)` returns; we only use that its elements are powers of two `≥ 2`.

**Main result (`not_dvd_termCount`).** Every component prime of `excess(p)` is `< p`, so
`p ∤ T` for `T = term_count`. With `FieldSize.pow_test_eq_of_not_dvd` this closes README caveat
3: the C++ test in `GF(2^T)` answers the same as Lenstra's test in `2(β) = GF(2^d)`, for any
`d ∣ T` with `p ∣ 2^d - 1` (`excess_test_eq_lenstra_test`).

**Second result (`ordTwo_dvd_termCount_excess`).** `f(p) ∣ T`, so `div_2_pow_min_1(p, T)` never
fails. This needs one hypothesis about `degree()`: each `D g` divides the term count of the
algebra built for `kappa_set(g)`, which is where the C++ computes it. That holds as soon as that
algebra is the field `GF(2^T)` (`deg_dvd_of_card`), i.e. it is a correctness property of
`impartial_term_algebra`, not of the recursion. The proof follows `kappa_set`: the prime-power
part `q` of `h` either stays in the Q-set (its chain `ℓ, …, q` gives `q ∣ T`) or is dropped
because `q ∣ D(h/q) ∣ T(h/q)`. **`hD` is proved** in `TermAlgebra` (`hD_true`) for the true
degrees, given the true excesses: `ordTwo_dvd_termCount_excess_true`.
-/

namespace TransfiniteNim

/-- C++ `q_set(p)`. -/
noncomputable def qSet (D : ℕ → ℕ) (p : ℕ) : List ℕ := if p = 2 then [] else kappaSet D (ordTwo p)

/-- `c` is one of the components that C++ `primitive_components(q)` returns. -/
inductive PrimComp (D : ℕ → ℕ) (F : ℕ → Set ℕ) : ℕ → ℕ → Prop
  /-- the chain `ℓ, ℓ², …, q` -/
  | chain {q i : ℕ} (hi : 1 ≤ i) (hin : i ≤ q.factorization q.minFac) :
      PrimComp D F q (q.minFac ^ i)
  /-- the recursion into `q_set(ℓ)` -/
  | sub {q q1 c : ℕ} (hq1 : q1 ∈ qSet D q.minFac) (h : PrimComp D F q1 c) : PrimComp D F q c
  /-- `finite_components(ℓ, excess(ℓ))` -/
  | fin {q c : ℕ} (hc : c ∈ F q.minFac) : PrimComp D F q c

/-- `c` is one of the components of the algebra built by `excess(p)`, for the finite
components `F p` of the current guess. -/
def ExcessComp (D : ℕ → ℕ) (F : ℕ → Set ℕ) (p c : ℕ) : Prop :=
  (∃ q ∈ qSet D p, PrimComp D F q c) ∨ c ∈ F p

/-- C++ `term_count_calc`: the product of `prime_pow(c).first` over the distinct components. -/
def termCount (C : Finset ℕ) : ℕ := ∏ c ∈ C, c.minFac

/-- Finite components are powers of two `≥ 2`. -/
def FinOK (F : ℕ → Set ℕ) : Prop := ∀ ℓ c, c ∈ F ℓ → ∃ k, c = 2 ^ (k + 1)

theorem minFac_two_pow_succ (k : ℕ) : (2 ^ (k + 1)).minFac = 2 :=
  Nat.minFac_eq_two_iff _ |>.mpr (dvd_pow_self 2 (Nat.succ_ne_zero k))

/-- Elements of `q_set(ℓ)` (ℓ prime) are prime powers whose prime is `< ℓ`. -/
theorem mem_qSet {D : ℕ → ℕ} {ℓ q : ℕ} (hℓ : ℓ.Prime) (hq : q ∈ qSet D ℓ) :
    IsPrimePow q ∧ q.minFac < ℓ := by
  unfold qSet at hq
  split_ifs at hq with h2
  · simp at hq
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hf := two_le_ordTwo (p := ℓ) h2
  refine ⟨(mem_kappaSet D hq).2 hf, ?_⟩
  have h1 : q.minFac ∣ ℓ - 1 := (minFac_dvd_of_mem_kappaSet D hq).trans (ordTwo_dvd_sub_one h2)
  have := Nat.le_of_dvd (by have := hℓ.two_le; omega) h1
  have := hℓ.two_le
  omega

/-- Every component of `primitive_components(q)` is `≥ 2`, with prime at most `q`'s prime. -/
theorem PrimComp.minFac_le {D : ℕ → ℕ} {F : ℕ → Set ℕ} (hF : FinOK F) {q c : ℕ}
    (h : PrimComp D F q c) (hq : IsPrimePow q) : 2 ≤ c ∧ c.minFac ≤ q.minFac := by
  induction h with
  | @chain q i hi hin =>
    have hℓ : q.minFac.Prime := Nat.minFac_prime hq.ne_one
    refine ⟨?_, ?_⟩
    · calc 2 ≤ q.minFac := hℓ.two_le
        _ = q.minFac ^ 1 := (pow_one _).symm
        _ ≤ q.minFac ^ i := Nat.pow_le_pow_right hℓ.pos hi
    · rw [hℓ.pow_minFac (by omega)]
  | @sub q q1 c hq1 h ih =>
    have hℓ : q.minFac.Prime := Nat.minFac_prime hq.ne_one
    obtain ⟨hpp, hlt⟩ := mem_qSet hℓ hq1
    obtain ⟨h1, h2⟩ := ih hpp
    exact ⟨h1, by omega⟩
  | @fin q c hc =>
    obtain ⟨k, rfl⟩ := hF _ _ hc
    have hℓ : q.minFac.Prime := Nat.minFac_prime hq.ne_one
    refine ⟨?_, by rw [minFac_two_pow_succ]; exact hℓ.two_le⟩
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Every component prime of `excess(p)` is `< p`** (`p` an odd prime). -/
theorem ExcessComp.minFac_lt {D : ℕ → ℕ} {F : ℕ → Set ℕ} (hF : FinOK F) {p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (h : ExcessComp D F p c) : 2 ≤ c ∧ c.minFac < p := by
  rcases h with ⟨q, hq, hc⟩ | hc
  · obtain ⟨hpp, hlt⟩ := mem_qSet hp hq
    obtain ⟨h1, h2⟩ := hc.minFac_le hF hpp
    exact ⟨h1, by omega⟩
  · obtain ⟨k, rfl⟩ := hF _ _ hc
    refine ⟨?_, by rw [minFac_two_pow_succ]; have := hp.two_le; omega⟩
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A prime `p` doesn't divide a product of primes `< p`. -/
theorem not_dvd_termCount_of_lt {p : ℕ} (hp : p.Prime) {C : Finset ℕ}
    (hC : ∀ c ∈ C, 2 ≤ c ∧ c.minFac < p) : ¬ p ∣ termCount C := by
  intro hdvd
  obtain ⟨c, hc, hpc⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  obtain ⟨h2, hlt⟩ := hC c hc
  have := (Nat.prime_dvd_prime_iff_eq hp (Nat.minFac_prime (by omega))).mp hpc
  omega

/-- **`p ∤ term_count`** for the algebra `excess(p)` builds (`p` an odd prime). -/
theorem not_dvd_termCount {D : ℕ → ℕ} {F : ℕ → Set ℕ} (hF : FinOK F) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {C : Finset ℕ} (hC : ∀ c ∈ C, ExcessComp D F p c) :
    ¬ p ∣ termCount C :=
  not_dvd_termCount_of_lt hp fun c hc => (hC c hc).minFac_lt hF hp hp2

/-- **README caveat 3, closed.** For any element `x` of degree dividing `d` with `d ∣ T`
(`T = term_count` of `excess(p)`'s algebra) and `p ∣ 2^d - 1`, the C++ test in `GF(2^T)`
agrees with Lenstra's (3.6) test in `GF(2^d)`. -/
theorem excess_test_eq_lenstra_test {K : Type*} [Field K] [CharP K 2]
    {D : ℕ → ℕ} {F : ℕ → Set ℕ} (hF : FinOK F) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {C : Finset ℕ} (hC : ∀ c ∈ C, ExcessComp D F p c) {d : ℕ} (hdT : d ∣ termCount C)
    {x : K} (hx : x ≠ 0) (hxd : x ^ 2 ^ d = x) (hpd : p ∣ 2 ^ d - 1) :
    x ^ ((2 ^ termCount C - 1) / p) = 1 ↔ x ^ ((2 ^ d - 1) / p) = 1 := by
  obtain ⟨r, hr⟩ := hdT
  have hpr : ¬ p ∣ r := fun h =>
    not_dvd_termCount hF hp hp2 hC (hr ▸ dvd_mul_of_dvd_right h d)
  rw [hr]
  exact pow_test_eq_of_not_dvd hp hx hxd hpd hpr

/-! ## `f(p) ∣ term_count` (README caveat 2) -/

section FDvd

variable {D : ℕ → ℕ} {F : ℕ → Set ℕ}

/-- The chain `ℓ, ℓ², …, q` of a prime power `q`. -/
def chainSet (q : ℕ) : Set ℕ := (fun i => q.minFac ^ i) '' Set.Icc 1 (q.factorization q.minFac)

/-- One unfolding of `primitive_components(q)`. -/
theorem primComp_subset (q : ℕ) :
    {c | PrimComp D F q c} ⊆
      chainSet q ∪ (⋃ q1 ∈ (qSet D q.minFac).toFinset, {c | PrimComp D F q1 c}) ∪ F q.minFac := by
  intro c h
  cases h with
  | chain hi hin => exact Or.inl (Or.inl ⟨_, ⟨hi, hin⟩, rfl⟩)
  | sub hq1 h => exact Or.inl (Or.inr (Set.mem_biUnion (List.mem_toFinset.mpr hq1) h))
  | fin hc => exact Or.inr hc

/-- `primitive_components(q)` is finite (the C++ recursion terminates): strong induction on
the prime of `q`, which drops along `q_set`. -/
theorem primComp_finite (hFfin : ∀ ℓ, (F ℓ).Finite) {q : ℕ} (hq : IsPrimePow q) :
    {c | PrimComp D F q c}.Finite := by
  induction h : q.minFac using Nat.strong_induction_on generalizing q with
  | _ ℓ ih =>
    have hℓ : q.minFac.Prime := Nat.minFac_prime hq.ne_one
    refine Set.Finite.subset ?_ (primComp_subset q)
    refine ((Set.Finite.image _ (Set.finite_Icc _ _)).union ?_).union (hFfin _)
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun q1 hq1 => ?_
    obtain ⟨hpp, hlt⟩ := mem_qSet hℓ (List.mem_toFinset.mp hq1)
    exact ih _ (h ▸ hlt) hpp rfl

/-- The components of the algebra C++ builds for a list `Q` of prime powers. -/
def compSet (D : ℕ → ℕ) (F : ℕ → Set ℕ) (Q : List ℕ) : Set ℕ := {c | ∃ q ∈ Q, PrimComp D F q c}

theorem compSet_finite (hFfin : ∀ ℓ, (F ℓ).Finite) {Q : List ℕ} (hQ : ∀ q ∈ Q, IsPrimePow q) :
    (compSet D F Q).Finite := by
  have : compSet D F Q = ⋃ q ∈ Q.toFinset, {c | PrimComp D F q c} := by
    ext c; simp [compSet]
  rw [this]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun q hq =>
    primComp_finite hFfin (hQ q (List.mem_toFinset.mp hq))

/-- C++ `term_count_calc` of a (finite) set of components. -/
noncomputable def termCountSet (S : Set ℕ) : ℕ := ∏ᶠ c ∈ S, c.minFac

theorem termCountSet_dvd_of_subset {S S' : Set ℕ} (hS' : S'.Finite) (hSS : S ⊆ S') :
    termCountSet S ∣ termCountSet S' := by
  have hS := hS'.subset hSS
  unfold termCountSet
  rw [finprod_mem_eq_finite_toFinset_prod _ hS, finprod_mem_eq_finite_toFinset_prod _ hS']
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Set.Finite.toFinset_subset_toFinset.mpr hSS)

/-- The chain of a prime power `q` contributes exactly `q` to `term_count`. -/
theorem termCountSet_chainSet {q : ℕ} (hq : IsPrimePow q) : termCountSet (chainSet q) = q := by
  have hℓ : q.minFac.Prime := Nat.minFac_prime hq.ne_one
  have hinj : Set.InjOn (fun i => q.minFac ^ i) (Set.Icc 1 (q.factorization q.minFac)) :=
    fun a _ b _ h => Nat.pow_right_injective hℓ.two_le h
  unfold termCountSet chainSet
  rw [finprod_mem_image hinj, finprod_mem_eq_finite_toFinset_prod _ (Set.finite_Icc _ _)]
  rw [Finset.prod_congr rfl (g := fun _ => q.minFac) (fun i hi => by
    simp only [Set.Finite.mem_toFinset, Set.mem_Icc] at hi
    exact hℓ.pow_minFac (by omega))]
  have hI : (Set.finite_Icc 1 (q.factorization q.minFac)).toFinset =
      Finset.Icc 1 (q.factorization q.minFac) := by ext; simp
  rw [Finset.prod_const, hI, Nat.card_Icc, Nat.add_sub_cancel]
  exact hq.minFac_pow_factorization_eq

theorem dvd_termCountSet_of_mem (hFfin : ∀ ℓ, (F ℓ).Finite) {Q : List ℕ}
    (hQ : ∀ q ∈ Q, IsPrimePow q) {q : ℕ} (hq : q ∈ Q) : q ∣ termCountSet (compSet D F Q) := by
  have hpp := hQ q hq
  rw [← termCountSet_chainSet hpp] at *
  apply termCountSet_dvd_of_subset (compSet_finite hFfin hQ)
  rintro _ ⟨i, ⟨hi, hin⟩, rfl⟩
  exact ⟨q, hq, PrimComp.chain hi hin⟩

theorem compSet_mono {Q Q' : List ℕ} (h : ∀ x ∈ Q, x ∈ Q') : compSet D F Q ⊆ compSet D F Q' :=
  fun _ ⟨q, hq, hc⟩ => ⟨q, h q hq, hc⟩

theorem isPrimePow_of_mem_kappaSet {h q : ℕ} (hh : 2 ≤ h) (hq : q ∈ kappaSet D h) :
    IsPrimePow q := (mem_kappaSet D hq).2 hh

/-- **`h ∣ term_count` of the algebra for `kappa_set(h)`**, provided every degree the C++ used
divides the term count of the algebra it was computed in (`hD`, true when that algebra is the
field `GF(2^T)`: see `deg_dvd_of_pow_card`). -/
theorem dvd_termCount_kappaSet (hFfin : ∀ ℓ, (F ℓ).Finite)
    (hD : ∀ g, 2 ≤ g → D g ∣ termCountSet (compSet D F (kappaSet D g))) :
    ∀ h, 2 ≤ h → h ∣ termCountSet (compSet D F (kappaSet D h)) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro hh
    have hQh : ∀ x ∈ kappaSet D h, IsPrimePow x := fun x hx => isPrimePow_of_mem_kappaSet hh hx
    by_cases hc : 2 ≤ h ∧ maxPowMinPrimeDiv h ≠ h
    · set q := maxPowMinPrimeDiv h with hqdef
      have hg2 := mem_kappaSet.two_le_div_of_ne hc
      have hlt : h / q < h := Nat.div_lt_self (by omega) (one_lt_maxPowMinPrimeDiv hc.1)
      have hK : kappaSet D h =
          if q ∣ D (h / q) then kappaSet D (h / q) else q :: kappaSet D (h / q) := by
        rw [kappaSet, dite_eq_left hc]
      have hsub : ∀ x ∈ kappaSet D (h / q), x ∈ kappaSet D h := by
        intro x hx; rw [hK]; split_ifs <;> simp [hx]
      have hTgh : termCountSet (compSet D F (kappaSet D (h / q))) ∣
          termCountSet (compSet D F (kappaSet D h)) :=
        termCountSet_dvd_of_subset (compSet_finite hFfin hQh) (compSet_mono hsub)
      have hgT := (ih _ hlt hg2).trans hTgh
      have hqT : q ∣ termCountSet (compSet D F (kappaSet D h)) := by
        by_cases hdvd : q ∣ D (h / q)
        · exact (hdvd.trans (hD _ hg2)).trans hTgh
        · exact dvd_termCountSet_of_mem hFfin hQh (by rw [hK, ite_eq_right hdvd]; simp)
      have hcop := coprime_maxPowMinPrimeDiv (n := h) (by omega)
      have := hcop.mul_dvd_of_dvd_of_dvd hqT hgT
      rwa [Nat.mul_div_cancel' (maxPowMinPrimeDiv_dvd h)] at this
    · have hK : kappaSet D h = [h] := by rw [kappaSet, dite_eq_right hc]
      exact dvd_termCountSet_of_mem hFfin hQh (by rw [hK]; simp)

/-- Why `hD` holds: in a ring of characteristic 2 where every `x` satisfies `x^(2^T) = x`
(e.g. the field `GF(2^T)` that `impartial_term_algebra` builds), the brute-force
`degree()` (least `m ≥ 1` with `x^(2^m) = x`) divides `T`. -/
theorem deg_dvd_of_pow_eq_self {K : Type*} [CommRing K] [CharP K 2] {T : ℕ}
    (hK : ∀ x : K, x ^ 2 ^ T = x) (x : K) : deg x ∣ T :=
  (pow_two_pow_eq_self_iff T x).mp (hK x)

/-- Same, for a finite field with `2^T` elements. -/
theorem deg_dvd_of_card {K : Type*} [Field K] [Fintype K] [CharP K 2] {T : ℕ}
    (hK : Fintype.card K = 2 ^ T) (x : K) : deg x ∣ T :=
  deg_dvd_of_pow_eq_self (fun y => hK ▸ FiniteField.pow_card y) x

theorem excessCompSet_finite (hFfin : ∀ ℓ, (F ℓ).Finite) {p : ℕ} (hp : p.Prime) :
    {c | ExcessComp D F p c}.Finite := by
  have hQ : ∀ q ∈ qSet D p, IsPrimePow q := fun q hq => (mem_qSet hp hq).1
  refine ((compSet_finite (D := D) hFfin hQ).union (hFfin p)).subset ?_
  rintro c (⟨q, hq, hc⟩ | hc)
  · exact Or.inl ⟨q, hq, hc⟩
  · exact Or.inr hc

/-- **README caveat 2, closed (given `hD`).** `f(p)` divides the term count `T` of the
algebra `excess(p)` builds, whatever the finite components of the current guess are. -/
theorem ordTwo_dvd_termCount_excess (hFfin : ∀ ℓ, (F ℓ).Finite)
    (hD : ∀ g, 2 ≤ g → D g ∣ termCountSet (compSet D F (kappaSet D g)))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ordTwo p ∣ termCountSet {c | ExcessComp D F p c} := by
  have : Fact p.Prime := ⟨hp⟩
  have hf := two_le_ordTwo (p := p) hp2
  refine (dvd_termCount_kappaSet hFfin hD _ hf).trans
    (termCountSet_dvd_of_subset (excessCompSet_finite hFfin hp) ?_)
  rintro c ⟨q, hq, hc⟩
  exact Or.inl ⟨q, by simpa [qSet, hp2] using hq, hc⟩

/-- Hence `div_2_pow_min_1(p, T)` always succeeds: the `exit(1)` branch in `excess()` is
unreachable. -/
theorem dvd_two_pow_termCount_sub_one (hFfin : ∀ ℓ, (F ℓ).Finite)
    (hD : ∀ g, 2 ≤ g → D g ∣ termCountSet (compSet D F (kappaSet D g)))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ 2 ^ termCountSet {c | ExcessComp D F p c} - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact (dvd_two_pow_sub_one_iff _).mpr (ordTwo_dvd_termCount_excess hFfin hD hp hp2)

end FDvd

end TransfiniteNim
