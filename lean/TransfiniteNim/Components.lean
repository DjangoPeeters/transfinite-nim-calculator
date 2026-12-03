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

end TransfiniteNim
