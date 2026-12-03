import TransfiniteNim.Degree
import TransfiniteNim.FiniteNimber

/-!
# Soundness of the `kappa_set` degree shortcut (`important_funcs.cpp`)

The C++ decides `q = ℓ^e ∣ deg κ(g)` without computing the degree, from per-summand values

```
struct deg_val { bool ok; uint32_t v; bool exact; };   // v ≥ v_ℓ(deg), = if exact
combine_deg_vals(parts)       // running max, how many parts attain it, all of those exact?
kappa_q_deg_val(q) = alpha_deg_val(ℓ') + valuation(q, ℓ)        // deg κ_q = q · deg α_ℓ'
finite part: v = (ℓ == 2 ? j : 0), exact, with j = least j with 2^j > msb(F)  // deg ∗F = 2^j
decision: ok && v < e → q ∈ Q;   ok && exact (and v ≥ e) → q ∉ Q;   else fall back to degree()
```

`DegVal.Sound ℓ x n` says `x` is a correct `deg_val` for a degree `n`. We prove:

* `combine_sound`: `combine_deg_vals` of sound parts is sound for the degree of the sum
  (any commutative ring of characteristic 2, summands of nonzero degree);
* `kappaQ_sound`, `valLoop_eq`: the `kappa_q_deg_val` step, and the `valuation` loop is `v_ℓ`;
* `finJ_spec`, `finite_part_sound`: the `j` loop gives `deg ∗F = 2^j` (assuming the nimbers
  below `2^(2^n)` are fields, as `FiniteNimber` does);
* `decide_in`, `decide_out`: both shortcut decisions agree with `q ∣ degree()`.

So the shortcut can only differ from `degree()` if a *domain* fact fails: `deg κ_q = q · deg α`
(`KappaDegree.deg_kappa_eq`, whose hypotheses the C++ checks) or the summand decomposition of
`κ(g)` / `α_p` (how `impartial_term_algebra` builds them).
-/

universe u

namespace TransfiniteNim

/-- C++ `deg_val`. -/
structure DegVal where
  ok : Bool
  v : ℕ
  exact : Bool

/-- `x` is a correct `deg_val` for a number `n` (a degree) at the prime `ℓ`. -/
def DegVal.Sound (ℓ : ℕ) (x : DegVal) (n : ℕ) : Prop :=
  x.ok = true → n.factorization ℓ ≤ x.v ∧ (x.exact = true → n.factorization ℓ = x.v)

/-- One iteration of the loop in `combine_deg_vals`; the state is `(r.v, at_max, max_exact)`. -/
def combineStep (st : ℕ × ℕ × Bool) (x : DegVal) : ℕ × ℕ × Bool :=
  if st.1 < x.v then (x.v, 1, x.exact)
  else if x.v = st.1 then (st.1, st.2.1 + 1, st.2.2 && x.exact)
  else st

/-- C++ `combine_deg_vals`. -/
def combine (L : List DegVal) : DegVal :=
  if L.all (·.ok) then
    let st := L.foldl combineStep (0, 0, true)
    ⟨true, st.1, st.1 == 0 || (st.2.1 == 1 && st.2.2)⟩
  else ⟨false, 0, false⟩

section Combine

variable {K : Type*} [CommRing K] [CharP K 2]

/-- Loop invariant of `combine_deg_vals`, for the running sum `s` of the summands seen so far. -/
def CombineInv (ℓ : ℕ) (st : ℕ × ℕ × Bool) (s : K) : Prop :=
  deg s ≠ 0 ∧ (deg s).factorization ℓ ≤ st.1 ∧
    (st.2.1 = 0 → (s = 0 ∧ st.1 = 0) ∨ (deg s).factorization ℓ < st.1) ∧
    (st.2.1 = 1 → st.2.2 = true → (deg s).factorization ℓ = st.1)

omit [CharP K 2] in
theorem combineInv_init (ℓ : ℕ) : CombineInv ℓ (0, 0, true) (0 : K) := by
  refine ⟨by simp [deg_zero], by simp [deg_zero], fun _ => Or.inl ⟨rfl, rfl⟩, ?_⟩
  intro h; simp at h

theorem combineInv_step {ℓ : ℕ} {st : ℕ × ℕ × Bool} {s a : K} (hinv : CombineInv ℓ st s)
    {x : DegVal} (hx : x.ok = true) (hsound : x.Sound ℓ (deg a)) (ha : deg a ≠ 0) :
    CombineInv ℓ (combineStep st x) (s + a) := by
  obtain ⟨V, c, e⟩ := st
  obtain ⟨hs0, hsV, hc0, hc1⟩ := hinv
  obtain ⟨hax, hexact⟩ := hsound hx
  simp only at hs0 hsV hc0 hc1
  obtain ⟨hsum0, hsumle⟩ := factorization_deg_add_le hs0 ha ℓ
  unfold combineStep
  split_ifs with hlt heq <;> (try dsimp only)
  · -- new strict maximum
    refine ⟨hsum0, by omega, by simp, fun _ he => ?_⟩
    have := hexact he
    rw [add_comm]
    exact (factorization_deg_add_of_lt ha hs0 (by omega)).trans this
  · -- ties the maximum
    subst heq
    refine ⟨hsum0, by omega, by simp, fun h1 he => ?_⟩
    dsimp only at h1 he
    have hc : c = 0 := by omega
    simp only [Bool.and_eq_true] at he
    have := hexact he.2
    rcases hc0 hc with ⟨rfl, -⟩ | hlt'
    · simpa using this
    · rw [add_comm]; exact (factorization_deg_add_of_lt ha hs0 (by omega)).trans this
  · -- below the maximum: state unchanged
    have hlt' : x.v < V := by omega
    refine ⟨hsum0, by omega, fun hc => ?_, fun h1 he => ?_⟩
    · rcases hc0 hc with ⟨-, rfl⟩ | h
      · omega
      · exact Or.inr (by omega)
    · exact (factorization_deg_add_of_lt hs0 ha (by rw [hc1 h1 he]; omega)).trans (hc1 h1 he)

theorem combineInv_foldl {ℓ : ℕ} :
    ∀ (L : List (DegVal × K)) (st : ℕ × ℕ × Bool) (s : K), CombineInv ℓ st s →
      (∀ y ∈ L, y.1.ok = true ∧ y.1.Sound ℓ (deg y.2) ∧ deg y.2 ≠ 0) →
      CombineInv ℓ ((L.map Prod.fst).foldl combineStep st) (s + (L.map Prod.snd).sum)
  | [], st, s, h, _ => by simpa using h
  | y :: L, st, s, h, hL => by
    obtain ⟨hok, hsd, hd⟩ := hL y (by simp)
    have := combineInv_foldl L _ _ (combineInv_step h hok hsd hd)
      (fun z hz => hL z (by simp [hz]))
    simpa [add_assoc] using this

/-- **`combine_deg_vals` is sound**: if every part is a sound `deg_val` for its summand, the
result is a sound `deg_val` for the degree of the sum. -/
theorem combine_sound {ℓ : ℕ} (L : List (DegVal × K))
    (hL : ∀ y ∈ L, y.1.Sound ℓ (deg y.2) ∧ deg y.2 ≠ 0) :
    (combine (L.map Prod.fst)).Sound ℓ (deg (L.map Prod.snd).sum) := by
  intro hok
  unfold combine at hok ⊢
  split_ifs at hok ⊢ with hall
  dsimp only at hok ⊢
  · simp only [List.all_eq_true, List.mem_map] at hall
    have hok' : ∀ y ∈ L, y.1.ok = true ∧ y.1.Sound ℓ (deg y.2) ∧ deg y.2 ≠ 0 :=
      fun y hy => ⟨hall _ ⟨y, hy, rfl⟩, hL y hy⟩
    obtain ⟨-, hle, -, h1⟩ := combineInv_foldl L _ _ (combineInv_init ℓ) hok'
    rw [zero_add] at hle h1
    refine ⟨hle, fun he => ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at he
    rcases he with h0 | ⟨hc, he⟩
    · rw [h0] at hle ⊢; omega
    · exact h1 hc he

end Combine

/-! ## The decision in `kappa_set` -/

/-- `ok && v < e` ⇒ `ℓ^e ∤ deg`, so `q` is put in the set. -/
theorem decide_in {ℓ e n : ℕ} (hℓ : ℓ.Prime) (hn : n ≠ 0) {x : DegVal} (hx : x.Sound ℓ n)
    (hok : x.ok = true) (hv : x.v < e) : ¬ ℓ ^ e ∣ n := by
  rw [hℓ.pow_dvd_iff_le_factorization hn]
  have := (hx hok).1
  omega

/-- `ok && exact && v ≥ e` ⇒ `ℓ^e ∣ deg`, so `q` is left out. -/
theorem decide_out {ℓ e n : ℕ} (hℓ : ℓ.Prime) (hn : n ≠ 0) {x : DegVal} (hx : x.Sound ℓ n)
    (hok : x.ok = true) (hex : x.exact = true) (hv : e ≤ x.v) : ℓ ^ e ∣ n := by
  rw [hℓ.pow_dvd_iff_le_factorization hn, (hx hok).2 hex]
  exact hv

/-! ## The parts -/

/-- C++ `valuation(n, l)`: `while (n != 0 && n % l == 0) { n /= l; v++; }`. -/
def valLoop (l n : ℕ) : ℕ :=
  if h : n ≠ 0 ∧ n % l = 0 ∧ 2 ≤ l then
    have : n / l < n := Nat.div_lt_self (Nat.pos_of_ne_zero h.1) (by omega)
    valLoop l (n / l) + 1
  else 0
termination_by n

/-- The `valuation` loop computes the `ℓ`-adic valuation. -/
theorem valLoop_eq {l : ℕ} (hl : l.Prime) (n : ℕ) : valLoop l n = n.factorization l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [valLoop]
    split_ifs with h
    · obtain ⟨hn, hmod, -⟩ := h
      have hdvd : l ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hlt : n / l < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hl.one_lt
      rw [ih _ hlt]
      obtain ⟨m, rfl⟩ := hdvd
      have hm : m ≠ 0 := by rintro rfl; simp at hn
      rw [Nat.mul_div_cancel_left _ hl.pos, Nat.factorization_mul hl.ne_zero hm,
        Finsupp.add_apply, hl.factorization_self]
      ring
    · push Not at h
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have : ¬ l ∣ n := fun hd => by
          have := h hn (Nat.mod_eq_zero_of_dvd hd); have := hl.two_le; omega
        exact (Nat.factorization_eq_zero_of_not_dvd this).symm

/-- `kappa_q_deg_val`: from a sound value for `deg α` and `deg κ = q · deg α`
(`KappaDegree.deg_kappa_eq`), adding `valuation(q, ℓ)` gives a sound value for `deg κ`. -/
theorem kappaQ_sound {ℓ q dα dκ : ℕ} (hℓ : ℓ.Prime) (hq : q ≠ 0) (hdα : dα ≠ 0)
    (hκ : dκ = q * dα) {a : DegVal} (ha : a.Sound ℓ dα) :
    (⟨a.ok, a.v + valLoop ℓ q, a.exact⟩ : DegVal).Sound ℓ dκ := by
  intro hok
  obtain ⟨h1, h2⟩ := ha hok
  dsimp only
  rw [hκ, Nat.factorization_mul hq hdα, Finsupp.add_apply, valLoop_eq hℓ]
  exact ⟨by omega, fun he => by rw [h2 he]; ring⟩

/-- The `j` loop for the finite summand: `j = 0` if `F ≤ 1`, otherwise the least `j` with
`2^j > msb(F)` (`msb = Nat.log 2`). -/
noncomputable def finJ (F : ℕ) : ℕ :=
  if F ≤ 1 then 0 else Nat.find (⟨_, Nat.lt_two_pow_self⟩ : ∃ j, Nat.log 2 F < 2 ^ j)

/-- For `F ≥ 2`, `finJ F` satisfies the hypotheses of `deg_natCast`. -/
theorem finJ_spec {F : ℕ} (hF : 2 ≤ F) :
    1 ≤ finJ F ∧ 2 ^ 2 ^ (finJ F - 1) ≤ F ∧ F < 2 ^ 2 ^ finJ F := by
  have hF' : ¬ F ≤ 1 := by omega
  have hex : ∃ j, Nat.log 2 F < 2 ^ j := ⟨_, Nat.lt_two_pow_self⟩
  have hj : finJ F = Nat.find hex := by simp [finJ, hF']
  have hlog : 1 ≤ Nat.log 2 F := Nat.le_log_of_pow_le (by norm_num) (by simpa using hF)
  have hspec := Nat.find_spec hex
  have hj1 : 1 ≤ Nat.find hex := by
    by_contra h0
    have : Nat.find hex = 0 := by omega
    rw [this] at hspec; simp at hspec; omega
  rw [hj]
  refine ⟨hj1, ?_, ?_⟩
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hmin
    exact (Nat.pow_le_pow_right (by norm_num) hmin).trans (Nat.pow_log_le_self 2 (by omega))
  · exact (Nat.lt_pow_succ_log_self (by norm_num) F).trans_le
      (Nat.pow_le_pow_right (by norm_num) hspec)

/-- The finite part `{ok, ℓ == 2 ? j : 0, exact}` is sound for `deg 2^j`. -/
theorem finite_part_sound {ℓ : ℕ} (hℓ : ℓ.Prime) (j : ℕ) :
    (⟨true, if ℓ = 2 then j else 0, true⟩ : DegVal).Sound ℓ (2 ^ j) := by
  intro _
  rw [Nat.Prime.factorization_pow Nat.prime_two]
  split_ifs with h
  · subst h; simp
  · simp [Ne.symm h]

/-- The finite summand `∗F` has degree `2^(finJ F)` (for `F ≤ 1` too), if the nimbers below
each `2^(2^n)` form a field. -/
theorem deg_finite_summand (hF : ∀ n : ℕ, Nimber.IsField (Nimber.of ((2 ^ 2 ^ n : ℕ) : Ordinal.{u})))
    (F : ℕ) : deg (Nimber.of (F : Ordinal.{u})) = 2 ^ finJ F := by
  rcases Nat.lt_or_ge F 2 with h | h
  · have hj : finJ F = 0 := by simp [finJ, show F ≤ 1 by omega]
    rw [hj, pow_zero]
    interval_cases F
    · simpa using deg_zero (K := Nimber.{u})
    · simp only [Nat.cast_one, Nimber.of_one]
      rw [deg, Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt, sq]; simp
  · obtain ⟨h1, hlo, hhi⟩ := finJ_spec h
    exact deg_natCast_of_isField hF h1 hlo hhi

end TransfiniteNim
