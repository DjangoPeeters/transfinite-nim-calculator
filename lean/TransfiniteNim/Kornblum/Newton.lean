import Mathlib

/-!
# Newton's identity for `∏ (1 - α X)`

For a multiset `s` of complex numbers let `Q s = ∏_{α ∈ s} (1 - α X)` and
`psum s k = -∑_{α ∈ s} α ^ k` (with `psum s 0 = 0`). Then for every `n`,

  `n · [X^n] Q s = ∑_{k ≤ n} psum s k · [X^(n-k)] Q s`  (`newton`).

Since this recursion determines the sequence `psum` from the coefficients of `Q s`
(`eq_of_recursion`), any other sequence satisfying it is `psum s`.
-/

open PowerSeries Finset

namespace Kornblum

/-- `∏_{α ∈ s} (1 - α X)` as a power series. -/
noncomputable def Q (s : Multiset ℂ) : ℂ⟦X⟧ := (s.map fun α => (1 - C α * X : ℂ⟦X⟧)).prod

/-- Negated power sums, with value `0` at `0`. -/
noncomputable def psum (s : Multiset ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else -(s.map (· ^ k)).sum

/-- The Euler operator `X d/dX`. -/
noncomputable def euler (A : ℂ⟦X⟧) : ℂ⟦X⟧ := mk fun n => (n : ℂ) * coeff n A

theorem euler_mul (A B : ℂ⟦X⟧) : euler (A * B) = euler A * B + A * euler B := by
  ext n
  simp only [euler, coeff_mk, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun ij hij => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  rw [← hij]; push_cast; ring

theorem euler_one_sub (α : ℂ) : euler (1 - C α * X) = -(C α * X) := by
  ext n
  simp only [euler, coeff_mk, map_sub, coeff_one, coeff_C_mul, coeff_X, map_neg]
  rcases n with _ | _ | n <;> simp

/-- `G α = -∑_{k ≥ 1} α ^ k X ^ k`. -/
noncomputable def G (α : ℂ) : ℂ⟦X⟧ := mk fun k => if k = 0 then 0 else -α ^ k

theorem one_sub_mul_G (α : ℂ) : (1 - C α * X) * G α = -(C α * X) := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, map_neg, coeff_C_mul]
  rcases n with _ | n
  · simp [G]
  · rw [coeff_succ_X_mul]
    rcases n with _ | n
    · simp [G, coeff_X]
    · simp [G, coeff_X]; ring

theorem euler_Q (s : Multiset ℂ) : euler (Q s) = Q s * mk (psum s) := by
  induction s using Multiset.induction_on with
  | empty =>
    have : mk (psum 0) = 0 := by ext n; simp [psum]
    simp [Q, this, euler]; ext n; simp
  | cons α t ih =>
    have hQ : Q (α ::ₘ t) = (1 - C α * X) * Q t := by simp [Q]
    have hP : mk (psum (α ::ₘ t)) = G α + mk (psum t) := by
      ext k; simp only [psum, G, coeff_mk, map_add, Multiset.map_cons, Multiset.sum_cons]
      split_ifs <;> ring
    rw [hQ, euler_mul, euler_one_sub, ih, hP, mul_add, ← one_sub_mul_G α]
    ring

/-- **Newton's identity.** -/
theorem newton (s : Multiset ℂ) (n : ℕ) :
    (n : ℂ) * coeff n (Q s) = ∑ k ∈ range (n + 1), psum s k * coeff (n - k) (Q s) := by
  have := congrArg (coeff n) (euler_Q s)
  rw [euler, coeff_mk, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (Q s) * coeff j (mk (psum s)))] at this
  rw [this, ← Finset.sum_range_reflect]
  refine sum_congr rfl (fun k hk => ?_)
  rw [mem_range] at hk
  rw [coeff_mk, mul_comm]
  congr 2; omega

/-- The recursion `n c n = ∑_{k ≤ n} S k c (n - k)` with `c 0 = 1` determines `S`. -/
theorem eq_of_recursion {c S T : ℕ → ℂ} (hc : c 0 = 1)
    (hS : ∀ n : ℕ, (n : ℂ) * c n = ∑ k ∈ range (n + 1), S k * c (n - k))
    (hT : ∀ n : ℕ, (n : ℂ) * c n = ∑ k ∈ range (n + 1), T k * c (n - k)) : S = T := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := (hS n).symm.trans (hT n)
    rw [sum_range_succ, sum_range_succ, Nat.sub_self, hc, mul_one, mul_one] at h
    rwa [sum_congr rfl (fun k hk => by rw [ih k (mem_range.mp hk)]), add_left_cancel_iff] at h

/-- A complex polynomial with constant term `1` is `∏ (1 - α X)` over the inverses `α` of its
roots. -/
theorem exists_Q_eq (A : Polynomial ℂ) (h0 : A.coeff 0 = 1) :
    ∃ s : Multiset ℂ, Multiset.card s = A.natDegree ∧ ∀ n, A.coeff n = coeff n (Q s) := by
  classical
  set r := A.roots with hr
  refine ⟨r.map (·⁻¹), by simp [hr, IsAlgClosed.card_roots_eq_natDegree], ?_⟩
  have hA := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := A))
  have hr0 : ∀ x ∈ r, x ≠ 0 := by
    intro x hx hx0
    rw [hr, hx0, Polynomial.mem_roots', Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero,
      h0] at hx
    exact one_ne_zero hx.2
  set Qp : Polynomial ℂ := ((r.map (·⁻¹)).map fun α =>
    (1 - Polynomial.C α * Polynomial.X : Polynomial ℂ)).prod with hQp
  have hfac : (r.map fun x => Polynomial.X - Polynomial.C x) =
      r.map fun x => Polynomial.C (-x) * (1 - Polynomial.C x⁻¹ * Polynomial.X) := by
    refine Multiset.map_congr rfl (fun x hx => ?_)
    rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ (hr0 x hx)]
    simp; ring
  have h2 : (r.map fun x => Polynomial.C (-x) * (1 - Polynomial.C x⁻¹ * Polynomial.X)).prod =
      Polynomial.C ((r.map fun x => -x).prod) * Qp := by
    rw [Multiset.prod_map_mul, hQp, Multiset.map_map, map_multiset_prod, Multiset.map_map]
    rfl
  have hQp0 : Qp.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQp, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  rw [hfac, h2, ← mul_assoc, ← Polynomial.C_mul] at hA
  have hκ : A.leadingCoeff * (r.map fun x => -x).prod = 1 := by
    have := congrArg (fun p : Polynomial ℂ => p.coeff 0) hA
    simp only [Polynomial.coeff_C_mul, hQp0, mul_one, h0] at this
    exact this
  rw [hκ, Polynomial.C_1, one_mul] at hA
  have hcoe : (Qp : ℂ⟦X⟧) = Q (r.map (·⁻¹)) := by
    rw [hQp, Q, ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    simp [Function.comp_def, Polynomial.coeToPowerSeries.ringHom_apply]
  intro n
  rw [← hcoe, Polynomial.coeff_coe, hA]

end Kornblum
