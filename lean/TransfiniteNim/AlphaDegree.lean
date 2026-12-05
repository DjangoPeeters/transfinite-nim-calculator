import TransfiniteNim.KappaDegree
import TransfiniteNim.Components

/-!
# `ℓ ∤ deg α_ℓ` for the `α` the C++ builds

`excess(p)`'s starting guess 1 is justified by `Excess.excess_guess_one_sound`, which needs
`ℓ ∤ deg α_ℓ` for `Q(p) = {ℓ^n}`. Here we prove it for the elements `impartial_term_algebra`
works with, from the way they are assembled (the same `α_p = finite summand + Σ κ_q` as
`alpha_deg_val`):

* `α_ℓ = F_ℓ + Σ_{q ∈ q_set(ℓ), q odd} κ_q`, where the finite summand `F_ℓ` has degree `2^j`;
* `κ_q ^ q = α_ℓ'` for odd `q = ℓ'^n` (how the κ table is built).

**Main result (`prime_dvd_deg_alpha_lt`).** In any field of characteristic 2 satisfying
those two relations, every prime dividing `deg α_ℓ` is `< ℓ`. In particular `ℓ ∤ deg α_ℓ`.

No "not an ℓ-th power" hypothesis is needed: instead of the exact `deg κ_q = q · deg α_ℓ'`
(`KappaDegree.deg_kappa_eq`) we only use `deg κ_q ∣ q · deg α_ℓ' · (ℓ' − 1)`
(`deg_dvd_of_pow_eq`), whose primes are all `≤ ℓ'`.
-/

namespace TransfiniteNim

/-- `(2^D - 1) · ℓ^n ∣ 2^(D(ℓ-1)ℓ^n) - 1` for an odd prime `ℓ` (induction on `n`, using
`2^(D(ℓ-1)ℓ^n) ≡ 1 mod ℓ`, so the geometric sum `1 + y + … + y^(ℓ-1)` is `≡ ℓ ≡ 0`). -/
theorem two_pow_sub_one_mul_pow_dvd {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (D n : ℕ) :
    (2 ^ D - 1) * ℓ ^ n ∣ 2 ^ (D * (ℓ - 1) * ℓ ^ n) - 1 := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    exact (Nat.pow_sub_one_dvd_pow_sub_one_iff (by norm_num)).mpr (dvd_mul_right _ _)
  | succ n ih =>
    set y := 2 ^ (D * (ℓ - 1) * ℓ ^ n) with hy
    have hy1 : 1 ≤ y := Nat.one_le_two_pow
    -- `ℓ ∣ y - 1`
    have hℓy : ℓ ∣ y - 1 := by
      rw [hy, dvd_two_pow_sub_one_iff]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (ordTwo_dvd_sub_one hℓ2) D) _
    -- `ℓ ∣ 1 + y + … + y^(ℓ-1)`
    have hsum : ℓ ∣ ∑ i ∈ Finset.range ℓ, y ^ i := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hy' : (y : ZMod ℓ) = 1 := by
        have : ((y - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hℓy
        rw [Nat.cast_sub hy1, sub_eq_zero, Nat.cast_one] at this
        exact this
      push_cast
      simp [hy']
    have hgeom : (y - 1) * ∑ i ∈ Finset.range ℓ, y ^ i = y ^ ℓ - 1 := by
      zify [hy1, Nat.one_le_pow ℓ y hy1]
      have hgs := geom_sum_mul (y : ℤ) ℓ
      linarith [hgs]
    have hpow : 2 ^ (D * (ℓ - 1) * ℓ ^ (n + 1)) = y ^ ℓ := by
      rw [hy, ← pow_mul, pow_succ, mul_assoc, mul_assoc, mul_assoc]
    rw [hpow, ← hgeom, pow_succ, ← mul_assoc]
    exact mul_dvd_mul ih hsum

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
/-- If `κ^(ℓ^n) = a` (`ℓ` an odd prime), then `deg κ ∣ ℓ^n · deg a · (ℓ - 1)`. -/
theorem deg_dvd_of_pow_eq {ℓ n : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {κ a : K}
    (hκ : κ ^ ℓ ^ n = a) : deg κ ∣ ℓ ^ n * deg a * (ℓ - 1) := by
  rcases eq_or_ne κ 0 with rfl | hκ0
  · rw [deg_zero]; exact one_dvd _
  have ha0 : a ≠ 0 := hκ ▸ pow_ne_zero _ hκ0
  rw [deg_dvd_iff_orderOf_dvd hκ0]
  have hoa : orderOf a ∣ 2 ^ deg a - 1 :=
    orderOf_dvd_of_pow_eq_one
      (pow_two_pow_sub_one_eq_one ha0 ((pow_two_pow_eq_self_iff _ _).mpr dvd_rfl))
  have hoκ : orderOf κ ∣ ℓ ^ n * orderOf a :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hκ, pow_orderOf_eq_one])
  refine hoκ.trans ((mul_comm (ℓ ^ n) _ ▸ mul_dvd_mul_right hoa _).trans ?_)
  have := two_pow_sub_one_mul_pow_dvd hℓ2 (deg a) n
  convert this using 3; ring

/-- A prime dividing the degree of a list sum divides the degree of some summand. -/
theorem not_dvd_deg_list_sum {r : ℕ} (hr : r.Prime) (L : List K)
    (hL : ∀ x ∈ L, ¬ r ∣ deg x) : ¬ r ∣ deg L.sum := by
  induction L with
  | nil =>
    rw [List.sum_nil, deg_zero, Nat.dvd_one]; exact hr.ne_one
  | cons x L ih =>
    rw [List.sum_cons]
    exact not_dvd_deg_add hr (hL x (by simp)) (ih fun y hy => hL y (by simp [hy]))

/-- **Every prime dividing `deg α_ℓ` is `< ℓ`**, for `α`, `κ` assembled as in the C++:
`α_ℓ = F_ℓ + Σ_{odd q ∈ q_set(ℓ)} κ_q`, `deg F_ℓ = 2^j`, and `κ_q^q = α_{ℓ'}` for odd
`q = ℓ'^n`. `D` (the `degree()` oracle behind `q_set`) is arbitrary. -/
theorem prime_dvd_deg_alpha_lt (D : ℕ → ℕ) (α κ F : ℕ → K)
    (hα : ∀ ℓ, ℓ.Prime → ℓ ≠ 2 →
      α ℓ = F ℓ + (((qSet D ℓ).filter (fun q => q % 2 == 1)).map κ).sum)
    (hF : ∀ ℓ, ∃ j, deg (F ℓ) = 2 ^ j)
    (hκ : ∀ q, IsPrimePow q → q % 2 = 1 → κ q ^ q = α q.minFac) :
    ∀ ℓ, ℓ.Prime → ℓ ≠ 2 → ∀ r, r.Prime → r ∣ deg (α ℓ) → r < ℓ := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ hℓ2 r hr hrd
    by_contra hge
    push Not at hge
    have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
    rw [hα ℓ hℓ hℓ2] at hrd
    refine not_dvd_deg_add hr ?_ (not_dvd_deg_list_sum hr _ ?_) hrd
    · -- the finite summand: `deg = 2^j`, and `r ≥ ℓ ≥ 3`
      obtain ⟨j, hj⟩ := hF ℓ
      rw [hj]; intro h
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      omega
    · -- each `κ_q`, `q = ℓ'^n` odd, `ℓ' < ℓ`
      intro x hx
      simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hx
      obtain ⟨q, ⟨hqQ, hqodd⟩, rfl⟩ := hx
      obtain ⟨hpp, hlt⟩ := mem_qSet hℓ hqQ
      set ℓ' := q.minFac
      have hℓ' : ℓ'.Prime := Nat.minFac_prime hpp.ne_one
      have hℓ'2 : ℓ' ≠ 2 := by
        intro h2
        have : 2 ∣ q := h2 ▸ Nat.minFac_dvd q
        omega
      have : Fact ℓ'.Prime := ⟨hℓ'⟩
      have hq : ℓ' ^ q.factorization ℓ' = q := hpp.minFac_pow_factorization_eq
      have hdvd := deg_dvd_of_pow_eq hℓ'2 (n := q.factorization ℓ') (a := α ℓ')
        (by rw [hq]; exact hκ q hpp hqodd)
      intro hrk
      have h3 := hrk.trans hdvd
      rcases (Nat.Prime.dvd_mul hr).mp h3 with h4 | h4
      · rcases (Nat.Prime.dvd_mul hr).mp h4 with h5 | h5
        · have := (Nat.prime_dvd_prime_iff_eq hr hℓ').mp (hr.dvd_of_dvd_pow h5); omega
        · have := ih ℓ' hlt hℓ' hℓ'2 r hr h5; omega
      · have := Nat.le_of_dvd (by have := hℓ'.two_le; omega) h4; omega

/-- **`ℓ ∤ deg α_ℓ`**: the hypothesis `excess_guess_one_sound` needs, for the C++'s `α_ℓ`. -/
theorem not_dvd_deg_alpha (D : ℕ → ℕ) (α κ F : ℕ → K)
    (hα : ∀ ℓ, ℓ.Prime → ℓ ≠ 2 →
      α ℓ = F ℓ + (((qSet D ℓ).filter (fun q => q % 2 == 1)).map κ).sum)
    (hF : ∀ ℓ, ∃ j, deg (F ℓ) = 2 ^ j)
    (hκ : ∀ q, IsPrimePow q → q % 2 = 1 → κ q ^ q = α q.minFac)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) : ¬ ℓ ∣ deg (α ℓ) := fun h =>
  lt_irrefl ℓ (prime_dvd_deg_alpha_lt D α κ F hα hF hκ ℓ hℓ hℓ2 ℓ hℓ h)

end TransfiniteNim
