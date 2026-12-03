import TransfiniteNim.Degree
import TransfiniteNim.Excess

/-!
# `deg κ_q = q · deg α_ℓ`

`kappa_set` decides whether `q ∈ Q` by brute-forcing `deg κ(g)` (C++ `degree()` /
`q_set_degree()`). For a single `κ_q` with `q = ℓ ^ n`, `ℓ` an odd prime, the degree is
determined by facts the C++ has already established elsewhere:

* `κ_q ^ q = α_ℓ` (Lenstra's definition of `κ`; an assumption here),
* `α_ℓ ^ (2 ^ T) = α_ℓ`, `ℓ ∣ 2 ^ T - 1` and `α_ℓ ^ ((2 ^ T - 1) / ℓ) ≠ 1`: exactly what
  `excess(ℓ)` verified in `GF(2 ^ T)`, `T = term_count` (the final `respow != one` test and
  `div_2_pow_min_1`).

`deg_kappa_eq` then gives `deg κ_q = ℓ ^ n · deg α_ℓ`. The proof computes
`orderOf κ_q = ℓ ^ n · orderOf α_ℓ` and uses lifting-the-exponent for `v_ℓ(2 ^ m - 1)`.

Combined with `Degree.factorization_deg_sum_of_unique_max`, this lets `kappa_set` read off
`v_ℓ(deg κ(g))` without computing `deg κ(g)`.
-/

namespace TransfiniteNim

section NT

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- Lifting the exponent: `v_ℓ(2 ^ (d k) - 1) = v_ℓ(2 ^ d - 1) + v_ℓ(k)` for odd `ℓ ∣ 2 ^ d - 1`. -/
theorem multiplicity_two_pow_mul_sub_one (hodd : Odd ℓ) {d k : ℕ} (hd0 : d ≠ 0)
    (hd : ℓ ∣ 2 ^ d - 1) (hk : k ≠ 0) :
    multiplicity ℓ (2 ^ (d * k) - 1) = multiplicity ℓ (2 ^ d - 1) + multiplicity ℓ k := by
  have h1 : 1 < 2 ^ d := Nat.one_lt_two_pow hd0
  have h2 : ¬ ℓ ∣ 2 ^ d := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).mp (hℓ.out.dvd_of_dvd_pow h)
    subst this
    exact (Nat.not_even_iff_odd.mpr hodd) even_two
  have := Nat.multiplicity_pow_sub_pow hodd h1 (by simpa using hd) h2 hk
  simpa [pow_mul] using this

/-- If `o ∣ X`, `ℓ ∣ X` and `o ∤ X / ℓ`, then `ℓ ∣ o`. -/
theorem prime_dvd_of_not_dvd_div {o X : ℕ} (hoX : o ∣ X) (hℓX : ℓ ∣ X) (hnot : ¬ o ∣ X / ℓ) :
    ℓ ∣ o := by
  by_contra h
  have hcop : Nat.Coprime o ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr h).symm
  obtain ⟨c, rfl⟩ := hℓX
  rw [Nat.mul_div_cancel_left c hℓ.out.pos] at hnot
  exact hnot (hcop.dvd_of_dvd_mul_left hoX)

/-- Number-theoretic core. Let `o ∣ 2 ^ D - 1` with `o ∤ (2 ^ D - 1) / ℓ` and `ℓ ∣ 2 ^ D - 1`,
and let `d` be the order of `2` modulo `o` (`o ∣ 2 ^ m - 1 ↔ d ∣ m`). Then
`ℓ ^ n · o ∣ 2 ^ m - 1 ↔ ℓ ^ n · d ∣ m`. -/
theorem pow_mul_dvd_two_pow_sub_one_iff (hodd : Odd ℓ) {o d D : ℕ} (n : ℕ)
    (hdeg : ∀ m, o ∣ 2 ^ m - 1 ↔ d ∣ m) (hD0 : D ≠ 0) (hoD : o ∣ 2 ^ D - 1)
    (hℓD : ℓ ∣ 2 ^ D - 1) (hnot : ¬ o ∣ (2 ^ D - 1) / ℓ) (m : ℕ) :
    ℓ ^ n * o ∣ 2 ^ m - 1 ↔ ℓ ^ n * d ∣ m := by
  have hX0 : ∀ {k : ℕ}, k ≠ 0 → 2 ^ k - 1 ≠ 0 := fun hk => by
    have := Nat.one_lt_two_pow hk; omega
  have hdD : d ∣ D := (hdeg D).mp hoD
  have hd0 : d ≠ 0 := by rintro rfl; exact hD0 (Nat.eq_zero_of_zero_dvd hdD)
  have hod : o ∣ 2 ^ d - 1 := (hdeg d).mpr dvd_rfl
  have hℓo : ℓ ∣ o := prime_dvd_of_not_dvd_div hoD hℓD hnot
  have hℓd : ℓ ∣ 2 ^ d - 1 := hℓo.trans hod
  have ho0 : o ≠ 0 := by rintro rfl; exact hX0 hD0 (Nat.eq_zero_of_zero_dvd hoD)
  obtain ⟨s, o', ho', ho⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho0 ℓ hℓ.out.ne_one
  have hcop : ∀ k, Nat.Coprime (ℓ ^ k) o' := fun k =>
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr ho')
  have ho'o : o' ∣ o := ⟨ℓ ^ s, by rw [ho, mul_comm]⟩
  -- valuations: s = v_ℓ(2^d - 1)
  have hs_le : s ≤ multiplicity ℓ (2 ^ d - 1) :=
    (multiplicity_dvd_iff_le (hX0 hd0)).mp ((Dvd.intro _ ho.symm).trans hod)
  obtain ⟨j, rfl⟩ := hdD
  have hj0 : j ≠ 0 := by rintro rfl; simp at hD0
  have hvD := multiplicity_two_pow_mul_sub_one hodd hd0 hℓd hj0
  have hvD_le : multiplicity ℓ (2 ^ (d * j) - 1) ≤ s := by
    by_contra hlt'
    have hlt := Nat.lt_of_not_le hlt'
    apply hnot
    have hpow : ℓ * ℓ ^ s ∣ 2 ^ (d * j) - 1 := by
      rw [← pow_succ']; exact (multiplicity_dvd_iff_le (hX0 hD0)).mpr hlt
    rw [ho]
    refine (hcop s).mul_dvd_of_dvd_of_dvd (Nat.dvd_div_of_mul_dvd hpow) ?_
    obtain ⟨c, hc⟩ := hℓD
    rw [hc, Nat.mul_div_cancel_left c hℓ.out.pos]
    rw [hc] at hoD
    exact ((hcop 1).symm.dvd_of_dvd_mul_left (by simpa using ho'o.trans hoD))
  have hs : multiplicity ℓ (2 ^ d - 1) = s := by omega
  rw [ho, ← mul_assoc, ← pow_add]
  constructor
  · intro h
    have hom : o ∣ 2 ^ m - 1 := by
      rw [ho]; exact (mul_dvd_mul_right (pow_dvd_pow ℓ (Nat.le_add_left s n)) o').trans h
    obtain ⟨k, rfl⟩ := (hdeg m).mp hom
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have h' := (multiplicity_dvd_iff_le (hX0 (mul_ne_zero hd0 hk))).mp
      ((Dvd.intro _ rfl).trans h)
    rw [multiplicity_two_pow_mul_sub_one hodd hd0 hℓd hk, hs] at h'
    have : ℓ ^ n ∣ k := (multiplicity_dvd_iff_le hk).mpr (by omega)
    rw [mul_comm d k]
    exact mul_dvd_mul_right this d
  · rintro ⟨c, rfl⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hm : ℓ ^ n * d * c = d * (ℓ ^ n * c) := by ring
    have hk : ℓ ^ n * c ≠ 0 := mul_ne_zero (pow_ne_zero _ hℓ.out.ne_zero) hc
    refine (hcop (n + s)).mul_dvd_of_dvd_of_dvd ?_ ?_
    · rw [hm, multiplicity_dvd_iff_le (hX0 (mul_ne_zero hd0 hk)),
        multiplicity_two_pow_mul_sub_one hodd hd0 hℓd hk, hs]
      have : n ≤ multiplicity ℓ (ℓ ^ n * c) :=
        (multiplicity_dvd_iff_le hk).mp (Dvd.intro _ rfl)
      omega
    · exact ho'o.trans ((hdeg _).mpr ⟨ℓ ^ n * c, hm⟩)

end NT

section field

variable {K : Type*} [Field K]

/-- For `x ≠ 0`: `deg x ∣ m ↔ orderOf x ∣ 2 ^ m - 1`. -/
theorem deg_dvd_iff_orderOf_dvd {x : K} (hx : x ≠ 0) (m : ℕ) :
    deg x ∣ m ↔ orderOf x ∣ 2 ^ m - 1 := by
  rw [← pow_two_pow_eq_self_iff, orderOf_dvd_iff_pow_eq_one]
  constructor
  · exact pow_two_pow_sub_one_eq_one hx
  · intro h
    calc x ^ 2 ^ m = x ^ (2 ^ m - 1) * x := by
          rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      _ = x := by rw [h, one_mul]

/-- If `κ ^ (ℓ ^ n) = a` and `ℓ ∣ orderOf a`, then
`orderOf κ = ℓ ^ n * orderOf a`. (If `a` has infinite order both sides are `0`.) -/
theorem orderOf_eq_of_pow_eq {κ a : K} {ℓ n : ℕ} (hℓ : ℓ.Prime) (hκ : κ ^ ℓ ^ n = a)
    (hℓo : ℓ ∣ orderOf a) : orderOf κ = ℓ ^ n * orderOf a := by
  have hgcd : orderOf a = orderOf κ / Nat.gcd (orderOf κ) (ℓ ^ n) := by
    rw [← hκ]; exact orderOf_pow' κ (pow_ne_zero _ hℓ.ne_zero)
  obtain ⟨j, hjn, hj⟩ := (Nat.dvd_prime_pow hℓ).mp (Nat.gcd_dvd_right (orderOf κ) (ℓ ^ n))
  have hN : orderOf κ = orderOf a * ℓ ^ j := by
    rw [hgcd, ← hj, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hjn' : j = n := by
    by_contra hne
    have hlt : j + 1 ≤ n := by omega
    have h1 : ℓ ^ (j + 1) ∣ orderOf κ := by
      rw [hN, pow_succ, mul_comm (ℓ ^ j)]; exact mul_dvd_mul_right hℓo _
    have h2 : ℓ ^ (j + 1) ∣ Nat.gcd (orderOf κ) (ℓ ^ n) :=
      Nat.dvd_gcd h1 (pow_dvd_pow ℓ hlt)
    rw [hj, Nat.pow_dvd_pow_iff_le_right hℓ.one_lt] at h2
    omega
  rw [hN, hjn', mul_comm]

/-- **`deg κ_q = q · deg α_ℓ`.** Let `ℓ` be an odd prime, `κ ^ (ℓ ^ n) = a`, `a ≠ 0`, and suppose
`a` is not an `ℓ`-th power in `GF(2 ^ D)` in the sense checked by `excess(ℓ)`:
`a ^ (2 ^ D) = a`, `ℓ ∣ 2 ^ D - 1`, `a ^ ((2 ^ D - 1) / ℓ) ≠ 1`. Then
`deg κ = ℓ ^ n * deg a`. -/
theorem deg_kappa_eq {κ a : K} {ℓ n D : ℕ} [hℓ : Fact ℓ.Prime] (hodd : Odd ℓ)
    (hκ : κ ^ ℓ ^ n = a) (ha : a ≠ 0) (haD : a ^ 2 ^ D = a) (hℓD : ℓ ∣ 2 ^ D - 1)
    (hnot : a ^ ((2 ^ D - 1) / ℓ) ≠ 1) :
    deg κ = ℓ ^ n * deg a := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hnot
  have hκ0 : κ ≠ 0 := by
    rintro rfl; apply ha; rw [← hκ, zero_pow (pow_ne_zero _ hℓ.out.ne_zero)]
  have h1 : a ^ (2 ^ D - 1) = 1 := pow_two_pow_sub_one_eq_one ha haD
  have hoD : orderOf a ∣ 2 ^ D - 1 := orderOf_dvd_of_pow_eq_one h1
  have hnot' : ¬ orderOf a ∣ (2 ^ D - 1) / ℓ := fun h => hnot (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord := orderOf_eq_of_pow_eq hℓ.out hκ (prime_dvd_of_not_dvd_div hoD hℓD hnot')
  have core := pow_mul_dvd_two_pow_sub_one_iff hodd n
    (fun m => (deg_dvd_iff_orderOf_dvd ha m).symm) hD0 hoD hℓD hnot'
  apply Nat.dvd_antisymm
  · rw [deg_dvd_iff_orderOf_dvd hκ0, hord]; exact (core _).mpr dvd_rfl
  · exact (core _).mp (hord ▸ (deg_dvd_iff_orderOf_dvd hκ0 _).mp dvd_rfl)

end field

end TransfiniteNim
