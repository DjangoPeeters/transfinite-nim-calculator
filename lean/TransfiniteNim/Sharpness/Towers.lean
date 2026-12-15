import TransfiniteNim.Sharpness.Basic

/-!
# Sharpness, part 2: the Mersenne tower (Theorem H) and the cube theorem for the Fermat family.

See `TransfiniteNim.Sharpness` for an overview.
-/

namespace TransfiniteNim

open Lenstra Nimber Ordinal

/-! ## Theorem H: the Mersenne tower

Fix an odd prime `ℓ`, `d = d(α_ℓ)`, `κ_n = κ_{ℓ^n}`, `L_n = GF(2^(ℓ^n d))`, `E_n = GF(2^(ℓ^n))`.
The minimal polynomial of `κ_(n+1)` over `L_n` is `X^ℓ - κ_n`, so the norm `L_(n+1) → L_n` of
`κ_(n+1) + 1` is `κ_n + 1` (`kappa_level_norm`). With `ν_n = N_{L_n/E_n}(κ_n + 1)` (`nuH`), the
`p`-th power tests of `ν_n` and `ν_i` agree whenever `f(p) = ℓ^i`, `i ≤ n` (`nuH_test_eq`). So the
excess is `1` at every prime factor of `2^(ℓ^n) - 1` iff `ν_n` generates `E_n^×`
(`excess_eq_one_all_iff_orderOf`). -/

theorem norm_eq_prod_pow {M : Type*} [CommMonoid M] (x : M) {D : ℕ} (hD : 0 < D) (r : ℕ) :
    x ^ ((2 ^ (D * r) - 1) / (2 ^ D - 1)) = ∏ j ∈ Finset.range r, x ^ 2 ^ (D * j) := by
  have hpos : 0 < 2 ^ D - 1 := by have := Nat.one_lt_two_pow hD.ne'; omega
  rw [← two_pow_sub_one_mul_geom, Nat.mul_div_cancel_left _ hpos, ← Finset.prod_pow_eq_pow_sum]
  simp only [← pow_mul]

section TheoremH

variable {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
include hℓ hℓ2

theorem kappa_ne_zero_odd {n : ℕ} (hn : 1 ≤ n) : (kappa (ℓ ^ n) : Nimber.{0}) ≠ 0 := by
  have := omega_le_kappa_odd hℓ hℓ2 (show n ≠ 0 by omega)
  intro h; rw [h] at this; exact absurd this (by simp)

/-- **One level of the tower.** `N_{L_(n+1)/L_n}(κ_(n+1) + 1) = κ_n + 1`. -/
theorem kappa_level_norm {n : ℕ} (hn : 1 ≤ n) :
    ((kappa (ℓ ^ (n + 1)) : Nimber.{0}) + 1) ^
      ((2 ^ (ℓ ^ (n + 1) * deg (alpha ℓ)) - 1) / (2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1)) =
      kappa (ℓ ^ n) + 1 := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set D := ℓ ^ n * deg (alpha ℓ) with hD
  set κ : Nimber.{0} := kappa (ℓ ^ (n + 1)) with hκ
  set c : Nimber.{0} := kappa (ℓ ^ n) with hc
  have hd0 := deg_alpha_ne_zero hℓ hℓ2
  have hD0 : 0 < D := Nat.mul_pos (pow_pos hℓ.pos _) (Nat.pos_of_ne_zero hd0)
  have hκc : κ ^ ℓ = c := kappa_pow_prime hℓ hℓ2 hn
  have hκ0 : κ ≠ 0 := kappa_ne_zero_odd hℓ hℓ2 (by omega)
  have hc0 : c ≠ 0 := kappa_ne_zero_odd hℓ hℓ2 hn
  have hdegκ : deg κ = D * ℓ := by rw [hκ, deg_kappa_odd hℓ hℓ2 (by omega), hD]; ring
  have hcD : c ^ 2 ^ D = c := (pow_two_pow_eq_self_iff _ _).mpr (by rw [hc, deg_kappa_odd hℓ hℓ2 hn])
  rw [show ℓ ^ (n + 1) * deg (alpha ℓ) = D * ℓ by rw [hD]; ring, norm_eq_prod_pow _ hD0]
  simp only [pow_two_pow_add, one_pow]
  -- the primitive `ℓ`-th root of unity `ζ = κ^(2^D) / κ`
  set ζ := κ ^ 2 ^ D * κ⁻¹ with hζ
  have hcj : ∀ j, c ^ 2 ^ (D * j) = c := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hcD]
  have hconjℓ : ∀ j, (κ ^ 2 ^ (D * j)) ^ ℓ = c := fun j => by
    rw [← pow_mul, mul_comm, pow_mul, hκc, hcj]
  have hζℓ : ζ ^ ℓ = 1 := by
    have := hconjℓ 1
    rw [mul_one] at this
    rw [hζ, mul_pow, inv_pow, this, hκc, mul_inv_cancel₀ hc0]
  have hζ1 : ζ ≠ 1 := by
    intro h
    rw [hζ, mul_inv_eq_one₀ hκ0, pow_two_pow_eq_self_iff, hdegκ] at h
    have := Nat.le_of_dvd hD0 h
    have : D * ℓ ≤ D * 1 := by simpa using this
    have := Nat.le_of_mul_le_mul_left this hD0
    exact absurd hℓ.two_le (by omega)
  have hprim : IsPrimitiveRoot ζ ℓ := by
    have := IsPrimitiveRoot.orderOf ζ
    rwa [orderOf_eq_prime hζℓ hζ1] at this
  -- `∏_{i<ℓ} (ζ^i κ + 1) = c + 1`
  have hP : ∏ i ∈ Finset.range ℓ, (ζ ^ i * κ + 1) = c + 1 := by
    have h := X_pow_sub_C_eq_prod hprim hℓ.pos hκc
    have h1 := congrArg (Polynomial.eval 1) h
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      one_pow, Polynomial.eval_prod] at h1
    simp only [CharTwo.sub_eq_add] at h1
    rw [add_comm c 1, h1]
    exact Finset.prod_congr rfl (fun i _ => add_comm _ _)
  rw [← hP]
  -- reindex: the conjugates `κ^(2^(D j))` are exactly the `ζ^i κ`
  have hfinj : Set.InjOn (fun j => κ ^ 2 ^ (D * j)) (Finset.range ℓ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hlt : ∀ m, m < ℓ → D * m < deg κ := fun m hm => by
      rw [hdegκ]; exact Nat.mul_lt_mul_of_pos_left hm hD0
    have := (Function.iterate_injOn_Iio_minimalPeriod (f := sq (K := Nimber.{0})) (x := κ))
      (show D * i ∈ Set.Iio (deg κ) from hlt i hi') (show D * j ∈ Set.Iio (deg κ) from hlt j hj')
      (by simp only [sq_iterate]; exact hij)
    exact Nat.eq_of_mul_eq_mul_left hD0 this
  have hginj : Set.InjOn (fun i => ζ ^ i * κ) (Finset.range ℓ) := by
    intro i hi j hj hij
    exact hprim.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (mul_right_cancel₀ hκ0 hij)
  have hsub : (Finset.range ℓ).image (fun j => κ ^ 2 ^ (D * j)) ⊆
      (Finset.range ℓ).image (fun i => ζ ^ i * κ) := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hyℓ : (κ ^ 2 ^ (D * j) * κ⁻¹) ^ ℓ = 1 := by
      rw [mul_pow, inv_pow, hconjℓ, hκc, mul_inv_cancel₀ hc0]
    obtain ⟨i, hi, hζi⟩ := hprim.eq_pow_of_pow_eq_one hyℓ
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    rw [hζi, mul_assoc, inv_mul_cancel₀ hκ0, mul_one]
  have heq : (Finset.range ℓ).image (fun j => κ ^ 2 ^ (D * j)) =
      (Finset.range ℓ).image (fun i => ζ ^ i * κ) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hfinj, Finset.card_image_of_injOn hginj]
  have h1 := Finset.prod_image (f := fun y => y + 1) hfinj
  have h2 := Finset.prod_image (f := fun y => y + 1) hginj
  rw [← h1, heq, h2]

/-- `ν_n = N_{L_n/E_n}(κ_n + 1)`. -/
noncomputable def nuH (ℓ n : ℕ) : Nimber.{0} :=
  ((kappa (ℓ ^ n) : Nimber.{0}) + 1) ^ ((2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1) / (2 ^ ℓ ^ n - 1))

/-- The norm from `L_n` down to `L_i` (`1 ≤ i ≤ n`) of `κ_n + 1` is `κ_i + 1`. -/
theorem kappa_norm_down {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ((kappa (ℓ ^ n) : Nimber.{0}) + 1) ^
      ((2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1) / (2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1)) =
      kappa (ℓ ^ i) + 1 := by
  induction n, hin using Nat.le_induction with
  | base =>
    have hpos : 0 < 2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1 := by
      have := Nat.one_lt_two_pow (n := ℓ ^ i * deg (alpha ℓ))
        (Nat.mul_ne_zero (pow_ne_zero _ hℓ.ne_zero) (deg_alpha_ne_zero hℓ hℓ2)); omega
    rw [Nat.div_self hpos, pow_one]
  | succ n hin ih =>
    obtain ⟨u, hu⟩ := two_pow_sub_one_dvd (e := ℓ ^ n * deg (alpha ℓ))
      (D := ℓ ^ (n + 1) * deg (alpha ℓ)) ⟨ℓ, by ring⟩
    obtain ⟨v, hv⟩ := two_pow_sub_one_dvd (e := ℓ ^ i * deg (alpha ℓ))
      (D := ℓ ^ n * deg (alpha ℓ)) (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow ℓ hin) _)
    have hpos : 0 < 2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1 := by
      have := Nat.one_lt_two_pow (n := ℓ ^ i * deg (alpha ℓ))
        (Nat.mul_ne_zero (pow_ne_zero _ hℓ.ne_zero) (deg_alpha_ne_zero hℓ hℓ2)); omega
    have hpos' : 0 < 2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1 := by
      have := Nat.one_lt_two_pow (n := ℓ ^ n * deg (alpha ℓ))
        (Nat.mul_ne_zero (pow_ne_zero _ hℓ.ne_zero) (deg_alpha_ne_zero hℓ hℓ2)); omega
    have hexp : (2 ^ (ℓ ^ (n + 1) * deg (alpha ℓ)) - 1) / (2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1) =
        u * v := by
      rw [hu, hv, mul_assoc, Nat.mul_div_cancel_left _ hpos]; ring
    have hu' : (2 ^ (ℓ ^ (n + 1) * deg (alpha ℓ)) - 1) / (2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1) = u := by
      rw [hu, Nat.mul_div_cancel_left _ hpos']
    have hv' : (2 ^ (ℓ ^ n * deg (alpha ℓ)) - 1) / (2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1) = v := by
      rw [hv, Nat.mul_div_cancel_left _ hpos]
    have hlev := kappa_level_norm hℓ hℓ2 (n := n) (by omega)
    rw [hu'] at hlev
    rw [hv'] at ih
    rw [hexp, pow_mul, hlev, ih]

/-- **Level coherence.** If `p ∣ 2^(ℓ^i) - 1` and `1 ≤ i ≤ n`, the `p`-th power tests of `ν_n` in
`E_n` and of `ν_i` in `E_i` agree. -/
theorem nuH_test_eq {p i n : ℕ} (hp : 0 < p) (hi : 1 ≤ i) (hin : i ≤ n)
    (hpi : p ∣ 2 ^ ℓ ^ i - 1) :
    nuH ℓ n ^ ((2 ^ ℓ ^ n - 1) / p) = nuH ℓ i ^ ((2 ^ ℓ ^ i - 1) / p) := by
  have hpn : p ∣ 2 ^ ℓ ^ n - 1 := hpi.trans (two_pow_sub_one_dvd (Nat.pow_dvd_pow ℓ hin))
  have hpDi : p ∣ 2 ^ (ℓ ^ i * deg (alpha ℓ)) - 1 :=
    hpi.trans (two_pow_sub_one_dvd (dvd_mul_right _ _))
  rw [nuH, nuH, ← pow_test_norm _ hp (dvd_mul_right _ _) hpn,
    ← pow_test_norm _ hp (dvd_mul_right _ _) hpi,
    pow_test_norm _ hp (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow ℓ hin) _) hpDi,
    kappa_norm_down hℓ hℓ2 hi hin]

/-- **Theorem H, one prime.** If `f(p) = ℓ^i` with `1 ≤ i ≤ n`, the excess is `1` iff `ν_n` fails
the `p`-th power test in `E_n = GF(2^(ℓ^n))`. -/
theorem excess_eq_one_iff_nuH {p e i n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i)
    (hin : i ≤ n) (hf : ordTwo p = ℓ ^ i) (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) :
    e = 1 ↔ nuH ℓ n ^ ((2 ^ ℓ ^ n - 1) / p) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpp : IsPrimePow (ℓ ^ i) := hℓ.isPrimePow.pow (by omega)
  have hQ : kappaSet degKappaH (ordTwo p) = [ℓ ^ i] := by rw [hf, kappaSet_prime_pow _ hpp]
  have hg := guess_of_odd_prime_pow hℓ hℓ2 hi hf
  have hpi : p ∣ 2 ^ ℓ ^ i - 1 := by rw [dvd_two_pow_sub_one_iff, hf]
  rw [excess_eq_one_iff hp hp2 hℓ hℓ2 hi hQ hg he, nuH_test_eq hℓ hℓ2 hp.pos hi hin hpi, hf, nuH]

theorem nuH_pow_eq_one {n : ℕ} (hn : 1 ≤ n) : nuH ℓ n ^ (2 ^ ℓ ^ n - 1) = 1 := by
  have hy0 : (kappa (ℓ ^ n) : Nimber.{0}) + 1 ≠ 0 := by
    intro h
    have : (kappa (ℓ ^ n) : Nimber.{0}) = 1 := by rw [← add_add_cancel (kappa (ℓ ^ n)) 1, h, zero_add]
    have h2 := omega_le_kappa_odd hℓ hℓ2 (show n ≠ 0 by omega)
    rw [this] at h2
    exact absurd h2 (by rw [← Nimber.of_one, OrderIso.le_iff_le, not_le]; exact_mod_cast
      Ordinal.one_lt_omega0)
  have hy : ((kappa (ℓ ^ n) : Nimber.{0}) + 1) ^ 2 ^ (ℓ ^ n * deg (alpha ℓ)) =
      kappa (ℓ ^ n) + 1 :=
    (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_add_one, deg_kappa_odd hℓ hℓ2 hn])
  rw [nuH, ← pow_mul, Nat.div_mul_cancel (two_pow_sub_one_dvd (dvd_mul_right _ _))]
  exact pow_two_pow_sub_one_eq_one hy0 hy

/-- **Theorem H.** Assuming (3.1) (`ExcessTrue m`), the excess is `1` at every prime factor of
`2^(ℓ^n) - 1` iff `ν_n` generates `GF(2^(ℓ^n))^×`. -/
theorem excess_eq_one_all_iff_orderOf {m : ℕ → ℕ} (hE : ExcessTrue m) {n : ℕ} (hn : 1 ≤ n) :
    (∀ p, p.Prime → p ∣ 2 ^ ℓ ^ n - 1 → m p = 1) ↔ orderOf (nuH ℓ n) = 2 ^ ℓ ^ n - 1 := by
  -- every prime factor `p` has `f(p) = ℓ^i`, `1 ≤ i ≤ n`
  have hlevel : ∀ p, p.Prime → p ∣ 2 ^ ℓ ^ n - 1 →
      p ≠ 2 ∧ ∃ i, 1 ≤ i ∧ i ≤ n ∧ ordTwo p = ℓ ^ i := by
    intro p hp hpd
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hodd : Odd (2 ^ ℓ ^ n - 1) := by
        have := Nat.one_le_two_pow (n := ℓ ^ n)
        have h2 : Even (2 ^ ℓ ^ n) := (Nat.even_pow' (pow_ne_zero _ hℓ.ne_zero)).mpr even_two
        obtain ⟨r, hr⟩ := h2
        exact ⟨r - 1, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
    refine ⟨hp2, ?_⟩
    obtain ⟨i, hi, hfi⟩ := (Nat.dvd_prime_pow hℓ).mp ((dvd_two_pow_sub_one_iff _).mp hpd)
    refine ⟨i, ?_, hi, hfi⟩
    rcases Nat.eq_zero_or_pos i with rfl | h
    · have := two_le_ordTwo (p := p) hp2; rw [hfi] at this; simp at this
    · exact h
  have hN : 0 < 2 ^ ℓ ^ n - 1 := by
    have := Nat.one_lt_two_pow (n := ℓ ^ n) (pow_ne_zero _ hℓ.ne_zero); omega
  constructor
  · intro hall
    apply orderOf_eq_of_pow_and_pow_div_prime (nuH_pow_eq_one hℓ hℓ2 hn)
    intro p hp hpd
    obtain ⟨hp2, i, hi, hin, hfi⟩ := hlevel p hp hpd
    exact (excess_eq_one_iff_nuH hℓ hℓ2 hp hp2 hi hin hfi (hE p hp hp2)).mp (hall p hp hpd)
  · intro hord p hp hpd
    obtain ⟨hp2, i, hi, hin, hfi⟩ := hlevel p hp hpd
    refine (excess_eq_one_iff_nuH hℓ hℓ2 hp hp2 hi hin hfi (hE p hp hp2)).mpr ?_
    apply pow_ne_one_of_lt_orderOf
    · exact (Nat.div_pos (Nat.le_of_dvd hN hpd) hp.pos).ne'
    · rw [hord]; exact Nat.div_lt_self hN hp.one_lt

end TheoremH

/-! ## The cube theorem: coherence of the Fermat family across levels

Write `L_j = GF(2^(2^(j+1)))`, `F_j = ∗2^(2^j) = fermat j ∈ L_j`, and for a prime `p` with
`f(p) = 2^(i+1)` (i.e. `p ∣ 2^(2^i) + 1`) let `t_j = F_j^((|L_j| - 1)/p)` (`fermatTest p j`), the
`p`-th power test of `F_j` in `L_j`. The norm `L_(n+1) → L_n` of `F_(n+1)` is `F_(n+1)(F_(n+1) + 1) =
∏_{j ≤ n} F_j`, and the `F_j` with `j < i` lie in fields of order prime to `p`. This gives
`t_(i+1) = t_i` and `t_(n+1) = t_n^3` for `n > i` (`fermatTest_eq`), so `t_(i+1+k) = t_i^(3^k)`:

* **`fermat_test_iff`** (`i ≥ 1`): `F_m` is a `p`-th power in `L_m` iff `F_i` is one in `L_i`, for
  every `m ≥ i`. With Theorem B, the excess at every prime factor of `2^(2^i) + 1` (`1 ≤ i ≤ m`) is
  read off the single element `F_m` (`excess_eq_zero_iff_fermatTest_level`).
* **`fermat_cube`** (`p = 3`, `i = 0`): `F_m` is a cube in `L_m` for every `m ≥ 2`. So
  `∗2^(2^m)` never generates `L_m^×` for `m ≥ 2` (e.g. `∗16` has order `85 = 255/3`). -/

/-- The `p`-th power test of `F_j = ∗2^(2^j)` in its field `L_j = GF(2^(2^(j+1)))`. -/
noncomputable def fermatTest (p j : ℕ) : Nimber.{0} := fermat j ^ ((2 ^ 2 ^ (j + 1) - 1) / p)

/-- If `x^(2^d) = x` (`d ≥ 1`), the norm exponent `(2^(dr) - 1)/(2^d - 1)` acts on `x` as `r`. -/
theorem pow_norm_of_fixed {M : Type*} [CommMonoid M] {x : M} {d : ℕ} (hd : 0 < d)
    (hx : x ^ 2 ^ d = x) (r : ℕ) : x ^ ((2 ^ (d * r) - 1) / (2 ^ d - 1)) = x ^ r := by
  have hpos : 0 < 2 ^ d - 1 := by have := Nat.one_lt_two_pow hd.ne'; omega
  rw [← two_pow_sub_one_mul_geom, Nat.mul_div_cancel_left _ hpos, ← Finset.prod_pow_eq_pow_sum]
  have hfix : ∀ i, x ^ ((2 ^ d) ^ i) = x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, hx]
  simp [hfix]

theorem fermat_fixed (j : ℕ) : fermat.{0} j ^ 2 ^ 2 ^ (j + 1) = fermat j :=
  (pow_two_pow_eq_self_iff _ _).mpr (by rw [deg_fermat])

/-- The norm of `F_m` from `L_m` to `L_(m-1)`: `F_m^(N+1) = F_m (F_m + 1) = F_m / 2`. -/
theorem fermat_norm (m : ℕ) : fermat.{0} m ^ (2 ^ 2 ^ m + 1) = fermatHalf m := by
  have h : (fermat.{0} m + 1) * fermat m = fermat m ^ 2 + fermat m := by ring
  rw [pow_succ, fermat_pow_self, h, fermat_sq, add_right_comm, add_self, zero_add]

section CubeTheorem

variable {p i : ℕ} [hpf : Fact p.Prime] (hf : ordTwo p = 2 ^ (i + 1))
include hf

theorem dvd_level_iff (j : ℕ) : p ∣ 2 ^ 2 ^ (j + 1) - 1 ↔ i ≤ j := by
  rw [dvd_two_pow_sub_one_iff, hf, Nat.pow_dvd_pow_iff_le_right (by norm_num)]
  omega

theorem fermat_pow_test_low {j n : ℕ} (hji : j < i) (hin : i ≤ n) :
    fermat.{0} j ^ ((2 ^ 2 ^ (n + 1) - 1) / p) = 1 := by
  have hx1 : fermat.{0} j ^ (2 ^ 2 ^ (j + 1) - 1) = 1 :=
    pow_two_pow_sub_one_eq_one (fermat_ne_zero j) (fermat_fixed j)
  have hnp : ¬ p ∣ 2 ^ 2 ^ (j + 1) - 1 := by rw [dvd_level_iff hf]; omega
  have hpD : p ∣ 2 ^ 2 ^ (n + 1) - 1 := (dvd_level_iff hf n).mpr hin
  have hdD : 2 ^ 2 ^ (j + 1) - 1 ∣ 2 ^ 2 ^ (n + 1) - 1 :=
    two_pow_sub_one_dvd (Nat.pow_dvd_pow 2 (by omega))
  have hcop : Nat.Coprime (2 ^ 2 ^ (j + 1) - 1) p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpf.out).mpr hnp)
  obtain ⟨c, hc⟩ : 2 ^ 2 ^ (j + 1) - 1 ∣ (2 ^ 2 ^ (n + 1) - 1) / p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rwa [Nat.mul_div_cancel' hpD]
  rw [hc, pow_mul, hx1, one_pow]

theorem fermat_pow_test_high {j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    fermat.{0} j ^ ((2 ^ 2 ^ (n + 1) - 1) / p) = fermatTest p j ^ 2 ^ (n - j) := by
  have hpe : p ∣ 2 ^ 2 ^ (j + 1) - 1 := (dvd_level_iff hf j).mpr hij
  have hD : 2 ^ (n + 1) = 2 ^ (j + 1) * 2 ^ (n - j) := by
    rw [← pow_add]; congr 1; omega
  rw [pow_test_norm _ hpf.out.pos (e := 2 ^ (j + 1)) (Nat.pow_dvd_pow 2 (by omega)) hpe, hD,
    pow_norm_of_fixed (by positivity) (fermat_fixed j), fermatTest, ← pow_mul, ← pow_mul,
    mul_comm]

/-- `t_(n+1) = ∏_{j ≤ n} g_j^(2^(n-j))`, with `g_j = t_j` for `j ≥ i` and `1` below. -/
theorem fermatTest_succ {n : ℕ} (hin : i ≤ n) :
    fermatTest p (n + 1) = ∏ j ∈ Finset.range (n + 1),
      (if i ≤ j then fermatTest p j else 1) ^ 2 ^ (n - j) := by
  have hpe : p ∣ 2 ^ 2 ^ (n + 1) - 1 := (dvd_level_iff hf n).mpr hin
  have hexp : (2 ^ 2 ^ (n + 1 + 1) - 1) / (2 ^ 2 ^ (n + 1) - 1) = 2 ^ 2 ^ (n + 1) + 1 := by
    have hpos : 0 < 2 ^ 2 ^ (n + 1) - 1 := by
      have := Nat.one_lt_two_pow (n := 2 ^ (n + 1)) (by positivity); omega
    rw [show 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring, two_pow_two_mul_sub_one,
      Nat.mul_div_cancel_left _ hpos]
  rw [fermatTest, pow_test_norm _ hpf.out.pos (e := 2 ^ (n + 1))
      (Nat.pow_dvd_pow 2 (by omega)) hpe, hexp, fermat_norm, ← prod_fermat, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
  split_ifs with hij
  · exact fermat_pow_test_high hf hij hjn
  · rw [one_pow]; exact fermat_pow_test_low hf (by omega) hin

omit hf in
theorem prod_range_two_pow_succ {M : Type*} [CommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1 + 1), g j ^ 2 ^ (n + 1 - j) =
      (∏ j ∈ Finset.range (n + 1), g j ^ 2 ^ (n - j)) ^ 2 * g (n + 1) := by
  rw [Finset.prod_range_succ, Nat.sub_self, pow_zero, pow_one, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
  rw [← pow_mul, ← pow_succ, show n - j + 1 = n + 1 - j by omega]

/-- **Level coherence.** `t_(i+1+k) = t_i^(3^k)`. -/
theorem fermatTest_eq (k : ℕ) : fermatTest p (i + 1 + k) = fermatTest p i ^ 3 ^ k := by
  set g : ℕ → Nimber.{0} := fun j => if i ≤ j then fermatTest p j else 1 with hg
  have hS : ∀ n, i ≤ n → fermatTest p (n + 1) = ∏ j ∈ Finset.range (n + 1), g j ^ 2 ^ (n - j) :=
    fun n hn => fermatTest_succ hf hn
  induction k with
  | zero =>
    rw [add_zero, hS i le_rfl, Finset.prod_range_succ, Nat.sub_self, pow_zero, pow_one,
      Finset.prod_eq_one fun j hj => by
        simp [hg, show ¬ i ≤ j from by have := Finset.mem_range.mp hj; omega]]
    simp [hg]
  | succ k ih =>
    have e1 : i + 1 + (k + 1) = i + k + 1 + 1 := by ring
    have hg1 : g (i + k + 1) = fermatTest p (i + k + 1) := by simp [hg]; omega
    rw [e1, hS (i + k + 1) (by omega), prod_range_two_pow_succ, ← hS (i + k) (by omega), hg1,
      show i + k + 1 = i + 1 + k by ring, ih]
    ring

theorem fermatTest_pow_p : fermatTest p i ^ p = 1 := by
  have hpe : p ∣ 2 ^ 2 ^ (i + 1) - 1 := (dvd_level_iff hf i).mpr le_rfl
  rw [fermatTest, ← pow_mul, Nat.div_mul_cancel hpe]
  exact pow_two_pow_sub_one_eq_one (fermat_ne_zero i) (fermat_fixed i)

/-- **Cube theorem, coherence part.** For `i ≥ 1` and `m ≥ i`, `F_m` is a `p`-th power in `L_m`
iff `F_i` is one in `L_i`. -/
theorem fermat_test_iff (hi : 1 ≤ i) {m : ℕ} (him : i ≤ m) :
    fermatTest p m = 1 ↔ fermatTest p i = 1 := by
  obtain ⟨k, rfl⟩ | rfl : (∃ k, m = i + 1 + k) ∨ m = i := by
    rcases Nat.eq_or_lt_of_le him with h | h
    · exact Or.inr h.symm
    · exact Or.inl ⟨m - i - 1, by omega⟩
  · rw [fermatTest_eq hf]
    constructor
    · intro h
      have hp3 : p ≠ 3 := by
        rintro rfl
        have := Nat.le_of_dvd (by norm_num) (hf ▸ ordTwo_dvd_sub_one (p := 3) (by norm_num))
        have : 4 ≤ 2 ^ (i + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hcop : Nat.Coprime (3 ^ k) p :=
        Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_three hpf.out).mpr (Ne.symm hp3))
      have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h)
        (orderOf_dvd_of_pow_eq_one (fermatTest_pow_p hf))
      rw [hcop.gcd_eq_one] at hd
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
    · intro h; rw [h, one_pow]
  · exact Iff.rfl

end CubeTheorem

theorem ordTwo_three : ordTwo 3 = 2 ^ (0 + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [ordTwo] using orderOf_eq_prime (G := ZMod 3) (x := 2) (by decide) (by decide)

/-- **Cube theorem, `p = 3`.** `∗2^(2^m)` is a cube in `GF(2^(2^(m+1)))` for every `m ≥ 2`. -/
theorem fermat_cube {m : ℕ} (hm : 2 ≤ m) : fermat.{0} m ^ ((2 ^ 2 ^ (m + 1) - 1) / 3) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = 0 + 1 + (k + 1) := ⟨m - 2, by omega⟩
  have h := fermatTest_eq ordTwo_three (k + 1)
  rw [fermatTest] at h
  rw [h, pow_succ', pow_mul, fermatTest_pow_p ordTwo_three, one_pow]

/-- Theorem B in level form: for `f(p) = 2^(i+1)`, the excess is `0` iff `F_i` fails the `p`-th
power test in `L_i`. -/
theorem excess_eq_zero_iff_fermatTest {p e i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hf : ordTwo p = 2 ^ (i + 1)) :
    e = 0 ↔ fermatTest p i ≠ 1 := by
  have hc := cand_of_two_pow hp hp2 hf
  have hfd : ordTwo p ∣ deg (cand p (guess p)) := by rw [hc, deg_fermat, hf]
  have hA := excess_eq_guess_iff_norm hp hp2 he hfd
  rw [hc, guess_of_two_pow hf] at hA
  have hpos : 0 < 2 ^ 2 ^ (i + 1) - 1 := by
    have := Nat.one_lt_two_pow (n := 2 ^ (i + 1)) (by positivity); omega
  rw [hA, deg_fermat, hf, Nat.div_self hpos, pow_one, fermatTest]

/-- **One element per level.** If `f(p) = 2^(i+1)` with `i ≥ 1`, then for any `m ≥ i` the excess
at `p` is `0` iff `∗2^(2^m)` is not a `p`-th power in `GF(2^(2^(m+1)))`. So the single element
`∗2^(2^m)` decides sharpness at every prime factor of `2^(2^i) + 1`, `1 ≤ i ≤ m`. -/
theorem excess_eq_zero_iff_fermatTest_level {p e i m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : alpha p = ∗((kappaH (ordTwo p)).val + e)) (hf : ordTwo p = 2 ^ (i + 1)) (hi : 1 ≤ i)
    (him : i ≤ m) : e = 0 ↔ fermatTest p m ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [excess_eq_zero_iff_fermatTest hp hp2 he hf, ne_eq, ne_eq, fermat_test_iff hf hi him]

end TransfiniteNim
