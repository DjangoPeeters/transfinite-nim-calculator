import TransfiniteNim.Basic
import TransfiniteNim.Degree
import TransfiniteNim.KappaSet

/-!
# Lower bounds for the excess: the starting guess in `important_funcs::excess` is sound

`excess(p)` searches for the least `m` such that `S + m` is **not** a `p`-th power, where `S` is
the κ-sum over the Q-set. It does not start at `m = 0`: it starts at a guess and only counts up.
So every value below the guess is *assumed* to give a `p`-th power, and that is never checked.

* Guess `0` (most primes): nothing to justify.
* Guess `1` (Q(p) = {q} with `q = ℓ ^ n` an odd prime power): the assumption is that `S = κ_q`
  itself is a `p`-th power. `kappa_isPthPower` proves this, given Lenstra's relation
  `κ_q ^ (ℓ ^ n) = α_ℓ` and `α_ℓ ∈ F_{2^d}` with `ℓ ∤ d`. The `p`-th root is a power of `κ_q`, so
  it lies in *every* field containing `κ_q`, in particular the C++ algebra `GF(2^term_count)`.
* Guess `4` (`f(p) = 2·3^k`; only `p = 19, 163, 1459` among the records): `m = 0` is covered by
  the same theorem; `m = 1, 2, 3` are still open.

Everything here holds in an arbitrary field, so it applies to `Nimber` directly.
-/

namespace TransfiniteNim

/-- In any monoid: if `x ^ N = 1` and `gcd(p, N) = 1`, then `x` is a `p`-th power of one of its
own powers. -/
theorem exists_pow_pow_eq_of_pow_eq_one {M : Type*} [Monoid M] {x : M} {N p : ℕ}
    (hx : x ^ N = 1) (hcop : Nat.Coprime p N) : ∃ k : ℕ, (x ^ k) ^ p = x := by
  have hdvd : orderOf x ∣ N := orderOf_dvd_of_pow_eq_one hx
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (hcop.coprime_dvd_right hdvd)
  exact ⟨m, by rw [← pow_mul, mul_comm, pow_mul, hm]⟩

variable {K : Type*} [Field K]

/-- If `a ≠ 0` and `a ^ (2 ^ d) = a`, then `a ^ (2 ^ d - 1) = 1`. -/
theorem pow_two_pow_sub_one_eq_one {a : K} {d : ℕ} (ha : a ≠ 0) (had : a ^ 2 ^ d = a) :
    a ^ (2 ^ d - 1) = 1 := by
  have h : a ^ (2 ^ d - 1) * a = 1 * a := by
    rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, had, one_mul]
  exact mul_right_cancel₀ ha h

/-- **Core lemma.** Let `κ ^ (ℓ ^ n) = a` with `a ≠ 0`, `a ^ (2 ^ d) = a`, `ℓ` prime, `p` prime,
`p ≠ ℓ` and `p ∤ 2 ^ d - 1`. Then `κ` is a `p`-th power of some power of `κ`. -/
theorem isPthPower_of_root {κ a : K} {ℓ n d p : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    (hκ : κ ^ ℓ ^ n = a) (ha : a ≠ 0) (had : a ^ 2 ^ d = a) (hpd : ¬ p ∣ 2 ^ d - 1) :
    ∃ k : ℕ, (κ ^ k) ^ p = κ := by
  refine exists_pow_pow_eq_of_pow_eq_one (N := ℓ ^ n * (2 ^ d - 1)) ?_ ?_
  · rw [pow_mul, hκ, pow_two_pow_sub_one_eq_one ha had]
  · rw [hp.coprime_iff_not_dvd]
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow h))
    · exact hpd h

/-- **The guess-1 case of `excess`.** Let `p` be an odd prime, `q = ℓ ^ n` with `ℓ` prime and
`ℓ ∣ f(p)` (true for every `q ∈ Q(p)`, since `Q(p) = kappa_set(f(p))` consists of prime-power
divisors of `f(p)`). Suppose `κ ^ q = α` (Lenstra: `κ_q ^ q = α_ℓ`), `α ≠ 0`, `α ^ (2 ^ d) = α`
and `ℓ ∤ d` (take `d = deg α_ℓ`). Then `κ` is a `p`-th power of one of its own powers.
In particular, `κ_q + 0` is a `p`-th power in `GF(2^term_count)`, so starting the search at 1 is
correct. -/
theorem kappa_isPthPower {p ℓ n d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓf : ℓ ∣ ordTwo p) (hℓd : ¬ ℓ ∣ d) {κ α : K}
    (hκ : κ ^ ℓ ^ n = α) (hα : α ≠ 0) (hαd : α ^ 2 ^ d = α) :
    ∃ k : ℕ, (κ ^ k) ^ p = κ := by
  have hp : p.Prime := Fact.out
  have hpℓ : p ≠ ℓ := by
    rintro rfl
    have h1 : p ∣ p - 1 := hℓf.trans (ordTwo_dvd_sub_one hp2)
    have h2 : p ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) h1
    have := hp.two_le
    omega
  refine isPthPower_of_root hp hℓ hpℓ hκ hα hαd ?_
  rw [dvd_two_pow_sub_one_iff]
  exact fun h => hℓd (hℓf.trans h)

/-- **The guess-1 case of `excess`, with the structural hypotheses discharged.**
`q` is any element of `Q(p) = kappa_set(f(p))`, whatever `degree()` returned along the way
(`D`). It only remains to assume
* Lenstra's relation `κ ^ q = α` (`κ_q ^ q = α_ℓ`), with `κ ≠ 0`, and
* `ℓ ∤ deg α` for the prime `ℓ` of `q`.
Then `κ` is a `p`-th power of one of its own powers. -/
theorem excess_guess_one_sound {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (D : ℕ → ℕ) {q : ℕ}
    (hq : q ∈ kappaSet D (ordTwo p)) {κ α : K} (hκ0 : κ ≠ 0) (hκ : κ ^ q = α)
    (hℓd : ¬ q.minFac ∣ deg α) :
    ∃ k : ℕ, (κ ^ k) ^ p = κ := by
  have h2 := two_le_ordTwo (p := p) hp2
  have hpp : IsPrimePow q := (mem_kappaSet D hq).2 h2
  have hqe : q.minFac ^ q.factorization q.minFac = q := hpp.minFac_pow_factorization_eq
  have hℓ : q.minFac.Prime := Nat.minFac_prime hpp.ne_one
  refine kappa_isPthPower (n := q.factorization q.minFac) hp2 hℓ
    (minFac_dvd_of_mem_kappaSet D hq) hℓd ?_ ?_ ((pow_two_pow_eq_self_iff _ α).mpr dvd_rfl)
  · rw [hqe, hκ]
  · rw [← hκ]; exact pow_ne_zero _ hκ0

end TransfiniteNim
