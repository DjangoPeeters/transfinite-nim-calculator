import TransfiniteNim.NimMul

/-!
# Orbit data in `GF(256)`

Computable `GF(256)` operations built on `nmul`, the orbit map `g_r(z) = ∗2·(z⁻¹)^(2^r)` used by
the `f(p) = 8·3^k` gap, and its orbit check by `decide +kernel` (about two minutes each).
-/

namespace TransfiniteNim

/-! ### Arithmetic in `GF(256)` on `ℕ` -/

/-- Nim square in `GF(256)`. -/
def nsq (z : ℕ) : ℕ := nmul 3 z z

/-- `z ↦ z^(2^r)` in `GF(256)`. -/
def nfrob : ℕ → ℕ → ℕ
  | 0, z => z
  | r + 1, z => nfrob r (nsq z)

/-- `z ↦ z^(2^k - 1)` in `GF(256)`. -/
def npm : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, z => nmul 3 (nsq (npm k z)) z

/-- Inverse in `GF(256)`: `z^254`. -/
def ninv (z : ℕ) : ℕ := nsq (npm 7 z)

/-- The orbit map `g_r(z) = ∗2·(z⁻¹)^(2^r)`. -/
def gmap (r z : ℕ) : ℕ := nmul 3 2 (nfrob r (ninv z))

/-- The least element met in `n` steps of `g_r` from `z` (or `best`). -/
def orbMin (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, best => best
  | n + 1, z, best => orbMin r n (gmap r z) (min best z)

/-- Every `z ∈ [16, 64)` other than `16, 18, 24, 26` meets a smaller element `≥ 16`. -/
def orbOk (r : ℕ) : Bool :=
  (List.range 64).all fun z => z < 16 || z == 16 || z == 18 || z == 24 || z == 26 ||
    (16 ≤ orbMin r 24 z z && orbMin r 24 z z < z)

theorem orbOk_one : orbOk 1 = true := by decide +kernel

theorem orbOk_three : orbOk 3 = true := by decide +kernel

end TransfiniteNim
