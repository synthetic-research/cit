import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TranscendentalSyntax.Width.Scanner.Bits

/-!
# The rank of the scanner against its size

Paper IV, Theorem 3.3(3) (*The scanner*, RES-013): written with identifiers
of a fixed width for its `3D + 9` symbols, the scanner `σ_D` has
`n_D = Θ(D³ log D)` bits, and the rank `2^D` of its residual is
`2^{Θ((n_D / log n_D)^{1/3})}`.

The core library counts the bits exactly and proves, with `Nat.log2`,
`D³ log₂ n_D ≤ 20 n_D` and `3 n_D ≤ 2382 D³ log₂ n_D` for `D ≥ 2`
(`ResourceScanner.bits_cube_bounds`). Here the natural logarithm and cube
roots give the statement of the paper: for `D ≥ 2`,
`c₁ (n_D / log n_D)^{1/3} ≤ D ≤ c₂ (n_D / log n_D)^{1/3}` with
`c₁ = (log 2 / 794)^{1/3}` and `c₂ = (40 log 2)^{1/3}`
(`scanner_depth_bounds`), and so the rank `2^D` lies between
`2^{c₁ (n_D / log n_D)^{1/3}}` and `2^{c₂ (n_D / log n_D)^{1/3}}`
(`scanner_rank_bounds`).
-/
namespace Contraction
namespace ScannerSize

open TranscendentalSyntax ResourceScanner

/-- The number of bits `n_D` of the scanner, with the least width of
identifiers that names its `3D + 9` symbols. -/
def scannerBits (D : ℕ) : ℕ := bits D (width D)

/-- `log n` lies between `⌊log₂ n⌋ log 2` and `(⌊log₂ n⌋ + 1) log 2`. -/
theorem log_bounds (n : ℕ) (hn : n ≠ 0) :
    (Nat.log2 n : ℝ) * Real.log 2 ≤ Real.log n ∧
      Real.log n < ((Nat.log2 n : ℝ) + 1) * Real.log 2 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  constructor
  · have h : ((2 ^ Nat.log2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.log2_self_le hn
    have h' := Real.log_le_log (by positivity) h
    rwa [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h'
  · have h : (n : ℝ) < ((2 ^ (Nat.log2 n + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_log2_self
    have h' := Real.log_lt_log hpos h
    rwa [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one] at h'

theorem cube_rpow_third {y : ℝ} (hy : 0 ≤ y) : (y ^ 3) ^ (1/3 : ℝ) = y := by
  rw [show (1/3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hy (by norm_num)

/-- From `x ≤ a y³`, `x^{1/3} ≤ a^{1/3} y`. -/
theorem rpow_third_le {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (h : x ≤ a * y ^ 3) :
    x ^ (1/3 : ℝ) ≤ a ^ (1/3 : ℝ) * y := by
  have h₁ := Real.rpow_le_rpow hx h (by norm_num : (0 : ℝ) ≤ 1/3)
  rwa [Real.mul_rpow ha (by positivity),cube_rpow_third hy] at h₁

/-- From `y³ ≤ a x`, `y ≤ a^{1/3} x^{1/3}`. -/
theorem le_rpow_third {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (h : y ^ 3 ≤ a * x) :
    y ≤ a ^ (1/3 : ℝ) * x ^ (1/3 : ℝ) := by
  have h₁ := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1/3)
  rwa [cube_rpow_third hy,Real.mul_rpow ha hx] at h₁

/-- **`D = Θ((n_D / log n_D)^{1/3})`** (Paper IV, Theorem 3.3(3)): for
`D ≥ 2`, `D` lies between `(log 2 / 794)^{1/3} (n_D / log n_D)^{1/3}` and
`(40 log 2)^{1/3} (n_D / log n_D)^{1/3}`. -/
theorem scanner_depth_bounds (D : ℕ) (hD : 2 ≤ D) :
    (Real.log 2 / 794) ^ (1/3 : ℝ) *
        ((scannerBits D : ℝ) / Real.log (scannerBits D)) ^ (1/3 : ℝ) ≤ D ∧
      (D : ℝ) ≤ (40 * Real.log 2) ^ (1/3 : ℝ) *
        ((scannerBits D : ℝ) / Real.log (scannerBits D)) ^ (1/3 : ℝ) := by
  have hA : D^3 * Nat.log2 (scannerBits D) ≤ 20 * scannerBits D := (bits_cube_bounds D hD).1
  have hB : 3 * scannerBits D ≤ 2382 * D^3 * Nat.log2 (scannerBits D) :=
    (bits_cube_bounds D hD).2
  have hw : 1 ≤ width D := by unfold width; omega
  have hb : 8 * width D * D^3 ≤ scannerBits D := (bits_bounds D (width D) (by omega) hw).1
  set n := scannerBits D with hn
  set L := Nat.log2 n with hL
  have hD3 : 8 ≤ D^3 := by
    have := Nat.pow_le_pow_left hD 3
    simpa using this
  have hn8 : 8 ≤ n := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hw) hD3
    omega
  have hL1 : 1 ≤ L := one_le_log2 n (by omega)
  obtain ⟨hlo,hhi⟩ := log_bounds n (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hℓ : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlo
  have hDr : (0 : ℝ) ≤ D := by positivity
  have hAr : ((D : ℝ)^3) * L ≤ 20 * n := by exact_mod_cast hA
  have hBr : 3 * (n : ℝ) ≤ 2382 * (D : ℝ)^3 * L := by exact_mod_cast hB
  have hx : 0 ≤ (n : ℝ) / Real.log n := by positivity
  constructor
  · -- `n / log n ≤ (794 / log 2) D³`
    have hup : (n : ℝ) / Real.log n ≤ (794 / Real.log 2) * (D : ℝ)^3 := by
      rw [div_le_iff₀ hℓ]
      calc (n : ℝ) ≤ 794 * (D : ℝ)^3 * L := by linarith
        _ = (794 / Real.log 2) * (D : ℝ)^3 * (L * Real.log 2) := by
            rw [show (794 / Real.log 2) * (D : ℝ)^3 * (L * Real.log 2) =
              794 * (D : ℝ)^3 * L * (Real.log 2 / Real.log 2) by ring,
              div_self hlog2.ne',mul_one]
        _ ≤ (794 / Real.log 2) * (D : ℝ)^3 * Real.log n :=
            mul_le_mul_of_nonneg_left hlo (by positivity)
    have hc := rpow_third_le hx hDr (by positivity) hup
    have he : (Real.log 2 / 794) ^ (1/3 : ℝ) * (794 / Real.log 2) ^ (1/3 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),div_mul_div_comm,
        mul_comm (Real.log 2) 794,div_self (by positivity),Real.one_rpow]
    calc (Real.log 2 / 794) ^ (1/3 : ℝ) * ((n : ℝ) / Real.log n) ^ (1/3 : ℝ)
        ≤ (Real.log 2 / 794) ^ (1/3 : ℝ) * ((794 / Real.log 2) ^ (1/3 : ℝ) * D) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = D := by rw [← mul_assoc,he,one_mul]
  · -- `D³ ≤ (40 log 2) (n / log n)`
    have hdown : (D : ℝ)^3 ≤ (40 * Real.log 2) * ((n : ℝ) / Real.log n) := by
      rw [mul_div_assoc',le_div_iff₀ hℓ]
      have h2 : Real.log n ≤ 2 * L * Real.log 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hLr) hlog2.le]
      calc (D : ℝ)^3 * Real.log n ≤ (D : ℝ)^3 * (2 * L * Real.log 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * Real.log 2 * ((D : ℝ)^3 * L) := by ring
        _ ≤ 2 * Real.log 2 * (20 * n) := mul_le_mul_of_nonneg_left hAr (by positivity)
        _ = 40 * Real.log 2 * n := by ring
    exact le_rpow_third hx hDr (by positivity) hdown

/-- **The rank `2^D` is `2^{Θ((n_D / log n_D)^{1/3})}`** (Paper IV,
Theorem 3.3(3)): for `D ≥ 2` it lies between `2^{c₁ (n_D / log n_D)^{1/3}}`
and `2^{c₂ (n_D / log n_D)^{1/3}}`, with `c₁ = (log 2 / 794)^{1/3}` and
`c₂ = (40 log 2)^{1/3}`. -/
theorem scanner_rank_bounds (D : ℕ) (hD : 2 ≤ D) :
    (2 : ℝ) ^ ((Real.log 2 / 794) ^ (1/3 : ℝ) *
        ((scannerBits D : ℝ) / Real.log (scannerBits D)) ^ (1/3 : ℝ)) ≤ 2 ^ D ∧
      (2 : ℝ) ^ D ≤ (2 : ℝ) ^ ((40 * Real.log 2) ^ (1/3 : ℝ) *
        ((scannerBits D : ℝ) / Real.log (scannerBits D)) ^ (1/3 : ℝ)) := by
  obtain ⟨h₁,h₂⟩ := scanner_depth_bounds D hD
  rw [← Real.rpow_natCast]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) h₁,
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h₂⟩

end ScannerSize
end Contraction
