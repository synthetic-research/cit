import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Analytic lemmas for harmonic trace convergence

The scalar analytic problem is independent of the interaction calculus.
The geometric mean detects repeated eigenvalues without assuming
aperiodicity, and the geometric majorant handles convergence.
-/

namespace Contraction
namespace CyclicWord
namespace Spectral

open Filter

universe u
variable {J : Type u}
open scoped Topology ENNReal

/-- A geometric average of a complex number in the closed unit disk
other than one vanishes, including unit-modulus roots of unity. -/
theorem geometric_average_tendsto_zero (q : ℂ) (hq : ‖q‖ ≤ 1) (hne : q ≠ 1) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, q ^ i) / (N : ℂ))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖q - 1‖))
  intro N
  rw [norm_div, Complex.norm_natCast, geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖q ^ N - 1‖ ≤ ‖q ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖q‖ ^ N + 1 := by rw [norm_pow, norm_one]
    _ ≤ 2 := by
      have hpow : ‖q‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
      linarith

/-- A finite family of eigenvalues strictly inside the unit disk
has an absolutely finite harmonic power sum. Multiplicities are
represented by the finite index type rather than by a set of values. -/
theorem harmonic_powerSum_finite [Fintype J] (lam : J → ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : ∀ j, ‖lam j‖ ≤ r) :
    (∑' n : ℕ, ENNReal.ofReal (‖∑ j, lam j ^ n‖ / (n : ℝ))) < ⊤ := by
  classical
  have hgeom : Summable (fun n : ℕ => (Fintype.card J : ℝ) * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hgeom.tsum_ofReal_lt_top
  intro n
  apply ENNReal.ofReal_le_ofReal
  cases n with
  | zero => simp
  | succ n =>
    have hnorm : ‖∑ j, lam j ^ (n + 1)‖ ≤ (Fintype.card J : ℝ) * r ^ (n + 1) := by
      calc
        ‖∑ j, lam j ^ (n + 1)‖ ≤ ∑ j, ‖lam j ^ (n + 1)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _j : J, r ^ (n + 1) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hr j) _
        _ = _ := by simp [nsmul_eq_mul]
    have hpos : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact (div_le_self (norm_nonneg _) hpos).trans hnorm

end Spectral
end CyclicWord
end Contraction
