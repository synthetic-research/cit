import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The nonnegative extended-real logarithmic series, including divergence
at the boundary and at infinity. The real logarithm is used only below one. -/
namespace Contraction
namespace QuantitativeCycle

open scoped ENNReal
noncomputable def logSeries (x : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, x^(n+1) / ((n+1 : ℕ) : ℝ≥0∞)

theorem logSeries_lt_one {x : ℝ≥0∞} (hx : x < 1) :
    logSeries x = ENNReal.ofReal (-Real.log (1-x.toReal)) := by
  have hf : x ≠ ∞ := ne_top_of_lt (hx.trans ENNReal.one_lt_top)
  have hr : x.toReal < 1 := by
    have h := ENNReal.toReal_lt_toReal hf ENNReal.one_ne_top |>.mpr hx
    simpa using h
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := x.toReal)
    (by rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hr)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  unfold logSeries
  apply tsum_congr
  intro n
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf]
  rw [← Nat.cast_add_one,ENNReal.ofReal_natCast,Nat.cast_add_one]

theorem logSeries_one : logSeries 1 = ∞ := by
  by_contra h
  have hs := ENNReal.summable_toReal h
  have hs' : Summable (fun n : ℕ => (1 / ((n : ℝ)+1))) := by
    change Summable (fun n : ℕ => (1^(n+1) / ((n+1 : ℕ) : ℝ≥0∞)).toReal) at hs
    apply hs.congr
    intro n
    rw [one_pow,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_natCast,Nat.cast_add_one]
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa using hs'

theorem logSeries_mono : Monotone logSeries := by
  intro x y h
  exact ENNReal.tsum_le_tsum (fun n => ENNReal.div_le_div_right (pow_le_pow_left' h _) _)

theorem logSeries_ge_one {x : ℝ≥0∞} (hx : 1 ≤ x) :
    logSeries x = ∞ := by
  apply top_unique
  rw [← logSeries_one]
  exact logSeries_mono hx

theorem logSeries_finite_iff (x : ℝ≥0∞) :
    logSeries x < ∞ ↔ x < 1 := by
  constructor
  · intro h
    by_contra hn
    rw [logSeries_ge_one (le_of_not_gt hn)] at h
    exact (lt_irrefl _) h
  · intro h
    rw [logSeries_lt_one h]
    exact ENNReal.ofReal_lt_top

end QuantitativeCycle
end Contraction
