import TranscendentalSyntaxMathlib.QuantitativeLogSeries
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Rational threshold tomography

This order-theoretic consequence is independent of the representation
of a programme. Positive rational probes distinguish all different
nonnegative extended-real pair weights, including zero and infinity.
A finite additive scalar offset does not affect finite orthogonality.
-/
namespace Contraction
namespace QuantitativeCycle

open scoped ENNReal

theorem probe_threshold (q x : ℝ≥0∞) (hq : 0<q) (hf : q<∞) :
    q*x<1 ↔ q<x⁻¹ := by
  rw [← one_div]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inr hf.ne) (Or.inr hq.ne')).symm

theorem rational_between {x y : ℝ≥0∞} (h : x<y) :
    ∃ q : ℚ, 0<q ∧ x<ENNReal.ofReal (q : ℝ) ∧ ENNReal.ofReal (q : ℝ)<y := by
  have hx : x≠∞ := ne_top_of_lt h
  by_cases hy : y=∞
  · obtain ⟨q,h₀,h₁⟩ := exists_rat_btwn (show x.toReal<x.toReal+1 by linarith)
    have hq : 0<(q : ℝ) := ENNReal.toReal_nonneg.trans_lt h₀
    exact ⟨q,by exact_mod_cast hq,(ENNReal.lt_ofReal_iff_toReal_lt hx).mpr h₀,
      hy ▸ ENNReal.ofReal_lt_top⟩
  · have he := (ENNReal.toReal_lt_toReal hx hy).mpr h
    obtain ⟨q,h₀,h₁⟩ := exists_rat_btwn he
    have hq : 0<(q : ℝ) := ENNReal.toReal_nonneg.trans_lt h₀
    exact ⟨q,by exact_mod_cast hq,(ENNReal.lt_ofReal_iff_toReal_lt hx).mpr h₀,
      (ENNReal.ofReal_lt_iff_lt_toReal hq.le hy).mpr h₁⟩

theorem rational_probe_separates {x y : ℝ≥0∞} (h : x<y) :
    ∃ q : ℚ, 0<q ∧ ENNReal.ofReal (q : ℝ)*x<1 ∧
      ¬ ENNReal.ofReal (q : ℝ)*y<1 := by
  obtain ⟨q,hq,h₀,h₁⟩ := rational_between (ENNReal.inv_lt_inv.mpr h)
  have hp : 0<ENNReal.ofReal (q : ℝ) := ENNReal.ofReal_pos.mpr (by exact_mod_cast hq)
  exact ⟨q,hq,(probe_threshold _ _ hp ENNReal.ofReal_lt_top).mpr h₁,
    fun h' => (not_lt_of_ge h₀.le) ((probe_threshold _ _ hp ENNReal.ofReal_lt_top).mp h')⟩

theorem rational_threshold_ext {x y : ℝ≥0∞}
    (h : ∀ q : ℚ, 0<q → (ENNReal.ofReal (q : ℝ)*x<1 ↔ ENNReal.ofReal (q : ℝ)*y<1)) :
    x=y := by
  rcases lt_trichotomy x y with hxy | he | hyx
  · obtain ⟨q,hq,hx,hy⟩ := rational_probe_separates hxy
    exact False.elim (hy ((h q hq).mp hx))
  · exact he
  · obtain ⟨q,hq,hy,hx⟩ := rational_probe_separates hyx
    exact False.elim (hx ((h q hq).mpr hy))

theorem finite_offset_threshold {c : ℝ≥0∞} (hc : c<∞) (x : ℝ≥0∞) :
    c+logSeries x<∞ ↔ x<1 := by
  rw [ENNReal.add_lt_top,logSeries_finite_iff]
  exact and_iff_right hc

theorem rational_finite_tomography {c d x y : ℝ≥0∞} (hc : c<∞) (hd : d<∞)
    (h : ∀ q : ℚ, 0<q →
      (c+logSeries (ENNReal.ofReal (q : ℝ)*x)<∞ ↔
       d+logSeries (ENNReal.ofReal (q : ℝ)*y)<∞)) : x=y := by
  apply rational_threshold_ext
  intro q hq
  exact (finite_offset_threshold hc _).symm.trans ((h q hq).trans (finite_offset_threshold hd _))

end QuantitativeCycle
end Contraction
