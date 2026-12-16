import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Finite weighted fibre summation

This is the extended-real counting identity needed for reverse
probes. It remains valid for zero and infinite weights. The finite
fibre cardinal equation is the sole orbit-counting hypothesis.
-/
namespace Contraction
namespace QuantitativeCycle

open scoped ENNReal BigOperators
universe u v
variable {X : Type u} {Y : Type v} [Fintype X]

theorem weighted_fibre_sum [DecidableEq Y] (c : X → Y) (w : Y → ℝ≥0∞)
    (a : Y → ℕ) (n : ℕ)
    (hcard : ∀ y ∈ Finset.univ.image c,
      (Finset.univ.filter fun x => c x = y).card * a y = n) :
    (∑ x, w (c x)) / (n : ℝ≥0∞) =
      ∑ y ∈ Finset.univ.image c, w y / (a y : ℝ≥0∞) := by
  classical
  rw [Finset.sum_comp w c,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  let m := (Finset.univ.filter fun x => c x = y).card
  have hm : m ≠ 0 := by
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hy
    exact Finset.card_ne_zero.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  have hm' : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm
  change (m • w y) * (n : ℝ≥0∞)⁻¹ = _
  rw [nsmul_eq_mul,← hcard y hy,Nat.cast_mul]
  change (m : ℝ≥0∞) * w y * ((m : ℝ≥0∞) * (a y : ℝ≥0∞))⁻¹ = _
  rw [ENNReal.mul_inv (Or.inl hm') (Or.inl (ENNReal.natCast_ne_top _)),div_eq_mul_inv]
  calc (m : ℝ≥0∞) * w y * ((m : ℝ≥0∞)⁻¹ * (a y : ℝ≥0∞)⁻¹) =
      ((m : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) * (w y * (a y : ℝ≥0∞)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hm' (ENNReal.natCast_ne_top _),one_mul]

end QuantitativeCycle
end Contraction
