import TranscendentalSyntaxMathlib.Algebra.Matrix.SeriesGeometric
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Formal boundary elimination

The effective adjacency retains the full coefficient algebra.
Hidden cycles are accounted for by the separate hidden determinant.
No charge projection is performed during elimination.
-/

namespace Contraction
namespace MatrixSeries

universe u v w
variable {B : Type u} {H : Type v} {R : Type w}
variable [CommRing R] [Fintype H] [DecidableEq H]

/-- Effective boundary adjacency: direct transitions plus all paths
whose intermediate states are hidden. -/
noncomputable def effectiveBoundary
    (A : Matrix B B (PowerSeries R)) (U : Matrix B H (PowerSeries R))
    (V : Matrix H B (PowerSeries R)) (D : Matrix H H (PowerSeries R)) :
    Matrix B B (PowerSeries R) :=
  A + U * geometric D * V

/-- Boundary elimination preserves the positive-order condition.
Only the left coupling needs zero constant coefficient for this
particular vanishing argument. -/
theorem constantCoeff_effectiveBoundary
    (A : Matrix B B (PowerSeries R)) (U : Matrix B H (PowerSeries R))
    (V : Matrix H B (PowerSeries R)) (D : Matrix H H (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0)
    (hU : ∀ i j, (U i j).constantCoeff = 0) (i j : B) :
    (effectiveBoundary A U V D i j).constantCoeff = 0 := by
  have hUG : ∀ a b, ((U * geometric D) a b).constantCoeff = 0 := by
    intro a b
    rw [Matrix.mul_apply, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_mul, hU, zero_mul]
  change PowerSeries.constantCoeff (A i j + ((U * geometric D) * V) i j) = 0
  rw [map_add, hA, zero_add, Matrix.mul_apply, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_mul, hUG, zero_mul]

variable [Fintype B] [DecidableEq B]

/-- Schur elimination using the specific, coefficientwise geometric
inverse of the hidden block. This is a determinant identity over
formal series, without a field or unrestricted inverse operation. -/
theorem det_one_sub_fromBlocks
    (A : Matrix B B (PowerSeries R)) (U : Matrix B H (PowerSeries R))
    (V : Matrix H B (PowerSeries R)) (D : Matrix H H (PowerSeries R))
    (hD : ∀ i j, (D i j).constantCoeff = 0) :
    (1 - Matrix.fromBlocks A U V D).det =
      (1 - D).det * (1 - effectiveBoundary A U V D).det := by
  let : Invertible (1 - D) :=
    ⟨geometric D, geometric_mul_one_sub D hD, one_sub_mul_geometric D hD⟩
  have hb : 1 - Matrix.fromBlocks A U V D =
      Matrix.fromBlocks (1 - A) (-U) (-V) (1 - D) := by
    rw [sub_eq_add_neg, Matrix.fromBlocks_neg, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_add]
    simp only [sub_eq_add_neg, zero_add]
  rw [hb, Matrix.det_fromBlocks₂₂]
  change (1 - D).det * ((1 - A) - (-U) * geometric D * (-V)).det = _
  have he : (1 - A) - (-U) * geometric D * (-V) =
      1 - effectiveBoundary A U V D := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    unfold effectiveBoundary
    abel
  rw [he]

end MatrixSeries
end Contraction
