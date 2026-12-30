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
  change PowerSeries.constantCoeff (A i j + ((U * geometric D) * V) i j) = 0
  rw [map_add, hA, zero_add]
  exact constantCoeff_mul_eq_zero (constantCoeff_mul_eq_zero hU) i j

/-- For `Ω` without constant term, the block on `b` of a solution of `M = Ω + Ω_{·a} M_{a·}` is
the effective boundary `Ω_bb + Ω_ba (1 - Ω_aa)⁻¹ Ω_ab`. -/
theorem submatrix_eq_effectiveBoundary_of {ι : Type*} (a : H → ι) (b : B → ι)
    {Ω M : Matrix ι ι (PowerSeries R)} (hΩ : ∀ i j, (Ω i j).constantCoeff = 0)
    (hM : M = Ω + Ω.submatrix id a * M.submatrix a id) :
    M.submatrix b b =
      effectiveBoundary (Ω.submatrix b b) (Ω.submatrix b a) (Ω.submatrix a b)
        (Ω.submatrix a a) := by
  have hD : ∀ i j, (Ω.submatrix a a i j).constantCoeff = 0 := fun _ _ => hΩ _ _
  have hon : M.submatrix a b = Ω.submatrix a b + Ω.submatrix a a * M.submatrix a b :=
    Matrix.ext fun x y => congrFun (congrFun hM (a x)) (b y)
  have hHB : M.submatrix a b = geometric (Ω.submatrix a a) * Ω.submatrix a b := by
    have h2 : (1 - Ω.submatrix a a) * M.submatrix a b = Ω.submatrix a b := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add]
      exact hon
    rw [← h2, ← Matrix.mul_assoc, geometric_mul_one_sub _ hD, Matrix.one_mul]
  have hoff : M.submatrix b b = Ω.submatrix b b + Ω.submatrix b a * M.submatrix a b :=
    Matrix.ext fun x y => congrFun (congrFun hM (b x)) (b y)
  rw [hoff, hHB, effectiveBoundary, Matrix.mul_assoc]

open PowerSeries in
/-- The effective boundary of `za, zu, zv, zd`, for matrices `a, u, v, d` of scalars:
`za + z²u(1 - zd)⁻¹v`. -/
theorem effectiveBoundary_X_smul (a : Matrix B B R) (u : Matrix B H R) (v : Matrix H B R)
    (d : Matrix H H R) :
    effectiveBoundary ((X : PowerSeries R) • a.map C) ((X : PowerSeries R) • u.map C)
        ((X : PowerSeries R) • v.map C) ((X : PowerSeries R) • d.map C) =
      (X : PowerSeries R) • a.map C +
        (X : PowerSeries R) ^ 2 •
          (u.map C * geometric ((X : PowerSeries R) • d.map C) * v.map C) := by
  rw [effectiveBoundary, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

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
