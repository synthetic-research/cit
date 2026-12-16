import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.Elimination

/-!
# Boundary block of the geometric response

The response at the named boundary is the geometric inverse of the
effective adjacency. This transports finite polynomial certificates
for the original matrix to the possibly infinite effective matrix.
-/

namespace Contraction
namespace MatrixSeries

universe u v w
variable {B : Type u} {H : Type v} {R : Type w}
variable [CommRing R] [Fintype B] [DecidableEq B] [Fintype H] [DecidableEq H]

/-- The boundary block of the full response equals the response of
the eliminated system. The proof derives the two block equations from
the two-sided geometric inverse, solves the lower one, and uses
uniqueness of inverses. -/
theorem geometric_fromBlocks_toBlocks₁₁
    (A : Matrix B B (PowerSeries R)) (U : Matrix B H (PowerSeries R))
    (V : Matrix H B (PowerSeries R)) (D : Matrix H H (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0)
    (hU : ∀ i j, (U i j).constantCoeff = 0)
    (hV : ∀ i j, (V i j).constantCoeff = 0)
    (hD : ∀ i j, (D i j).constantCoeff = 0) :
    (geometric (Matrix.fromBlocks A U V D)).toBlocks₁₁ =
      geometric (effectiveBoundary A U V D) := by
  let M := Matrix.fromBlocks A U V D
  let G := geometric M
  have hM : ∀ i j, (M i j).constantCoeff = 0 := by
    intro i j
    cases i <;> cases j
    · exact hA _ _
    · exact hU _ _
    · exact hV _ _
    · exact hD _ _
  have hb : 1 - M = Matrix.fromBlocks (1 - A) (-U) (-V) (1 - D) := by
    change 1 - Matrix.fromBlocks A U V D = _
    rw [sub_eq_add_neg, Matrix.fromBlocks_neg, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_add]
    simp only [sub_eq_add_neg, zero_add]
  have h := one_sub_mul_geometric M hM
  change (1 - M) * G = 1 at h
  rw [hb, ← Matrix.fromBlocks_toBlocks G, Matrix.fromBlocks_multiply] at h
  have htop := congrArg
    (fun T : Matrix (B ⊕ H) (B ⊕ H) (PowerSeries R) => T.toBlocks₁₁) h
  have hbot := congrArg
    (fun T : Matrix (B ⊕ H) (B ⊕ H) (PowerSeries R) => T.toBlocks₂₁) h
  rw [Matrix.toBlocks_fromBlocks₁₁, ← Matrix.fromBlocks_one,
    Matrix.toBlocks_fromBlocks₁₁] at htop
  rw [Matrix.toBlocks_fromBlocks₂₁, ← Matrix.fromBlocks_one,
    Matrix.toBlocks_fromBlocks₂₁] at hbot
  rw [Matrix.neg_mul] at hbot htop
  have hb' : (1 - D) * G.toBlocks₂₁ = V * G.toBlocks₁₁ := by
    exact (neg_add_eq_zero.mp hbot).symm
  have hsol : G.toBlocks₂₁ = geometric D * V * G.toBlocks₁₁ := by
    calc
      G.toBlocks₂₁ = (geometric D * (1 - D)) * G.toBlocks₂₁ := by
        rw [geometric_mul_one_sub D hD, Matrix.one_mul]
      _ = geometric D * ((1 - D) * G.toBlocks₂₁) := by rw [Matrix.mul_assoc]
      _ = geometric D * V * G.toBlocks₁₁ := by rw [hb', Matrix.mul_assoc]
  have he : (1 - effectiveBoundary A U V D) * G.toBlocks₁₁ = 1 := by
    unfold effectiveBoundary
    rw [← sub_sub, Matrix.sub_mul]
    rw [hsol] at htop
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at htop
    simpa only [sub_eq_add_neg] using htop
  have hE := constantCoeff_effectiveBoundary A U V D hA hU
  change G.toBlocks₁₁ = _
  calc
    G.toBlocks₁₁ =
        (geometric (effectiveBoundary A U V D) * (1 - effectiveBoundary A U V D)) *
          G.toBlocks₁₁ := by rw [geometric_mul_one_sub _ hE, one_mul]
    _ = geometric (effectiveBoundary A U V D) := by rw [mul_assoc, he, mul_one]

end MatrixSeries
end Contraction
