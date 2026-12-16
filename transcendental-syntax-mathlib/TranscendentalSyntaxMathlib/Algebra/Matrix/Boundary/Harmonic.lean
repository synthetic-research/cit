import TranscendentalSyntaxMathlib.Algebra.Matrix.FormalLogDet
import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.Elimination

/-!
# Additive formal measurement under boundary elimination

Normalized determinants are units with constant coefficient one.
Their formal negative logarithms turn multiplication into addition.
The resulting decomposition holds before any charge projection.
-/

namespace Contraction
namespace MatrixSeries

universe u v w
variable {R : Type w} [CommRing R] [Algebra ℚ R]

open PowerSeries

/-- Formal logarithmic additivity for series with constant coefficient
one. No arbitrary branch choice or analytic convergence is involved. -/
theorem negLogOneSub_one_sub_mul (P Q : PowerSeries R)
    (hP : P.constantCoeff = 1) (hQ : Q.constantCoeff = 1) :
    negLogOneSub (1 - P * Q) =
      negLogOneSub (1 - P) + negLogOneSub (1 - Q) := by
  have hp : (1 - P).constantCoeff = 0 := by rw [map_sub, map_one, hP, sub_self]
  have hq : (1 - Q).constantCoeff = 0 := by rw [map_sub, map_one, hQ, sub_self]
  have hpq : (1 - P * Q).constantCoeff = 0 := by
    rw [map_sub, map_one, map_mul, hP, hQ, one_mul, sub_self]
  let gP := FormalSeries.geometric (1 - P)
  let gQ := FormalSeries.geometric (1 - Q)
  let gPQ := FormalSeries.geometric (1 - P * Q)
  have ip : gP * P = 1 := by
    have h := FormalSeries.geometric_mul_one_sub (1 - P) hp
    rw [sub_sub_cancel] at h
    exact h
  have iq : gQ * Q = 1 := by
    have h := FormalSeries.geometric_mul_one_sub (1 - Q) hq
    rw [sub_sub_cancel] at h
    exact h
  have ipq : gPQ * (P * Q) = 1 := by
    have h := FormalSeries.geometric_mul_one_sub (1 - P * Q) hpq
    rw [sub_sub_cancel] at h
    exact h
  have hprod : (P * Q) * (gP * gQ) = 1 := by
    calc
      (P * Q) * (gP * gQ) = (gP * P) * (gQ * Q) := by ac_rfl
      _ = 1 := by rw [ip, iq, one_mul]
  have hg : gPQ = gP * gQ := by
    calc
      gPQ = gPQ * 1 := (mul_one _).symm
      _ = gPQ * ((P * Q) * (gP * gQ)) := by rw [hprod]
      _ = gP * gQ := by rw [← mul_assoc, ipq, one_mul]
  apply eq_of_derivative_and_constant
  · rw [map_add, derivative_negLogOneSub _ hpq,
      derivative_negLogOneSub _ hp, derivative_negLogOneSub _ hq]
    simp only [map_sub, PowerSeries.derivative_one, zero_sub,
      Derivation.leibniz, smul_eq_mul]
    change gPQ * -(P * PowerSeries.derivative Q + Q * PowerSeries.derivative P) =
      gP * -PowerSeries.derivative P + gQ * -PowerSeries.derivative Q
    rw [hg]
    calc
      (gP * gQ) * -(P * PowerSeries.derivative Q + Q * PowerSeries.derivative P) =
          (gP * P) * (gQ * -PowerSeries.derivative Q) +
            (gQ * Q) * (gP * -PowerSeries.derivative P) := by ring
      _ = _ := by rw [ip, iq, one_mul, one_mul, add_comm]
  · rw [map_add, constantCoeff_negLogOneSub, constantCoeff_negLogOneSub,
      constantCoeff_negLogOneSub, add_zero]

variable {B : Type u} {H : Type v}
variable [Fintype B] [DecidableEq B] [Fintype H] [DecidableEq H]

/-- Eliminating hidden states splits the harmonic measurement into
hidden cycles and the effective boundary harmonic measurement.
This identity is in the complete coefficient algebra. -/
theorem harmonic_fromBlocks
    (A : Matrix B B (PowerSeries R)) (U : Matrix B H (PowerSeries R))
    (V : Matrix H B (PowerSeries R)) (D : Matrix H H (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0)
    (hU : ∀ i j, (U i j).constantCoeff = 0)
    (hV : ∀ i j, (V i j).constantCoeff = 0)
    (hD : ∀ i j, (D i j).constantCoeff = 0) :
    harmonic (Matrix.fromBlocks A U V D) =
      harmonic D + harmonic (effectiveBoundary A U V D) := by
  have hM : ∀ i j, ((Matrix.fromBlocks A U V D) i j).constantCoeff = 0 := by
    intro i j
    cases i <;> cases j
    · exact hA _ _
    · exact hU _ _
    · exact hV _ _
    · exact hD _ _
  have hE := constantCoeff_effectiveBoundary A U V D hA hU
  rw [harmonic_eq_negLogDet _ hM, det_one_sub_fromBlocks A U V D hD,
    negLogOneSub_one_sub_mul _ _ (constantCoeff_det_one_sub D hD)
      (constantCoeff_det_one_sub _ hE),
    ← harmonic_eq_negLogDet D hD, ← harmonic_eq_negLogDet _ hE]

end MatrixSeries
end Contraction
