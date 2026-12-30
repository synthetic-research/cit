import TranscendentalSyntaxMathlib.Algebra.Matrix.FormalHarmonic
import TranscendentalSyntaxMathlib.Algebra.Matrix.FirstVariation

/-!
# Formal log determinant

The scalar logarithm is the one-dimensional harmonic trace, with an
explicit coefficient formula. The determinant identity is proved
using the particular geometric inverse, never an arbitrary division
operation on the coefficient ring. Only Jacobi's formula for
`det(1 - B)⁻¹` (`derivative_inv_det_one_sub`), over a field of
characteristic zero, uses the inverse of power series.
-/

namespace Contraction
namespace MatrixSeries

universe u v
variable {R : Type v} [CommRing R] [Algebra ℚ R]

open PowerSeries

/-- The one-dimensional matrix representation of a scalar. -/
def scalarMatrix (a : PowerSeries R) : Matrix (Fin 1) (Fin 1) (PowerSeries R) :=
  fun _ _ => a

private def scalarMatrixHom : PowerSeries R →+* Matrix (Fin 1) (Fin 1) (PowerSeries R) where
  toFun := scalarMatrix
  map_zero' := rfl
  map_one' := by
    apply Matrix.ext
    intro i j
    have h : i = j := Subsingleton.elim _ _
    simp [scalarMatrix, Matrix.one_apply, h]
  map_add' _ _ := rfl
  map_mul' a b := by
    apply Matrix.ext
    intro i j
    simp [scalarMatrix, Matrix.mul_apply]

omit [Algebra ℚ R] in
private theorem scalarMatrix_pow (a : PowerSeries R) (k : Nat) :
    scalarMatrix a ^ k = scalarMatrix (a ^ k) :=
  (map_pow (scalarMatrixHom (R := R)) a k).symm

/-- The formal series -log(1-a); its usual coefficient formula is
proved below, independently of the determinant theorem. -/
noncomputable def negLogOneSub (a : PowerSeries R) : PowerSeries R :=
  harmonic (scalarMatrix a)

theorem coeff_negLogOneSub (a : PowerSeries R) (m : Nat) :
    (negLogOneSub a).coeff m =
      ∑ k ∈ Finset.range (m + 1),
        if k = 0 then 0 else
          algebraMap ℚ R ((k : ℚ)⁻¹) * (a ^ k).coeff m := by
  unfold negLogOneSub harmonic FormalSeries.localSum
  rw [PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = 0
  · simp [harmonicTerm, hk]
  · rw [harmonicTerm, ite_eq_right hk, ite_eq_right hk, scalarMatrix_pow,
      Matrix.trace_fin_one]
    exact PowerSeries.coeff_C_mul m (a ^ k) _

theorem constantCoeff_negLogOneSub (a : PowerSeries R) :
    (negLogOneSub a).constantCoeff = 0 :=
  constantCoeff_harmonic (scalarMatrix a)

omit [Algebra ℚ R] in
private theorem scalar_geometric_entry (a : PowerSeries R)
    (ha : a.constantCoeff = 0) :
    geometric (scalarMatrix a) 0 0 = FormalSeries.geometric a := by
  have h := geometric_mul_one_sub (scalarMatrix a) (fun _ _ => ha)
  have h₁ := congrArg (fun A : Matrix (Fin 1) (Fin 1) (PowerSeries R) => A 0 0) h
  have h₂ : geometric (scalarMatrix a) 0 0 * (1 - a) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_one, scalarMatrix] using h₁
  calc
    geometric (scalarMatrix a) 0 0 =
        geometric (scalarMatrix a) 0 0 * 1 := (mul_one _).symm
    _ = geometric (scalarMatrix a) 0 0 * ((1 - a) * FormalSeries.geometric a) := by
      rw [FormalSeries.one_sub_mul_geometric a ha]
    _ = FormalSeries.geometric a := by rw [← mul_assoc, h₂, one_mul]

/-- Scalar formal logarithmic derivative from the matrix theorem. -/
theorem derivative_negLogOneSub (a : PowerSeries R) (ha : a.constantCoeff = 0) :
    PowerSeries.derivative (negLogOneSub a) =
      FormalSeries.geometric a * PowerSeries.derivative a := by
  unfold negLogOneSub
  rw [derivative_harmonic (scalarMatrix a) (fun _ _ => ha),
    Matrix.trace_fin_one, Matrix.mul_apply, Fin.sum_univ_one,
    scalar_geometric_entry a ha]
  rfl

/-- Derivative and constant coefficient determine a formal series
over any rational algebra. The cancellation proof uses a specified
rational reciprocal rather than a field instance on R. -/
theorem eq_of_derivative_and_constant {f g : PowerSeries R}
    (hd : PowerSeries.derivative f = PowerSeries.derivative g)
    (hc : f.constantCoeff = g.constantCoeff) : f = g := by
  apply PowerSeries.ext
  intro m
  cases m with
  | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  | succ m =>
    have he := congrArg (PowerSeries.coeff m) hd
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at he
    let r : R := algebraMap ℚ R (((m + 1 : Nat) : ℚ)⁻¹)
    have hr : ((m + 1 : Nat) : R) * r = 1 := by
      have hq : (((m + 1 : Nat) : ℚ)) * (((m + 1 : Nat) : ℚ)⁻¹) = 1 :=
        mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m)
      have h := congrArg (algebraMap ℚ R) hq
      simpa only [r, map_mul, map_natCast, map_one] using h
    calc
      f.coeff (m + 1) = f.coeff (m + 1) * (((m + 1 : Nat) : R) * r) := by
        rw [hr, mul_one]
      _ = g.coeff (m + 1) * (((m + 1 : Nat) : R) * r) := by
        rw [← mul_assoc, ← mul_assoc]
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun x : R => x * r) he
      _ = g.coeff (m + 1) := by rw [hr, mul_one]

variable {n : Type u} [Fintype n] [DecidableEq n]

omit [Algebra ℚ R] in
/-- The determinant of I-A has constant coefficient one. -/
theorem constantCoeff_det_one_sub (A : Matrix n n (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0) :
    ((1 - A).det).constantCoeff = 1 := by
  have hm := (PowerSeries.constantCoeff (R := R)).map_det (1 - A)
  change ((1 - A).det).constantCoeff = _ at hm
  rw [hm]
  have h : (PowerSeries.constantCoeff (R := R)).mapMatrix (1 - A) = 1 := by
    apply Matrix.ext
    intro i j
    change PowerSeries.constantCoeff ((1 : Matrix n n (PowerSeries R)) i j - A i j) =
      (1 : Matrix n n R) i j
    rw [map_sub, hA, sub_zero]
    by_cases hij : i = j
    · simp [Matrix.one_apply, hij]
    · simp [hij]
  rw [h, Matrix.det_one]

/-- Factorized Jacobi gives the differential equation for the
determinant, without a division or a logarithm in the base ring. -/
theorem derivative_det_one_sub (A : Matrix n n (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0) :
    PowerSeries.derivative ((1 - A).det) =
      -((1 - A).det * PowerSeries.derivative (harmonic A)) := by
  have h : (1 - A) * (-(geometric A * A.map PowerSeries.derivative)) =
      (1 - A).map PowerSeries.derivative := by
    rw [mul_neg, ← mul_assoc, one_sub_mul_geometric A hA, one_mul]
    apply Matrix.ext
    intro i j
    change -PowerSeries.derivative (A i j) =
      PowerSeries.derivative ((1 : Matrix n n (PowerSeries R)) i j - A i j)
    rw [map_sub]
    have hz : PowerSeries.derivative ((1 : Matrix n n (PowerSeries R)) i j) = 0 := by
      by_cases hij : i = j
      · simp [Matrix.one_apply, hij]
      · simp [hij]
    rw [hz, zero_sub]
  rw [MatrixVariation.derivation_det_factored PowerSeries.derivative (1 - A)
    (-(geometric A * A.map PowerSeries.derivative)) h,
    Matrix.trace_neg, derivative_harmonic A hA, mul_neg]

/-- Formal trace-log identity, for every finite square matrix with
entrywise zero constant coefficient over a commutative rational
algebra. The right side is the ordinary coefficientwise -log(det(I-A)). -/
theorem harmonic_eq_negLogDet (A : Matrix n n (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0) :
    harmonic A = negLogOneSub (1 - (1 - A).det) := by
  let Q := (1 - A).det
  have hQ : Q.constantCoeff = 1 := constantCoeff_det_one_sub A hA
  have hzero : (1 - Q).constantCoeff = 0 := by rw [map_sub, map_one, hQ, sub_self]
  have hinv := FormalSeries.geometric_mul_one_sub (1 - Q) hzero
  rw [sub_sub_cancel] at hinv
  apply eq_of_derivative_and_constant
  · change PowerSeries.derivative (harmonic A) =
      PowerSeries.derivative (negLogOneSub (1 - Q))
    rw [derivative_negLogOneSub _ hzero, map_sub, PowerSeries.derivative_one, zero_sub]
    have hD : PowerSeries.derivative Q =
        -(Q * PowerSeries.derivative (harmonic A)) :=
      derivative_det_one_sub A hA
    rw [hD, neg_neg, ← mul_assoc, hinv, one_mul]
  · rw [constantCoeff_harmonic, constantCoeff_negLogOneSub]

section Field

variable {k : Type*} [Field k] [CharZero k]

/-- Jacobi's formula for `c = det(1 - B)⁻¹`: `c' = c tr((1 - B)⁻¹ B')`, for `B` without constant
term, over a field of characteristic zero. -/
theorem derivative_inv_det_one_sub {B : Matrix n n (PowerSeries k)}
    (hB : ∀ i j, (B i j).constantCoeff = 0) :
    d⁄dX ((1 - B).det)⁻¹ = ((1 - B).det)⁻¹ * (geometric B * B.map d⁄dX).trace := by
  have hD : constantCoeff (1 - B).det = 1 := constantCoeff_det_one_sub B hB
  have hcD : ((1 - B).det)⁻¹ * (1 - B).det = 1 :=
    MvPowerSeries.inv_mul_cancel _ (by change constantCoeff _ ≠ 0; rw [hD]; exact one_ne_zero)
  rw [derivative_inv', derivative_det_one_sub B hB, derivative_harmonic B hB]
  linear_combination ((1 - B).det)⁻¹ * (geometric B * B.map d⁄dX).trace * hcD

end Field

end MatrixSeries
end Contraction
