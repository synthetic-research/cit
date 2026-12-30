import TranscendentalSyntaxMathlib.Algebra.Matrix.SeriesGeometric
import TranscendentalSyntaxMathlib.Algebra.Matrix.TraceDerivative
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Algebra.Rat

/-!
# Formal harmonic traces

Differentiate using finite coefficient cutoffs. Rational scalars are
embedded as constants; the coefficient ring itself need not be a field.
-/

namespace Contraction
namespace MatrixSeries

universe u v
variable {n : Type u} {R : Type v} [Fintype n] [DecidableEq n]
variable [CommRing R] [Algebra ℚ R]

open PowerSeries

/-- The constant coefficient representing the reciprocal of a
positive natural number in a commutative rational algebra. -/
noncomputable def reciprocal (k : Nat) : PowerSeries R :=
  PowerSeries.C (algebraMap ℚ R ((k : ℚ)⁻¹))

private theorem reciprocal_mul_natCast (k : Nat) (hk : k ≠ 0) :
    reciprocal (R := R) k * (k : PowerSeries R) = 1 := by
  unfold reciprocal
  have hq : (k : ℚ)⁻¹ * (k : ℚ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast hk)
  have h := congrArg (PowerSeries.C.comp (algebraMap ℚ R)) hq
  simpa only [RingHom.comp_apply, map_mul, map_natCast, map_one] using h

/-- The zeroth term is zero, not the trace of the identity. -/
noncomputable def harmonicTerm (A : Matrix n n (PowerSeries R)) (k : Nat) :
    PowerSeries R :=
  if k = 0 then 0 else reciprocal k * (A ^ k).trace

/-- The coefficientwise finite harmonic trace. -/
noncomputable def harmonic (A : Matrix n n (PowerSeries R)) : PowerSeries R :=
  FormalSeries.localSum (harmonicTerm A)

theorem coeff_harmonicTerm_eq_zero_of_lt (A : Matrix n n (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0)
    (k m : Nat) (hm : m < k) :
    (harmonicTerm A k).coeff m = 0 := by
  have hk : k ≠ 0 := by omega
  unfold harmonicTerm reciprocal
  rw [ite_eq_right hk, PowerSeries.coeff_C_mul]
  suffices h : (A ^ k).trace.coeff m = 0 by rw [h, mul_zero]
  change (∑ i, (A ^ k) i i).coeff m = 0
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i _ => coeff_pow_eq_zero_of_lt A hA k m hm i i)

theorem constantCoeff_harmonic (A : Matrix n n (PowerSeries R)) :
    (harmonic A).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [harmonic, FormalSeries.localSum, harmonicTerm]

/-- A positive summand differentiates to the unweighted trace of the
preceding power times the entrywise derivative. -/
theorem derivative_harmonicTerm_succ (A : Matrix n n (PowerSeries R)) (k : Nat) :
    PowerSeries.derivative (harmonicTerm A (k + 1)) =
      (A ^ k * A.map PowerSeries.derivative).trace := by
  unfold harmonicTerm
  rw [ite_eq_right (Nat.succ_ne_zero k), Derivation.leibniz,
    MatrixVariation.derivation_trace_pow_succ]
  have hc : PowerSeries.derivative (reciprocal (R := R) (k + 1)) = 0 := by
    unfold reciprocal
    exact PowerSeries.derivative_C
  rw [hc, smul_zero, add_zero, smul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  rw [reciprocal_mul_natCast (k + 1) (Nat.succ_ne_zero k), one_mul]

/-- A purely formal derivative identity. At degree m, replace the
harmonic series by its finite sum through m+1, differentiate term by
term, and use the degree-m geometric trace truncation. -/
theorem derivative_harmonic (A : Matrix n n (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0) :
    PowerSeries.derivative (harmonic A) =
      (geometric A * A.map PowerSeries.derivative).trace := by
  apply PowerSeries.ext
  intro m
  have hc : (PowerSeries.derivative (harmonic A)).coeff m =
      (PowerSeries.derivative
        (∑ k ∈ Finset.range (m + 2), harmonicTerm A k)).coeff m := by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    unfold harmonic
    rw [FormalSeries.coeff_localSum_eq_partial (harmonicTerm A)
      (coeff_harmonicTerm_eq_zero_of_lt A hA) (m + 1) (m + 1) le_rfl]
  rw [hc, coeff_trace_geometric_mul_eq_partial A (A.map PowerSeries.derivative)
    hA m m le_rfl]
  have hsum :
      PowerSeries.derivative (∑ k ∈ Finset.range (m + 2), harmonicTerm A k) =
      ((∑ k ∈ Finset.range (m + 1), A ^ k) * A.map PowerSeries.derivative).trace := by
    rw [map_sum, Finset.sum_range_succ']
    have hzero : PowerSeries.derivative (harmonicTerm A 0) = 0 := by
      simp [harmonicTerm]
    rw [hzero, add_zero, Finset.sum_mul, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact derivative_harmonicTerm_succ A k
  rw [hsum]

omit [Algebra ℚ R] in
/-- The derivative of the geometric inverse: `((1 - B)⁻¹)' = (1 - B)⁻¹ B' (1 - B)⁻¹`, for `B`
without constant term. -/
theorem map_derivative_geometric {B : Matrix n n (PowerSeries R)}
    (hB : ∀ i j, (B i j).constantCoeff = 0) :
    (geometric B).map d⁄dX = geometric B * B.map d⁄dX * geometric B := by
  have h1 := one_sub_mul_geometric B hB
  have h2 := geometric_mul_one_sub B hB
  have hdsub : (1 - B).map d⁄dX = -(B.map d⁄dX) := by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrFun
      (MatrixVariation.map_derivation_one (n := n) (R := R) (S := PowerSeries R) d⁄dX) i) j
    rw [Matrix.map_apply, Matrix.zero_apply] at h
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub, h, zero_sub, Matrix.neg_apply,
      Matrix.map_apply]
  have h := congrArg (fun Y => Y.map d⁄dX) h2
  rw [MatrixVariation.map_derivation_mul, hdsub, MatrixVariation.map_derivation_one,
    Matrix.mul_neg, neg_add_eq_zero] at h
  calc (geometric B).map d⁄dX
      = (geometric B).map d⁄dX * ((1 - B) * geometric B) := by rw [h1, Matrix.mul_one]
    _ = geometric B * B.map d⁄dX * geometric B := by rw [← Matrix.mul_assoc, ← h]

omit [Algebra ℚ R] in
/-- `(Ω N)' = (1 + Ω N P) Ω' N` for `N = (1 - P Ω)⁻¹`, a constant `P` and `P Ω` without constant
term. -/
theorem map_derivative_mul_geometric {P Ω : Matrix n n (PowerSeries R)}
    (hP : P.map d⁄dX = 0) (hB : ∀ i j, ((P * Ω) i j).constantCoeff = 0) :
    (Ω * geometric (P * Ω)).map d⁄dX =
      (1 + Ω * geometric (P * Ω) * P) * Ω.map d⁄dX * geometric (P * Ω) := by
  have hdB : (P * Ω).map d⁄dX = P * Ω.map d⁄dX := by
    rw [MatrixVariation.map_derivation_mul, hP, Matrix.zero_mul, add_zero]
  rw [MatrixVariation.map_derivation_mul, map_derivative_geometric hB, hdB]
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  exact add_comm _ _

end MatrixSeries
end Contraction
