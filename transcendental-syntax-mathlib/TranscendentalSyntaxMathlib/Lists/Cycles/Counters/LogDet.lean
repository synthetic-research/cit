import TranscendentalSyntaxMathlib.Algebra.Matrix.DegreeCharge
import TranscendentalSyntaxMathlib.Algebra.Matrix.FormalLogDet
import TranscendentalSyntaxMathlib.Lists.Cycles.Counters.Grading

/-!
# Arithmetic realization of graded counter execution

The joint degree-charge traces are regrouped, summed into the harmonic
series, and projected onto zero charge. The scalar denominator is occurrence
count, not total degree. Charge extraction is only additive.
-/

namespace Contraction
namespace DegreeCharge

universe u v w
variable {K : Type u} {L : Type v} {X : Type w}
variable [Field K] [CharZero K] [AddCommMonoid L]
variable [Fintype X] [DecidableEq X]

/-- Extracting a charge coefficient commutes with division by a positive
natural scalar. The proof uses additive cancellation of the scalar, not
a multiplicative property of charge projection. -/
theorem coeff_projected_harmonicTerm
    (A : Matrix X X (AddMonoidAlgebra K (Nat × L))) (k m : Nat) (b : L) :
    (chargeProjection b (MatrixSeries.harmonicTerm (A.map regroup) k)).coeff m =
      (A ^ k).trace.coeff (m, b) / (k : K) := by
  by_cases hk : k = 0
  · simp [hk, MatrixSeries.harmonicTerm]
  have hr : MatrixSeries.reciprocal (R := AddMonoidAlgebra K L) k *
      (k : PowerSeries (AddMonoidAlgebra K L)) = 1 := by
    have hq : (k : ℚ)⁻¹ * (k : ℚ) = 1 :=
      inv_mul_cancel₀ (by exact_mod_cast hk)
    have h := congrArg
      (PowerSeries.C.comp (algebraMap ℚ (AddMonoidAlgebra K L))) hq
    simpa only [MatrixSeries.reciprocal, RingHom.comp_apply, map_mul,
      map_natCast, map_one] using h
  have hmul : k • MatrixSeries.harmonicTerm (A.map regroup) k =
      (A.map regroup ^ k).trace := by
    rw [MatrixSeries.harmonicTerm, ite_eq_right hk, nsmul_eq_mul,
      ← mul_assoc, mul_comm (k : PowerSeries (AddMonoidAlgebra K L)), hr, one_mul]
  let projection : PowerSeries (AddMonoidAlgebra K L) →+ K :=
    (PowerSeries.coeff m).toAddMonoidHom.comp (chargeProjection b)
  have he := congrArg projection hmul
  rw [map_nsmul] at he
  change k • (chargeProjection b (MatrixSeries.harmonicTerm (A.map regroup) k)).coeff m =
    (chargeProjection b (A.map regroup ^ k).trace).coeff m at he
  simp only [nsmul_eq_mul, coeff_chargeProjection, coeff_trace_regroup_pow] at he
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hk)).2
  rw [mul_comm, coeff_chargeProjection]
  exact he

/-- The harmonic coefficient is exactly the finite joint trace sum. -/
theorem coeff_projected_harmonic
    (A : Matrix X X (AddMonoidAlgebra K (Nat × L))) (m : Nat) (b : L) :
    (chargeProjection b (MatrixSeries.harmonic (A.map regroup))).coeff m =
      ∑ k ∈ Finset.range (m + 1), (A ^ k).trace.coeff (m, b) / (k : K) := by
  rw [coeff_chargeProjection, MatrixSeries.harmonic, FormalSeries.localSum,
    PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [← coeff_chargeProjection]
  exact coeff_projected_harmonicTerm A k m b

end DegreeCharge

namespace CyclicWord

open TranscendentalSyntax
universe u v
variable {ι : Type u} {Symbol : Type v} {X K : Type*}

/-- The polynomial-in-degree adjacency of the independent-counter
programme, retaining the entire Laurent charge algebra. -/
noncomputable def counterSeriesAdjacency [Fintype ι] [CommSemiring K]
    (src dst : ι → X) (weight : ι → K) (degree : ι → Nat) (d : Nat)
    (r : ι → Nat → UnaryCounter.Rule) :
    Matrix X X (PowerSeries (AddMonoidAlgebra K (Fin d → Int))) :=
  (Trace.chargeAdjacency src dst weight (gradedCounterCharge degree d r)).map
    DegreeCharge.regroup

open scoped Classical in
/-- Each indexed edge supplies one monomial, including parallel edges. -/
theorem counterSeriesAdjacency_apply [Fintype ι] [CommSemiring K]
    (src dst : ι → X) (weight : ι → K) (degree : ι → Nat) (d : Nat)
    (r : ι → Nat → UnaryCounter.Rule) (i j : X) :
    counterSeriesAdjacency src dst weight degree d r i j =
      ∑ e, if Trace.controlEdge src dst e i j then
        PowerSeries.monomial (degree e) (AddMonoidAlgebra.single
          (counterCharge d r e) (weight e)) else 0 := by
  classical
  change DegreeCharge.regroup (∑ e, if Trace.controlEdge src dst e i j then
    AddMonoidAlgebra.single (gradedCounterCharge degree d r e) (weight e) else 0) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : Trace.controlEdge src dst e i j
  · rw [ite_eq_left he, ite_eq_left he]
    exact DegreeCharge.regroup_single (degree e) (counterCharge d r e) (weight e)
  · rw [ite_eq_right he, ite_eq_right he, map_zero]

/-- Strictly positive source degrees give a matrix with zero constant
coefficient. No nilpotence assumption on the control graph is needed. -/
theorem constantCoeff_counterSeriesAdjacency [Fintype ι] [CommSemiring K]
    (src dst : ι → X) (weight : ι → K) (degree : ι → Nat) (d : Nat)
    (r : ι → Nat → UnaryCounter.Rule) (hd : ∀ e, 0 < degree e) (i j : X) :
    (counterSeriesAdjacency src dst weight degree d r i j).constantCoeff = 0 := by
  classical
  rw [counterSeriesAdjacency_apply, map_sum]
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : Trace.controlEdge src dst e i j
  · rw [ite_eq_left he, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_monomial, ite_eq_right (Nat.ne_of_lt (hd e))]
  · rw [ite_eq_right he, map_zero]

/-- Actual augmented weighted execution is the zero-charge projection
of the harmonic trace, not a ground-witness count. -/
theorem augmented_eq_projected_harmonic [Fintype X] [DecidableEq X] [Fintype ι]
    [DecidableEq ι] [Field K] [CharZero K]
    (P : Family K Symbol ι) (A : Set Symbol) (p c nil base : Symbol) (d : Nat)
    (tag : X → Symbol) (ht : Function.Injective tag) (src dst : ι → X)
    (r : ι → Nat → UnaryCounter.Rule) (hp : p ∈ A)
    (hP : P.clause = TranscendentalSyntax.CyclicWord.programme p
      (CounterTuple.patterns c nil d (tag ∘ src) (tag ∘ dst) r))
    (hd : ∀ i, 0 < P.degree i) :
    seriesAugmentation (P.weightedExecution A) =
      DegreeCharge.chargeProjection 0
        (MatrixSeries.harmonic (counterSeriesAdjacency src dst P.weight P.degree d r)) := by
  apply PowerSeries.ext
  intro m
  rw [coeff_augmented_gradedCounterTrace P A p c nil base d tag ht src dst r hp hP hd]
  exact (DegreeCharge.coeff_projected_harmonic
    (Trace.chargeAdjacency src dst P.weight (gradedCounterCharge P.degree d r)) m 0).symm

/-- Formal log-determinant form of the actual weighted execution in
the independent-counter fragment. The
negative logarithm is the formal series of FormalLogDet, with
zero constant coefficient, not an analytic branch. -/
theorem augmented_eq_projected_negLogDet [Fintype X] [DecidableEq X] [Fintype ι]
    [DecidableEq ι] [Field K] [CharZero K]
    (P : Family K Symbol ι) (A : Set Symbol) (p c nil base : Symbol) (d : Nat)
    (tag : X → Symbol) (ht : Function.Injective tag) (src dst : ι → X)
    (r : ι → Nat → UnaryCounter.Rule) (hp : p ∈ A)
    (hP : P.clause = TranscendentalSyntax.CyclicWord.programme p
      (CounterTuple.patterns c nil d (tag ∘ src) (tag ∘ dst) r))
    (hd : ∀ i, 0 < P.degree i) :
    seriesAugmentation (P.weightedExecution A) =
      DegreeCharge.chargeProjection 0
        (MatrixSeries.negLogOneSub
          (1 - (1 - counterSeriesAdjacency src dst P.weight P.degree d r).det)) := by
  rw [augmented_eq_projected_harmonic P A p c nil base d tag ht src dst r hp hP hd,
    MatrixSeries.harmonic_eq_negLogDet _
      (constantCoeff_counterSeriesAdjacency src dst P.weight P.degree d r hd)]

end CyclicWord
end Contraction
