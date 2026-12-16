import TranscendentalSyntaxMathlib.Algebra.PowerSeries
import TranscendentalSyntaxMathlib.Lists.Families.Orbits

/-!
# The correspondence

The contraction paper at a38b294d, Section 6, Theorem 6.4 (correspondence): for every family
`P` and every set of symbols `A`, `H_A(S_P) = Ex_A(P)`; and Corollary 6.5 (presentation
invariance).

The proof follows the paper's outline. Lemma 6.6 with Proposition 5.2 writes `E_A[e^{S_P}]` as
the labelled sum of the closed solvable matchings (`Family.coeff_expectation_seriesExp`), and
Lemma 6.7 writes `Ex_A(P)` as the labelled sum of the connected ones
(`Labelled.coeff_weightedExecution`). Grouping by components gives
`E_A[e^{S_P}] = exp(Ex_A(P))` (`Family.expectation_seriesExp_programme`): here through the
labelled exponential formula (`TranscendentalSyntaxMathlib.Lists.Families.ExponentialFormula`, from Lemma 6.8(1)), where the
paper counts isomorphism classes with Lemma 6.8(2) and (3). Taking logarithms gives the theorem
(`Family.hide_programme`).
-/

namespace Contraction

open TranscendentalSyntax Configuration PowerSeries
open MonoidAlgebra (single)

universe u v

variable {k : Type*} {Symbol : Type u} {I : Type v} [Field k] [DecidableEq I]
  (P : Family k Symbol I) (A : Set Symbol)

namespace Family

theorem connectedSum_empty : P.connectedSum A ∅ = 0 := by
  classical
  rw [connectedSum]
  refine Finset.sum_eq_zero fun M hM => absurd (Finset.mem_filter.1 hM).2.1 ?_
  simp

variable [CharZero k]

/-- The weighted execution has no constant term: a connected interaction has an instance. -/
theorem constantCoeff_weightedExecution : constantCoeff (P.weightedExecution A) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Labelled.coeff_weightedExecution, labelledSum,
    Finset.sum_range_one, sequenceSum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
  have h : instancesOf σ = ∅ := by
    simp [instancesOf]
  rw [h, connectedSum_empty, smul_zero]

/-- **The exponential formula.** `E_A[e^{S_P}] = exp(Ex_A(P))`. -/
theorem expectation_seriesExp_programme :
    expectation k A (seriesExp P.programme) = seriesExp (P.weightedExecution A) := by
  refine eq_seriesExp_of_coeff (P.constantCoeff_weightedExecution A)
    (constantCoeff_expectation_seriesExp A P.constantCoeff_programme) fun d => ?_
  rw [P.coeff_expectation_seriesExp A, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k,
    P.degree_smul_labelledSum A]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Labelled.coeff_weightedExecution, P.coeff_expectation_seriesExp A, Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul, mul_assoc]

/-- **Theorem 6.4 (correspondence).** Hiding `A` in the programme of a family is its weighted
execution on `A`: `H_A(S_P) = Ex_A(P)`. -/
theorem hide_programme : hide k A P.programme = P.weightedExecution A := by
  rw [hide, P.expectation_seriesExp_programme A,
    seriesLog_seriesExp (P.constantCoeff_weightedExecution A)]

/-- **Corollary 6.5 (presentation invariance).** Two families that present the same programme
have the same weighted execution. -/
theorem weightedExecution_eq_of_programme_eq {I' : Type*} [DecidableEq I']
    (P' : Family k Symbol I') (h : P.programme = P'.programme) :
    P.weightedExecution A = P'.weightedExecution A := by
  rw [← P.hide_programme A, ← P'.hide_programme A, h]

end Family

end Contraction
