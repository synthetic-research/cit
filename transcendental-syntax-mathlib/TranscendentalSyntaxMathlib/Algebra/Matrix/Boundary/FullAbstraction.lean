import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.Context
import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.EdgeProbe
import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.ChargeProbe

/-!
# Matrix-level contextual full abstraction

An effective boundary and its hidden scalar are determined by the
empty observation and all unit-weight, degree-one edge observations.
Source-level realizability of these contexts is a separate theorem.
-/

namespace Contraction
namespace DegreeCharge

universe u v w
variable {K : Type u} {L : Type v} {B : Type w}
variable [Field K] [CharZero K] [AddCommGroup L]
variable [Fintype B] [DecidableEq B]

open MatrixSeries

/-- The increment of a closed measurement under a single probe. -/
theorem measurement_add_edgeProbe
    (E : Matrix B B (PowerSeries (AddMonoidAlgebra K L)))
    (hE : ∀ i j, (E i j).constantCoeff = 0) (j i : B) (b : L) :
    measurement (E + edgeProbe j i (probeScalar b)) =
      measurement E + chargeProjection 0
        (negLogOneSub (probeScalar b * geometric E i j)) := by
  unfold measurement
  rw [harmonic_add_edgeProbe E hE j i _ (constantCoeff_probeScalar b), map_add]

omit [CharZero K] in
/-- The particular geometric response determines the adjacency,
by uniqueness of the inverse on both sides. -/
theorem eq_of_geometric_eq
    (E F : Matrix B B (PowerSeries (AddMonoidAlgebra K L)))
    (hE : ∀ i j, (E i j).constantCoeff = 0)
    (hF : ∀ i j, (F i j).constantCoeff = 0)
    (h : geometric E = geometric F) : E = F := by
  have he : 1 - E = 1 - F := by
    calc
      1 - E = (1 - E) * (geometric F * (1 - F)) := by
        rw [geometric_mul_one_sub F hF, mul_one]
      _ = 1 - F := by
        rw [← h, ← mul_assoc, one_sub_mul_geometric E hE, one_mul]
  have hh := congrArg
    (fun X : Matrix B B (PowerSeries (AddMonoidAlgebra K L)) => 1 - X) he
  simpa only [sub_sub_cancel] using hh

/-- Complete observations of an abstract boundary pair consist of
the empty closure and the degree-one unit-weight closing edges.
The hidden scalar need not have any additional positivity property. -/
theorem boundary_pair_eq_iff_probes
    (E F : Matrix B B (PowerSeries (AddMonoidAlgebra K L)))
    (s t : PowerSeries K)
    (hE : ∀ i j, (E i j).constantCoeff = 0)
    (hF : ∀ i j, (F i j).constantCoeff = 0) :
    (E = F ∧ s = t) ↔
      (s + measurement E = t + measurement F) ∧
      (∀ j i : B, ∀ b : L,
        s + measurement (E + edgeProbe j i (probeScalar b)) =
          t + measurement (F + edgeProbe j i (probeScalar b))) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ _ _ => rfl⟩
  · rintro ⟨hbase, hp⟩
    have hG : geometric E = geometric F := by
      apply Matrix.ext
      intro i j
      apply eq_of_projected_log_probes
      intro b
      have hh := hp j i b
      rw [measurement_add_edgeProbe E hE j i b,
        measurement_add_edgeProbe F hF j i b,
        ← add_assoc, ← add_assoc, hbase] at hh
      exact add_left_cancel hh
    have he := eq_of_geometric_eq E F hE hF hG
    rw [he] at hbase
    exact ⟨he, add_right_cancel hbase⟩

/-- Equivalence under all positive-order boundary matrices is
equivalent to equality of boundary pairs. Single-edge probes
suffice for the nontrivial direction. -/
theorem boundary_pair_eq_iff_contexts
    (E F : Matrix B B (PowerSeries (AddMonoidAlgebra K L)))
    (s t : PowerSeries K)
    (hE : ∀ i j, (E i j).constantCoeff = 0)
    (hF : ∀ i j, (F i j).constantCoeff = 0) :
    (E = F ∧ s = t) ↔
      ∀ N : Matrix B B (PowerSeries (AddMonoidAlgebra K L)),
        (∀ i j, (N i j).constantCoeff = 0) →
          s + measurement (E + N) = t + measurement (F + N) := by
  constructor
  · rintro ⟨rfl, rfl⟩ N _
    rfl
  · intro h
    apply (boundary_pair_eq_iff_probes E F s t hE hF).mpr
    constructor
    · have hh := h 0 (fun _ _ => map_zero _)
      simpa only [add_zero] using hh
    · intro j i b
      apply h
      intro x y
      unfold edgeProbe
      split
      · exact constantCoeff_probeScalar b
      · exact map_zero _

end DegreeCharge
end Contraction
