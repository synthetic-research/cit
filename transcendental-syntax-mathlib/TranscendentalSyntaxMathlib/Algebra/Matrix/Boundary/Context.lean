import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.Harmonic
import TranscendentalSyntaxMathlib.Algebra.Matrix.DegreeCharge

/-!
# Closing contexts on a common boundary

The boundary matrix is retained in the entire charge algebra.
Only the hidden scalar is projected. These are matrix-level
closing contexts; source-level gluing is a separate adequacy result.
-/

namespace Contraction
namespace DegreeCharge

universe u v w
variable {K : Type u} {L : Type v} {B : Type w}
variable [Field K] [CharZero K] [AddCommMonoid L]
variable [Fintype B] [DecidableEq B]

open MatrixSeries

/-- The closed measurement of a matrix with charge-valued entries. -/
noncomputable def measurement {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X (PowerSeries (AddMonoidAlgebra K L))) : PowerSeries K :=
  chargeProjection 0 (harmonic M)

omit [CharZero K] [Fintype B] [DecidableEq B] in
/-- A boundary context changes only the direct boundary block. -/
theorem effectiveBoundary_add_context {H : Type*} [Fintype H] [DecidableEq H]
    (A N : Matrix B B (PowerSeries (AddMonoidAlgebra K L)))
    (U : Matrix B H (PowerSeries (AddMonoidAlgebra K L)))
    (V : Matrix H B (PowerSeries (AddMonoidAlgebra K L)))
    (D : Matrix H H (PowerSeries (AddMonoidAlgebra K L))) :
    effectiveBoundary (A + N) U V D = effectiveBoundary A U V D + N := by
  unfold effectiveBoundary
  abel

/-- The measurement of a programme closed by an arbitrary positive
order boundary matrix is the hidden measurement plus the measurement
of the effective boundary with that context. -/
theorem measurement_add_context {H : Type*} [Fintype H] [DecidableEq H]
    (A N : Matrix B B (PowerSeries (AddMonoidAlgebra K L)))
    (U : Matrix B H (PowerSeries (AddMonoidAlgebra K L)))
    (V : Matrix H B (PowerSeries (AddMonoidAlgebra K L)))
    (D : Matrix H H (PowerSeries (AddMonoidAlgebra K L)))
    (hA : ∀ i j, (A i j).constantCoeff = 0)
    (hN : ∀ i j, (N i j).constantCoeff = 0)
    (hU : ∀ i j, (U i j).constantCoeff = 0)
    (hV : ∀ i j, (V i j).constantCoeff = 0)
    (hD : ∀ i j, (D i j).constantCoeff = 0) :
    measurement (Matrix.fromBlocks (A + N) U V D) =
      measurement D + measurement (effectiveBoundary A U V D + N) := by
  have hAN : ∀ i j, ((A + N) i j).constantCoeff = 0 := by
    intro i j
    change PowerSeries.constantCoeff (A i j + N i j) = 0
    rw [map_add, hA, hN, add_zero]
  unfold measurement
  rw [harmonic_fromBlocks (A + N) U V D hAN hU hV hD, map_add,
    effectiveBoundary_add_context]

/-- Equal effective boundary dynamics and hidden measurements imply
equal closing measurements, even with different hidden index types. -/
theorem measurement_context_congr
    {H₁ H₂ : Type*} [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    (A₁ A₂ N : Matrix B B (PowerSeries (AddMonoidAlgebra K L)))
    (U₁ : Matrix B H₁ (PowerSeries (AddMonoidAlgebra K L)))
    (V₁ : Matrix H₁ B (PowerSeries (AddMonoidAlgebra K L)))
    (D₁ : Matrix H₁ H₁ (PowerSeries (AddMonoidAlgebra K L)))
    (U₂ : Matrix B H₂ (PowerSeries (AddMonoidAlgebra K L)))
    (V₂ : Matrix H₂ B (PowerSeries (AddMonoidAlgebra K L)))
    (D₂ : Matrix H₂ H₂ (PowerSeries (AddMonoidAlgebra K L)))
    (hA₁ : ∀ i j, (A₁ i j).constantCoeff = 0)
    (hA₂ : ∀ i j, (A₂ i j).constantCoeff = 0)
    (hN : ∀ i j, (N i j).constantCoeff = 0)
    (hU₁ : ∀ i j, (U₁ i j).constantCoeff = 0)
    (hV₁ : ∀ i j, (V₁ i j).constantCoeff = 0)
    (hD₁ : ∀ i j, (D₁ i j).constantCoeff = 0)
    (hU₂ : ∀ i j, (U₂ i j).constantCoeff = 0)
    (hV₂ : ∀ i j, (V₂ i j).constantCoeff = 0)
    (hD₂ : ∀ i j, (D₂ i j).constantCoeff = 0)
    (hE : effectiveBoundary A₁ U₁ V₁ D₁ = effectiveBoundary A₂ U₂ V₂ D₂)
    (hh : measurement D₁ = measurement D₂) :
    measurement (Matrix.fromBlocks (A₁ + N) U₁ V₁ D₁) =
      measurement (Matrix.fromBlocks (A₂ + N) U₂ V₂ D₂) := by
  rw [measurement_add_context A₁ N U₁ V₁ D₁ hA₁ hN hU₁ hV₁ hD₁,
    measurement_add_context A₂ N U₂ V₂ D₂ hA₂ hN hU₂ hV₂ hD₂, hE, hh]

end DegreeCharge
end Contraction
