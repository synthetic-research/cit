import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.FullAbstraction

/-!
# Full abstraction of concrete block matrices

Apply the abstract boundary-pair result to actual block matrices,
allowing different hidden state spaces.
-/

namespace Contraction
namespace DegreeCharge

universe u v w
variable {K : Type u} {L : Type v} {B : Type w}
variable [Field K] [CharZero K] [AddCommGroup L]
variable [Fintype B] [DecidableEq B]

open MatrixSeries

/-- Two concrete open block systems have equal boundary semantics
exactly when all positive-order boundary contexts give equal
closed measurements. -/
theorem block_contexts_iff_boundary
    {H₁ H₂ : Type*} [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    (A₁ A₂ : Matrix B B (PowerSeries (AddMonoidAlgebra K L)))
    (U₁ : Matrix B H₁ (PowerSeries (AddMonoidAlgebra K L)))
    (V₁ : Matrix H₁ B (PowerSeries (AddMonoidAlgebra K L)))
    (D₁ : Matrix H₁ H₁ (PowerSeries (AddMonoidAlgebra K L)))
    (U₂ : Matrix B H₂ (PowerSeries (AddMonoidAlgebra K L)))
    (V₂ : Matrix H₂ B (PowerSeries (AddMonoidAlgebra K L)))
    (D₂ : Matrix H₂ H₂ (PowerSeries (AddMonoidAlgebra K L)))
    (hA₁ : ∀ i j, (A₁ i j).constantCoeff = 0)
    (hA₂ : ∀ i j, (A₂ i j).constantCoeff = 0)
    (hU₁ : ∀ i j, (U₁ i j).constantCoeff = 0)
    (hV₁ : ∀ i j, (V₁ i j).constantCoeff = 0)
    (hD₁ : ∀ i j, (D₁ i j).constantCoeff = 0)
    (hU₂ : ∀ i j, (U₂ i j).constantCoeff = 0)
    (hV₂ : ∀ i j, (V₂ i j).constantCoeff = 0)
    (hD₂ : ∀ i j, (D₂ i j).constantCoeff = 0) :
    (effectiveBoundary A₁ U₁ V₁ D₁ = effectiveBoundary A₂ U₂ V₂ D₂ ∧
      measurement D₁ = measurement D₂) ↔
      ∀ N : Matrix B B (PowerSeries (AddMonoidAlgebra K L)),
        (∀ i j, (N i j).constantCoeff = 0) →
        measurement (Matrix.fromBlocks (A₁ + N) U₁ V₁ D₁) =
          measurement (Matrix.fromBlocks (A₂ + N) U₂ V₂ D₂) := by
  rw [boundary_pair_eq_iff_contexts _ _ _ _
    (constantCoeff_effectiveBoundary A₁ U₁ V₁ D₁ hA₁ hU₁)
    (constantCoeff_effectiveBoundary A₂ U₂ V₂ D₂ hA₂ hU₂)]
  constructor
  · intro h N hN
    rw [measurement_add_context A₁ N U₁ V₁ D₁ hA₁ hN hU₁ hV₁ hD₁,
      measurement_add_context A₂ N U₂ V₂ D₂ hA₂ hN hU₂ hV₂ hD₂]
    exact h N hN
  · intro h N hN
    have hh := h N hN
    rw [measurement_add_context A₁ N U₁ V₁ D₁ hA₁ hN hU₁ hV₁ hD₁,
      measurement_add_context A₂ N U₂ V₂ D₂ hA₂ hN hU₂ hV₂ hD₂] at hh
    exact hh

end DegreeCharge
end Contraction
