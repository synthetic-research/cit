import Contraction.Translation.CounterContexts
import Contraction.Matrix.BoundaryContext

/-!
# Actual weighted execution under indexed gluing

Build the existing contraction Family from finite independent-counter
rules. Glue by disjoint union of indices, using common rigid tags.
The resulting measurement is the augmentation of weightedExecution,
not a newly defined graph-counting semantics.
-/

namespace Contraction
namespace CyclicWord

open TranscendentalSyntax
universe u v w t
variable {ι : Type u} {κ : Type v} {X : Type w} {Symbol : Type t} {K : Type*}

/-- The canonical weighted source family for a finite indexed system. -/
def counterFamily [Finite ι]
    (p c nil : Symbol) (d : Nat) (tag : X → Symbol)
    (src dst : ι → X) (weight : ι → K) (degree : ι → Nat)
    (r : ι → Nat → UnaryCounter.Rule) (hd : ∀ i, 0 < degree i) :
    Family K Symbol ι where
  clause := TranscendentalSyntax.CyclicWord.programme p
    (CounterTuple.patterns c nil d (tag ∘ src) (tag ∘ dst) r)
  degree := degree
  weight := weight
  one_le_degree := hd
  finite_degree := fun _ => Set.toFinite _

/-- Glue two finite indexed systems without identifying equal patterns. -/
def gluedCounterFamily [Finite ι] [Finite κ]
    (p c nil : Symbol) (d : Nat) (tag : X → Symbol)
    (s₁ t₁ : ι → X) (w₁ : ι → K) (l₁ : ι → Nat)
    (s₂ t₂ : κ → X) (w₂ : κ → K) (l₂ : κ → Nat)
    (r₁ : ι → Nat → UnaryCounter.Rule) (r₂ : κ → Nat → UnaryCounter.Rule)
    (h₁ : ∀ i, 0 < l₁ i) (h₂ : ∀ i, 0 < l₂ i) :
    Family K Symbol (ι ⊕ κ) :=
  counterFamily p c nil d tag (Sum.elim s₁ s₂) (Sum.elim t₁ t₂)
    (Sum.elim w₁ w₂) (Sum.elim l₁ l₂) (Sum.elim r₁ r₂)
    (fun i => by cases i with
      | inl i => exact h₁ i
      | inr i => exact h₂ i)

/-- Actual augmented execution of the canonical family is the
certified arithmetic measurement of its indexed adjacency. -/
theorem counterFamily_measurement [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] [Field K] [CharZero K]
    (A : Set Symbol) (p c nil base : Symbol) (d : Nat)
    (tag : X → Symbol) (ht : Function.Injective tag)
    (src dst : ι → X) (weight : ι → K) (degree : ι → Nat)
    (r : ι → Nat → UnaryCounter.Rule) (hd : ∀ i, 0 < degree i) (hp : p ∈ A) :
    seriesAugmentation ((counterFamily p c nil d tag src dst weight degree r hd).weightedExecution A) =
      DegreeCharge.measurement (counterSeriesAdjacency src dst weight degree d r) := by
  exact augmented_eq_projected_harmonic
    (counterFamily p c nil d tag src dst weight degree r hd)
    A p c nil base d tag ht src dst r hp rfl hd

/-- Execution after indexed gluing is the arithmetic measurement of
the sum of the two full adjacencies on the common control space. -/
theorem gluedCounterFamily_measurement [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X] [Field K] [CharZero K]
    (A : Set Symbol) (p c nil base : Symbol) (d : Nat)
    (tag : X → Symbol) (ht : Function.Injective tag)
    (s₁ t₁ : ι → X) (w₁ : ι → K) (l₁ : ι → Nat)
    (s₂ t₂ : κ → X) (w₂ : κ → K) (l₂ : κ → Nat)
    (r₁ : ι → Nat → UnaryCounter.Rule) (r₂ : κ → Nat → UnaryCounter.Rule)
    (h₁ : ∀ i, 0 < l₁ i) (h₂ : ∀ i, 0 < l₂ i) (hp : p ∈ A) :
    seriesAugmentation ((gluedCounterFamily p c nil d tag
      s₁ t₁ w₁ l₁ s₂ t₂ w₂ l₂ r₁ r₂ h₁ h₂).weightedExecution A) =
      DegreeCharge.measurement (counterSeriesAdjacency s₁ t₁ w₁ l₁ d r₁ +
        counterSeriesAdjacency s₂ t₂ w₂ l₂ d r₂) := by
  unfold gluedCounterFamily
  rw [counterFamily_measurement A p c nil base d tag ht _ _ _ _ _ _ hp,
    counterSeriesAdjacency_sum]

end CyclicWord
end Contraction
