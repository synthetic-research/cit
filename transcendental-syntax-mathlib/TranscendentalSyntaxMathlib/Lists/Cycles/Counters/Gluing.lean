import TranscendentalSyntaxMathlib.Lists.Cycles.Counters.Contexts
import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.Context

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
arithmetic measurement of its indexed adjacency. -/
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

/-- Embedding boundary-only rules into a larger control space
changes only the boundary-to-boundary block. -/
theorem counterSeriesAdjacency_inl {B H : Type*} [Fintype κ] [CommSemiring K]
    (src dst : κ → B) (weight : κ → K) (degree : κ → Nat)
    (d : Nat) (r : κ → Nat → UnaryCounter.Rule) :
    counterSeriesAdjacency ((Sum.inl : B → B ⊕ H) ∘ src) (Sum.inl ∘ dst)
      weight degree d r =
      Matrix.fromBlocks (counterSeriesAdjacency src dst weight degree d r) 0 0 0 := by
  classical
  apply Matrix.ext
  intro i j
  cases i <;> cases j
  case inl.inl x y =>
    change counterSeriesAdjacency ((Sum.inl : B → B ⊕ H) ∘ src)
      (Sum.inl ∘ dst) weight degree d r (Sum.inl x) (Sum.inl y) =
      counterSeriesAdjacency src dst weight degree d r x y
    rw [counterSeriesAdjacency_apply, counterSeriesAdjacency_apply]
    apply Finset.sum_congr rfl
    intro e _
    have heq : Trace.controlEdge ((Sum.inl : B → B ⊕ H) ∘ src)
        (Sum.inl ∘ dst) e (Sum.inl x) (Sum.inl y) ↔
        Trace.controlEdge src dst e x y := by
      simp [Trace.controlEdge]
    by_cases he : Trace.controlEdge src dst e x y
    · rw [ite_eq_left (heq.mpr he), ite_eq_left he]
    · rw [ite_eq_right (fun h => he (heq.mp h)), ite_eq_right he]
  all_goals simp [counterSeriesAdjacency_apply, Trace.controlEdge, Function.comp_def]

/-- Actual weighted execution after gluing a boundary-only indexed
context decomposes into the hidden scalar and the effective boundary
measurement. The block decomposition is an equality of the original
source adjacency, not an independently chosen representation. -/
theorem gluedCounterFamily_boundary_measurement
    {B H : Type*} [Fintype B] [DecidableEq B] [Fintype H] [DecidableEq H]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Field K] [CharZero K]
    (S : Set Symbol) (p c nil base : Symbol) (d : Nat)
    (tag : B ⊕ H → Symbol) (ht : Function.Injective tag)
    (s₁ t₁ : ι → B ⊕ H) (w₁ : ι → K) (l₁ : ι → Nat)
    (s₂ t₂ : κ → B) (w₂ : κ → K) (l₂ : κ → Nat)
    (r₁ : ι → Nat → UnaryCounter.Rule) (r₂ : κ → Nat → UnaryCounter.Rule)
    (h₁ : ∀ i, 0 < l₁ i) (h₂ : ∀ i, 0 < l₂ i) (hp : p ∈ S)
    (A : Matrix B B (PowerSeries (AddMonoidAlgebra K (Fin d → Int))))
    (U : Matrix B H (PowerSeries (AddMonoidAlgebra K (Fin d → Int))))
    (V : Matrix H B (PowerSeries (AddMonoidAlgebra K (Fin d → Int))))
    (D : Matrix H H (PowerSeries (AddMonoidAlgebra K (Fin d → Int))))
    (hM : counterSeriesAdjacency s₁ t₁ w₁ l₁ d r₁ = Matrix.fromBlocks A U V D) :
    seriesAugmentation ((gluedCounterFamily p c nil d tag
      s₁ t₁ w₁ l₁ (Sum.inl ∘ s₂) (Sum.inl ∘ t₂) w₂ l₂ r₁ r₂ h₁ h₂).weightedExecution S) =
      DegreeCharge.measurement D +
        DegreeCharge.measurement (MatrixSeries.effectiveBoundary A U V D +
          counterSeriesAdjacency s₂ t₂ w₂ l₂ d r₂) := by
  have hz := constantCoeff_counterSeriesAdjacency s₁ t₁ w₁ l₁ d r₁ h₁
  rw [hM] at hz
  have hA : ∀ i j, (A i j).constantCoeff = 0 :=
    fun i j => hz (Sum.inl i) (Sum.inl j)
  have hU : ∀ i j, (U i j).constantCoeff = 0 :=
    fun i j => hz (Sum.inl i) (Sum.inr j)
  have hV : ∀ i j, (V i j).constantCoeff = 0 :=
    fun i j => hz (Sum.inr i) (Sum.inl j)
  have hD : ∀ i j, (D i j).constantCoeff = 0 :=
    fun i j => hz (Sum.inr i) (Sum.inr j)
  rw [gluedCounterFamily_measurement S p c nil base d tag ht
    s₁ t₁ w₁ l₁ _ _ w₂ l₂ r₁ r₂ h₁ h₂ hp, hM,
    counterSeriesAdjacency_inl, Matrix.fromBlocks_add]
  simp only [add_zero]
  exact DegreeCharge.measurement_add_context A _ U V D hA
    (constantCoeff_counterSeriesAdjacency s₂ t₂ w₂ l₂ d r₂ h₂) hU hV hD

end CyclicWord
end Contraction
