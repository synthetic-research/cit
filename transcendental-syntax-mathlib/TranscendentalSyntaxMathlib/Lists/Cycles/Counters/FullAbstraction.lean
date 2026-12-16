import TranscendentalSyntaxMathlib.Lists.Cycles.Counters.Gluing
import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.FullAbstraction

/-!
# Contextual full abstraction of finite independent-counter sources

The observation is actual augmented weighted execution after indexed
gluing. A context uses only the named boundary states. No statement
about arbitrary compositions is made here.
-/

namespace Contraction
namespace CyclicWord

open TranscendentalSyntax

/-- Bundle the original indexed counter data, not a quotient of rules. -/
structure CounterRules (K X : Type*) (d : Nat) (I : Type*) where
  src : I → X
  dst : I → X
  weight : I → K
  degree : I → Nat
  rule : I → Nat → UnaryCounter.Rule
  positive : ∀ i, 0 < degree i

namespace CounterRules

variable {K B H I J Symbol : Type*} {d : Nat}

noncomputable def adjacency [CommSemiring K] [Fintype I]
    (P : CounterRules K B d I) :
    Matrix B B (PowerSeries (AddMonoidAlgebra K (Fin d → Int))) :=
  counterSeriesAdjacency P.src P.dst P.weight P.degree d P.rule

theorem adjacency_zero_constant [CommSemiring K] [Fintype I]
    (P : CounterRules K B d I) (i j : B) :
    (P.adjacency i j).constantCoeff = 0 :=
  constantCoeff_counterSeriesAdjacency P.src P.dst P.weight P.degree d P.rule P.positive i j

def empty : CounterRules K B d Empty where
  src := fun e => nomatch e
  dst := fun e => nomatch e
  weight := fun e => nomatch e
  degree := fun e => nomatch e
  rule := fun e => nomatch e
  positive := fun e => nomatch e

theorem adjacency_empty [CommSemiring K] :
    (empty : CounterRules K B d Empty).adjacency = 0 := by
  classical
  apply Matrix.ext
  intro i j
  simp [adjacency, counterSeriesAdjacency_apply]

def probe [One K] (j i : B) (b : Fin d → Int) : CounterRules K B d Unit where
  src := fun _ => j
  dst := fun _ => i
  weight := fun _ => 1
  degree := fun _ => 1
  rule := rulesOfCharge d (-b)
  positive := fun _ => Nat.zero_lt_succ 0

theorem adjacency_probe [Field K] [DecidableEq B] (j i : B) (b : Fin d → Int) :
    (probe (K := K) j i b).adjacency =
      MatrixSeries.edgeProbe j i (DegreeCharge.probeScalar b) :=
  counterSeriesAdjacency_probe d b j i

variable [Field K] [CharZero K] [Fintype I] [Fintype H] [DecidableEq H]
variable [Fintype B] [DecidableEq B]

/-- Effective boundary of the original adjacency, split by Sum.inl
and Sum.inr. -/
noncomputable def effective (P : CounterRules K (B ⊕ H) d I) :=
  MatrixSeries.effectiveBoundary P.adjacency.toBlocks₁₁ P.adjacency.toBlocks₁₂
    P.adjacency.toBlocks₂₁ P.adjacency.toBlocks₂₂

/-- Projected hidden harmonic measurement. -/
noncomputable def hidden (P : CounterRules K (B ⊕ H) d I) : PowerSeries K :=
  DegreeCharge.measurement P.adjacency.toBlocks₂₂

omit [CharZero K] [Fintype B] [DecidableEq B] in
theorem effective_zero_constant (P : CounterRules K (B ⊕ H) d I) (i j : B) :
    (P.effective i j).constantCoeff = 0 :=
  MatrixSeries.constantCoeff_effectiveBoundary _ _ _ _
    (fun x y => P.adjacency_zero_constant (Sum.inl x) (Sum.inl y))
    (fun x y => P.adjacency_zero_constant (Sum.inl x) (Sum.inr y)) i j

variable [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Actual augmented weighted execution of the glued indexed family.
The same abstract context is interpreted using the given rigid tags. -/
noncomputable def observe (P : CounterRules K (B ⊕ H) d I)
    (C : CounterRules K B d J) (S : Set Symbol) (p c nil : Symbol)
    (tag : B ⊕ H → Symbol) : PowerSeries K :=
  seriesAugmentation ((gluedCounterFamily p c nil d tag
    P.src P.dst P.weight P.degree (Sum.inl ∘ C.src) (Sum.inl ∘ C.dst)
    C.weight C.degree P.rule C.rule P.positive C.positive).weightedExecution S)

theorem observe_eq (P : CounterRules K (B ⊕ H) d I)
    (C : CounterRules K B d J) (S : Set Symbol) (p c nil base : Symbol)
    (tag : B ⊕ H → Symbol) (ht : Function.Injective tag) (hp : p ∈ S) :
    P.observe C S p c nil tag =
      P.hidden + DegreeCharge.measurement (P.effective + C.adjacency) := by
  exact gluedCounterFamily_boundary_measurement S p c nil base d tag ht
    P.src P.dst P.weight P.degree C.src C.dst C.weight C.degree P.rule C.rule
    P.positive C.positive hp _ _ _ _ (Matrix.fromBlocks_toBlocks P.adjacency).symm

end CounterRules

/-- Full abstraction for finite boundary-only independent-counter
contexts. The hidden types and original rule types may differ. The
empty and singleton contexts have index types in Type 0, so testing
all finite Type 0 contexts already suffices. -/
theorem source_boundary_eq_iff_contexts
    {K B H₁ H₂ I₁ I₂ Symbol : Type*} {d : Nat}
    [Field K] [CharZero K] [Fintype B]
    [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (P : CounterRules K (B ⊕ H₁) d I₁)
    (Q : CounterRules K (B ⊕ H₂) d I₂)
    (S : Set Symbol) (p c nil base : Symbol) (hp : p ∈ S)
    (tagP : B ⊕ H₁ → Symbol) (tagQ : B ⊕ H₂ → Symbol)
    (htP : Function.Injective tagP) (htQ : Function.Injective tagQ) :
    (P.effective = Q.effective ∧ P.hidden = Q.hidden) ↔
      ∀ (J : Type) [Fintype J] [DecidableEq J] (C : CounterRules K B d J),
        P.observe C S p c nil tagP = Q.observe C S p c nil tagQ := by
  classical
  constructor
  · rintro ⟨he, hh⟩ J _ _ C
    rw [P.observe_eq C S p c nil base tagP htP hp,
      Q.observe_eq C S p c nil base tagQ htQ hp, he, hh]
  · intro h
    apply (DegreeCharge.boundary_pair_eq_iff_probes P.effective Q.effective
      P.hidden Q.hidden P.effective_zero_constant Q.effective_zero_constant).mpr
    constructor
    · let C : CounterRules K B d Empty := CounterRules.empty
      have he := h Empty C
      rw [P.observe_eq C S p c nil base tagP htP hp,
        Q.observe_eq C S p c nil base tagQ htQ hp] at he
      simpa only [C, CounterRules.adjacency_empty, add_zero] using he
    · intro j i b
      let C : CounterRules K B d Unit := CounterRules.probe j i b
      have he := h Unit C
      rw [P.observe_eq C S p c nil base tagP htP hp,
        Q.observe_eq C S p c nil base tagQ htQ hp] at he
      simpa only [C, CounterRules.adjacency_probe] using he

end CyclicWord
end Contraction
