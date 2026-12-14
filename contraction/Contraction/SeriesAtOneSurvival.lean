import Contraction.SeriesAtOneIdentity

/-!
# Native survival inequality

The constant-wire obstruction needs coefficientwise survival for
the actual canonical series category, not merely for the enriched
label/value model. A cut-free source contributes its singleton
interaction with exactly its original weight.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- A source with no selected literal is accepted as a singleton
under native closed completion, regardless of other sources. -/
theorem single_avoiding_accepted (P : ι → Clause Symbol)
    (A : Symbol → Prop) (i : ι)
    (hi : ∀ a : Literal Symbol, Item.literal a ∈ P i → ¬ A a.symbol) :
    (Interaction.single i).Accepted P A .closed := by
  apply Interaction.single_accepted
  intro o a ha hs
  obtain ⟨j,hj,hitem⟩ := Interaction.item_eq_some.mp
    (Interaction.literal_eq_some.mp ha)
  have hji : j = i := by
    have hm := List.mem_of_getElem? hj
    simpa [Interaction.single] using hm
  subst j
  exact hi a (List.mem_of_getElem? hitem) hs

/-- Native singleton survival, including infinite source weights. -/
theorem source_weight_le_executeIndexed [DecidableEq Symbol]
    (P : ι → Clause Symbol) (w : ι → ℝ≥0∞) (A : Symbol → Prop) (i : ι)
    (hi : ∀ a : Literal Symbol, Item.literal a ∈ P i → ¬ A a.symbol) :
    w i ≤ executeIndexed P w A (Configuration.mk (P i)) := by
  let h := single_avoiding_accepted P A i hi
  let c := Execution.mk P A .closed (Interaction.single i) h
  have hr : Configuration.mk (Execution.resolvent P A .closed c) =
      Configuration.mk (P i) :=
    (residualConfiguration_mk P A _ h).trans (single_residual_configuration P i)
  have hw : groupoidWeight w (Execution.rep P A .closed c) = w i :=
    (native_groupoidWeight_rep_mk P A w _ h).trans (single_groupoidWeight w i)
  unfold executeIndexed
  rw [← hw]
  exact ENNReal.le_tsum
    (f := fun k : {k : Execution P A .closed //
      Configuration.mk (Execution.resolvent P A .closed k) = Configuration.mk (P i)} =>
      groupoidWeight w (Execution.rep P A .closed k.1)) ⟨c,hr⟩

/-- Coefficientwise survival in the canonical extended series. -/
theorem coefficient_le_execute [DecidableEq Symbol]
    (S : SeriesAtOne Symbol) (A : Symbol → Prop) (C : Configuration Symbol)
    (hC : ∀ a : Literal Symbol, Item.literal a ∈ representative C → ¬ A a.symbol) :
    S C ≤ execute S A C := by
  have h := source_weight_le_executeIndexed representative S A C hC
  rw [mk_representative] at h
  exact h

/-- A surviving coefficient cannot be erased by adding another
source programme before a cut. This is the exact inequality
needed for the counit and the universal-arrow reflection steps. -/
theorem coefficient_le_execute_add [DecidableEq Symbol]
    (S T : SeriesAtOne Symbol) (A : Symbol → Prop) (C : Configuration Symbol)
    (hC : ∀ a : Literal Symbol, Item.literal a ∈ representative C → ¬ A a.symbol) :
    S C ≤ execute (S + T) A C := by
  calc
    _ ≤ (S + T) C := by
      change S C ≤ S C + T C
      exact le_self_add
    _ ≤ _ := coefficient_le_execute (S + T) A C hC

end SeriesAtOne
end Contraction
