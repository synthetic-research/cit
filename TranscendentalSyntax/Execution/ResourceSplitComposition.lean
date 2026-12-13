import TranscendentalSyntax.Execution.ResourceSplitClasses
import TranscendentalSyntax.Execution.GroundCongruence

/-!
# Composition of the two split operands

The combined-list source and the disjoint sum of the two operand
families are ground-equivalent. Transfer the exact public relation
to ordinary addition followed by hiding the intermediate interface.
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction GroundSemantics ResourceOverlay

abbrev Operand (L : List (Flow Sym)) := {f : Flow Sym // f ∈ L}

def operand (L : List (Flow Sym)) : Operand L → Clause Sym := programme Subtype.val

theorem combined_add_equivalent (D : Nat) :
    GroundEquivalent (operand (combined D)) (add (operand (F D)) (operand (G D))) := by
  intro C
  constructor
  · rintro ⟨i,hi⟩
    have hm := i.property
    change i.val ∈ F D ++ G D at hm
    rw [List.mem_append] at hm
    rcases hm with hf | hg
    · exact ⟨Sum.inl ⟨i.val,hf⟩,hi⟩
    · exact ⟨Sum.inr ⟨i.val,hg⟩,hi⟩
  · rintro ⟨i,hi⟩
    cases i with
    | inl f => exact ⟨⟨f.val,List.mem_append_left _ f.property⟩,hi⟩
    | inr g => exact ⟨⟨g.val,List.mem_append_right _ g.property⟩,hi⟩

theorem composition_pair_exact (D : Nat) (s t : T) :
    ClassGroundSupport (add (operand (F D)) (operand (G D)))
      selected (GroundProbe.flowClause .a .b s t) ↔ TemplatePairs D s t := by
  have he := execution_ground_congruence _ _ .stop (combined_add_equivalent D) selected
  exact (he (GroundProbe.flowClause .a .b s t)).symm.trans (execution_template_exact D s t)

/-- A bounded pair of finite flat operands composes to a relation
whose minimal flat public rank is exactly 2^D. No infinite alphabet
is required for this lower bound. -/
theorem composition_amplification (D : Nat) :
    flatRank (F D) ≤ 3 ∧ flatRank (G D) ≤ 1 ∧
    flatRank [outputFlow D] = 2^D ∧
    (∀ s t, GroundPairs [outputFlow D] s t ↔
      ClassGroundSupport (add (operand (F D)) (operand (G D)))
        selected (GroundProbe.flowClause .a .b s t)) ∧
    (∀ L : List (Flow Sym),
      (∀ s t, GroundPairs L s t ↔
        ClassGroundSupport (add (operand (F D)) (operand (G D)))
          selected (GroundProbe.flowClause .a .b s t)) → 2^D ≤ flatRank L) := by
  refine ⟨F_rank_bound D,G_rank_bound D,output_rank D,?_,?_⟩
  · intro s t
    exact (output_flow_exact D s t).trans (execution_pair_exact D s t).symm |>.trans
      ((execution_ground_congruence _ _ .stop (combined_add_equivalent D) selected)
        (GroundProbe.flowClause .a .b s t))
  · intro L he
    exact output_rank_minimal D L (fun s t => (he s t).trans
      ((composition_pair_exact D s t).trans (split_ground_exact D s t).symm))

end Split
end ResourceScanner
end TranscendentalSyntax
