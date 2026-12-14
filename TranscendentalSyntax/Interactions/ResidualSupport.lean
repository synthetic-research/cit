import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Solvability

/-!
# Survival of unselected literals

The occurrence-level part of support reflection: contracting on selected
symbols cannot erase a literal on another symbol. This does not require a
principal unifier or completeness; it holds for any residual substitution.
-/

namespace TranscendentalSyntax

namespace Interaction

universe u v
variable {ι : Type u} {Symbol : Type v}
variable {P : ι → Clause Symbol} {δ : Interaction ι} {A : Symbol → Prop}

/-- Every occurrence of an unselected literal contributes a literal with
the same symbol to the residual. -/
theorem Admissible.unselected_literal_survives (h : δ.Admissible P A)
    {o : Occurrence} {a : Literal Symbol}
    (ha : δ.literal P o = some a) (hn : ¬ A a.symbol)
    (μ : Nat → Term Symbol) :
    ∃ b : Literal Symbol, Item.literal b ∈ δ.resolventWith P μ ∧
      b.symbol = a.symbol := by
  have hi := literal_eq_some.mp ha
  have he : o ∉ δ.endpoints := by
    intro ho
    obtain ⟨l, hl, ho⟩ := mem_endpoints.mp ho
    obtain ⟨b, c, hb, hc, hs, hbc⟩ := h.complementary l hl
    rcases ho with rfl | rfl
    · have hab : a = b := Option.some.inj (ha.symm.trans hb)
      exact hn (hab.symm ▸ hs)
    · have hac : a = c := Option.some.inj (ha.symm.trans hc)
      apply hn
      rw [hac, ← hbc.2.1]
      exact hs
  refine ⟨(a.subst fun y => Term.var (slot o.inst y)).subst μ, ?_, rfl⟩
  unfold resolventWith
  refine List.mem_filterMap.mpr ⟨o, mem_unlinked.mpr
    ⟨mem_occurrences_of_item_eq_some hi, he⟩, ?_⟩
  simp only [hi, Option.map_some, Item.rename, Item.subst]

end Interaction
end TranscendentalSyntax
