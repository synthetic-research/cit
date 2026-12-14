import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Solvability
import TranscendentalSyntax.Interactions.Variants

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

/-- The same survival statement, expressed at the source-index level. -/
theorem Admissible.unselected_source_literal_survives (h : δ.Admissible P A)
    {i : ι} (hi : i ∈ δ.instances) {a : Literal Symbol}
    (ha : Item.literal a ∈ P i) (hn : ¬ A a.symbol)
    (μ : Nat → Term Symbol) :
    ∃ b : Literal Symbol, Item.literal b ∈ δ.resolventWith P μ ∧
      b.symbol = a.symbol := by
  obtain ⟨n, hn', he⟩ := List.mem_iff_getElem.mp hi
  obtain ⟨j, hj, hitem⟩ := List.mem_iff_getElem.mp ha
  have hl : δ.literal P ⟨n, j⟩ = some a :=
    literal_eq_some.mpr (item_eq_some.mpr
      ⟨i, List.getElem?_eq_some_iff.mpr ⟨hn', he⟩,
        List.getElem?_eq_some_iff.mpr ⟨hj, hitem⟩⟩)
  exact h.unselected_literal_survives hl hn μ

end Interaction

namespace Clause

universe v

/-- Substitution and permutation cannot erase the symbol of a literal. -/
theorem InstanceOf.literal_symbol_survives {Symbol : Type v}
    {c c' : Clause Symbol} (h : InstanceOf c c')
    {a : Literal Symbol} (ha : Item.literal a ∈ c) :
    ∃ b : Literal Symbol, Item.literal b ∈ c' ∧ b.symbol = a.symbol := by
  obtain ⟨ρ, hp⟩ := h
  refine ⟨a.subst ρ, hp.mem_iff.mp ?_, rfl⟩
  exact List.mem_map.mpr ⟨Item.literal a, ha, rfl⟩

end Clause
end TranscendentalSyntax
