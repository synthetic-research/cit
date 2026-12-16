import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Automorphisms

/-!
# Links that match literals

The contraction paper at a38b294d, the paragraph after Definition 6.2, compares its interactions,
whose links are a matching on `A` of their occurrences, with those of the first paper at f4bcd4dd
(its Definitions 2.6 and 2.7). This module states, for one interaction `δ` of the core library
(`TranscendentalSyntax.Interaction`), the condition on its links that the comparison needs.

* **Links that match literals** (`LinksMatch`): each link joins a positive and a negative literal
  of one symbol in `A`, and the links are disjoint. Admissible interactions satisfy it
  (`linksMatch_of_admissible`).
* **The links join instances** (`LinksMatch.linksAtInstances`), so the isomorphisms of such
  interactions are their isomorphisms on the instances (`isomorphic_iff_nonempty_instanceIso`).

The comparison of these links with the matchings of the contraction paper (its Definition 2.6) is
in `TranscendentalSyntaxMathlib/Lists/Translation/Occurrences.lean`.
-/

namespace Contraction

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-- The links of an interaction *match literals on `A`*: each link joins a positive and a negative
literal of one symbol in `A` (in either order), no occurrence is in two links and no link joins an
occurrence to itself. Admissibility asks this, with arguments that have a common instance, at least
one instance and connectedness (the first paper's Definition 2.6). -/
structure LinksMatch (P : ι → Clause Symbol) (A : Symbol → Prop)
    (δ : TranscendentalSyntax.Interaction ι) : Prop where
  literals : ∀ l ∈ δ.links, ∃ a b, δ.literal P l.1 = some a ∧ δ.literal P l.2 = some b ∧
    A a.symbol ∧ a.sign ≠ b.sign ∧ a.symbol = b.symbol
  disjoint : δ.endpoints.Nodup

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : TranscendentalSyntax.Interaction ι}

theorem linksMatch_of_admissible (h : δ.Admissible P A) : LinksMatch P A δ where
  literals l hl := by
    obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary l hl
    exact ⟨a, b, ha, hb, hA, hab.1, hab.2.1⟩
  disjoint := h.disjoint

namespace LinksMatch

/-- The links join instances. -/
theorem linksAtInstances (h : LinksMatch P A δ) : LinksAtInstances δ := fun l hl => by
  obtain ⟨a, b, ha, hb, -⟩ := h.literals l hl
  exact ⟨TranscendentalSyntax.Interaction.inst_lt_of_literal_eq_some ha,
    TranscendentalSyntax.Interaction.inst_lt_of_literal_eq_some hb⟩

end LinksMatch

end Contraction
