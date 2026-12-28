import TranscendentalSyntaxMathlib.Width.InnerComponents

/-!
# Matchings for a partner set

Paper IV (Resources), Section 7.8 ("Reductions"), before Proposition 7.15 "Contraction"
(RES-083): a partner set is a symmetric set of pairs of partners, "a matching *for* it is one
whose links join occurrences of pairs in it, and (H) ... for it [is] defined as before"; and the
partner relation is split "into an *inner* partner set `I` and the *outer* rest".

* **Matchings for a partner set** (`IsMatchingFor`, `SatisfiesHFor`): a matching of `P` on `R`
  whose links all join pairs of `J`, each an inner link for `J` in the sense of
  `Width/InnerComponents.lean` (`IsInnerLink`); and (H) for `J`: every matching for `J` is
  solvable.
* **For a partner set, the pairs decide** (`isMatchingFor_iff`): as the pairs of a partner set are
  partners on `R`, a matching for it is an interaction whose links join its pairs and in which no
  occurrence lies in two links, which the paper's definition reduces to for a partner set.
* **Outer pairs** (`OuterPair`, `OuterPair.symm`): the pairs of positions whose literals are
  partners on `R` and which `I` does not hold, the outer rest; they are symmetric when `I` is.

Uses, from the core: `Clause`; the `symbol` of a literal, `Complementary` and
`Complementary.symm`; `Interaction` with `links`, `endpoints` and `Solvable`. From this package:
`Width/InnerComponents.lean` (`PartnerSet` with the fields `symm` and `partners`, `IsInnerLink`),
`Width/RouteFlows.lean` (`literalAt`, `literal_eq_literalAt`) and `Width/Matchings.lean`
(`IsMatching` with the fields `partners` and `disjoint`). From Lean's library, besides the rules
of equality and of the connectives: `List.Nodup`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-- **A matching for a partner set `J`** (Paper IV (Resources), Section 7.8 "Reductions"): a
matching of `P` on `R` whose links all join occurrences of pairs of `J`. -/
structure IsMatchingFor (P : ι → Clause Symbol) (R : Symbol → Prop)
    (J : ι × Nat → ι × Nat → Prop) (Γ : TranscendentalSyntax.Interaction ι) : Prop where
  /-- It is a matching of `P` on `R`. -/
  matching : IsMatching P R Γ
  /-- Its links join pairs of `J`. -/
  inner : ∀ l ∈ Γ.links, IsInnerLink J Γ l

/-- **(H) for a partner set `J`** (Section 7.8): every matching of `P` for `J` is solvable. -/
def SatisfiesHFor (P : ι → Clause Symbol) (R : Symbol → Prop)
    (J : ι × Nat → ι × Nat → Prop) : Prop :=
  ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatchingFor P R J Γ → Γ.Solvable P

/-- **For a partner set, a matching for it is an interaction whose links join its pairs** and in
which no occurrence lies in two links: the condition on partners follows from the pairs. -/
theorem isMatchingFor_iff {P : ι → Clause Symbol} {R : Symbol → Prop}
    {J : ι × Nat → ι × Nat → Prop} (hJ : PartnerSet P R J)
    {Γ : TranscendentalSyntax.Interaction ι} :
    IsMatchingFor P R J Γ ↔ (∀ l ∈ Γ.links, IsInnerLink J Γ l) ∧ Γ.endpoints.Nodup := by
  refine ⟨fun h => ⟨h.inner, h.matching.disjoint⟩, fun h => ⟨⟨fun l hl => ?_, h.2⟩, h.1⟩⟩
  obtain ⟨i, i', hi, hi', hl'⟩ := h.1 l hl
  obtain ⟨a, b, ha, hb, hR, hc⟩ := hJ.partners hl'
  exact ⟨a, b, (literal_eq_literalAt hi).trans ha, (literal_eq_literalAt hi').trans hb, hR, hc⟩

/-- **An outer pair** for the inner partner set `I` (Section 7.8): two positions whose literals are
partners on `R`, complementary literals of a symbol in `R`, and which `I` does not hold. -/
def OuterPair (P : ι → Clause Symbol) (R : Symbol → Prop) (I : ι × Nat → ι × Nat → Prop)
    (r r' : ι × Nat) : Prop :=
  (∃ a b, literalAt P r.1 r.2 = some a ∧ literalAt P r'.1 r'.2 = some b ∧ R a.symbol ∧
    a.Complementary b) ∧ ¬ I r r'

/-- **The outer pairs are symmetric** when the inner partner set is. -/
theorem OuterPair.symm {P : ι → Clause Symbol} {R : Symbol → Prop}
    {I : ι × Nat → ι × Nat → Prop} (hI : PartnerSet P R I) {r r' : ι × Nat}
    (h : OuterPair P R I r r') : OuterPair P R I r' r := by
  obtain ⟨⟨a, b, ha, hb, hR, hc⟩, hn⟩ := h
  exact ⟨⟨b, a, hb, ha, hc.2.1 ▸ hR, hc.symm⟩, fun h' => hn (hI.symm h')⟩

end Matchings
end Contraction
