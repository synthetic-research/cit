import TranscendentalSyntaxMathlib.Width.ContractionHeights

/-!
# The bound of the contraction

The third sentence of Proposition 7.15(1) "Contraction" (RES-083) of Paper IV (Resources), Section
7.8 ("Reductions"), but for "decidable" and "computed": "If moreover the exposed arguments of the
decorations are linear, then (H) is decidable, and P satisfies it exactly when it satisfies H_d,
for a d computed from P". The proof, Appendix A.6, takes row 4 of Theorem 7.12 for the decorated
pairs and a unifier of the decorated equations back to `P`; here they are
`satisfiesHeightFor_of_linear` (`Width/PartnerSetPumping.lean`) and
`satisfiesHeight_of_contraction` (`Width/ContractionHeights.lean`).

* **Finitely many shapes** (`length_le_of_boundedComponents`, `finite_shape`): a shape is one
  component of itself, so it has at most as many instances as the bound on components; its links
  join occurrences of these instances, none twice. So a finite programme whose matchings have
  components of bounded size has finitely many shapes.
* **The height of a shape** (`shapeHeight`, `height_le_shapeHeight`): the largest height of an
  argument of the shape after its principal unifier.
* **Lean's `d`** (`contractionHeight`): the largest height of a shape, plus twice the size on `R`
  of the programme of the decorations, the proof's `2|P^dec|`.
* **The sentence** (`satisfiesH_iff_satisfiesHeight_contractionHeight`, and
  `exists_fintype_satisfiesH_iff` under bounded components): for an inner partner set whose
  decorations have linear arguments on `R` at the places of the decorated pairs, `P` satisfies (H)
  on `R` exactly when it satisfies `H_d`. Under (H), every shape and every pairing is solvable
  (`not_satisfiesH_of_pairing`), and the decorations satisfy (H) for the decorated pairs
  (`satisfiesHFor_decorations`), so row 4 for the decorated pairs gives `H_{2|P^dec|}` for them,
  and the contraction gives `H_d` for `P`.

Readings:
* **Lean's `d` is larger than the proof's.** The proof's `d` is `2|P^dec| + h′`, for the
  decorations of the finitely many components up to isomorphism, their exposed occurrences only,
  and `h′` the largest height of an argument after the unifier of its component. Lean's `d` is
  defined from the programme of the decorations of all shapes, each the whole resolvent of its
  shape (`Width/Decorations.lean`), and its heights run over every literal of every shape. Each
  choice can only make it larger. The smaller `d` stays by hand.
* "The exposed arguments of the decorations are linear" is read for the places of the decorated
  pairs only (`hlin`), those that a matching for the decorated pairs can link.
* "Decidable" and "computed" are not proved here: `contractionHeight` is defined, not computed.

Uses, from the core: `Interaction` with `instances`, `links`, `literal`, `endpoints` and
`occurrences`, `Interaction.item_eq_some`, `Interaction.literal_eq_some`,
`Interaction.mem_endpoints`, `Interaction.mem_occurrences_of_item_eq_some`,
`Interaction.length_endpoints`, `Occurrence` with `inst` and `pos`, `Link`, `Literal` with `arg`
and `symbol`, `slot`, `Term.rename`, `Term.subst`, `ProtectedFork.height`,
`ResourceOverlay.Linear`, `Staging.pieceUnifier`. From this package:
`Width/ContractionHeights.lean` (`satisfiesHeight_of_contraction`),
`Width/PartnerSetPumping.lean` (`satisfiesHeightFor_of_linear`), `Width/Decorations.lean`
(`Shape`, `decorations`, `decoratedPairs`, `pairing`, `not_satisfiesH_of_pairing`,
`satisfiesHFor_decorations`, `partnerSet_decoratedPairs`), `Width/PartnerSetMatchings.lean`
(`IsMatchingFor` with the fields `matching` and `inner`), `Width/InnerComponents.lean`
(`PartnerSet` with the field `symm`, `BoundedComponents`, `innerComponent`, `mem_innerComponent`,
`innerPart_eq_self`, `listsWithin`, `mem_listsWithin`), `Width/CycleRankOne.lean` (`sizeOnR`),
`Width/RouteFlows.lean` (`literalAt`) and `Width/Matchings.lean` (`IsMatching` with the fields
`partners` and `disjoint`, `Connected`, `SatisfiesH`, `SatisfiesHeight`,
`SatisfiesHeight.satisfiesH`, `le_foldr_max`). From Mathlib: `Finite`, `Finite.of_injective`,
`Fintype`, `Fintype.ofFinite`, `Finset.range`, `Finset.card_range`, `Finset.card_le_card`,
`Finset.mem_range`, `Finset.mem_image`, `Finset.mem_product`, `Finset.mem_univ`, `Finset.sup`,
`Finset.le_sup`, `List.toFinset_card_of_nodup`, `List.mem_toFinset`,
`List.getElem?_eq_some_iff`, `List.mem_map`, `Subtype.mk.injEq`, `Prod.mk.injEq`,
`Classical.byContradiction` and `lt_of_lt_of_le`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork

universe u v

variable {ι : Type u} {Symbol : Type v}
  {P : ι → Clause Symbol} {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}

/-! ## Finitely many shapes -/

/-- **A shape has at most as many instances as a bound on components**: it is connected along its
links, which are all inner, so its instances form one component of itself. -/
theorem length_le_of_boundedComponents {N : Nat}
    (hN : ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N) (k : Shape P R I) :
    k.1.instances.length ≤ N :=
  calc k.1.instances.length = (Finset.range k.1.instances.length).card :=
        (Finset.card_range _).symm
    _ ≤ (innerComponent I k.1 0).card := Finset.card_le_card fun w hw =>
        mem_innerComponent.2 ⟨Finset.mem_range.1 hw, by
          rw [innerPart_eq_self k.2.1.inner]
          exact k.2.2.2 w (Finset.mem_range.1 hw)⟩
    _ ≤ N := hN k.1 k.2.1.matching 0

/-- **Finitely many shapes** (Appendix A.6, proof of Proposition 7.15(1), RES-083, "the finitely
many components"): when the components of the matchings of a finite programme have bounded size,
it has finitely many shapes. A shape has at most as many instances as the bound, and its links
join occurrences of these instances, each occurrence in at most one link. -/
theorem finite_shape [Fintype ι] (hB : BoundedComponents P R I) : Finite (Shape P R I) := by
  classical
  obtain ⟨N, hN⟩ := hB
  -- the occurrences of at most `N` instances, at positions below the longest clause
  let M : Nat := Finset.univ.sup fun j => (P j).length
  let occs : Finset Occurrence :=
    (Finset.range N ×ˢ Finset.range M).image fun q => (⟨q.1, q.2⟩ : Occurrence)
  have hocc : ∀ (k : Shape P R I) (o : Occurrence) (a : Literal Symbol),
      k.1.literal P o = some a → o ∈ occs := by
    intro k o a ho
    obtain ⟨i, hi, hp⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ho)
    refine Finset.mem_image.2 ⟨(o.inst, o.pos), Finset.mem_product.2
      ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, rfl⟩
    · exact lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hi).1
        (length_le_of_boundedComponents hN k)
    · exact lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hp).1
        (Finset.le_sup (f := fun j => (P j).length) (Finset.mem_univ i))
  have hend : ∀ (k : Shape P R I) (o : Occurrence), o ∈ k.1.endpoints → o ∈ occs := by
    intro k o ho
    obtain ⟨l, hl, rfl | rfl⟩ := Interaction.mem_endpoints.1 ho
    · obtain ⟨a, -, ha, -⟩ := k.2.1.matching.partners l hl
      exact hocc k _ a ha
    · obtain ⟨-, b, -, hb, -⟩ := k.2.1.matching.partners l hl
      exact hocc k _ b hb
  -- the instances and the links of a shape
  let T : Finset (List ι × List Link) :=
    listsWithin Finset.univ N ×ˢ listsWithin (occs ×ˢ occs) occs.card
  have hmem : ∀ k : Shape P R I, (k.1.instances, k.1.links) ∈ T := by
    intro k
    refine Finset.mem_product.2 ⟨mem_listsWithin (length_le_of_boundedComponents hN k)
      fun _ _ => Finset.mem_univ _, mem_listsWithin ?_ fun l hl => Finset.mem_product.2 ⟨?_, ?_⟩⟩
    · show k.1.links.length ≤ occs.card
      have h₁ := Interaction.length_endpoints k.1
      have h₂ : k.1.endpoints.length ≤ occs.card := by
        rw [← List.toFinset_card_of_nodup k.2.1.matching.disjoint]
        exact Finset.card_le_card fun o ho => hend k o (List.mem_toFinset.1 ho)
      omega
    · exact hend k _ (Interaction.mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
    · exact hend k _ (Interaction.mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
  refine Finite.of_injective (β := {x // x ∈ T}) (fun k => ⟨(k.1.instances, k.1.links), hmem k⟩)
    ?_
  rintro ⟨⟨is, ls⟩, hk⟩ ⟨⟨is', ls'⟩, hk'⟩ h
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-! ## The bound -/

variable [DecidableEq Symbol]

/-- **The height of a shape after its unifier**: the largest height of an argument of the shape,
at any occurrence, after the shape's principal unifier (`Staging.pieceUnifier`). -/
def shapeHeight (k : Shape P R I) : Nat :=
  ((k.1.occurrences P).map fun o =>
    ((k.1.literal P o).map fun a =>
      height ((a.arg.rename (slot o.inst)).subst (Staging.pieceUnifier P Subtype.val k))).getD
        0).foldr max 0

/-- Every argument of a shape, after the shape's unifier, has height at most the height of the
shape. -/
theorem height_le_shapeHeight (k : Shape P R I) {u : Occurrence} {a : Literal Symbol}
    (h : k.1.literal P u = some a) :
    height ((a.arg.rename (slot u.inst)).subst (Staging.pieceUnifier P Subtype.val k)) ≤
      shapeHeight k :=
  le_foldr_max (List.mem_map.2 ⟨u, Interaction.mem_occurrences_of_item_eq_some
    (Interaction.literal_eq_some.1 h), by rw [h]; rfl⟩)

variable (P R I) in
/-- **Lean's bound `d`** in the third sentence of Proposition 7.15(1) (RES-083): the largest height
of a shape after its unifier, plus twice the size on `R` of the programme of the decorations, the
proof's `2|P^dec|`. -/
noncomputable def contractionHeight [Fintype (Shape P R I)] : Nat :=
  (Finset.univ : Finset (Shape P R I)).sup shapeHeight + 2 * sizeOnR (decorations P R I) R

/-- **The third sentence of Proposition 7.15(1), but for "decidable" and "computed"** (RES-083;
Appendix A.6): for an inner partner set `I` with finitely many shapes, if the arguments on `R` of
the decorations at the places of the decorated pairs are linear, then `P` satisfies (H) on `R`
exactly when it satisfies `H_d`, for Lean's bound `d` (`contractionHeight`). The symbol `c` plays
the paper's `nil`. -/
theorem satisfiesH_iff_satisfiesHeight_contractionHeight [Fintype (Shape P R I)] (c : Symbol)
    (hI : PartnerSet P R I)
    (hlin : ∀ {q q' : Shape P R I × Nat}, decoratedPairs P R I q q' → ∀ a,
      literalAt (decorations P R I) q.1 q.2 = some a → R a.symbol →
        ResourceOverlay.Linear a.arg) :
    SatisfiesH P R ↔ SatisfiesHeight P R (contractionHeight P R I) := by
  refine ⟨fun hH => ?_, SatisfiesHeight.satisfiesH⟩
  have hpair : ∀ (k k' : Shape P R I) (p p' : Nat), decoratedPairs P R I (k, p) (k', p') →
      (pairing k k' p p').Solvable (decorations P R I) := fun _ _ _ _ hd =>
    Classical.byContradiction fun hn => not_satisfiesH_of_pairing hd hn hH
  exact satisfiesHeight_of_contraction c (fun k => hH _ k.2.1.matching) hpair
    (satisfiesHeightFor_of_linear c (partnerSet_decoratedPairs hI hpair).symm hlin
      (satisfiesHFor_decorations hH))
    fun k _ _ hu _ => (height_le_shapeHeight k hu).trans (Finset.le_sup (Finset.mem_univ k))

/-- **The third sentence of Proposition 7.15(1), but for "decidable" and "computed", under bounded
components** (RES-083): when the components of the matchings of a finite programme have bounded
size, its shapes are finitely many, and with them `P` satisfies (H) on `R` exactly when it
satisfies `H_d`, for Lean's bound `d`, if the arguments on `R` of the decorations at the places of
the decorated pairs are linear. The bound does not depend on how the shapes are listed. The symbol
`c` plays the paper's `nil`. -/
theorem exists_fintype_satisfiesH_iff [Fintype ι] (c : Symbol) (hI : PartnerSet P R I)
    (hB : BoundedComponents P R I)
    (hlin : ∀ {q q' : Shape P R I × Nat}, decoratedPairs P R I q q' → ∀ a,
      literalAt (decorations P R I) q.1 q.2 = some a → R a.symbol →
        ResourceOverlay.Linear a.arg) :
    ∃ _ : Fintype (Shape P R I),
      (SatisfiesH P R ↔ SatisfiesHeight P R (contractionHeight P R I)) := by
  have := finite_shape hB
  let inst : Fintype (Shape P R I) := Fintype.ofFinite _
  exact ⟨inst, satisfiesH_iff_satisfiesHeight_contractionHeight c hI hlin⟩

end Matchings
end Contraction
