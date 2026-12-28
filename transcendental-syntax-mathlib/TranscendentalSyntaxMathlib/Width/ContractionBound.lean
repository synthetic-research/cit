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
* **How many** (`occurrencesBelow`, `length_endpoints_le`, `exists_shapeLists`, `shape_injective`,
  `card_shape_le`): for a bound `N` on the components and a bound `M` on the lengths of the
  clauses, a shape has at most `N M` ends of links, and it is fixed by its lists of instances and
  of links, so there are at most `(|ι| + 1)^N ((N M)^2 + 1)^(N M)` shapes.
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
`innerPart_eq_self`, `listsWithin`, `mem_listsWithin`, `card_listsWithin_le`),
`Width/CycleRankOne.lean` (`sizeOnR`),
`Width/RouteFlows.lean` (`literalAt`) and `Width/Matchings.lean` (`IsMatching` with the fields
`partners` and `disjoint`, `Connected`, `SatisfiesH`, `SatisfiesHeight`,
`SatisfiesHeight.satisfiesH`, `le_foldr_max`). From Mathlib: `Finite`, `Finite.of_injective`,
`Fintype`, `Fintype.ofFinite`, `Fintype.card`, `Fintype.card_le_of_injective`,
`Fintype.card_coe`, `Finset.range`, `Finset.card_range`, `Finset.card_le_card`,
`Finset.card_image_le`, `Finset.card_product`, `Finset.card_univ`, `Finset.mem_range`,
`Finset.mem_image`, `Finset.mem_product`, `Finset.mem_univ`, `Finset.sup`, `Finset.le_sup`,
`List.toFinset_card_of_nodup`, `List.mem_toFinset`, `List.getElem?_eq_some_iff`, `List.mem_map`,
`Prod.mk.injEq`, `Classical.byContradiction` and `lt_of_lt_of_le`. From Lean's library:
`Function.Injective`, `Nat.le_trans`, `Nat.le_refl`, `Nat.mul_le_mul`, `Nat.pow_le_pow_left`,
`Nat.add_le_add_right` and `Nat.pow_two`.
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

/-- **The occurrences of at most `N` instances, at places below `M`.** -/
def occurrencesBelow (N M : Nat) : Finset Occurrence :=
  (Finset.range N ×ˢ Finset.range M).image fun q => (⟨q.1, q.2⟩ : Occurrence)

/-- There are at most `N M` occurrences of at most `N` instances at places below `M`. -/
theorem card_occurrencesBelow_le (N M : Nat) : (occurrencesBelow N M).card ≤ N * M :=
  Nat.le_trans Finset.card_image_le
    (by simp only [Finset.card_product, Finset.card_range, Nat.le_refl])

/-- An occurrence of a literal of a shape is an occurrence of at most `N` instances at a place
below `M`, for a bound `N` on the components and a bound `M` on the lengths of the clauses. -/
theorem mem_occurrencesBelow {N M : Nat}
    (hN : ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N)
    (hM : ∀ j, (P j).length ≤ M) (k : Shape P R I) {o : Occurrence} {a : Literal Symbol}
    (ho : k.1.literal P o = some a) : o ∈ occurrencesBelow N M := by
  obtain ⟨i, hi, hp⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ho)
  refine Finset.mem_image.2 ⟨(o.inst, o.pos), Finset.mem_product.2
    ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, rfl⟩
  · exact lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hi).1 (length_le_of_boundedComponents hN k)
  · exact lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hp).1 (hM i)

/-- The ends of the links of a shape hold literals, so they are occurrences of at most `N`
instances at places below `M`. -/
theorem mem_occurrencesBelow_of_mem_endpoints {N M : Nat}
    (hN : ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N)
    (hM : ∀ j, (P j).length ≤ M) (k : Shape P R I) {o : Occurrence} (ho : o ∈ k.1.endpoints) :
    o ∈ occurrencesBelow N M := by
  obtain ⟨l, hl, rfl | rfl⟩ := Interaction.mem_endpoints.1 ho
  · obtain ⟨a, -, ha, -⟩ := k.2.1.matching.partners l hl
    exact mem_occurrencesBelow hN hM k ha
  · obtain ⟨-, b, -, hb, -⟩ := k.2.1.matching.partners l hl
    exact mem_occurrencesBelow hN hM k hb

/-- **A shape has at most `N M` ends of links**: they are occurrences of at most `N` instances at
places below `M`, none an end twice. -/
theorem length_endpoints_le {N M : Nat}
    (hN : ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N)
    (hM : ∀ j, (P j).length ≤ M) (k : Shape P R I) : k.1.endpoints.length ≤ N * M := by
  classical
  rw [← List.toFinset_card_of_nodup k.2.1.matching.disjoint]
  exact Nat.le_trans (Finset.card_le_card fun o ho =>
    mem_occurrencesBelow_of_mem_endpoints hN hM k (List.mem_toFinset.1 ho))
    (card_occurrencesBelow_le N M)

/-- **The instances and the links of the shapes lie in a set of at most
`(|ι| + 1)^N ((N M)^2 + 1)^(N M)` pairs of lists**, for a bound `N` on the components and a bound
`M` on the lengths of the clauses: at most `N` indices, and at most `N M` links between
occurrences of `N` instances at places below `M` (`listsWithin`, `card_listsWithin_le`). -/
theorem exists_shapeLists [Fintype ι] {N M : Nat}
    (hN : ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N)
    (hM : ∀ j, (P j).length ≤ M) :
    ∃ T : Finset (List ι × List Link),
      T.card ≤ (Fintype.card ι + 1) ^ N * ((N * M) ^ 2 + 1) ^ (N * M) ∧
        ∀ k : Shape P R I, (k.1.instances, k.1.links) ∈ T := by
  classical
  refine ⟨listsWithin Finset.univ N ×ˢ
    listsWithin (occurrencesBelow N M ×ˢ occurrencesBelow N M) (N * M), ?_, fun k => ?_⟩
  · rw [Finset.card_product]
    refine Nat.mul_le_mul ?_ (Nat.le_trans (card_listsWithin_le _ _)
      (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) _))
    · simpa only [Finset.card_univ] using card_listsWithin_le (Finset.univ : Finset ι) N
    · rw [Finset.card_product, Nat.pow_two]
      exact Nat.mul_le_mul (card_occurrencesBelow_le N M) (card_occurrencesBelow_le N M)
  · refine Finset.mem_product.2 ⟨mem_listsWithin (length_le_of_boundedComponents hN k)
      fun _ _ => Finset.mem_univ _, mem_listsWithin ?_ fun l hl => Finset.mem_product.2 ⟨?_, ?_⟩⟩
    · show k.1.links.length ≤ N * M
      have h₁ := Interaction.length_endpoints k.1
      have h₂ := length_endpoints_le hN hM k
      omega
    · exact mem_occurrencesBelow_of_mem_endpoints hN hM k
        (Interaction.mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
    · exact mem_occurrencesBelow_of_mem_endpoints hN hM k
        (Interaction.mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)

/-- **A shape is fixed by its instances and its links.** -/
theorem shape_injective :
    Function.Injective fun k : Shape P R I => (k.1.instances, k.1.links) := by
  rintro ⟨⟨is, ls⟩, hk⟩ ⟨⟨is', ls'⟩, hk'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- **Finitely many shapes** (Appendix A.6, proof of Proposition 7.15(1), RES-083, "the finitely
many components"): when the components of the matchings of a finite programme have bounded size,
it has finitely many shapes. A shape has at most as many instances as the bound, and its links
join occurrences of these instances, each occurrence in at most one link (`exists_shapeLists`). -/
theorem finite_shape [Fintype ι] (hB : BoundedComponents P R I) : Finite (Shape P R I) := by
  obtain ⟨N, hN⟩ := hB
  obtain ⟨T, -, hT⟩ := exists_shapeLists (M := Finset.univ.sup fun j => (P j).length) hN
    fun j => Finset.le_sup (f := fun j => (P j).length) (Finset.mem_univ j)
  exact Finite.of_injective (β := {x // x ∈ T}) (fun k => ⟨_, hT k⟩)
    fun _ _ h => shape_injective (congrArg Subtype.val h)

/-- **The shapes are at most `(|ι| + 1)^N ((N M)^2 + 1)^(N M)`**, for a bound `N` on the
components and a bound `M` on the lengths of the clauses (`exists_shapeLists`). -/
theorem card_shape_le [Fintype ι] [Fintype (Shape P R I)] {N M : Nat}
    (hN : ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N)
    (hM : ∀ j, (P j).length ≤ M) :
    Fintype.card (Shape P R I) ≤ (Fintype.card ι + 1) ^ N * ((N * M) ^ 2 + 1) ^ (N * M) := by
  classical
  obtain ⟨T, hTc, hT⟩ := exists_shapeLists hN hM
  calc Fintype.card (Shape P R I) ≤ Fintype.card {x // x ∈ T} :=
        Fintype.card_le_of_injective (fun k => ⟨_, hT k⟩)
          fun _ _ h => shape_injective (congrArg Subtype.val h)
    _ = T.card := Fintype.card_coe T
    _ ≤ _ := hTc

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
