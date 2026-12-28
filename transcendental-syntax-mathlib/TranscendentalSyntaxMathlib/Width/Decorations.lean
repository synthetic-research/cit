import TranscendentalSyntax.Staging.Expansion
import TranscendentalSyntaxMathlib.Width.PartnerSetMatchings

/-!
# Decorations of components

The second sentence of Proposition 7.15(1) "Contraction" (RES-083) of Paper IV (Resources),
Section 7.8 ("Reductions"), by its proof (Appendix A.6, "Reductions"), in part: the programme of
the decorations of the components, the direction from `P` to it, and the case in which `P`
violates (H). The converse direction is in `Width/MatchingContraction.lean`.

* **Shapes and decorations** (`Shape`, `decorations`, `origin`, `decoratedPairs`). A shape is a
  connected matching of `P` on `R` for the inner partner set `I`: the instances and inner links of
  a component. Its decoration is its resolvent (the core's `resolvent`): the items of its unlinked
  occurrences, renamed apart by instance, under the principal unifier of its equations. The place
  `p` of the decoration of `k` has an original position (`origin`), the index and place of the
  `p`-th unlinked occurrence of `k`; two places of decorations form a decorated pair when their
  original positions form an outer pair (`OuterPair`, `Width/PartnerSetMatchings.lean`).
* **Expansion** (`expanded`, `isMatching_expanded`). An interaction `ε` of shapes whose links join
  decorated pairs, no occurrence lying in two links, expands into a matching of `P` on `R`: each
  instance becomes a copy of its shape, and each link of `ε` joins the occurrences of the copies
  that its ends show. This is the core's expansion of staged interactions (`Staging.expand`), for
  the staged programme whose rest is empty and whose pieces are the shapes, read back on the
  indices of `P`. The links of the copies join partners as the shapes are matchings, and the other
  links join the literals of outer pairs, which are partners.
* **The direction from `P` to the decorations** (`solvable_of_satisfiesH`,
  `satisfiesHFor_decorations`), by the argument that Appendix A.6 gives for the decorations of
  (2): "each matching of `P^dec` for this partner set expands into a matching of `P`, so (H) for
  `P` implies (H) for `P^dec`". If `P` satisfies (H) on `R`, the expansion of `ε` is solvable,
  and so is `ε` for the decorations, since expansion preserves and reflects solvability when the
  pieces are solvable (`Staging.solvable_expand_iff`), and shapes are, being matchings. Only the
  links of `ε` and their disjointness are used.
* **When `P` violates (H)** (`not_satisfiesH_of_shape`, `not_satisfiesH_of_pairing`): when a shape
  is not solvable, or two copies of shapes joined by one decorated pair (`pairing`) are not, for
  the decorations.
* **The decorated pairs form a partner set** (`partners_decoratedPairs`,
  `partnerSet_decoratedPairs`) when every such pairing is solvable, the case that the previous item
  leaves: the literals of the decorations keep the signs and symbols of the literals at their
  original positions, and a solution of the pairing makes the two literals complementary.

Readings:
* **The decoration is the whole resolvent.** The paper's decoration keeps the exposed occurrences
  of a component, those without an inner link whose position has an outer partner. The decoration
  here keeps every unlinked occurrence of the shape, which in a shape is every occurrence without
  an inner link. The extra occurrences, whose positions have no outer partner, carry no decorated
  pair, so no link of a matching for the decorated pairs meets them. Deleting them renumbers the
  places of each decoration and changes no equation of such a matching, so (H) for the decorated
  pairs holds for the two programmes alike; this last step is argued here, not proved.
* **Two copies.** "A link between the exposed occurrences of two components" is read as two copies
  of shapes, possibly of one shape, joined by one decorated pair (the proof's "two copies of
  them").
* **All shapes.** The programme of the decorations is indexed by all shapes, not by the finitely
  many components, up to isomorphism, that bounded size leaves. Nothing here uses boundedness.
  The two programmes give the same (H), in three steps, argued here, not proved: each shape is a
  component, of itself, being connected with only inner links; each component of a matching is a
  shape, its block (`isShape_blockOf`, `Width/MatchingContraction.lean`); and isomorphic shapes
  have variant decorations (`Interaction.Iso.resolvent_variant`) whose places keep their original
  positions, the unlinked occurrences of one being the images of those of the other
  (`Interaction.Iso.unlinked_perm`). So one decoration for each component, up to isomorphism,
  gives the same (H) for the decorated pairs.

Uses, from the core: `Clause`; `Literal` with `sign`, `symbol`, `arg`, `subst` and `Complementary`;
`Item.literal`, `Item.rename` and `Item.subst`; `Term.var`, `Term.rename` and `Term.subst_rename`;
`slot`; `Occurrence` with `inst` and `pos`; `Interaction` with `instances`, `links`, `endpoints`,
`item`, `literal`, `argument`, `unlinked`, `itemWith`, `unifier`, `resolvent`, `reindex` and
`Solvable`, and `Interaction.getElem?_resolventWith`, `Interaction.item_eq_some`,
`Interaction.literal_eq_some`, `Interaction.mem_endpoints`, `Interaction.mem_occurrences_iff`,
`Interaction.mem_unlinked`, `Interaction.inst_lt_of_literal_eq_some`,
`Interaction.mem_equations_of_mem_links`, `Interaction.item_reindex`,
`Interaction.literal_reindex` and `Interaction.solvable_reindex_iff`;
from `Staging/Staging.lean`, `Staging.staged`, `Staging.direct`, `Staging.image`,
`Staging.expand`, `Staging.image_inr` and `Staging.mem_copyLinks`; from `Staging/Expansion.lean`,
`Staging.solvable_expand_iff`, `Staging.literal_expand_inr` and `Staging.nodup_endpoints_expand`.
From this package: `Width/PartnerSetMatchings.lean` (`IsMatchingFor` with the fields `matching`
and `inner`, `SatisfiesHFor`, `OuterPair`, `OuterPair.symm`), `Width/InnerComponents.lean`
(`PartnerSet` with the fields `symm` and `partners`, `IsInnerLink`),
`Width/MatchingComponents.lean` (`IsMatching.inst_lt`), `Width/Matchings.lean` (`IsMatching` with
the fields `partners` and `disjoint`, `Connected`, `SatisfiesH`) and `Width/RouteFlows.lean`
(`literalAt`, `literal_eq_literalAt`). From Lean's library, besides the rules of equality and of
the connectives: `DecidableEq`, `id`, `Empty` and `Empty.elim`, `Sum.elim`, `Sum.inl`, `Sum.inr`,
`Subtype.val`, `Prod.mk.inj`, `Option.bind`, `Option.map`, `Option.getD`, `Option.bind_eq_some_iff`,
`Option.bind_some`, `Option.map_eq_some_iff`, `Option.map_some`, `List.Nodup`, `List.mem_append`,
`List.mem_map`, `List.mem_singleton`, `List.mem_singleton_self`, `List.mem_of_getElem?` and
`List.getElem?_eq_some_iff`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Shapes, original positions and decorated pairs -/

/-- **A shape** for the inner partner set `I` (Paper IV (Resources), Section 7.8 "Reductions"): a
connected matching of `P` on `R` for `I`, as the instances and inner links of a component form. -/
abbrev Shape (P : ι → Clause Symbol) (R : Symbol → Prop) (I : ι × Nat → ι × Nat → Prop) :
    Type u :=
  {Δ : TranscendentalSyntax.Interaction ι // IsMatchingFor P R I Δ ∧ Connected Δ}

/-- **The original position** of the place `p` of the resolvent of `Δ` (Section 7.8): the index and
place of the `p`-th unlinked occurrence of `Δ`, the occurrence that the resolvent shows at `p`. -/
def origin (P : ι → Clause Symbol) (Δ : TranscendentalSyntax.Interaction ι) (p : Nat) :
    Option (ι × Nat) :=
  (Δ.unlinked P)[p]?.bind fun u => Δ.instances[u.inst]?.map fun i => (i, u.pos)

/-- **The decorated pairs** (Section 7.8): two places of the decorations of shapes whose original
positions form an outer pair. -/
def decoratedPairs (P : ι → Clause Symbol) (R : Symbol → Prop) (I : ι × Nat → ι × Nat → Prop)
    (q q' : Shape P R I × Nat) : Prop :=
  ∃ r r', origin P q.1.1 q.2 = some r ∧ origin P q'.1.1 q'.2 = some r' ∧ OuterPair P R I r r'

/-- **Two copies joined by one link** (Section 7.8): the shapes `k` and `k'` as two instances, with
one link from the place `p` of the first to the place `p'` of the second. -/
def pairing {P : ι → Clause Symbol} {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}
    (k k' : Shape P R I) (p p' : Nat) : TranscendentalSyntax.Interaction (Shape P R I) where
  instances := [k, k']
  links := [(⟨0, p⟩, ⟨1, p'⟩)]

/-- **The expansion** of an interaction of shapes (Section 7.8): each instance is replaced by a copy
of its shape, and each link at the place `p` of an instance is attached to the `p`-th unlinked
occurrence of the copy. This is the core's `Staging.expand`, for the staged programme with an
empty rest whose pieces are the shapes, read back on the indices of `P`. -/
def expanded (P : ι → Clause Symbol) {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}
    (ε : TranscendentalSyntax.Interaction (Shape P R I)) : TranscendentalSyntax.Interaction ι :=
  (Staging.expand P Subtype.val (ε.reindex (Sum.inr (α := Empty)))).reindex
    (Sum.elim Empty.elim id)

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}

/-- The place `p` has the original position `(i, q)` when the `p`-th unlinked occurrence of `Δ`
lies at an instance of `i`, at the place `q`. -/
theorem origin_eq_some {Δ : TranscendentalSyntax.Interaction ι} {p : Nat} {i : ι} {q : Nat} :
    origin P Δ p = some (i, q) ↔
      ∃ u, (Δ.unlinked P)[p]? = some u ∧ Δ.instances[u.inst]? = some i ∧ u.pos = q := by
  constructor
  · intro h
    obtain ⟨u, hu, h'⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨j, hj, hji⟩ := Option.map_eq_some_iff.1 h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hji
    exact ⟨u, hu, hj, rfl⟩
  · rintro ⟨u, hu, hi, rfl⟩
    simp [origin, hu, hi]

/-- Reading the direct programme with an empty rest back on the indices of `P` keeps the
clauses. -/
theorem direct_empty (P : ι → Clause Symbol) :
    ∀ i : Empty ⊕ ι, P (Sum.elim Empty.elim id i) = Staging.direct Empty.elim P i
  | .inl e => e.elim
  | .inr _ => rfl

/-- **The expansion shows at the image of a place the literal of its original position**: at the
occurrence of the copy of `k` to which the place `p` of an instance of `k` goes. -/
theorem literal_expanded_image {ε : TranscendentalSyntax.Interaction (Shape P R I)} {n p : Nat}
    {k : Shape P R I} (hk : ε.instances[n]? = some k) {r : ι × Nat}
    (hr : origin P k.1 p = some r) :
    (expanded P ε).literal P
        (Staging.image P Subtype.val (ε.reindex (Sum.inr (α := Empty))) ⟨n, p⟩) =
      literalAt P r.1 r.2 := by
  obtain ⟨i, q⟩ := r
  obtain ⟨u, hu, hi, rfl⟩ := origin_eq_some.1 hr
  have hs : (ε.reindex (Sum.inr (α := Empty))).instances[n]? = some (Sum.inr k) := by simp [hk]
  rw [Staging.image_inr hs hu, expanded, Interaction.literal_reindex (direct_empty P),
    Staging.literal_expand_inr hs (List.getElem?_eq_some_iff.1 hi).1, literal_eq_literalAt hi]

/-- The links of a shape join its instances. -/
theorem shape_inst_lt (k : Shape P R I) {u : Occurrence} (hu : u ∈ k.1.endpoints) :
    u.inst < k.1.instances.length := by
  obtain ⟨l, hl, rfl | rfl⟩ := Interaction.mem_endpoints.1 hu
  · exact (k.2.1.matching.inst_lt hl).1
  · exact (k.2.1.matching.inst_lt hl).2

/-! ## (H) fails on an unsolvable shape -/

/-- **A shape that is not solvable violates (H)** (Section 7.8, Proposition 7.15(1): "either a
component ... is not solvable, and `P` violates (H) on `R`"), as a shape is a matching. -/
theorem not_satisfiesH_of_shape (k : Shape P R I) (hk : ¬ k.1.Solvable P) : ¬ SatisfiesH P R :=
  fun hH => hk (hH _ k.2.1.matching)

/-! ## Decorations -/

variable [DecidableEq Symbol]

variable (P R I) in
/-- **The decorations** (Section 7.8): the clause of a shape is its resolvent, the items of its
unlinked occurrences, renamed apart by instance, under the principal unifier of its equations. -/
def decorations (k : Shape P R I) : Clause Symbol :=
  k.1.resolvent P

/-- The place `p` of the decoration of `k` shows the item of the `p`-th unlinked occurrence of
`k`, renamed apart, under the unifier of `k`. -/
theorem getElem?_decorations (k : Shape P R I) (p : Nat) :
    (decorations P R I k)[p]? =
      (k.1.unlinked P)[p]?.bind (k.1.itemWith P ((k.1.unifier P).getD Term.var)) :=
  Interaction.getElem?_resolventWith P k.1 _ p

/-- A place with an original position holds an item of the decorations, at an instance of an
interaction of shapes read as a staged interaction. -/
theorem exists_item_of_origin {ε : TranscendentalSyntax.Interaction (Shape P R I)}
    {o : Occurrence} {k : Shape P R I} (hk : ε.instances[o.inst]? = some k) {r : ι × Nat}
    (hr : origin P k.1 o.pos = some r) :
    ∃ x, (ε.reindex (Sum.inr (α := Empty))).item (Staging.staged Empty.elim P Subtype.val) o =
      some x := by
  obtain ⟨i, q⟩ := r
  obtain ⟨u, hu, -, -⟩ := origin_eq_some.1 hr
  obtain ⟨x, hx⟩ :=
    Interaction.mem_occurrences_iff.1 (Interaction.mem_unlinked.1 (List.mem_of_getElem? hu)).1
  refine ⟨(x.rename (slot u.inst)).subst ((k.1.unifier P).getD Term.var), ?_⟩
  rw [Interaction.item_reindex (Q := Staging.staged Empty.elim P Subtype.val) (e := Sum.inr)
    (P := decorations P R I) (fun _ => rfl)]
  refine Interaction.item_eq_some.2 ⟨k, hk, ?_⟩
  rw [getElem?_decorations, hu, Option.bind_some, Interaction.itemWith, hx, Option.map_some]

/-- The ends of the links of `ε` hold items of the decorations when its links join decorated
pairs. -/
theorem exists_item_of_inner {ε : TranscendentalSyntax.Interaction (Shape P R I)}
    (hJ : ∀ l ∈ ε.links, IsInnerLink (decoratedPairs P R I) ε l) :
    ∀ o ∈ (ε.reindex (Sum.inr (α := Empty))).endpoints, ∃ x,
      (ε.reindex (Sum.inr (α := Empty))).item (Staging.staged Empty.elim P Subtype.val) o =
        some x := by
  intro o ho
  obtain ⟨l, hl, ho⟩ := Interaction.mem_endpoints.1 ho
  obtain ⟨k, k', hk, hk', r, r', hr, hr', -⟩ := hJ l hl
  rcases ho with rfl | rfl
  · exact exists_item_of_origin hk hr
  · exact exists_item_of_origin hk' hr'

/-! ## Expansion -/

omit [DecidableEq Symbol] in
/-- **The expansion is a matching of `P` on `R`** (Appendix A.6, in the proof of (2): "each
matching of `P^dec` for this partner set expands into a matching of `P`"), when the links of `ε`
join decorated pairs and no occurrence of `ε` lies in two links. -/
theorem isMatching_expanded {ε : TranscendentalSyntax.Interaction (Shape P R I)}
    (hJ : ∀ l ∈ ε.links, IsInnerLink (decoratedPairs P R I) ε l) (hd : ε.endpoints.Nodup) :
    IsMatching P R (expanded P ε) where
  partners := by
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨n, k, hk, l', hl', rfl⟩ := Staging.mem_copyLinks.1 hl
      obtain ⟨a, b, ha, hb, hR, hc⟩ := k.2.1.matching.partners l' hl'
      refine ⟨a, b, ?_, ?_, hR, hc⟩
      · rw [expanded, Interaction.literal_reindex (direct_empty P)]
        exact (Staging.literal_expand_inr hk (Interaction.inst_lt_of_literal_eq_some ha)).trans ha
      · rw [expanded, Interaction.literal_reindex (direct_empty P)]
        exact (Staging.literal_expand_inr hk (Interaction.inst_lt_of_literal_eq_some hb)).trans hb
    · obtain ⟨⟨⟨n, p⟩, ⟨n', p'⟩⟩, hl₀, rfl⟩ := List.mem_map.1 hl
      obtain ⟨k, k', hk, hk', r, r', hr, hr', ⟨a, b, ha, hb, hR, hc⟩, -⟩ := hJ _ hl₀
      exact ⟨a, b, (literal_expanded_image hk hr).trans ha,
        (literal_expanded_image hk' hr').trans hb, hR, hc⟩
  disjoint := by
    classical
    exact Staging.nodup_endpoints_expand (exists_item_of_inner hJ) hd
      (fun k _ hu => shape_inst_lt k hu) fun k => k.2.1.matching.disjoint

/-- **(H) for `P` makes the interactions of decorations solvable** (Section 7.8): an interaction of
shapes whose links join decorated pairs, no occurrence lying in two links, is solvable for the
decorations, as its expansion is a matching of `P` and expansion reflects solvability. -/
theorem solvable_of_satisfiesH (hH : SatisfiesH P R)
    {ε : TranscendentalSyntax.Interaction (Shape P R I)}
    (hJ : ∀ l ∈ ε.links, IsInnerLink (decoratedPairs P R I) ε l) (hd : ε.endpoints.Nodup) :
    ε.Solvable (decorations P R I) := by
  have h := hH _ (isMatching_expanded hJ hd)
  rw [expanded, Interaction.solvable_reindex_iff (direct_empty P),
    Staging.solvable_expand_iff (exists_item_of_inner hJ) (fun k => hH _ k.2.1.matching)
      (fun k _ hu => shape_inst_lt k hu)] at h
  exact (Interaction.solvable_reindex_iff (Q := Staging.staged Empty.elim P Subtype.val)
    (e := Sum.inr) (P := decorations P R I) (fun _ => rfl) ε).1 h

/-- **(H) for `P` gives (H) for the decorations, for the decorated pairs** (Proposition 7.15(1),
one direction of the equivalence in its second sentence; Appendix A.6 argues it in the proof of
(2): "so (H) for `P` implies (H) for `P^dec`"). -/
theorem satisfiesHFor_decorations (hH : SatisfiesH P R) :
    SatisfiesHFor (decorations P R I) R (decoratedPairs P R I) :=
  fun _ hε => solvable_of_satisfiesH hH hε.inner hε.matching.disjoint

/-! ## Two copies -/

/-- **Two copies of shapes joined by a decorated pair that are not solvable violate (H)** (Section
7.8, Proposition 7.15(1): "or a link between the exposed occurrences of two components, is not
solvable, and `P` violates (H) on `R`"). -/
theorem not_satisfiesH_of_pairing {k k' : Shape P R I} {p p' : Nat}
    (hJ : decoratedPairs P R I (k, p) (k', p'))
    (hs : ¬ (pairing k k' p p').Solvable (decorations P R I)) : ¬ SatisfiesH P R := by
  intro hH
  refine hs (solvable_of_satisfiesH hH (fun l hl => ?_) ?_)
  · rw [List.mem_singleton.1 hl]
    exact ⟨k, k', rfl, rfl, hJ⟩
  · simp [pairing, Interaction.endpoints]

/-- The place `p` of the decoration of `k` holds a literal with the sign and symbol of the literal
at its original position. -/
theorem exists_literalAt_decorations {k : Shape P R I} {p : Nat} {r : ι × Nat}
    (hr : origin P k.1 p = some r) {a₀ : Literal Symbol} (ha₀ : literalAt P r.1 r.2 = some a₀) :
    ∃ a, literalAt (decorations P R I) k p = some a ∧ a.sign = a₀.sign ∧
      a.symbol = a₀.symbol := by
  obtain ⟨i, q⟩ := r
  obtain ⟨u, hu, hi, rfl⟩ := origin_eq_some.1 hr
  have hx : k.1.item P u = some (.literal a₀) :=
    Interaction.literal_eq_some.1 ((literal_eq_literalAt hi).trans ha₀)
  refine ⟨(a₀.subst fun y => .var (slot u.inst y)).subst ((k.1.unifier P).getD Term.var), ?_,
    rfl, rfl⟩
  rw [literalAt, getElem?_decorations, hu, Option.bind_some, Interaction.itemWith, hx,
    Option.map_some, Option.bind_some]
  rfl

/-- **A decorated pair holds partners** (Section 7.8) when the pairing of two copies of shapes
along it is solvable: its literals keep the signs and symbols of the literals at the original
positions, which are partners on `R`, and a solution of the pairing gives their arguments a common
instance once renamed apart. -/
theorem partners_decoratedPairs {k k' : Shape P R I} {p p' : Nat}
    (hJ : decoratedPairs P R I (k, p) (k', p'))
    (hs : (pairing k k' p p').Solvable (decorations P R I)) :
    ∃ a b, literalAt (decorations P R I) k p = some a ∧
      literalAt (decorations P R I) k' p' = some b ∧ R a.symbol ∧ a.Complementary b := by
  obtain ⟨ρ, hρ⟩ := hs
  obtain ⟨r, r', hr, hr', ⟨a₀, b₀, ha₀, hb₀, hR, hc⟩, -⟩ := hJ
  obtain ⟨a, ha, has, haf⟩ := exists_literalAt_decorations hr ha₀
  obtain ⟨b, hb, hbs, hbf⟩ := exists_literalAt_decorations hr' hb₀
  have h₀ : (pairing k k' p p').literal (decorations P R I) ⟨0, p⟩ = some a :=
    (literal_eq_literalAt rfl).trans ha
  have h₁ : (pairing k k' p p').literal (decorations P R I) ⟨1, p'⟩ = some b :=
    (literal_eq_literalAt rfl).trans hb
  have he := hρ _ (Interaction.mem_equations_of_mem_links (List.mem_singleton_self _)
    (s := a.arg.rename (slot 0)) (t := b.arg.rename (slot 1))
    (by simp [Interaction.argument, h₀]) (by simp [Interaction.argument, h₁]))
  simp only [Term.subst_rename] at he
  refine ⟨a, b, ha, hb, haf ▸ hR, ?_, ?_, _, _, he⟩
  · rw [has, hbs]
    exact hc.1
  · rw [haf, hbf]
    exact hc.2.1

/-- **The decorated pairs form a partner set** (Section 7.8) when every pairing of two copies of
shapes along a decorated pair is solvable: they hold partners (`partners_decoratedPairs`), and they
are symmetric as the outer pairs are. -/
theorem partnerSet_decoratedPairs (hI : PartnerSet P R I)
    (h : ∀ (k k' : Shape P R I) (p p' : Nat), decoratedPairs P R I (k, p) (k', p') →
      (pairing k k' p p').Solvable (decorations P R I)) :
    PartnerSet (decorations P R I) R (decoratedPairs P R I) where
  symm := by
    rintro ⟨k, p⟩ ⟨k', p'⟩ ⟨r, r', hr, hr', ho⟩
    exact ⟨r', r, hr', hr, ho.symm hI⟩
  partners := by
    rintro ⟨k, p⟩ ⟨k', p'⟩ hJ
    exact partners_decoratedPairs hJ (h k k' p p' hJ)

end Matchings
end Contraction
