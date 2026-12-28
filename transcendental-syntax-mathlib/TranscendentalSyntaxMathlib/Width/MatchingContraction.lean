import TranscendentalSyntax.Staging.Contraction
import TranscendentalSyntaxMathlib.Width.Decorations

/-!
# Contracting matchings into decorations

The second sentence of Proposition 7.15(1) "Contraction" (RES-083) of Paper IV (Resources),
Section 7.8 ("Reductions"): "either a component, or a link between the exposed occurrences of two
components, is not solvable, and `P` violates (H) on `R`; or `P` satisfies (H) on `R` exactly when
the programme of the decorations ... does, for the outer pairs". `Width/Decorations.lean` gives the
decorations, the direction from `P` to them and the two failures; this module gives the converse
direction, by the contraction of Appendix A.6 ("Reductions"), and the sentence as a whole.

* **A matching on the direct programme** (`toDirect`): a matching `Γ` of `P`, read as an
  interaction over the core's direct programme with an empty rest (`Staging.direct`), each of its
  instances an instance of the first stage.
* **Components as blocks** (`isShape_blockOf`, `shapeAt`): along the inner links of `Γ` for `I`
  (`IsInnerLink`), the core's units of the direct reading (`Staging.ByLinks`) are the components
  of `Γ`, and the block of each, its instances with the inner links between them, is a shape when
  `Γ` is a connected matching.
* **The contraction** (`contraction`, `contractedShapes`): the core's contraction along the inner
  links (`Staging.ByLinks.Contraction`) whose piece for each component is its own block, through the
  identity of its places. It has one instance of a shape for each component, and each link of `Γ`
  that is not inner goes to the places of the decorations that hold its ends.
* **The contraction is a matching for the decorated pairs** (`origin_occ`,
  `isInnerLink_contractedShapes`, `isMatchingFor_contractedShapes`): the end of a link that is not
  inner goes to a place whose original position is its own, so the link joins a decorated pair,
  the two positions being partners but not a pair of `I`; and no occurrence lies in two links. When
  every pairing is solvable, a decorated pair holds partners (`partners_decoratedPairs`), and these
  facts make the contraction a matching for the decorated pairs.
* **The converse direction** (`solvable_of_satisfiesHFor`, `satisfiesH_of_satisfiesHFor`): when
  every shape and every pairing is solvable, (H) for the decorations, for the decorated pairs,
  gives (H) for `P`. By `satisfiesH_iff_connected` only connected matchings matter; the contraction
  of one is solvable for the decorations, so is its expansion, as the pieces are solvable
  (`Staging.solvable_expand_iff`), and so is the matching, which is isomorphic to the expansion of
  its contraction (`Staging.ByLinks.Contraction.iso`).
* **The second sentence** (`satisfiesH_iff_satisfiesHFor`, `violatesH_or_satisfiesH_iff`): with
  `Width/Decorations.lean`, either a shape or a pairing is not solvable and `P` violates (H), or
  `P` satisfies (H) exactly when the decorations do, for the decorated pairs.

Nothing here asks that `I` be a partner set: the paper takes an inner partner set, but these
theorems hold for any relation on positions, as no step uses that `I` is symmetric or that its
pairs are partners. The readings of `Width/Decorations.lean` hold here: the decoration of a
component is its whole resolvent, and the programme of the decorations is indexed by all shapes,
not by the finitely many components that bounded size leaves; nothing here uses boundedness.

Uses, from the core: `Clause`; `Link`; `Occurrence` with `inst`, `pos` and `relabel`;
`Interaction` with `instances`, `links`, `endpoints`, `unlinked`, `reindex`, `Admissible` (with
the fields `nonempty` and `complementary`) and `Solvable`, and `Interaction.mem_endpoints`,
`Interaction.Admissible.inst_lt_of_mem_endpoints`, `Interaction.admissible_reindex_iff` and
`Interaction.solvable_reindex_iff`; `Interaction.Iso.refl` and `Interaction.Iso.solvable_iff`; from
`Staging/Staging.lean`, `Staging.direct` and `Staging.staged`; from `Staging/Expansion.lean`,
`Staging.solvable_expand_iff`; from `Staging/Blocks.lean`, `Staging.IsInr`, `Staging.ByLinks.Inner`,
`Staging.ByLinks.lead`, `Staging.ByLinks.unitIndex`, `Staging.ByLinks.toBlock`,
`Staging.ByLinks.blockOf`, `Staging.ByLinks.admissible_blockOf`,
`Staging.ByLinks.mem_blockOf_links`, `Staging.ByLinks.same_of_inner`, `Staging.ByLinks.Same.trans`
and `Staging.ByLinks.getElem?_blockOf_place`; from `Staging/Contraction.lean`,
`Staging.ByLinks.Contraction` with the fields `pick`, `fwd`, `bwd`, `pick_inl`, `fwd_inl`,
`bwd_inl` and `inr`, and `occ`, `contracted`, `iso`, `lead_facts`, `getElem?_contracted`,
`mem_contracted_links`, `mem_unlinked_of_not_inner`, `nodup_endpoints_contracted` and
`exists_item_contracted` in its namespace. From this package: `Width/Decorations.lean` (`Shape`,
`origin`, `origin_eq_some`, `decoratedPairs`, `pairing`, `decorations`, `shape_inst_lt`,
`not_satisfiesH_of_shape`, `not_satisfiesH_of_pairing`, `satisfiesHFor_decorations`,
`partners_decoratedPairs`), `Width/PartnerSetMatchings.lean` (`IsMatchingFor` with the fields
`matching` and `inner`, `SatisfiesHFor`), `Width/InnerComponents.lean` (`IsInnerLink`),
`Width/MatchingComponents.lean` (`satisfiesH_iff_connected`, `IsMatching.inst_lt`),
`Width/Matchings.lean` (the fields `partners` and `disjoint` of a matching, `Connected`,
`SatisfiesH`, `admissible_iff`) and `Width/RouteFlows.lean` (`literal_eq_literalAt`). From Lean's
library, besides the rules of equality and of the connectives: `DecidableEq`, `id`, `Empty` and
`Empty.elim`, `Sum.elim`, `Sum.inr`, `Sum.inr.inj`, `Subtype.val`, `Option.map`, `Classical.em`,
`Classical.byContradiction`, `List.idxOf`, `List.idxOf_lt_length_of_mem`, `List.getElem_idxOf`,
`List.getElem?_eq_getElem`, `List.getElem?_eq_some_iff`, `List.getElem?_map`, `List.length_map`,
`List.length_pos_iff`, `List.map_map` and `List.map_id`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## A matching on the direct programme -/

/-- **A matching read on the direct programme** with an empty rest: its instances, each an
instance of the first stage, and its links. -/
abbrev toDirect (Γ : TranscendentalSyntax.Interaction ι) :
    TranscendentalSyntax.Interaction (Empty ⊕ ι) :=
  Γ.reindex Sum.inr

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}
  {Γ : TranscendentalSyntax.Interaction ι}

/-- The instances of the direct reading are those of `Γ`, as instances of the first stage. -/
theorem getElem?_toDirect (n : Nat) :
    (toDirect Γ).instances[n]? = Γ.instances[n]?.map Sum.inr :=
  List.getElem?_map

/-- The direct reading has as many instances as `Γ`. -/
theorem length_toDirect : (toDirect Γ).instances.length = Γ.instances.length :=
  List.length_map _

/-- Each instance of the direct reading is an instance of the first stage. -/
theorem isInr_toDirect {n : Nat} (hn : n < Γ.instances.length) : Staging.IsInr (toDirect Γ) n :=
  ⟨Γ.instances[n], by rw [getElem?_toDirect, List.getElem?_eq_getElem hn]; rfl⟩

/-- The direct reading of an admissible interaction on `R` is admissible on `R`. -/
theorem admissible_toDirect (hΓ : Γ.Admissible P R) :
    (toDirect Γ).Admissible (Staging.direct Empty.elim P) R :=
  (Interaction.admissible_reindex_iff (Q := Staging.direct Empty.elim P) (e := Sum.inr) (P := P)
    (fun _ => rfl) R Γ).2 hΓ

/-! ## Components as blocks -/

/-- **The block of a component is a shape** (Section 7.8): along the inner links of a connected
matching `Γ` for `I`, the block of an instance, its component with the inner links between its
instances, is a connected matching for `I`. -/
theorem isShape_blockOf (hΓ : Γ.Admissible P R) {s : Nat} (hs : s < Γ.instances.length) :
    IsMatchingFor P R I (Staging.ByLinks.blockOf (IsInnerLink I Γ) (toDirect Γ) s) ∧
      Connected (Staging.ByLinks.blockOf (IsInnerLink I Γ) (toDirect Γ) s) := by
  have hδ := admissible_toDirect hΓ
  have hs' := isInr_toDirect hs
  obtain ⟨hm, hc⟩ := admissible_iff.1 (Staging.ByLinks.admissible_blockOf
    (L := IsInnerLink I Γ) (A := R) hδ (fun l hl _ => by
      obtain ⟨a, -, ha, -, hR, -⟩ := hδ.complementary l hl
      exact ⟨a, ha, hR⟩) hs')
  refine ⟨⟨hm, fun l' hl' => ?_⟩, hc⟩
  obtain ⟨l, hl, hi, hsl, rfl⟩ := Staging.ByLinks.mem_blockOf_links.1 hl'
  obtain ⟨i, i', h₁, h₂, hI⟩ := hi.2.2
  have hsl' := hsl.trans (Staging.ByLinks.same_of_inner hl hi)
  exact ⟨i, i', Staging.ByLinks.getElem?_blockOf_place hs' hsl
      (by rw [getElem?_toDirect, h₁]; rfl),
    Staging.ByLinks.getElem?_blockOf_place hs' hsl' (by rw [getElem?_toDirect, h₂]; rfl), hI⟩

variable (I) in
/-- **The shape of the component of instance `s`** of a connected matching `Γ`: its block along the
inner links, and that of instance `0` when `s` is not an instance of `Γ`. -/
noncomputable def shapeAt (hΓ : Γ.Admissible P R) (s : Nat) : Shape P R I :=
  if h : s < Γ.instances.length then
    ⟨Staging.ByLinks.blockOf (IsInnerLink I Γ) (toDirect Γ) s, isShape_blockOf hΓ h⟩
  else
    ⟨Staging.ByLinks.blockOf (IsInnerLink I Γ) (toDirect Γ) 0,
      isShape_blockOf hΓ (List.length_pos_iff.2 hΓ.nonempty)⟩

/-- At an instance, the shape is the block of its component. -/
theorem shapeAt_val (hΓ : Γ.Admissible P R) {s : Nat} (hs : s < Γ.instances.length) :
    (shapeAt I hΓ s).1 = Staging.ByLinks.blockOf (IsInnerLink I Γ) (toDirect Γ) s := by
  simp [shapeAt, hs]

/-! ## The contraction -/

variable (I) in
/-- **The contraction of a connected matching along its inner links** (Section 7.8, Appendix
A.6): the core's contraction along the inner links, whose piece for each component is its own
block, through the identity of its places. -/
noncomputable def contraction (hΓ : Γ.Admissible P R) :
    Staging.ByLinks.Contraction P (IsInnerLink I Γ)
      (Subtype.val : Shape P R I → TranscendentalSyntax.Interaction ι) (toDirect Γ) where
  pick s := .inr (shapeAt I hΓ s)
  fwd _ := id
  bwd _ := id
  pick_inl _ j _ := j.elim
  fwd_inl _ j _ := j.elim
  bwd_inl _ j _ := j.elim
  inr s _ hi _ := ⟨shapeAt I hΓ s, rfl, by
    have hs : s < Γ.instances.length :=
      length_toDirect (Γ := Γ) ▸ (List.getElem?_eq_some_iff.1 hi).1
    rw [shapeAt_val hΓ hs]
    exact ⟨Interaction.Iso.refl _, rfl, rfl⟩⟩

variable (I) in
/-- **The contraction as an interaction of shapes** (Section 7.8): one instance of the shape of
each component, and the links of `Γ` that are not inner, between the places of the decorations
that hold their ends. -/
noncomputable def contractedShapes (hΓ : Γ.Admissible P R) :
    TranscendentalSyntax.Interaction (Shape P R I) :=
  (contraction I hΓ).contracted.reindex (Sum.elim Empty.elim id)

/-- Reading an interaction over a programme with an empty rest back on the second stage and
forth again returns it. -/
theorem reindex_inr_elim {K : Type _} (X : TranscendentalSyntax.Interaction (Empty ⊕ K)) :
    (X.reindex (Sum.elim Empty.elim id)).reindex (Sum.inr (α := Empty)) = X := by
  have h : (Sum.inr ∘ Sum.elim Empty.elim id : Empty ⊕ K → Empty ⊕ K) = id := by
    funext x
    rcases x with e | k
    · exact e.elim
    · rfl
  cases X with
  | mk instances links =>
    show (⟨(instances.map (Sum.elim Empty.elim id)).map Sum.inr, links⟩ :
      TranscendentalSyntax.Interaction (Empty ⊕ K)) = ⟨instances, links⟩
    rw [List.map_map, h, List.map_id]

/-- The contraction is the interaction of shapes, read on the staged programme. -/
theorem reindex_contractedShapes (hΓ : Γ.Admissible P R) :
    (contractedShapes I hΓ).reindex (Sum.inr (α := Empty)) = (contraction I hΓ).contracted :=
  reindex_inr_elim _

/-- **Where an end of a link that is not inner goes** (Section 7.8): to the instance of the
contraction that holds the shape of its component, at the place of the decoration whose original
position is its own. -/
theorem origin_occ (hΓ : Γ.Admissible P R) {l : Link} (hl : l ∈ Γ.links)
    (hni : ¬ Staging.ByLinks.Inner (IsInnerLink I Γ) (toDirect Γ) l) {o : Occurrence}
    (ho : o = l.1 ∨ o = l.2) {i : ι} (hi : Γ.instances[o.inst]? = some i) :
    (contractedShapes I hΓ).instances[((contraction I hΓ).occ o).inst]? =
        some (shapeAt I hΓ (Staging.ByLinks.lead (IsInnerLink I Γ) (toDirect Γ) o.inst)) ∧
      origin P (shapeAt I hΓ (Staging.ByLinks.lead (IsInnerLink I Γ) (toDirect Γ) o.inst)).1
        ((contraction I hΓ).occ o).pos = some (i, o.pos) := by
  have hδ := admissible_toDirect hΓ
  have hoN : o.inst < (toDirect Γ).instances.length :=
    hδ.inst_lt_of_mem_endpoints (Interaction.mem_endpoints.2 ⟨l, hl, ho⟩)
  obtain ⟨h1, h2, h3, -⟩ := Staging.ByLinks.Contraction.lead_facts (L := IsInnerLink I Γ) hoN
  have hs : Staging.ByLinks.lead (IsInnerLink I Γ) (toDirect Γ) o.inst < Γ.instances.length :=
    length_toDirect (Γ := Γ) ▸ h1
  obtain ⟨i₀, hi₀⟩ := isInr_toDirect hs
  refine ⟨?_, ?_⟩
  · show ((contraction I hΓ).contracted.instances.map (Sum.elim Empty.elim id))[
      Staging.ByLinks.unitIndex (IsInnerLink I Γ) (toDirect Γ)
        (Staging.ByLinks.lead (IsInnerLink I Γ) (toDirect Γ) o.inst)]? = _
    rw [List.getElem?_map, (contraction I hΓ).getElem?_contracted h1 h2]
    rfl
  · obtain ⟨k, hk, e, hf, -⟩ := (contraction I hΓ).inr _ i₀ hi₀ h2
    obtain rfl : k = shapeAt I hΓ (Staging.ByLinks.lead (IsInnerLink I Γ) (toDirect Γ) o.inst) :=
      (Sum.inr.inj hk).symm
    have hu := Staging.ByLinks.Contraction.mem_unlinked_of_not_inner hδ hl hni ho hi₀ e
    rw [hf] at hu
    have hocc : ((contraction I hΓ).occ o).pos =
        ((Subtype.val (shapeAt I hΓ
          (Staging.ByLinks.lead (IsInnerLink I Γ) (toDirect Γ) o.inst))).unlinked P).idxOf
          ((Staging.ByLinks.toBlock (IsInnerLink I Γ) (toDirect Γ)
            (Staging.ByLinks.lead (IsInnerLink I Γ) (toDirect Γ) o.inst) o).relabel
              ((contraction I hΓ).fwd
                (Staging.ByLinks.lead (IsInnerLink I Γ) (toDirect Γ) o.inst))) := by
      simp only [Staging.ByLinks.Contraction.occ]
      rfl
    have hidx := List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hu)
    rw [List.getElem_idxOf] at hidx
    rw [hocc, origin_eq_some]
    refine ⟨_, hidx, ?_, rfl⟩
    rw [shapeAt_val hΓ hs]
    exact Staging.ByLinks.getElem?_blockOf_place ⟨i₀, hi₀⟩ h3
      (by rw [getElem?_toDirect, hi]; rfl)

/-- **The links of the contraction join decorated pairs** (Section 7.8): the ends of a link of `Γ`
that is not inner go to places whose original positions are their own, which are partners on `R`
and not a pair of `I`. -/
theorem isInnerLink_contractedShapes (hΓ : Γ.Admissible P R) {l : Link}
    (hl : l ∈ (contractedShapes I hΓ).links) :
    IsInnerLink (decoratedPairs P R I) (contractedShapes I hΓ) l := by
  obtain ⟨l', hl', hni, rfl⟩ := (contraction I hΓ).mem_contracted_links.1 hl
  have hm := (admissible_iff.1 hΓ).1
  obtain ⟨h₁, h₂⟩ := hm.inst_lt hl'
  obtain ⟨hk, hr⟩ := origin_occ hΓ hl' hni (Or.inl rfl) (List.getElem?_eq_getElem h₁)
  obtain ⟨hk', hr'⟩ := origin_occ hΓ hl' hni (Or.inr rfl) (List.getElem?_eq_getElem h₂)
  obtain ⟨a, b, ha, hb, hR, hc⟩ := hm.partners l' hl'
  refine ⟨_, _, hk, hk', _, _, hr, hr', ⟨a, b, ?_, ?_, hR, hc⟩, fun hI => hni
    ⟨isInr_toDirect h₁, isInr_toDirect h₂, _, _, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem h₂, hI⟩⟩
  · exact (literal_eq_literalAt (List.getElem?_eq_getElem h₁)).symm.trans ha
  · exact (literal_eq_literalAt (List.getElem?_eq_getElem h₂)).symm.trans hb

variable [DecidableEq Symbol]

/-- **The contraction is a matching for the decorated pairs** (Section 7.8) when every pairing is
solvable: its links join decorated pairs, which then hold partners, and no occurrence lies in two
links. -/
theorem isMatchingFor_contractedShapes
    (hpair : ∀ (k k' : Shape P R I) (p p' : Nat), decoratedPairs P R I (k, p) (k', p') →
      (pairing k k' p p').Solvable (decorations P R I))
    (hΓ : Γ.Admissible P R) :
    IsMatchingFor (decorations P R I) R (decoratedPairs P R I) (contractedShapes I hΓ) where
  matching :=
    { partners := fun l hl => by
        obtain ⟨k, k', hk, hk', hJ⟩ := isInnerLink_contractedShapes hΓ hl
        obtain ⟨a, b, ha, hb, hR, hc⟩ := partners_decoratedPairs hJ (hpair _ _ _ _ hJ)
        exact ⟨a, b, (literal_eq_literalAt hk).trans ha, (literal_eq_literalAt hk').trans hb, hR,
          hc⟩
      disjoint := (contraction I hΓ).nodup_endpoints_contracted (admissible_toDirect hΓ)
        fun k _ hu => shape_inst_lt k hu }
  inner := fun _ hl => isInnerLink_contractedShapes hΓ hl

/-! ## The converse direction -/

/-- **A connected matching is solvable when the decorations satisfy (H)** (Section 7.8, Appendix
A.6), every shape and every pairing being solvable: its contraction is a matching for the
decorated pairs, so it is solvable; so is its expansion, as the shapes are; and the matching is
isomorphic to the expansion of its contraction. -/
theorem solvable_of_satisfiesHFor (hshape : ∀ k : Shape P R I, k.1.Solvable P)
    (hpair : ∀ (k k' : Shape P R I) (p p' : Nat), decoratedPairs P R I (k, p) (k', p') →
      (pairing k k' p p').Solvable (decorations P R I))
    (hH : SatisfiesHFor (decorations P R I) R (decoratedPairs P R I))
    (hΓ : Γ.Admissible P R) : Γ.Solvable P := by
  have hδ := admissible_toDirect hΓ
  have hrepv : ∀ k : Shape P R I, ∀ u ∈ k.1.endpoints, u.inst < k.1.instances.length :=
    fun k _ hu => shape_inst_lt k hu
  have h := hH _ (isMatchingFor_contractedShapes hpair hΓ)
  rw [← Interaction.solvable_reindex_iff (Q := Staging.staged Empty.elim P Subtype.val)
      (e := Sum.inr) (P := decorations P R I) (fun _ => rfl), reindex_contractedShapes,
    ← Staging.solvable_expand_iff ((contraction I hΓ).exists_item_contracted hδ) hshape hrepv,
    ← ((contraction I hΓ).iso hδ hrepv).solvable_iff] at h
  exact (Interaction.solvable_reindex_iff (Q := Staging.direct Empty.elim P) (e := Sum.inr)
    (P := P) (fun _ => rfl) Γ).1 h

/-- **(H) for the decorations gives (H) for `P`** (Proposition 7.15(1), the converse direction of
the equivalence in its second sentence), when every shape and every pairing is solvable. -/
theorem satisfiesH_of_satisfiesHFor (hshape : ∀ k : Shape P R I, k.1.Solvable P)
    (hpair : ∀ (k k' : Shape P R I) (p p' : Nat), decoratedPairs P R I (k, p) (k', p') →
      (pairing k k' p p').Solvable (decorations P R I))
    (hH : SatisfiesHFor (decorations P R I) R (decoratedPairs P R I)) : SatisfiesH P R :=
  satisfiesH_iff_connected.2 fun _ hm hc =>
    solvable_of_satisfiesHFor hshape hpair hH (admissible_iff.2 ⟨hm, hc⟩)

/-- **`P` satisfies (H) exactly when the decorations do, for the decorated pairs** (Proposition
7.15(1), second sentence, its second case), when every shape and every pairing is solvable. -/
theorem satisfiesH_iff_satisfiesHFor (hshape : ∀ k : Shape P R I, k.1.Solvable P)
    (hpair : ∀ (k k' : Shape P R I) (p p' : Nat), decoratedPairs P R I (k, p) (k', p') →
      (pairing k k' p p').Solvable (decorations P R I)) :
    SatisfiesH P R ↔ SatisfiesHFor (decorations P R I) R (decoratedPairs P R I) :=
  ⟨satisfiesHFor_decorations, satisfiesH_of_satisfiesHFor hshape hpair⟩

variable (P R I) in
/-- **The second sentence of Proposition 7.15(1)** (Section 7.8), for all shapes: either a shape,
or two copies of shapes joined by a decorated pair, are not solvable, and `P` violates (H) on `R`;
or `P` satisfies (H) on `R` exactly when the decorations do, for the decorated pairs. -/
theorem violatesH_or_satisfiesH_iff :
    (((∃ k : Shape P R I, ¬ k.1.Solvable P) ∨
        ∃ (k k' : Shape P R I) (p p' : Nat), decoratedPairs P R I (k, p) (k', p') ∧
          ¬ (pairing k k' p p').Solvable (decorations P R I)) ∧ ¬ SatisfiesH P R) ∨
      (SatisfiesH P R ↔ SatisfiesHFor (decorations P R I) R (decoratedPairs P R I)) := by
  rcases Classical.em ((∃ k : Shape P R I, ¬ k.1.Solvable P) ∨
      ∃ (k k' : Shape P R I) (p p' : Nat), decoratedPairs P R I (k, p) (k', p') ∧
        ¬ (pairing k k' p p').Solvable (decorations P R I)) with h | h
  · refine Or.inl ⟨h, ?_⟩
    rcases h with ⟨k, hk⟩ | ⟨k, k', p, p', hJ, hs⟩
    · exact not_satisfiesH_of_shape k hk
    · exact not_satisfiesH_of_pairing hJ hs
  · refine Or.inr (satisfiesH_iff_satisfiesHFor (fun k => ?_) fun k k' p p' hJ => ?_)
    · exact Classical.byContradiction fun hk => h (Or.inl ⟨k, hk⟩)
    · exact Classical.byContradiction fun hs => h (Or.inr ⟨k, k', p, p', hJ, hs⟩)

end Matchings
end Contraction
