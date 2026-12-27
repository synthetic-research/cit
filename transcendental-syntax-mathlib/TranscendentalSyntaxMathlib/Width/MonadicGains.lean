import TranscendentalSyntaxMathlib.Width.MarkedContexts
import TranscendentalSyntaxMathlib.Width.MarkedPaths
import TranscendentalSyntaxMathlib.Width.MonadicLinks

/-!
# The gains of row 7

Paper IV (Resources), Theorem 7.12 *Decidable fragments* (RES-082), row 7 of its Table 5, part
*Gains* of its proof in Appendix A.6, "Rows 7 and 8: marked contexts", on the scheme of row 7
(`monadicScheme`) and a tree whose links join partners.

* **The link edges of a link** (`exists_pairEdges_monadic`): the free edges of the core's unifier
  of the pair of literals at its two positions; their ends are local vertices
  (`mem_vertices_of_sideVars`).
* **Gains are differences of levels** (`levelPot`, `placeLink_gain`, `slotEdge_gain`): for a family
  that solves the link, a free edge placed on the link gains the level of the value at its end
  minus that at its start. Both directions of a placed free edge are placed edges
  (`slotEdge_symm`, `slotGraph_adj_dir`).
* **Closings have gain `0` under (H)** (`closing_links`, `closing_solvesLink`,
  `gainOf_closingEdges_eq_zero`): a solution of the closing of a repeat, which (H) gives, solves
  each link of the closing read at the addresses of the tree; the chosen edges of the closing are
  balanced (`closing_balanced`), and each gains a difference of levels, so their gain is `0`. The
  paper splits them into closed walks instead (Appendix A.6, row 7, *Gains*).
* **Profiles and gains of addresses** (`PartnerKey`, `profile_mem`, `natAbs_markedGain_le`): the
  profile of an address lies in any set holding the keys of partners with records of the right
  length and at most one source and one sink; each address other than the root gains at most the
  sum of the largest gains of the free edges of its link.
* **The gain of a path is bounded** (`natAbs_levelPot_sub_le`): under (H), for a family that
  solves every link of the tree, two local vertices joined by a path of placed free edges have
  levels that differ by at most `η (1 + δ + ⋯ + δ^n)`, for `n` a bound on the number of profiles
  and `η` one on the sum of the largest gains of the free edges of one pair: the path is a valid
  marking (`exists_pathMarking_valid`), Lemma 7.10(4) (`markedContexts_four`) gives a tree of at
  most `1 + δ + ⋯ + δ^n` addresses with its gain, and each of its addresses gains at most `η`.

The paper reads the path in a matching and lifts it into a tree covering; here the path lies in a
tree from the start (Proposition 7.5(1)).

Uses, from the core: `Clause`, `FiniteUnification.Solves`, `Interaction.argument_eq_some`,
`Interaction.equations`, `Interaction.links`, `Interaction.literal`,
`Interaction.solves_equations_iff`, `Link`, `Occurrence.inst`, `slot`; `Literal` with `arg`,
`Complementary` and `symbol`; `Term` with `rename`, `subst` and `vars`. From this package:
`Width/AddressTrees.lean` (`AddressTree` with `addresses`, `down`, `index`, `label`, `linkOf_mem`,
`literal_index`, `Partners`, `toInteraction`, `up`, `WellFormed`, `WellFormed.index_root`,
`WellFormed.nodup`, `WellFormed.root_mem` and `WellFormed.tail`), `Width/CycleRankOne.lean`
(`maxPositionsOnR`), `Width/GradedDecision.lean` (`argumentsOnR` and `mem_argumentsOnR`),
`Width/MarkedClosings.lean` (`AddressTree.append_mem_closingAddresses`,
`AddressTree.closing_balanced`, `AddressTree.closingAddresses`, `AddressTree.closingEdges`,
`AddressTree.closingParent` and `AddressTree.mem_closingAddresses`), `Width/MarkedContexts.lean`
(`AddressTree.Cut`, `AddressTree.markedContexts_four` and `AddressTree.MarkingValid.graft`),
`Width/MarkedGrafts.lean` (`AddressTree.Partners.graft` and `AddressTree.WellFormed.graft`),
`Width/MarkedPaths.lean` (`AddressTree.exists_pathMarking_valid`, `AddressTree.SlotEdge`,
`AddressTree.slotGraph`, `edgeBound`, `gainOf_eq_zero_of_balanced`, `natAbs_gainOf_chosenEdges_le`,
`natAbs_le_edgeBound` and `pick_ends`), `Width/MarkedTrees.lean` (`AddressTree.IsRepeat`,
`AddressTree.IsRepeat.key`, `AddressTree.localsAt`, `AddressTree.markedGain`,
`AddressTree.markedGain_eq`, `AddressTree.MarkingValid`, `AddressTree.ownGain`,
`AddressTree.pairEdges`, `AddressTree.profile`, `AddressTree.recordAt`, `AddressTree.subtreeAt`,
`AddressTree.surplusCount`, `chosenEdges`, `gainOf`, `Marking`, `Marking.record`, `placeLink`,
`placeSide`; `MarkingScheme` with `linkEdges` and `vertices`; `SchemeEdge` with `bwd`, `fwd` and
`pick`), `Width/Matchings.lean` (`SatisfiesH`), `Width/MonadicLevels.lean` (`OneVarTerm.Letters` and
`OneVarTerm.levelOf`), `Width/MonadicLinks.lean` (`exists_pairUnifier`, `freeEdge_allowed`,
`freeEdge_values`, `freeEdges`, `mem_sideVars`, `Monadic`, `MonadicPair`, `monadicScheme`,
`pairEdgesOf`, `pairEdgesOf_some`, `pairUnifier`, `pick_gain` and `sideVars`),
`Width/OneVariableTerms.lean` (`OneVarTerm`), `Width/RouteFlows.lean` (`literalAt`),
`Width/ShiftGradedClauses.lean` (`mem_of_literalAt`) and `Width/TreeParts.lean`
(`AddressTree.closing`, `AddressTree.closingLink`, `AddressTree.context`,
`AddressTree.context_down`, `AddressTree.context_label`, `AddressTree.context_up`,
`AddressTree.familyOf`, `AddressTree.isMatching_closing`, `AddressTree.mem_context`,
`AddressTree.SolvesLink`, `AddressTree.subst_familyOf`, `AddressTree.take_append_length` and
`AddressTree.WellFormed.context`). From Mathlib: `Fintype`, `Int.natAbs_sum_le`, `LE.le.trans`,
`le_trans`, `List.mem_toFinset`, `List.toFinset`, `List.toFinset_card_le`, `Relation.ReflTransGen`,
`Relation.ReflTransGen.refl`, `Relation.ReflTransGen.tail`, `SimpleGraph.Adj`,
`SimpleGraph.fromRel_adj`, `SimpleGraph.Reachable`, `smul_eq_mul`, `zero_add`; `Finset` with `card`,
`filter_subset`, `range`, `sum_const`, `sum_le_sum` and `sum_le_sum_of_subset`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification OneVarTerm

universe u v w x

variable {ι : Type u} {Symbol : Type v} [DecidableEq Symbol]
  {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R] {L : List (OneVarTerm Symbol)}

/-- **The potential of a family**: the level of the value of each local vertex. -/
noncomputable def levelPot {α : Type w} (L : List (OneVarTerm Symbol))
    (W : List α → Nat → Term Symbol) (v : List α × Nat) : Int :=
  (levelOf L (W v.1 v.2) : Int)

/-- **A placed free edge gains the difference of the potential**, when the family solves its
link: a free edge of a pair of partners with a monadic unifier, chosen in a direction and placed
on a link with its side `false` at `c` and its side `true` at `a`, gains the potential at its end
minus that at its start. -/
theorem placeLink_gain {α : Type w} (hL : Letters L) {b b' : Literal Symbol}
    (hc : b.Complementary b') {μ : Nat → Term Symbol} (hμ : pairUnifier b b' = some μ)
    (hM : MonadicPair L b b' μ) {e : SchemeEdge (Bool × Nat)} (he : e ∈ freeEdges L μ b b')
    {W : List α → Nat → Term Symbol} {c a : List α} (hW : b.arg.subst (W c) = b'.arg.subst (W a))
    {d : Option Bool} {E : (Bool × Nat) × (Bool × Nat) × Int} (hE : e.pick d = some E) :
    (placeLink c a E).2.2 = levelPot L W (placeLink c a E).2.1 - levelPot L W (placeLink c a E).1 :=
  pick_gain (ρ := fun s => W (if s then a else c)) hL hc hμ hM he hW hE

/-- **The ends of a free edge are local vertices**: a variable of a side of a pair of partners on
`R` is a variable of an argument on `R` of the index of that side. -/
theorem mem_vertices_of_sideVars {j j' : ι} {p p' : Nat} {b b' : Literal Symbol}
    (hb : literalAt P j p = some b) (hb' : literalAt P j' p' = some b') (hR : R b.symbol)
    (hc : b.Complementary b') {u : Bool × Nat} (hu : u ∈ sideVars b b') :
    u.2 ∈ (monadicScheme P R L).vertices (if u.1 then j' else j) := by
  obtain ⟨s, y⟩ := u
  have hu' := mem_sideVars.mp hu
  cases s
  · show y ∈ (argumentsOnR P R j).flatMap Term.vars
    exact List.mem_flatMap.mpr ⟨b.arg, mem_argumentsOnR.mpr ⟨b, mem_of_literalAt hb, hR, rfl⟩, hu'⟩
  · show y ∈ (argumentsOnR P R j').flatMap Term.vars
    exact List.mem_flatMap.mpr
      ⟨b'.arg, mem_argumentsOnR.mpr ⟨b', mem_of_literalAt hb', hc.2.1 ▸ hR, rfl⟩, hu'⟩

namespace AddressTree

section Links

variable {α : Type w} {T : AddressTree ι α}

/-- **The link edges of a link between partners** are the free edges of the core's unifier of the
pair of literals at its two positions. -/
theorem exists_pairEdges_monadic (hp : T.Partners P R) {a : List α} (ha : a ∈ T.addresses)
    (ha₀ : a ≠ []) :
    ∃ b b' μ, literalAt P (T.label a.tail) (T.down a) = some b ∧
      literalAt P (T.label a) (T.up a) = some b' ∧ R b.symbol ∧ b.Complementary b' ∧
        pairUnifier b b' = some μ ∧ T.pairEdges (monadicScheme P R L) a = freeEdges L μ b b' := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ha₀
  obtain ⟨b, b', hb, hb', hR, hc⟩ := hp ha
  obtain ⟨μ, hμ⟩ := exists_pairUnifier hc
  refine ⟨b, b', μ, hb, hb', hR, hc, hμ, ?_⟩
  show pairEdgesOf L (literalAt P (T.label t) (T.down (x :: t)))
    (literalAt P (T.label (x :: t)) (T.up (x :: t))) = _
  rw [hb, hb']
  exact pairEdgesOf_some hμ

/-- The scheme of row 7 has no local edges. -/
theorem localsAt_monadic (T : AddressTree ι α) (m : Marking α) (a : List α) :
    T.localsAt (monadicScheme P R L) m a = [] := by
  simp [localsAt, monadicScheme, chosenEdges]

/-- **Both directions of a placed free edge are placed edges**: on a tree whose links join
partners, a link edge of the scheme of row 7 placed in one direction is also placed in the other.
-/
theorem slotEdge_symm (hp : T.Partners P R) {a : List α} {i : Nat} {d : Bool}
    {v v' : List α × Nat} {k : Int} (h : T.SlotEdge (monadicScheme P R L) a i d (v, v', k)) :
    ∃ k', T.SlotEdge (monadicScheme P R L) a i (!d) (v', v, k') := by
  obtain ⟨ha, ha₀, e, he, hE⟩ := h
  obtain ⟨b, b', μ, -, -, -, -, -, hedges⟩ := exists_pairEdges_monadic (L := L) hp ha ha₀
  have hmem : e ∈ freeEdges L μ b b' := hedges ▸ List.mem_of_getElem? he
  obtain ⟨hf, hb⟩ := freeEdge_allowed hmem
  cases hf' : e.fwd with
  | none => exact absurd hf' hf
  | some kf =>
    cases hb' : e.bwd with
    | none => exact absurd hb' hb
    | some kb =>
      cases d
      · simp only [SchemeEdge.pick, hb', Option.map_some, placeLink, Option.some.injEq,
          Prod.mk.injEq] at hE
        obtain ⟨h₁, h₂, -⟩ := hE
        subst h₁ h₂
        refine ⟨kf, ha, ha₀, e, he, ?_⟩
        simp only [Bool.not_false, SchemeEdge.pick, hf', Option.map_some]
        rfl
      · simp only [SchemeEdge.pick, hf', Option.map_some, placeLink, Option.some.injEq,
          Prod.mk.injEq] at hE
        obtain ⟨h₁, h₂, -⟩ := hE
        subst h₁ h₂
        refine ⟨kb, ha, ha₀, e, he, ?_⟩
        simp only [Bool.not_true, SchemeEdge.pick, hb', Option.map_some]
        rfl

/-- **Each adjacency of the graph of free edges is a placed edge in its direction**, on a tree
whose links join partners. -/
theorem slotGraph_adj_dir (hp : T.Partners P R) {v v' : List α × Nat}
    (h : (T.slotGraph (monadicScheme P R L)).Adj v v') :
    ∃ a i d k, T.SlotEdge (monadicScheme P R L) a i d (v, v', k) := by
  rw [slotGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | ⟨a, i, d, k, hs⟩
  · exact h
  · obtain ⟨k', hs'⟩ := slotEdge_symm hp hs
    exact ⟨a, i, !d, k', hs'⟩

/-- **A placed free edge gains the difference of levels** of a family that solves every link of
the tree: the level of the value at its end minus that at its start. -/
theorem slotEdge_gain (hL : Letters L) (hP : Monadic P R L) (hp : T.Partners P R)
    {W : List α → Nat → Term Symbol} (hW : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P W x t)
    {a : List α} {i : Nat} {d : Bool} {E : (List α × Nat) × (List α × Nat) × Int}
    (h : T.SlotEdge (monadicScheme P R L) a i d E) :
    E.2.2 = levelPot L W E.2.1 - levelPot L W E.1 := by
  obtain ⟨ha, ha₀, e, he, hE⟩ := h
  obtain ⟨b, b', μ, hb, hb', hR, hc, hμ, hedges⟩ := exists_pairEdges_monadic (L := L) hp ha ha₀
  have hmem : e ∈ freeEdges L μ b b' := hedges ▸ List.mem_of_getElem? he
  obtain ⟨E', hE', rfl⟩ := Option.map_eq_some_iff.mp hE
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ha₀
  exact placeLink_gain hL hc hμ (hP hb hb' hR hc hμ) hmem (hW x t ha b b' hb hb') hE'

end Links

/-! ## Closings -/

section Closings

variable {α : Type w} [DecidableEq α] {T : AddressTree ι α}

omit [DecidableEq Symbol] in
/-- **A solution of the closing solves the links of the context and the closing link**: for each
link of the context, and for the new link from the position of the link of the descendant in its
parent `c₀` to the position of the link of `g` in `g`, the family of the context given by the
solution. -/
theorem closing_links (hT : T.WellFormed) {g c₀ : List α} {x' : α} (hg : g ∈ T.addresses)
    (hw : x' :: (c₀ ++ g) ∈ T.addresses) {θ : Nat → Term Symbol}
    (hθ : Solves ((T.closing g c₀ x').equations P) θ) :
    (∀ x t, x :: t ∈ (T.context g c₀ x').addresses →
      (T.context g c₀ x').SolvesLink P ((T.context g c₀ x').familyOf θ) x t) ∧
    ∀ b b' : Literal Symbol, literalAt P (T.label (c₀ ++ g)) (T.down (x' :: (c₀ ++ g))) = some b →
      literalAt P (T.label g) (T.up g) = some b' →
        b.arg.subst ((T.context g c₀ x').familyOf θ c₀) =
          b'.arg.subst ((T.context g c₀ x').familyOf θ []) := by
  have hU := hT.context g c₀ x'
  have hc₀ : c₀ ∈ (T.context g c₀ x').addresses := by
    refine (mem_context hT hg).mpr ⟨hT.tail hw, fun h => ?_⟩
    have hl := h.length_le
    simp only [List.length_cons] at hl
    omega
  have hs := Interaction.solves_equations_iff.mp hθ
  refine ⟨fun x t hxt b b' hb hb' => ?_, fun b b' hb hb' => ?_⟩
  · have hl : ((⟨(T.context g c₀ x').index t, (T.context g c₀ x').down (x :: t)⟩,
        ⟨(T.context g c₀ x').index (x :: t), (T.context g c₀ x').up (x :: t)⟩) : Link) ∈
        (T.closing g c₀ x').links := by
      show _ ∈ (T.context g c₀ x').toInteraction.links ++ [T.closingLink g c₀ x']
      exact List.mem_append_left _ (linkOf_mem hxt)
    have h₁ : (T.closing g c₀ x').literal P
        ⟨(T.context g c₀ x').index t, (T.context g c₀ x').down (x :: t)⟩ = some b := by
      change (T.context g c₀ x').toInteraction.literal P ⟨_, _⟩ = _
      rw [literal_index (hU.tail hxt)]
      exact hb
    have h₂ : (T.closing g c₀ x').literal P
        ⟨(T.context g c₀ x').index (x :: t), (T.context g c₀ x').up (x :: t)⟩ = some b' := by
      change (T.context g c₀ x').toInteraction.literal P ⟨_, _⟩ = _
      rw [literal_index hxt]
      exact hb'
    have e := hs _ hl _ _ (Interaction.argument_eq_some.mpr ⟨b, h₁, rfl⟩)
      (Interaction.argument_eq_some.mpr ⟨b', h₂, rfl⟩)
    simpa only [subst_familyOf] using e
  · have hl : T.closingLink g c₀ x' ∈ (T.closing g c₀ x').links := by
      show _ ∈ (T.context g c₀ x').toInteraction.links ++ [T.closingLink g c₀ x']
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have h₁ : (T.closing g c₀ x').literal P (T.closingLink g c₀ x').1 = some b := by
      change (T.context g c₀ x').toInteraction.literal P
        ⟨(T.context g c₀ x').index c₀, T.down (x' :: (c₀ ++ g))⟩ = _
      rw [literal_index hc₀, context_label]
      exact hb
    have h₂ : (T.closing g c₀ x').literal P (T.closingLink g c₀ x').2 = some b' := by
      have hl' := literal_index (P := P) hU.root_mem (T.up g)
      rw [hU.index_root, context_label, List.nil_append] at hl'
      change (T.context g c₀ x').toInteraction.literal P ⟨0, T.up g⟩ = _
      rw [hl']
      exact hb'
    have e := hs _ hl _ _ (Interaction.argument_eq_some.mpr ⟨b, h₁, rfl⟩)
      (Interaction.argument_eq_some.mpr ⟨b', h₂, rfl⟩)
    have e₁ : (b.arg.rename (slot (T.closingLink g c₀ x').1.inst)).subst θ =
        b.arg.subst ((T.context g c₀ x').familyOf θ c₀) := subst_familyOf θ c₀ b.arg
    have e₂ : (b'.arg.rename (slot (T.closingLink g c₀ x').2.inst)).subst θ =
        b'.arg.subst ((T.context g c₀ x').familyOf θ []) := by
      show (b'.arg.rename (slot 0)).subst θ = _
      rw [← subst_familyOf, hU.index_root]
    exact e₁.symm.trans (e.trans e₂)

/-- **The value at an address of the tree** of the family of the context given by `θ`: for an
address `c ++ g`, the value at the address `c` of the context. -/
def closingValue (T : AddressTree ι α) (g c₀ : List α) (x' : α) (θ : Nat → Term Symbol)
    (a : List α) : Nat → Term Symbol :=
  (T.context g c₀ x').familyOf θ (a.take (a.length - g.length))

variable {V : Type x} [DecidableEq V] {K : MarkingScheme ι V} {m : Marking α}
  {g c₀ : List α} {x' : α}

/-- **The other end of the link of an address of the closing** is an address of the closing, with
the index of the parent of the address in the tree. -/
theorem closingParent_mem (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') {a : List α}
    (ha : a ∈ T.closingAddresses g c₀ x') :
    closingParent g c₀ a ∈ T.closingAddresses g c₀ x' ∧
      T.label (closingParent g c₀ a) = T.label a.tail := by
  obtain ⟨haT, hga, hnd⟩ := mem_closingAddresses.mp ha
  by_cases hag : a = g
  · have e : closingParent g c₀ a = c₀ ++ g := ite_eq_left hag
    rw [e, hag]
    refine ⟨mem_closingAddresses.mpr ⟨hT.tail h.2.2.1, List.suffix_append c₀ g, fun hs => ?_⟩,
      h.key.1⟩
    have hl := hs.length_le
    simp only [List.length_cons] at hl
    omega
  · have e : closingParent g c₀ a = a.tail := ite_eq_right hag
    rw [e]
    refine ⟨mem_closingAddresses.mpr ⟨?_, ?_, fun hs => hnd (hs.trans (List.tail_suffix a))⟩, rfl⟩
    · obtain ⟨y, s, rfl⟩ := List.exists_cons_of_ne_nil fun h0 : a = [] =>
        h.2.1 (List.suffix_nil.mp (h0 ▸ hga))
      exact hT.tail haT
    · obtain ⟨c, rfl⟩ := hga
      obtain ⟨y, s, rfl⟩ := List.exists_cons_of_ne_nil fun h0 : c = [] =>
        hag (by rw [h0, List.nil_append])
      exact List.suffix_append s g

omit [DecidableEq Symbol] in
/-- **A solution of the closing solves the link of each address of the closing**, read at the
addresses of the tree: the link of `g` from `c₀ ++ g`, and that of every other address from its
parent. -/
theorem closing_solvesLink (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x')
    {θ : Nat → Term Symbol} (hθ : Solves ((T.closing g c₀ x').equations P) θ) {a : List α}
    (ha : a ∈ T.closingAddresses g c₀ x') {b b' : Literal Symbol}
    (hb : literalAt P (T.label a.tail) (T.down a) = some b)
    (hb' : literalAt P (T.label a) (T.up a) = some b') :
    b.arg.subst (T.closingValue g c₀ x' θ (closingParent g c₀ a)) =
      b'.arg.subst (T.closingValue g c₀ x' θ a) := by
  obtain ⟨hlinks, hclose⟩ := closing_links hT h.1 h.2.2.1 hθ
  obtain ⟨hk₁, hk₂, -, -, -⟩ := h.key
  by_cases hag : a = g
  · rw [show closingParent g c₀ a = c₀ ++ g from ite_eq_left hag, hag]
    rw [hag] at hb hb'
    have v₁ : T.closingValue g c₀ x' θ (c₀ ++ g) = (T.context g c₀ x').familyOf θ c₀ := by
      simp only [closingValue, take_append_length]
    have v₂ : T.closingValue g c₀ x' θ g = (T.context g c₀ x').familyOf θ [] := by
      simp [closingValue]
    rw [v₁, v₂]
    exact hclose b b' (by rw [hk₁, hk₂]; exact hb) hb'
  · have hc := (mem_closingAddresses.mp ha).2.1
    obtain ⟨c, rfl⟩ := hc
    obtain ⟨y, s, rfl⟩ := List.exists_cons_of_ne_nil fun h0 : c = [] =>
      hag (by rw [h0, List.nil_append])
    have hcU : y :: s ∈ (T.context g c₀ x').addresses :=
      (append_mem_closingAddresses hT h.1).mp ha
    rw [show closingParent g c₀ ((y :: s) ++ g) = s ++ g from ite_eq_right hag]
    have v₁ : T.closingValue g c₀ x' θ (s ++ g) = (T.context g c₀ x').familyOf θ s := by
      simp only [closingValue, take_append_length]
    have v₂ : T.closingValue g c₀ x' θ ((y :: s) ++ g) =
        (T.context g c₀ x').familyOf θ (y :: s) := by
      simp only [closingValue, take_append_length]
    rw [v₁, v₂]
    refine hlinks y s hcU b b' ?_ ?_
    · rw [context_label, context_down]
      exact hb
    · rw [context_label, context_up]
      exact hb'

/-- **Closings have gain `0` under (H)** (proof of row 7, *Gains*): for a valid marking of the
scheme of row 7 on a well-formed tree whose links join partners, the chosen edges of the closing
of a repeat gain `0`. (H) gives a solution of the closing, a matching; each chosen edge gains the
level of the value at its end minus that at its start, and at each end of a chosen edge as many
chosen edges enter as leave (`closing_balanced`). -/
theorem gainOf_closingEdges_eq_zero (hL : Letters L) (hP : Monadic P R L) (hH : SatisfiesH P R)
    (hT : T.WellFormed) (hp : T.Partners P R) (hm : T.MarkingValid (monadicScheme P R L) m)
    (h : T.IsRepeat (monadicScheme P R L) m g c₀ x') :
    gainOf (T.closingEdges (monadicScheme P R L) m g c₀ x') = 0 := by
  obtain ⟨-, -, hk₃, hk₄, -⟩ := h.key
  obtain ⟨θ, hθ⟩ := hH _ (isMatching_closing hT hp h.1 h.2.1 h.2.2.1 ⟨hk₃, hk₄⟩)
  have hedge : ∀ E ∈ T.closingEdges (monadicScheme P R L) m g c₀ x',
      E.2.2 = levelPot L (T.closingValue g c₀ x' θ) E.2.1 -
        levelPot L (T.closingValue g c₀ x' θ) E.1 ∧
      (E.1.1 ∈ T.closingAddresses g c₀ x' ∧
        E.1.2 ∈ (monadicScheme P R L).vertices (T.label E.1.1)) ∧
      (E.2.1.1 ∈ T.closingAddresses g c₀ x' ∧
        E.2.1.2 ∈ (monadicScheme P R L).vertices (T.label E.2.1.1)) := by
    intro E hE
    unfold closingEdges at hE
    rcases List.mem_append.mp hE with hE | hE
    · obtain ⟨a, -, hE⟩ := List.mem_flatMap.mp hE
      obtain ⟨E', hE', -⟩ := List.mem_map.mp hE
      rw [localsAt_monadic] at hE'
      exact absurd hE' List.not_mem_nil
    · obtain ⟨a, ha, hE⟩ := List.mem_flatMap.mp hE
      obtain ⟨E', hE', rfl⟩ := List.mem_map.mp hE
      unfold recordAt chosenEdges at hE'
      obtain ⟨⟨e, d⟩, hed, hpick⟩ := List.mem_filterMap.mp hE'
      have he := (List.of_mem_zip hed).1
      obtain ⟨haT, hga, -⟩ := mem_closingAddresses.mp ha
      have ha₀ : a ≠ [] := fun h0 => h.2.1 (List.suffix_nil.mp (h0 ▸ hga))
      obtain ⟨b, b', μ, hb, hb', hR, hc, hμ, hedges⟩ :=
        exists_pairEdges_monadic (L := L) hp haT ha₀
      have hmem : e ∈ freeEdges L μ b b' := hedges ▸ he
      have hW := closing_solvesLink hT h hθ ha hb hb'
      obtain ⟨hpar, hlab⟩ := closingParent_mem hT h ha
      obtain ⟨-, -, -, -, hsrc, hdst, -⟩ := freeEdge_values hL hc hμ (hP hb hb' hR hc hμ) hmem
      have hend : ∀ u ∈ sideVars b b', (placeSide (closingParent g c₀ a) a u).1 ∈
          T.closingAddresses g c₀ x' ∧ (placeSide (closingParent g c₀ a) a u).2 ∈
            (monadicScheme P R L).vertices (T.label (placeSide (closingParent g c₀ a) a u).1) := by
        intro u hu
        have hv := mem_vertices_of_sideVars (L := L) hb hb' hR hc hu
        obtain ⟨s, y⟩ := u
        cases s
        · exact ⟨hpar, by rw [show (placeSide (closingParent g c₀ a) a (false, y)).1 =
            closingParent g c₀ a from rfl, hlab]; exact hv⟩
        · exact ⟨ha, hv⟩
      have hpick' : e.pick d = some E' := hpick
      obtain ⟨h₁, h₂⟩ := pick_ends hpick'
      refine ⟨placeLink_gain hL hc hμ (hP hb hb' hR hc hμ) hmem hW hpick', ?_, ?_⟩
      · show (placeSide (closingParent g c₀ a) a E'.1).1 ∈ T.closingAddresses g c₀ x' ∧
          (placeSide (closingParent g c₀ a) a E'.1).2 ∈ (monadicScheme P R L).vertices
            (T.label (placeSide (closingParent g c₀ a) a E'.1).1)
        rcases h₁ with h₁ | h₁ <;> rw [h₁]
        · exact hend _ hsrc
        · exact hend _ hdst
      · show (placeSide (closingParent g c₀ a) a E'.2.1).1 ∈ T.closingAddresses g c₀ x' ∧
          (placeSide (closingParent g c₀ a) a E'.2.1).2 ∈ (monadicScheme P R L).vertices
            (T.label (placeSide (closingParent g c₀ a) a E'.2.1).1)
        rcases h₂ with h₂ | h₂ <;> rw [h₂]
        · exact hend _ hsrc
        · exact hend _ hdst
  refine gainOf_eq_zero_of_balanced _ (fun E hE => (hedge E hE).1) fun E hE v hv => ?_
  have hv' : v.1 ∈ T.closingAddresses g c₀ x' ∧
      v.2 ∈ (monadicScheme P R L).vertices (T.label v.1) := by
    rcases hv with rfl | rfl
    · exact (hedge E hE).2.1
    · exact (hedge E hE).2.2
  exact (closing_balanced hT hm h hv'.1 hv'.2).symm

omit [DecidableEq Symbol] [DecidablePred R] in
/-- **Cuts keep the tree well formed, with links between partners and a valid marking.** -/
theorem cut_invariant (hT : T.WellFormed) (hp : T.Partners P R) (hm : T.MarkingValid K m)
    {q : AddressTree ι α × Marking α} (hq : Relation.ReflTransGen (Cut K) (T, m) q) :
    q.1.WellFormed ∧ q.1.Partners P R ∧ q.1.MarkingValid K q.2 := by
  induction hq with
  | refl => exact ⟨hT, hp, hm⟩
  | tail _ hc ih =>
    obtain ⟨hT', hp', hm'⟩ := ih
    obtain ⟨g, c₀, x', hr, rfl⟩ := hc
    exact ⟨WellFormed.graft hT' hr, Partners.graft hp' hr, MarkingValid.graft hT' hm' hr⟩

end Closings

end AddressTree

/-! ## Profiles and gains of addresses -/

/-- **A key of partners**: two positions whose literals are partners on `R`; the key of the link
of an address of a tree whose links join partners. -/
def PartnerKey (P : ι → Clause Symbol) (R : Symbol → Prop) (k : ι × Nat × ι × Nat) : Prop :=
  ∃ b b', literalAt P k.1 k.2.1 = some b ∧ literalAt P k.2.2.1 k.2.2.2 = some b' ∧ R b.symbol ∧
    b.Complementary b'

namespace AddressTree

variable {α : Type w} [DecidableEq α] {T : AddressTree ι α} {V : Type x} [DecidableEq V]
  {K : MarkingScheme ι V} {m : Marking α}

omit [DecidableEq Symbol] [DecidablePred R] in
/-- **The profiles of a marking with one choice for each link edge, at most one source and at
most one sink** lie in any set holding the keys of partners with records of the length of their
link edges and at most one source and one sink. -/
theorem profile_mem (hp : T.Partners P R)
    (hlen : ∀ a, (m.record a).length = (T.pairEdges K a).length)
    (hs : ∀ s, T.surplusCount K m s T.addresses.toFinset ≤ 1)
    {Q : Finset ((ι × Nat × ι × Nat) × List (Option Bool) × Nat × Nat)}
    (hQ : ∀ k r s₀ s₁, PartnerKey P R k →
      r.length = (K.linkEdges k.1 k.2.1 k.2.2.1 k.2.2.2).length → s₀ ≤ 1 → s₁ ≤ 1 →
        (k, r, s₀, s₁) ∈ Q)
    {a : List α} (ha : a ∈ T.addresses) (ha₀ : a ≠ []) : T.profile K m a ∈ Q := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ha₀
  have hsub : ∀ s, T.surplusCount K m s (T.subtreeAt (x :: t)) ≤ 1 := by
    intro s
    refine le_trans ?_ (hs s)
    unfold surplusCount subtreeAt
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact hQ _ _ _ _ (hp ha) (hlen _) (hsub false) (hsub true)

omit [DecidableEq α] [DecidableEq V] in
/-- **Each address gains at most `η`**, and a marked tree at most `η` times its number of
addresses: in the scheme of row 7, an address other than the root gains only through the record
of its link, at most the sum of the largest gains of the free edges of its pair. -/
theorem natAbs_markedGain_le (hT : T.WellFormed) (hp : T.Partners P R) (m : Marking α) {η : Nat}
    (hη : ∀ k, PartnerKey P R k →
      (((monadicScheme P R L).linkEdges k.1 k.2.1 k.2.2.1 k.2.2.2).map edgeBound).sum ≤ η) :
    (T.markedGain (monadicScheme P R L) m).natAbs ≤ T.addresses.length * η := by
  classical
  have hown : ∀ a ∈ T.addresses.toFinset,
      (T.ownGain (monadicScheme P R L) m a).natAbs ≤ η := by
    intro a ha
    have hg0 : gainOf (T.localsAt (monadicScheme P R L) m a) = 0 := by
      rw [localsAt_monadic]
      rfl
    unfold ownGain
    rw [hg0, zero_add]
    by_cases ha₀ : a = []
    · simp only [ha₀, ↓reduceIte, Int.natAbs_zero]
      exact Nat.zero_le _
    · simp only [ha₀, ↓reduceIte]
      obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ha₀
      show (gainOf (chosenEdges (T.pairEdges (monadicScheme P R L) (x :: t))
        (m.record (x :: t)))).natAbs ≤ η
      exact (natAbs_gainOf_chosenEdges_le edgeBound fun e _ d F h => natAbs_le_edgeBound h).trans
        (hη (T.label t, T.down (x :: t), T.label (x :: t), T.up (x :: t))
          (hp (List.mem_toFinset.mp ha)))
  rw [markedGain_eq hT.nodup]
  calc (∑ a ∈ T.addresses.toFinset, T.ownGain (monadicScheme P R L) m a).natAbs
      ≤ ∑ a ∈ T.addresses.toFinset, (T.ownGain (monadicScheme P R L) m a).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ _a ∈ T.addresses.toFinset, η := Finset.sum_le_sum hown
    _ = T.addresses.toFinset.card * η := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ T.addresses.length * η := Nat.mul_le_mul_right _ (List.toFinset_card_le _)

omit [DecidableEq α] in
/-- **The gain of a path is bounded** (proof of row 7, *Gains*): under (H), for a family that
solves every link of a well-formed tree whose links join partners, two local vertices joined by a
path of placed free edges have levels that differ by at most `η (1 + δ + ⋯ + δ^n)`, when the
profiles of keys of partners lie in a set of at most `n`, and the largest gains of the free edges
of a pair of partners add up to at most `η`. The path is a valid marking with at most one source
and at most one sink; Lemma 7.10(4) gives a tree of at most `1 + δ + ⋯ + δ^n` addresses with its
gain, closings having gain `0` under (H). -/
theorem natAbs_levelPot_sub_le [Fintype ι] (hL : Letters L) (hP : Monadic P R L)
    (hH : SatisfiesH P R) (hT : T.WellFormed) (hp : T.Partners P R)
    {W : List α → Nat → Term Symbol} (hW : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P W x t)
    {Q : Finset ((ι × Nat × ι × Nat) × List (Option Bool) × Nat × Nat)} {n : Nat}
    (hQn : Q.card ≤ n)
    (hQ : ∀ k r s₀ s₁, PartnerKey P R k →
      r.length = ((monadicScheme P R L).linkEdges k.1 k.2.1 k.2.2.1 k.2.2.2).length →
        s₀ ≤ 1 → s₁ ≤ 1 → (k, r, s₀, s₁) ∈ Q)
    {η : Nat} (hη : ∀ k, PartnerKey P R k →
      (((monadicScheme P R L).linkEdges k.1 k.2.1 k.2.2.1 k.2.2.2).map edgeBound).sum ≤ η)
    {y₀ y₁ : List α × Nat} (hr : (T.slotGraph (monadicScheme P R L)).Reachable y₀ y₁) :
    (levelPot L W y₁ - levelPot L W y₀).natAbs ≤
      η * ∑ i ∈ Finset.range (n + 1), maxPositionsOnR P R ^ i := by
  classical
  obtain ⟨m, hm, hs, hg, hlen⟩ := exists_pathMarking_valid (K := monadicScheme P R L) hT
    (fun v v' h => slotGraph_adj_dir hp h) (levelPot L W)
    (fun a i d E h => slotEdge_gain hL hP hp hW h) hr
  obtain ⟨T₁, m₁, -, -, hT₁, hp₁, -, -, hg₁, -, hlen₁⟩ := markedContexts_four hT hp hm hs hQn
    (fun a ha ha₀ => profile_mem hp hlen hs hQ ha ha₀)
    (fun q hq g c₀ x' hr' => by
      obtain ⟨hT', hp', hm'⟩ := cut_invariant hT hp hm hq
      exact gainOf_closingEdges_eq_zero hL hP hH hT' hp' hm' hr')
  rw [← hg, ← hg₁]
  calc (T₁.markedGain (monadicScheme P R L) m₁).natAbs ≤ T₁.addresses.length * η :=
        natAbs_markedGain_le hT₁ hp₁ m₁ hη
    _ ≤ (∑ i ∈ Finset.range (n + 1), maxPositionsOnR P R ^ i) * η :=
        Nat.mul_le_mul_right _ hlen₁
    _ = η * ∑ i ∈ Finset.range (n + 1), maxPositionsOnR P R ^ i := Nat.mul_comm _ _

end AddressTree

end Matchings
end Contraction
