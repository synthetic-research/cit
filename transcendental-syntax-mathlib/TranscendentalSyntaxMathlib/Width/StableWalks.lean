import TranscendentalSyntaxMathlib.Width.Cells
import TranscendentalSyntaxMathlib.Width.StableValues
import TranscendentalSyntaxMathlib.Width.StackRounds

/-!
# Walks in the scheme of row 8

The step of the proof of row 8 of Theorem 7.12 (RES-082) of Paper IV (Resources), Appendix A.6,
"Rows 7 and 8: marked contexts", that turns a walk of the cell graph into a path of the `k`-graph
with strict edges, "whose gain is its number of edges", on a tree whose links join partners.

* **Places as local vertices** (`stackVertexOf`, `termAt_tree`): a place of the interaction of an
  address tree, with a stack, is the local vertex of the scheme of row 8 at the address of its
  instance, with the key of its node and the stack. All the places of one variable of an instance
  have one key, so that the paper's nodes are read on places.
* **Edges of the `k`-graph are placed edges** (`stackEdge_placed`, `reachable_of_stackJoined`): an
  edge of the `k`-graph joins two places of one node, or is a link edge or a child edge of the
  scheme, placed in its direction, of gain `0`. So two vertices joined in the `k`-graph are joined
  in the graph `zeroGraph` of the placed edges of gain `0`.
* **Values along placed edges** (`placedEdge_heightStep`, `treeValue_support`): for a family that
  solves every link, a placed edge keeps or lowers values; along a path of `zeroGraph` every
  vertex has the value of the start.
* **Cell walks give paths** (`exists_stablePath`): when two related places of the tree are joined
  in the `k`-graph from the empty stack, a walk of `n` edges of the cell graph from a place gives
  a path, each of whose steps is a placed edge taken in its direction, with `n` strict edges,
  whose vertices have values no higher than that of the start. Each edge of the cell walk is a
  path of `zeroGraph` between the two related places, then a strict edge to a child. The paper
  deletes the closed parts of the walk; here each part is a path, and the vertices of the later
  parts have lower values, so the parts do not meet.

Uses, from the core: `Clause`, `Occurrence.inst`, `Occurrence.pos`, `ProtectedFork.height`, `slot`,
`slot_inj`; `Term` with `pair`, `rename`, `subst`, `subst_pair`, `symbol` and `var`. From this
package: `Width/AddressTrees.lean` (`AddressTree` with `addresses`, `down`,
`exists_of_literal_eq_some`, `getElem_index`, `index`, `index_inj`, `index_lt`, `label`,
`mem_links`, `Partners`, `toInteraction`, `up`, `WellFormed` and `WellFormed.tail`),
`Width/Cells.lean` (`WalkFrom`), `Width/CycleRankOne.lean` (`argAt_of_literalAt`),
`Width/MarkedChains.lean` (`AddressTree.PlacedEdge`), `Width/MarkedTrees.lean`
(`MarkingScheme.linkEdges`, `MarkingScheme.localEdges`, `placeLocal` and `SchemeEdge.pick`),
`Width/Rounds.lean` (`Address`, `Base.link`, `Base.node`, `IsPlace`, `Related`, `subtermAt`,
`subtermAt_cons_eq_some`; `Place` with `addr`, `child` and `occ`; `TermAt` with `child` and
`isPlace`), `Width/RouteFlows.lean` (`argAt` and `PositionOn`), `Width/StableScheme.lean`
(`childEdge`, `keyOf`, `keyOf_of_pair`, `linkEdge`, `mem_linkEdges`, `mem_localEdges`,
`mem_pairAddresses`, `placedEdge_gain`, `placedEdge_symm`, `stableGain`, `stableScheme`,
`StackVertex` and `strictEdge`), `Width/StableValues.lean` (`AddressTree.placeLink_heightStep`,
`AddressTree.placeLocal_heightStep`, `AddressTree.treeValue`, `HeightStep`, `stackValue` and
`stackValue_keyOf`), `Width/StackRounds.lean` (`StackEdge` with `base` and `child`),
`Width/TreeCoverings.lean` (`subtermAt_rename`) and `Width/TreeParts.lean`
(`AddressTree.SolvesLink`). From Mathlib: `le_refl`, `le_top`, `List.sum_eq_zero`, `lt_irrefl`,
`lt_of_le_of_lt`, `Relation.EqvGen`, `Relation.EqvGen.refl`, `Relation.EqvGen.rel`,
`Relation.EqvGen.symm`, `Relation.EqvGen.trans`; `SimpleGraph` with `Adj`, `Adj.reachable`,
`Dart.adj`, `Dart.toProd`, `fromRel`, `fromRel_adj`, `Reachable`, `Reachable.exists_isPath`,
`Reachable.refl`, `Reachable.symm`, `Reachable.trans`, `top_adj`, `Walk`, `Walk.append`,
`Walk.cons`, `Walk.darts`, `Walk.darts_append`, `Walk.darts_cons`, `Walk.end_mem_support`,
`Walk.IsPath`, `Walk.IsPath.nil`, `Walk.isPath_def`, `Walk.map_cons`, `Walk.mapLe`, `Walk.nil`,
`Walk.support`, `Walk.support_append`, `Walk.support_cons`, `Walk.support_mapLe_eq_support` and
`Walk.support_nil`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork

universe u v w x

variable {ι : Type u} {Symbol : Type v}

/-! ## Walks in a larger graph -/

/-- A walk read in a larger graph has the same pairs of ends of steps. -/
theorem darts_mapLe_toProd {W : Type x} {G G' : SimpleGraph W} (h : G ≤ G') :
    ∀ {u v : W} (p : G.Walk u v),
      (p.mapLe h).darts.map SimpleGraph.Dart.toProd = p.darts.map SimpleGraph.Dart.toProd
  | _, _, .nil => rfl
  | _, _, .cons _ p => by
    simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, SimpleGraph.Walk.darts_cons,
      List.map_cons]
    exact congrArg _ (darts_mapLe_toProd h p)

namespace AddressTree

variable {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R] {k : Nat}
  {α : Type w} [DecidableEq α] {T : AddressTree ι α}

/-! ## Places as local vertices -/

variable (P T) in
/-- **The local vertex of a place with a stack**: at the address of the instance of its occurrence,
the key of its node, with the stack. -/
def stackVertexOf (q : Place) (ω : List Bool) : List α × StackVertex :=
  (T.addresses.getD q.occ.inst [],
    (keyOf (argAt P (T.label (T.addresses.getD q.occ.inst [])) q.occ.pos) q.occ.pos q.addr, ω))

/-- The address at the number of an address is that address. -/
theorem getD_index {a : List α} (h : a ∈ T.addresses) : T.addresses.getD (T.index a) [] = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (index_lt h), Option.getD_some,
    getElem_index h]

omit [DecidablePred R] in
/-- **A place of the interaction of a well-formed tree** lies at an occurrence of the instance at
an address, at a position on `R`, at an address of its argument, renamed by the instance. -/
theorem termAt_tree (hT : T.WellFormed) {q : Place} {s : Term Symbol}
    (h : TermAt P R T.toInteraction q s) :
    ∃ a ∈ T.addresses, q.occ.inst = T.index a ∧ PositionOn P R (T.label a) q.occ.pos ∧
      ∃ s₀, subtermAt (argAt P (T.label a) q.occ.pos) q.addr = some s₀ ∧
        s = s₀.rename (slot (T.index a)) := by
  obtain ⟨lit, hlit, hR, hs⟩ := h
  obtain ⟨a, ha, ho, hla⟩ := exists_of_literal_eq_some hT hlit
  have hinst : q.occ.inst = T.index a := by rw [ho]
  refine ⟨a, ha, hinst, ⟨lit, hla, hR⟩, ?_⟩
  rw [hinst, subtermAt_rename] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨s₀, by rw [argAt_of_literalAt hla]; exact hs₀, rfl⟩

/-- The local vertex of a place at the address `a`. -/
theorem stackVertexOf_eq {q : Place} {a : List α} (ha : a ∈ T.addresses)
    (hq : q.occ.inst = T.index a) (ω : List Bool) :
    stackVertexOf P T q ω = (a, (keyOf (argAt P (T.label a) q.occ.pos) q.occ.pos q.addr, ω)) := by
  unfold stackVertexOf
  rw [hq, getD_index ha]

/-- The key of a variable is the variable. -/
theorem keyOf_of_var {t : Term Symbol} {p : Nat} {α' : Address} {y : Nat}
    (h : subtermAt t α' = some (.var y)) : keyOf t p α' = .inr y := by
  unfold keyOf
  rw [h]

/-- A renamed term is a variable only when the term is one. -/
theorem eq_var_of_rename {f : Nat → Nat} {s₀ : Term Symbol} {w : Nat}
    (h : Term.var w = s₀.rename f) : ∃ y, s₀ = .var y ∧ w = f y := by
  cases s₀ with
  | var y => exact ⟨y, rfl, by simpa [Term.rename] using h⟩
  | symbol a => simp [Term.rename] at h
  | pair a b => simp [Term.rename] at h

/-- A renamed term is a pair only when the term is one. -/
theorem eq_pair_of_rename {f : Nat → Nat} {s₀ l r : Term Symbol}
    (h : Term.pair l r = s₀.rename f) : ∃ l₀ r₀, s₀ = .pair l₀ r₀ := by
  cases s₀ with
  | var y => simp [Term.rename] at h
  | symbol a => simp [Term.rename] at h
  | pair a b => exact ⟨a, b, rfl⟩

/-! ## Edges of the `k`-graph -/

/-- **An edge of the `k`-graph is a placed edge of gain `0`**, or joins two places of one node:
a generator of a link is a link edge, and a child edge is a local child edge. -/
theorem stackEdge_placed (hT : T.WellFormed) {u v : Place × List Bool}
    (h : StackEdge P R T.toInteraction k u v) :
    stackVertexOf P T u.1 u.2 = stackVertexOf P T v.1 v.2 ∨ T.PlacedEdge (stableScheme P R k)
      (stackVertexOf P T u.1 u.2, stackVertexOf P T v.1 v.2, 0) := by
  cases h with
  | @base p q ω hb hω =>
    cases hb with
    | link hl ho ho' =>
      right
      obtain ⟨x, t, hxt, hl'⟩ := mem_links.mp hl
      simp only [Prod.mk.injEq] at hl'
      obtain ⟨rfl, rfl⟩ := hl'
      have ht := hT.tail hxt
      dsimp only
      rw [stackVertexOf_eq ht rfl, stackVertexOf_eq hxt rfl]
      have hmem : linkEdge (argAt P (T.label t) (T.down (x :: t))) (T.down (x :: t))
          (argAt P (T.label (x :: t)) (T.up (x :: t))) (T.up (x :: t)) ω ∈
          (stableScheme P R k).linkEdges (T.label t) (T.down (x :: t)) (T.label (x :: t))
            (T.up (x :: t)) := mem_linkEdges.mpr ⟨ω, hω, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      exact Or.inl ⟨x :: t, i, true, hxt, List.cons_ne_nil x t, _, hi, rfl⟩
    | node hs =>
      left
      rcases hs with rfl | ⟨w', hpw, hqw⟩
      · rfl
      · obtain ⟨a, ha, hia, -, s₀, hs₀, hsr⟩ := termAt_tree hT hpw
        obtain ⟨a', ha', hia', -, s₀', hs₀', hsr'⟩ := termAt_tree hT hqw
        obtain ⟨y, rfl, rfl⟩ := eq_var_of_rename hsr
        obtain ⟨y', rfl, hyy⟩ := eq_var_of_rename hsr'
        obtain ⟨hidx, rfl⟩ := slot_inj.mp hyy
        have e := index_inj ha ha' hidx
        subst e
        dsimp only
        rw [stackVertexOf_eq ha hia, stackVertexOf_eq ha hia', keyOf_of_var hs₀,
          keyOf_of_var hs₀']
  | @child q l r b ω hq hω =>
    right
    obtain ⟨a, ha, hia, hpos, s₀, hs₀, hsr⟩ := termAt_tree hT hq
    obtain ⟨l₀, r₀, rfl⟩ := eq_pair_of_rename hsr
    dsimp only
    rw [stackVertexOf_eq ha hia, stackVertexOf_eq (q := q.child b) ha hia, keyOf_of_pair hs₀]
    have hmem : childEdge (argAt P (T.label a) q.occ.pos) q.occ.pos q.addr b ω ∈
        (stableScheme P R k).localEdges (T.label a) :=
      mem_localEdges.mpr ⟨q.occ.pos, q.addr, b, hpos, mem_pairAddresses.mpr ⟨l₀, r₀, hs₀⟩,
        Or.inr ⟨ω, hω, rfl⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    refine Or.inr ⟨a, i, true, ha, _, hi, ?_⟩
    simp only [SchemeEdge.pick, childEdge, Option.map_some, placeLocal]
    rfl

variable (P R k T) in
/-- **The graph of the placed edges of gain `0`** of the scheme of row 8 on a tree. -/
def zeroGraph : SimpleGraph (List α × StackVertex) :=
  SimpleGraph.fromRel fun u v => T.PlacedEdge (stableScheme P R k) (u, v, 0)

/-- **Vertices joined in the `k`-graph are joined in `zeroGraph`.** -/
theorem reachable_of_stackJoined (hT : T.WellFormed) {u v : Place × List Bool}
    (h : Relation.EqvGen (StackEdge P R T.toInteraction k) u v) :
    (zeroGraph P R k T).Reachable (stackVertexOf P T u.1 u.2) (stackVertexOf P T v.1 v.2) := by
  induction h with
  | rel u v h =>
    rcases stackEdge_placed hT h with e | e
    · rw [e]
    · by_cases hne : stackVertexOf P T u.1 u.2 = stackVertexOf P T v.1 v.2
      · rw [hne]
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl e⟩)
  | refl => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Values along placed edges -/

omit [DecidableEq α] in
/-- **A placed edge keeps or lowers values**, for a family that solves every link of a tree whose
links join partners. -/
theorem placedEdge_heightStep (hp : T.Partners P R) {F : List α → Nat → Term Symbol}
    (hF : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P F x t)
    {E : (List α × StackVertex) × (List α × StackVertex) × Int}
    (h : T.PlacedEdge (stableScheme P R k) E) : HeightStep (treeValue P T F) E := by
  rcases h with ⟨a, i, d, ha, ha₀, e, he, hE⟩ | ⟨a, i, d, ha, e, he, hE⟩
  · obtain ⟨E', hE', rfl⟩ := Option.map_eq_some_iff.mp hE
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ha₀
    obtain ⟨b, b', hb, hb', -, -⟩ := hp ha
    exact placeLink_heightStep F rfl rfl hb hb' (hF x t ha b b' hb hb')
      (List.mem_of_getElem? he) hE'
  · obtain ⟨E', hE', rfl⟩ := Option.map_eq_some_iff.mp hE
    exact placeLocal_heightStep F (List.mem_of_getElem? he) hE'

omit [DecidableEq α] in
/-- **Adjacent vertices of `zeroGraph` have one value**, or none. -/
theorem treeValue_eq_of_adj (hp : T.Partners P R) {F : List α → Nat → Term Symbol}
    (hF : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P F x t) {u v : List α × StackVertex}
    (h : (zeroGraph P R k T).Adj u v) : treeValue P T F u = treeValue P T F v := by
  obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
  · rcases placedEdge_heightStep hp hF h with ⟨-, hv⟩ | ⟨h1, -⟩
    · exact hv
    · exact absurd h1 (by simp)
  · rcases placedEdge_heightStep hp hF h with ⟨-, hv⟩ | ⟨h1, -⟩
    · exact hv.symm
    · exact absurd h1 (by simp)

omit [DecidableEq α] in
/-- **Along a walk of `zeroGraph`, every vertex has the value of the start.** -/
theorem treeValue_support (hp : T.Partners P R) {F : List α → Nat → Term Symbol}
    (hF : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P F x t) :
    ∀ {u v : List α × StackVertex} (Q : (zeroGraph P R k T).Walk u v),
      ∀ w ∈ Q.support, treeValue P T F w = treeValue P T F u
  | _, _, .nil, w, hw => by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    rw [hw]
  | _, _, .cons h Q, w, hw => by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rfl
    · rw [treeValue_support hp hF Q w hw, ← treeValue_eq_of_adj hp hF h]

omit [DecidablePred R] in
/-- **The value of a place at the empty stack**: the value of its subterm under the substitution
of its address. -/
theorem treeValue_stackVertexOf (hT : T.WellFormed) (F : List α → Nat → Term Symbol) {q : Place}
    {s : Term Symbol} (h : TermAt P R T.toInteraction q s) :
    ∃ a ∈ T.addresses, q.occ.inst = T.index a ∧ PositionOn P R (T.label a) q.occ.pos ∧
      ∃ s₀, subtermAt (argAt P (T.label a) q.occ.pos) q.addr = some s₀ ∧
        s = s₀.rename (slot (T.index a)) ∧
        treeValue P T F (stackVertexOf P T q []) = some (s₀.subst (F a)) := by
  obtain ⟨a, ha, hia, hpos, s₀, hs₀, hsr⟩ := termAt_tree hT h
  refine ⟨a, ha, hia, hpos, s₀, hs₀, hsr, ?_⟩
  rw [stackVertexOf_eq ha hia]
  show stackValue P (T.label a) (F a) (keyOf _ _ _, []) = _
  rw [stackValue_keyOf, hs₀]
  rfl

/-! ## Cell walks give paths -/

/-- **A walk of the cell graph gives a path of placed edges** (proof of row 8): on a well-formed
tree whose links join partners, for a family `F` that solves every link, when related places are
joined in the `k`-graph from the empty stack, a walk of `n` edges of the cell graph from a place
`q` gives a path from the local vertex of `q`, each of whose steps is a placed edge taken in its
direction, with `n` strict edges, whose vertices have values no higher than that of `q`. -/
theorem exists_stablePath (hT : T.WellFormed) (hp : T.Partners P R)
    {F : List α → Nat → Term Symbol} (hF : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P F x t)
    (hrel : ∀ q q', Related P R T.toInteraction q q' →
      Relation.EqvGen (StackEdge P R T.toInteraction k) (q, []) (q', [])) :
    ∀ (n : Nat) (q : Place), IsPlace P R T.toInteraction q → WalkFrom P R T.toInteraction q n →
      ∃ (y : List α × StackVertex)
        (Q : (⊤ : SimpleGraph (List α × StackVertex)).Walk (stackVertexOf P T q []) y)
        (s : Term Symbol), Q.IsPath ∧
        (∀ e ∈ Q.darts.map SimpleGraph.Dart.toProd,
          ∃ c, T.PlacedEdge (stableScheme P R k) (e.1, e.2, c)) ∧
        ((Q.darts.map SimpleGraph.Dart.toProd).map fun e => stableGain e.1 e.2).sum = n ∧
        treeValue P T F (stackVertexOf P T q []) = some s ∧
        ∀ w ∈ Q.support, ∃ s', treeValue P T F w = some s' ∧ height s' ≤ height s
  | 0, q, ⟨s, hs⟩, _ => by
    obtain ⟨a, -, -, -, s₀, -, -, hv⟩ := treeValue_stackVertexOf hT F hs
    refine ⟨_, .nil, _, .nil, by simp, by simp, hv, fun w hw => ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact ⟨_, hw ▸ hv, le_refl _⟩
  | n + 1, q, ⟨s, hs⟩, ⟨q', l, r, b, hqq, hq', hw⟩ => by
    obtain ⟨y, Q', sc, hQ'p, hQ'd, hQ'g, hQ'v, hQ'h⟩ :=
      exists_stablePath hT hp hF hrel n (q'.child b) (hq'.child b).isPlace hw
    obtain ⟨Q₀, hQ₀⟩ := (reachable_of_stackJoined hT (hrel q q' hqq)).exists_isPath
    obtain ⟨a, -, -, -, s₀, -, -, hv⟩ := treeValue_stackVertexOf hT F hs
    obtain ⟨a', ha', hia', hpos', s₀', hs₀', hsr', hv'⟩ := treeValue_stackVertexOf hT F hq'
    obtain ⟨l₀, r₀, rfl⟩ := eq_pair_of_rename hsr'
    have hQ₀v := treeValue_support hp hF Q₀
    have hvq' : treeValue P T F (stackVertexOf P T q' []) = some (s₀.subst (F a)) := by
      rw [hQ₀v _ Q₀.end_mem_support, hv]
    rw [hv', Option.some.injEq] at hvq'
    -- the child
    have hc : stackVertexOf P T (q'.child b) [] =
        (a', (keyOf (argAt P (T.label a') q'.occ.pos) q'.occ.pos (b :: q'.addr), [])) :=
      stackVertexOf_eq (q := q'.child b) ha' hia' []
    have hvc : treeValue P T F (stackVertexOf P T (q'.child b) []) =
        some ((if b then r₀ else l₀).subst (F a')) := by
      rw [hc]
      show stackValue P (T.label a') (F a') (keyOf _ _ _, []) = _
      rw [stackValue_keyOf, subtermAt_cons_eq_some.mpr ⟨l₀, r₀, hs₀', rfl⟩]
      rfl
    rw [hvc, Option.some.injEq] at hQ'v
    have hlt : height sc < height (s₀.subst (F a)) := by
      rw [← hQ'v, ← hvq', Term.subst_pair]
      show height ((if b then r₀ else l₀).subst (F a')) <
        1 + max (height (l₀.subst (F a'))) (height (r₀.subst (F a')))
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    -- the strict edge
    have hmem : strictEdge (argAt P (T.label a') q'.occ.pos) q'.occ.pos q'.addr b ∈
        (stableScheme P R k).localEdges (T.label a') :=
      mem_localEdges.mpr ⟨q'.occ.pos, q'.addr, b, hpos', mem_pairAddresses.mpr ⟨l₀, r₀, hs₀'⟩,
        Or.inl rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    have hstrict : T.PlacedEdge (stableScheme P R k)
        (stackVertexOf P T q' [], stackVertexOf P T (q'.child b) [], 1) := by
      rw [hc, stackVertexOf_eq ha' hia', keyOf_of_pair hs₀']
      exact Or.inr ⟨a', i, true, ha', _, hi, rfl⟩
    have hne : stackVertexOf P T q' [] ≠ stackVertexOf P T (q'.child b) [] := by
      intro e
      have h₁ := hQ₀v _ Q₀.end_mem_support
      rw [e, hvc, hv, Option.some.injEq] at h₁
      rw [← hQ'v, h₁] at hlt
      exact lt_irrefl _ hlt
    let Q : (⊤ : SimpleGraph (List α × StackVertex)).Walk (stackVertexOf P T q []) y :=
      (Q₀.mapLe le_top).append (.cons ((SimpleGraph.top_adj _ _).mpr hne) Q')
    have hsupp : Q.support = Q₀.support ++ Q'.support := by
      simp only [Q, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_mapLe_eq_support,
        SimpleGraph.Walk.support_cons, List.tail_cons]
    have hdarts : Q.darts.map SimpleGraph.Dart.toProd = Q₀.darts.map SimpleGraph.Dart.toProd ++
        (stackVertexOf P T q' [], stackVertexOf P T (q'.child b) []) ::
          Q'.darts.map SimpleGraph.Dart.toProd := by
      simp only [Q, SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_cons, List.map_append,
        List.map_cons, darts_mapLe_toProd]
    have hQ₀d : ∀ e ∈ Q₀.darts.map SimpleGraph.Dart.toProd,
        T.PlacedEdge (stableScheme P R k) (e.1, e.2, 0) := by
      intro e he
      obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp he
      obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp dd.adj
      · exact h
      · exact placedEdge_symm h
    refine ⟨y, Q, s₀.subst (F a), ?_, ?_, ?_, hv, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, hsupp, List.nodup_append]
      refine ⟨(SimpleGraph.Walk.isPath_def _).mp hQ₀, (SimpleGraph.Walk.isPath_def _).mp hQ'p,
        fun w hw w' hw' e => ?_⟩
      subst e
      obtain ⟨s', hs', hle⟩ := hQ'h w hw'
      rw [hQ₀v w hw, hv, Option.some.injEq] at hs'
      rw [← hs'] at hle
      exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)
    · rw [hdarts]
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨0, hQ₀d e he⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨1, hstrict⟩
        · exact hQ'd e he
    · rw [hdarts, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hQ'g,
        ← (placedEdge_gain hstrict).1]
      have h0 : ((Q₀.darts.map SimpleGraph.Dart.toProd).map fun e => stableGain e.1 e.2).sum =
          0 := List.sum_eq_zero fun c hc => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        exact ((placedEdge_gain (hQ₀d e he)).1).symm
      rw [h0]
      push_cast
      ring
    · intro w hw
      rw [hsupp] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact ⟨_, by rw [hQ₀v w hw, hv], le_refl _⟩
      · obtain ⟨s', hs', hle⟩ := hQ'h w hw
        exact ⟨s', hs', by omega⟩

end AddressTree

end Matchings
end Contraction
