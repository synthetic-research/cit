import TranscendentalSyntaxMathlib.Graphs.Forests

/-!
# Cherry graphs and par graphs

Fleury and Retoré's theorem, that every mix net is the linking of a proof with mix, is cited by
Paper III (Logic) at main 1bc4e5e9 in Section 5, the paragraph "Formulas and proofs" (before
Section 5.1), and used for the clause of Lemma 5.3 (LOG-048) on mix nets. The proof planned here
makes the pars of a mix net into tensors, one at a time, until it is a proof net. This module
gives the graph theory of one step, for any graph with black edges and pars; nothing in it is
stated in the paper.

A *par graph* (`ParGraph`) is a multigraph whose edges are *black* edges and the two edges of
each *par*: the edge `b` of the par `q` joins its node to its premise `b`. For a formula with a
linking, the vertices are the nodes of the formula, the tensor edges and the pairs of the linking
are black, and a switching keeps one edge of each par. A *cherry graph* (`CherryGraph`) has
vertices and *cherries*; each cherry has a centre and two premises. The *block graph* of a par
graph (`ParGraph.blockGraph`) has the components of its black graph as vertices, the *blocks*,
and a cherry for each par, from the block of its node to the blocks of its premises: for a net
this is Retoré's aggregate (C. Retoré, Réseaux et séquents ordonnés, thèse, Université Paris 7,
1993, Definition 4.14).

* **Flipping a par** (`ParGraph.graph`, `ParGraph.NoCycle`, `ParGraph.Flippable`,
  `ParGraph.flip`, `ParGraph.noCycle_flip_iff`). When all the switching graphs are forests, making
  both edges of a par `q` black keeps them forests exactly when no switching graph of the other
  pars joins the two premises of `q`. If one did, the edge `true` of `q` would close a cycle with
  the edge `false`; if none does, the edge `true` meets nothing that the edge `false` and the
  other pars join to the node of `q`.
* **The block graph** (`ParGraph.blackGraph`, `ParGraph.blockGraph`,
  `ParGraph.WellFormed.contracts_graph`, `ParGraph.WellFormed.acyclic_contract_iff`,
  `ParGraph.NoCycle.blockGraph`, `ParGraph.WellFormed.noCycle_iff`). The switching graphs are
  forests exactly when the black graph is a forest and every transversal of the block graph is a
  forest: contract the black edges (`Multigraph.Contracts.acyclic`,
  `Multigraph.Contracts.acyclic_of`) and rename the other edges by their pars.
* **Contracting a par whose premises lie in one block** (`ParGraph.contractPar`,
  `ParGraph.WellFormed.contractPar`, `ParGraph.NoCycle.contractPar`,
  `ParGraph.Flippable.of_contractPar`, `ParGraph.joined_whole_contractPar`,
  `ParGraph.joined_graph_of_contractPar`). Its edge `false` becomes black and the par goes. Each
  of its edges then joins what the other joins, so switching graphs stay forests, paths stay
  paths, and a par that can be flipped after the contraction can be flipped before it.
* **Flipping from the cherry lemma** (`CherryGraph`, `CherryGraph.WellFormed`,
  `CherryGraph.transversal`, `CherryGraph.NoCycle`, `CherryGraph.Flippable`, `CherryLemma`,
  `ParGraph.WellFormed.blockGraph`, `ParGraph.Flippable.of_blockGraph`,
  `ParGraph.exists_flippable`). If the switching graphs are forests and one of them leaves apart
  two vertices that the whole graph joins, some par can be flipped, given the cherry lemma.
  Contract the pars whose premises lie in one block, as long as there are any; then pars remain,
  and their block graph is a cherry graph whose transversals are forests. A cherry that can be
  flipped there gives a par that can be flipped in the par graph.

The cherry lemma (`CherryLemma`) is a hypothesis here. `FlippableCherries` proves it
(`cherryLemma`) from Yeo's theorem on edge-coloured graphs without properly coloured cycles, with
one colour for each cherry, in the form that R. Di Guardia, O. Laurent, L. Tortora de Falco and
L. Vaux Auclair prove by cusp minimization (Yeo's theorem for locally colored graphs: the path to
sequentialization in linear logic, arXiv:2603.03262, 2026, Theorem 3.6).

Package declarations used: `Multigraph`, `Multigraph.Joins`, `Multigraph.Joined`,
`Multigraph.eraseEdge`, `Multigraph.eraseEdge_edges`, `Multigraph.Joined.symm`,
`Multigraph.Joined.mono` (from `Multigraphs`); `Multigraph.Acyclic`, `Multigraph.Joined.map`,
`Multigraph.Acyclic.mono`, `Multigraph.Joined.eraseEdge_or`, `Multigraph.acyclic_iff_eraseEdge`,
`Multigraph.acyclic_iff_of_injOn`, `Multigraph.component`, `Multigraph.component_eq_iff`,
`Multigraph.contract`, `Multigraph.Contracts`, `Multigraph.Contracts.acyclic`,
`Multigraph.Contracts.acyclic_of` (from `Forests`). No core declarations are used.
-/

namespace TranscendentalSyntax.Graphs

universe u v w

/-! ## Cherry graphs -/

/-- **A cherry graph**: vertices and cherries. A cherry `q` has a centre and two premises, and its
two edges join its centre to each premise. -/
structure CherryGraph (V : Type u) (Q : Type w) where
  /-- The vertices. -/
  verts : Finset V
  /-- The cherries. -/
  cherries : Finset Q
  /-- The centre of each cherry. -/
  centre : Q → V
  /-- The two premises of each cherry. -/
  premise : Q → Bool → V

namespace CherryGraph

variable {V : Type u} {Q : Type w}

/-- The centres and the premises of the cherries are vertices, and the centre and the two premises
of each cherry are three different vertices. -/
structure WellFormed (G : CherryGraph V Q) : Prop where
  centre_mem : ∀ q ∈ G.cherries, G.centre q ∈ G.verts
  premise_mem : ∀ q ∈ G.cherries, ∀ b, G.premise q b ∈ G.verts
  centre_ne : ∀ q ∈ G.cherries, ∀ b, G.centre q ≠ G.premise q b
  premise_ne : ∀ q ∈ G.cherries, G.premise q false ≠ G.premise q true

/-- **The transversal `t` of the cherries `C`**: one edge of each, from its centre to its premise
`t q`. -/
def transversal (G : CherryGraph V Q) (C : Finset Q) (t : Q → Bool) : Multigraph V Q :=
  ⟨G.verts, C, fun q => (G.centre q, G.premise q (t q))⟩

variable [DecidableEq Q]

/-- **Every transversal of the cherries is a forest.** -/
def NoCycle (G : CherryGraph V Q) : Prop :=
  ∀ t : Q → Bool, (G.transversal G.cherries t).Acyclic

/-- **The cherry `q` can be flipped**: no transversal of the other cherries joins its two
premises. -/
def Flippable (G : CherryGraph V Q) (q : Q) : Prop :=
  ∀ t : Q → Bool,
    ¬ (G.transversal (G.cherries.erase q) t).Joined (G.premise q false) (G.premise q true)

end CherryGraph

/-- **The cherry lemma**: in a cherry graph whose transversals are forests, if there is a cherry,
some cherry can be flipped. It follows from Yeo's theorem with one colour for each cherry, in the
form of Di Guardia, Laurent, Tortora de Falco and Vaux Auclair (arXiv:2603.03262, Theorem 3.6).
`FlippableCherries` proves it (`cherryLemma`); `ParGraph.exists_flippable` here takes it as a
hypothesis. -/
def CherryLemma : Prop :=
  ∀ (V : Type u) (Q : Type w) [DecidableEq Q] (G : CherryGraph V Q),
    G.WellFormed → G.NoCycle → G.cherries.Nonempty → ∃ q ∈ G.cherries, G.Flippable q

/-! ## Par graphs -/

/-- **A par graph**: a multigraph whose edges are black edges and the two edges of each par.
The edge `edge q b` of the par `q` joins its node, the first end, to its premise `b`, the
second end. -/
structure ParGraph (V : Type u) (E : Type v) (Q : Type w) where
  /-- The vertices. -/
  verts : Finset V
  /-- The two ends of each edge. -/
  ends : E → V × V
  /-- The black edges. -/
  black : Finset E
  /-- The pars. -/
  pars : Finset Q
  /-- The two edges of each par. -/
  edge : Q → Bool → E

namespace ParGraph

open Multigraph

variable {V : Type u} {E : Type v} {Q : Type w} (G : ParGraph V E Q)

/-- The node of the par `q`: the first end of its edge `false`. -/
def node (q : Q) : V := (G.ends (G.edge q false)).1

/-- The premise `b` of the par `q`: the second end of its edge `b`. -/
def premise (q : Q) (b : Bool) : V := (G.ends (G.edge q b)).2

/-- The ends of the edges are vertices, both edges of a par start at its node, the edges of the
pars are not black, and different pars, or different sides, have different edges. -/
structure WellFormed : Prop where
  black_mem : ∀ e ∈ G.black, (G.ends e).1 ∈ G.verts ∧ (G.ends e).2 ∈ G.verts
  node_mem : ∀ q ∈ G.pars, G.node q ∈ G.verts
  premise_mem : ∀ q ∈ G.pars, ∀ b, G.premise q b ∈ G.verts
  node_eq : ∀ q ∈ G.pars, ∀ b, (G.ends (G.edge q b)).1 = G.node q
  edge_not_mem : ∀ q ∈ G.pars, ∀ b, G.edge q b ∉ G.black
  edge_inj : ∀ q ∈ G.pars, ∀ q' ∈ G.pars, ∀ b b', G.edge q b = G.edge q' b' → q = q' ∧ b = b'

variable {G} in
/-- The edge `b` of a par `q` joins its node to its premise `b`. -/
theorem WellFormed.joins_edge (hG : G.WellFormed) {q : Q} (hq : q ∈ G.pars) (b : Bool)
    {H : Multigraph V E} (hends : H.ends = G.ends) (he : G.edge q b ∈ H.edges) :
    H.Joins (G.node q) (G.premise q b) :=
  ⟨G.edge q b, he, Or.inl (by rw [hends, ← hG.node_eq q hq b]; rfl)⟩

variable {G} in
/-- A path from the node of a par `q` to its premise `b` joins the ends of its edge `b`. -/
theorem WellFormed.joined_ends_edge (hG : G.WellFormed) {q : Q} (hq : q ∈ G.pars) {b : Bool}
    {H : Multigraph V E} (h : H.Joined (G.node q) (G.premise q b)) :
    H.Joined (G.ends (G.edge q b)).1 (G.ends (G.edge q b)).2 := by
  rw [hG.node_eq q hq b]
  exact h

variable [DecidableEq E]

/-- **The switching graph of the pars `C` at `t`**: the black edges and the edge `t q` of each
par `q` of `C`. -/
def graph (C : Finset Q) (t : Q → Bool) : Multigraph V E :=
  ⟨G.verts, G.black ∪ C.image fun q => G.edge q (t q), G.ends⟩

/-- **The black graph**: the black edges. -/
def blackGraph : Multigraph V E :=
  ⟨G.verts, G.black, G.ends⟩

/-- **The whole graph**: the black edges and both edges of each par. -/
def whole : Multigraph V E :=
  ⟨G.verts, G.black ∪ (G.pars.image fun q => G.edge q false) ∪
    G.pars.image fun q => G.edge q true, G.ends⟩

/-- **Every switching graph is a forest.** -/
def NoCycle : Prop :=
  ∀ t : Q → Bool, (G.graph G.pars t).Acyclic

/-- **The block graph**: the components of the black graph, its blocks, as vertices, and a cherry
for each par, from the block of its node to the blocks of its premises. -/
noncomputable def blockGraph [DecidableEq V] : CherryGraph (Finset V) Q where
  verts := G.verts.image G.blackGraph.component
  cherries := G.pars
  centre q := G.blackGraph.component (G.node q)
  premise q b := G.blackGraph.component (G.premise q b)

variable {G}

theorem mem_graph_edges {C : Finset Q} {t : Q → Bool} {e : E} :
    e ∈ (G.graph C t).edges ↔ e ∈ G.black ∨ ∃ q ∈ C, G.edge q (t q) = e := by
  simp [graph]

theorem mem_whole_edges {e : E} :
    e ∈ G.whole.edges ↔
      e ∈ G.black ∨ (∃ q ∈ G.pars, G.edge q false = e) ∨ ∃ q ∈ G.pars, G.edge q true = e := by
  simp [whole]

/-- The switching graph of `C` at `t` depends on `t` on `C` only. -/
theorem graph_congr {C : Finset Q} {t t' : Q → Bool} (h : ∀ q ∈ C, t q = t' q) :
    G.graph C t = G.graph C t' := by
  have : (C.image fun q => G.edge q (t q)) = C.image fun q => G.edge q (t' q) :=
    Finset.image_congr fun q hq => by simp only [h q hq]
  simp only [graph, this]

/-- The ends of the edges of a switching graph are vertices. -/
theorem WellFormed.graph_ends_mem (hG : G.WellFormed) {C : Finset Q} (hC : C ⊆ G.pars)
    {t : Q → Bool} :
    ∀ e ∈ (G.graph C t).edges, (G.ends e).1 ∈ G.verts ∧ (G.ends e).2 ∈ G.verts := by
  intro e he
  rcases mem_graph_edges.1 he with he | ⟨q, hq, rfl⟩
  · exact hG.black_mem e he
  · rw [hG.node_eq q (hC hq)]
    exact ⟨hG.node_mem q (hC hq), hG.premise_mem q (hC hq) _⟩

variable [DecidableEq Q]

variable (G) in
/-- **The par `q` can be flipped**: no switching graph of the other pars joins its premises. -/
def Flippable (q : Q) : Prop :=
  ∀ t : Q → Bool, ¬ (G.graph (G.pars.erase q) t).Joined (G.premise q false) (G.premise q true)

variable (G) in
/-- **Flipping the par `q`**: both its edges become black, as for a tensor. -/
def flip (q : Q) : ParGraph V E Q :=
  { G with
    black := insert (G.edge q false) (insert (G.edge q true) G.black)
    pars := G.pars.erase q }

variable (G) in
/-- **Contracting the par `q`**, whose premises lie in one block: its edge `false` becomes black
and the par goes. -/
def contractPar (q : Q) : ParGraph V E Q :=
  { G with
    black := insert (G.edge q false) G.black
    pars := G.pars.erase q }

/-! ### Flipping a par -/

/-- The edges of the pars other than `q` are not the edges of `q`. -/
theorem WellFormed.edge_not_mem_graph (hG : G.WellFormed) {q : Q} (hq : q ∈ G.pars)
    (t : Q → Bool) (b : Bool) : G.edge q b ∉ (G.graph (G.pars.erase q) t).edges := by
  intro h
  rcases mem_graph_edges.1 h with h | ⟨q', hq', he⟩
  · exact hG.edge_not_mem q hq b h
  · exact (Finset.mem_erase.1 hq').1
      (hG.edge_inj q' (Finset.mem_of_mem_erase hq') q hq _ _ he).1

/-- The switching graph of all the pars, with `q` keeping `b`, is the switching graph of the other
pars with the edge `b` of `q`. -/
theorem graph_update_edges {q : Q} (hq : q ∈ G.pars) (t : Q → Bool) (b : Bool) :
    (G.graph G.pars (Function.update t q b)).edges =
      insert (G.edge q b) (G.graph (G.pars.erase q) t).edges := by
  have hoff : G.graph (G.pars.erase q) (Function.update t q b) = G.graph (G.pars.erase q) t :=
    graph_congr fun q' hq' => Function.update_of_ne (Finset.mem_erase.1 hq').1 _ _
  rw [← hoff]
  simp only [graph]
  conv_lhs => rw [← Finset.insert_erase hq]
  rw [Finset.image_insert, Finset.union_insert, Function.update_self]

/-- **Flipping a par** (when every switching graph is a forest): the switching graphs stay
forests after making both edges of `q` black exactly when no switching graph of the other pars
joins the premises of `q`. -/
theorem noCycle_flip_iff (hG : G.WellFormed) (hH : G.NoCycle) {q : Q} (hq : q ∈ G.pars) :
    (G.flip q).NoCycle ↔ G.Flippable q := by
  have hFT : G.edge q false ≠ G.edge q true := fun h =>
    Bool.false_ne_true (hG.edge_inj q hq q hq _ _ h).2
  -- the switching graph of the flip at `t`: both edges of `q` and the other pars at `t`
  have hflip : ∀ t, ((G.flip q).graph (G.flip q).pars t).edges =
      insert (G.edge q false) (insert (G.edge q true) (G.graph (G.pars.erase q) t).edges) := by
    intro t
    simp only [graph, flip, Finset.insert_union]
  have hT : ∀ t, G.edge q true ∈ ((G.flip q).graph (G.flip q).pars t).edges := fun t => by
    rw [hflip]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  -- without its edge `true`, it is the switching graph of all pars, with `q` keeping `false`
  have hflipT : ∀ t, (((G.flip q).graph (G.flip q).pars t).eraseEdge (G.edge q true)).edges =
      (G.graph G.pars (Function.update t q false)).edges := by
    intro t
    rw [eraseEdge_edges, hflip, graph_update_edges hq, Finset.erase_insert_of_ne hFT,
      Finset.erase_insert (hG.edge_not_mem_graph hq t true)]
  -- in the switching graphs of all pars, the other pars do not join `q`'s node to a premise
  have hnot : ∀ t b, ¬ (G.graph (G.pars.erase q) t).Joined (G.node q) (G.premise q b) := by
    intro t b h
    have hb : G.edge q b ∈ (G.graph G.pars (Function.update t q b)).edges := by
      rw [graph_update_edges hq]
      exact Finset.mem_insert_self _ _
    refine hH _ _ hb (hG.joined_ends_edge hq ?_)
    refine h.mono _ (fun e he => ?_) fun _ _ => rfl
    rw [eraseEdge_edges, graph_update_edges hq]
    exact Finset.mem_erase.2 ⟨fun h' => hG.edge_not_mem_graph hq t b (h' ▸ he),
      Finset.mem_insert_of_mem he⟩
  constructor
  · intro hflipH t hX
    refine hflipH t _ (hT t) (hG.joined_ends_edge hq ?_)
    have hsub : ∀ e ∈ (G.graph (G.pars.erase q) t).edges,
        e ∈ (((G.flip q).graph (G.flip q).pars t).eraseEdge (G.edge q true)).edges := by
      intro e he
      rw [hflipT, graph_update_edges hq]
      exact Finset.mem_insert_of_mem he
    refine Relation.ReflTransGen.head (hG.joins_edge hq false rfl ?_) (hX.mono _ hsub
      fun _ _ => rfl)
    rw [hflipT, graph_update_edges hq]
    exact Finset.mem_insert_self _ _
  · intro hfl t
    rw [acyclic_iff_eraseEdge (hT t)]
    refine ⟨(hH (Function.update t q false)).mono (hflipT t).subset fun _ _ => rfl, fun h => ?_⟩
    change (((G.flip q).graph (G.flip q).pars t).eraseEdge (G.edge q true)).Joined
      (G.ends (G.edge q true)).1 (G.premise q true) at h
    rw [hG.node_eq q hq true] at h
    -- without the edge `false` of `q` as well, only the other pars are left
    have hX : ∀ {a b}, ((((G.flip q).graph (G.flip q).pars t).eraseEdge
        (G.edge q true)).eraseEdge (G.edge q false)).Joined a b →
        (G.graph (G.pars.erase q) t).Joined a b := by
      intro a b h'
      refine h'.mono _ (fun e he => ?_) fun _ _ => rfl
      rw [eraseEdge_edges, eraseEdge_edges, hflip] at he
      obtain ⟨heF, he⟩ := Finset.mem_erase.1 he
      obtain ⟨heT, he⟩ := Finset.mem_erase.1 he
      rcases Finset.mem_insert.1 he with he | he
      · exact absurd he heF
      rcases Finset.mem_insert.1 he with he | he
      · exact absurd he heT
      · exact he
    rcases h.eraseEdge_or (G.edge q false) with h' | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hnot t true (hX h')
    · exact hfl t (hX h2)
    · exact hnot t true (hX h2)

/-! ### Contracting a par whose premises lie in one block -/

variable {q : Q}

omit [DecidableEq E] [DecidableEq Q] in
/-- In a multigraph with the ends of `G`, the black edges and one edge of a par `q` whose premises
lie in one block, the node of `q` is joined to both premises. -/
theorem WellFormed.joined_premise (hG : G.WellFormed) (hq : q ∈ G.pars)
    (hjq : G.blackGraph.Joined (G.premise q false) (G.premise q true)) {H : Multigraph V E}
    (hends : H.ends = G.ends) (hblack : G.black ⊆ H.edges) {b : Bool}
    (hb : G.edge q b ∈ H.edges) (b' : Bool) : H.Joined (G.node q) (G.premise q b') := by
  have hbl : ∀ {x y}, G.blackGraph.Joined x y → H.Joined x y := fun h =>
    h.mono H hblack fun _ _ => by rw [hends]; rfl
  have hpp : G.blackGraph.Joined (G.premise q b) (G.premise q b') := by
    cases b <;> cases b'
    exacts [.refl, hjq, hjq.symm, .refl]
  exact Relation.ReflTransGen.head (hG.joins_edge hq b hends hb) (hbl hpp)

theorem WellFormed.contractPar (hG : G.WellFormed) (hq : q ∈ G.pars) :
    (G.contractPar q).WellFormed where
  black_mem e he := by
    rcases Finset.mem_insert.1 he with rfl | he
    · show (G.ends (G.edge q false)).1 ∈ G.verts ∧ (G.ends (G.edge q false)).2 ∈ G.verts
      rw [hG.node_eq q hq false]
      exact ⟨hG.node_mem q hq, hG.premise_mem q hq false⟩
    · exact hG.black_mem e he
  node_mem r hr := hG.node_mem r (Finset.mem_of_mem_erase hr)
  premise_mem r hr := hG.premise_mem r (Finset.mem_of_mem_erase hr)
  node_eq r hr := hG.node_eq r (Finset.mem_of_mem_erase hr)
  edge_not_mem r hr b h := by
    obtain ⟨hrq, hr⟩ := Finset.mem_erase.1 hr
    rcases Finset.mem_insert.1 h with h | h
    · exact hrq (hG.edge_inj r hr q hq _ _ h).1
    · exact hG.edge_not_mem r hr b h
  edge_inj r hr r' hr' := hG.edge_inj r (Finset.mem_of_mem_erase hr) r'
    (Finset.mem_of_mem_erase hr')

/-- **Contracting a par keeps the switching graphs forests**: those of the contraction are the
switching graphs with the par keeping `false`. -/
theorem NoCycle.contractPar (hH : G.NoCycle) (hq : q ∈ G.pars) : (G.contractPar q).NoCycle := by
  intro t
  refine (hH (Function.update t q false)).mono ?_ fun _ _ => rfl
  intro e he
  rw [graph_update_edges hq, Finset.mem_insert, mem_graph_edges]
  rcases mem_graph_edges.1 he with he | ⟨r, hr, rfl⟩
  · rcases Finset.mem_insert.1 he with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)

/-- **The contraction keeps the paths of the whole graph**: its edge `true` is joined around by
its edge `false` and the black edges. -/
theorem joined_whole_contractPar (hG : G.WellFormed) (hq : q ∈ G.pars)
    (hjq : G.blackGraph.Joined (G.premise q false) (G.premise q true)) {x y : V}
    (h : G.whole.Joined x y) : (G.contractPar q).whole.Joined x y := by
  have hblack : G.black ⊆ (G.contractPar q).whole.edges := fun e he =>
    mem_whole_edges.2 (Or.inl (Finset.mem_insert_of_mem he))
  have hF : G.edge q false ∈ (G.contractPar q).whole.edges :=
    mem_whole_edges.2 (Or.inl (Finset.mem_insert_self _ _))
  have hother : ∀ r ∈ G.pars, r ≠ q → ∀ b, G.edge r b ∈ (G.contractPar q).whole.edges := by
    intro r hr hrq b
    cases b
    · exact mem_whole_edges.2 (Or.inr (Or.inl ⟨r, Finset.mem_erase.2 ⟨hrq, hr⟩, rfl⟩))
    · exact mem_whole_edges.2 (Or.inr (Or.inr ⟨r, Finset.mem_erase.2 ⟨hrq, hr⟩, rfl⟩))
  refine h.map id fun e he => ?_
  rcases mem_whole_edges.1 he with he | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact .single ⟨e, hblack he, Or.inl rfl⟩
  · by_cases hrq : r = q
    · rw [hrq]
      exact .single ⟨_, hF, Or.inl rfl⟩
    · exact .single ⟨_, hother r hr hrq false, Or.inl rfl⟩
  · by_cases hrq : r = q
    · rw [hrq]
      exact hG.joined_ends_edge hq (hG.joined_premise hq hjq rfl hblack hF true)
    · exact .single ⟨_, hother r hr hrq true, Or.inl rfl⟩

/-- **A path of a switching graph of the contraction is one of the switching graph** with the
same choices: the edge `false` of `q` is joined around by its edge `t q` and the black edges. -/
theorem joined_graph_of_contractPar (hG : G.WellFormed) (hq : q ∈ G.pars)
    (hjq : G.blackGraph.Joined (G.premise q false) (G.premise q true)) {t : Q → Bool}
    {x y : V} (h : ((G.contractPar q).graph (G.contractPar q).pars t).Joined x y) :
    (G.graph G.pars t).Joined x y := by
  have hblack : G.black ⊆ (G.graph G.pars t).edges := Finset.subset_union_left
  have hq' : G.edge q (t q) ∈ (G.graph G.pars t).edges :=
    mem_graph_edges.2 (Or.inr ⟨q, hq, rfl⟩)
  refine h.map id fun e he => ?_
  rcases mem_graph_edges.1 he with he | ⟨r, hr, rfl⟩
  · rcases Finset.mem_insert.1 he with rfl | he
    · exact hG.joined_ends_edge hq (hG.joined_premise hq hjq rfl hblack hq' false)
    · exact .single ⟨e, hblack he, Or.inl rfl⟩
  · exact .single ⟨_, mem_graph_edges.2 (Or.inr ⟨r, Finset.mem_of_mem_erase hr, rfl⟩),
      Or.inl rfl⟩

/-- **A par that can be flipped after the contraction can be flipped before it**: a switching
graph of the other pars that joined its premises gives one of the contraction, the edge `true`
of `q` being joined around by its edge `false` and the black edges. -/
theorem Flippable.of_contractPar (hG : G.WellFormed) (hq : q ∈ G.pars)
    (hjq : G.blackGraph.Joined (G.premise q false) (G.premise q true)) {r : Q}
    (hr : (G.contractPar q).Flippable r) : G.Flippable r := by
  intro t h
  refine hr t ?_
  have hblack : G.black ⊆ ((G.contractPar q).graph ((G.contractPar q).pars.erase r) t).edges :=
    fun e he => mem_graph_edges.2 (Or.inl (Finset.mem_insert_of_mem he))
  have hF : G.edge q false ∈
      ((G.contractPar q).graph ((G.contractPar q).pars.erase r) t).edges :=
    mem_graph_edges.2 (Or.inl (Finset.mem_insert_self _ _))
  refine h.map id fun e he => ?_
  rcases mem_graph_edges.1 he with he | ⟨r', hr', rfl⟩
  · exact .single ⟨e, hblack he, Or.inl rfl⟩
  · obtain ⟨hr'r, hr'⟩ := Finset.mem_erase.1 hr'
    by_cases hr'q : r' = q
    · rw [hr'q]
      exact hG.joined_ends_edge hq (hG.joined_premise hq hjq rfl hblack hF (t q))
    · exact .single ⟨_, mem_graph_edges.2 (Or.inr ⟨r', Finset.mem_erase.2 ⟨hr'r,
        Finset.mem_erase.2 ⟨hr'q, hr'⟩⟩, rfl⟩), Or.inl rfl⟩

/-! ### The block graph -/

omit [DecidableEq Q] in
/-- The black edges of a switching graph are contracted by the components of the black graph. -/
theorem WellFormed.contracts_graph (hG : G.WellFormed) (t : Q → Bool) :
    (G.graph G.pars t).Contracts G.black G.blackGraph.component :=
  ⟨Finset.subset_union_left, hG.graph_ends_mem subset_rfl,
    fun _ _ _ hy => component_eq_iff hy⟩

variable [DecidableEq V]

/-- The contraction of the black edges of a switching graph is the transversal of the block
graph, with its edges renamed by their pars. -/
theorem WellFormed.acyclic_contract_iff (hG : G.WellFormed) (t : Q → Bool) :
    ((G.graph G.pars t).contract G.black G.blackGraph.component).Acyclic ↔
      (G.blockGraph.transversal G.pars t).Acyclic := by
  refine (acyclic_iff_of_injOn (fun q => G.edge q (t q)) ?_ ?_ ?_).symm
  · intro q hq q' hq' h
    exact (hG.edge_inj q hq q' hq' _ _ h).1
  · show (G.black ∪ G.pars.image fun q => G.edge q (t q)) \ G.black =
      G.pars.image fun q => G.edge q (t q)
    refine Finset.union_sdiff_cancel_left (Finset.disjoint_left.2 fun e he he' => ?_)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he'
    exact hG.edge_not_mem q hq _ he
  · intro q hq
    show (G.blackGraph.component (G.ends (G.edge q (t q))).1,
      G.blackGraph.component (G.ends (G.edge q (t q))).2) =
        (G.blackGraph.component (G.node q), G.blackGraph.component (G.premise q (t q)))
    rw [hG.node_eq q hq]
    rfl

/-- **The transversals of the block graph are forests** when the switching graphs are. -/
theorem NoCycle.blockGraph (hH : G.NoCycle) (hG : G.WellFormed) :
    G.blockGraph.NoCycle :=
  fun t => (hG.acyclic_contract_iff t).1 ((hG.contracts_graph t).acyclic (hH t))

/-- **The switching graphs are forests exactly when the black graph is a forest and every
transversal of the block graph is a forest.** -/
theorem WellFormed.noCycle_iff (hG : G.WellFormed) :
    G.NoCycle ↔ G.blackGraph.Acyclic ∧ G.blockGraph.NoCycle := by
  refine ⟨fun hH => ⟨(hH fun _ => false).mono Finset.subset_union_left fun _ _ => rfl,
    hH.blockGraph hG⟩, fun ⟨hB, hT⟩ t => ?_⟩
  exact (hG.contracts_graph t).acyclic_of hB ((hG.acyclic_contract_iff t).2 (hT t))

/-- **A par that can be flipped in the block graph can be flipped.** A switching graph of the
other pars that joined its premises would join their blocks in a transversal. -/
theorem Flippable.of_blockGraph (hG : G.WellFormed) {r : Q} (hr : G.blockGraph.Flippable r) :
    G.Flippable r := by
  intro t h
  refine hr t ?_
  refine h.map G.blackGraph.component fun e he => ?_
  rcases mem_graph_edges.1 he with he | ⟨q, hq, rfl⟩
  · have hc := (component_eq_iff (G := G.blackGraph) (hG.black_mem e he).2).2
      (.single ⟨e, he, Or.inl rfl⟩)
    show (G.blockGraph.transversal (G.pars.erase r) t).Joined
      (G.blackGraph.component (G.ends e).1) (G.blackGraph.component (G.ends e).2)
    rw [hc]
  · refine .single ⟨q, hq, Or.inl ?_⟩
    show (G.blackGraph.component (G.node q), G.blackGraph.component (G.premise q (t q))) =
      (G.blackGraph.component (G.ends (G.edge q (t q))).1,
        G.blackGraph.component (G.ends (G.edge q (t q))).2)
    rw [hG.node_eq q (Finset.mem_of_mem_erase hq)]
    rfl

omit [DecidableEq Q] in
/-- **The block graph is a cherry graph** when every switching graph is a forest and no par has
its premises in one block. -/
theorem WellFormed.blockGraph (hG : G.WellFormed) (hH : G.NoCycle)
    (hdeg : ∀ q ∈ G.pars, ¬ G.blackGraph.Joined (G.premise q false) (G.premise q true)) :
    G.blockGraph.WellFormed where
  centre_mem q hq := Finset.mem_image_of_mem _ (hG.node_mem q hq)
  premise_mem q hq b := Finset.mem_image_of_mem _ (hG.premise_mem q hq b)
  centre_ne q hq b h := by
    have hj := (component_eq_iff (G := G.blackGraph) (hG.premise_mem q hq b)).1 h
    have hb : G.edge q b ∈ (G.graph G.pars fun _ => b).edges :=
      mem_graph_edges.2 (Or.inr ⟨q, hq, rfl⟩)
    refine hH (fun _ => b) _ hb (hG.joined_ends_edge hq ?_)
    exact hj.mono _ (fun e he => Finset.mem_erase.2 ⟨fun h' => hG.edge_not_mem q hq b (h' ▸ he),
      Finset.mem_union_left _ he⟩) fun _ _ => rfl
  premise_ne q hq h :=
    hdeg q hq ((component_eq_iff (G := G.blackGraph) (hG.premise_mem q hq true)).1 h)

/-! ### Flipping from the cherry lemma -/

omit [DecidableEq V] in
/-- **Some par can be flipped, given the cherry lemma**, when every switching graph is a forest
and one of them leaves apart two vertices that the whole graph joins. Contract the pars whose
premises lie in one block, one at a time; this keeps all the hypotheses. When none is left, there
is a par, as otherwise the switching graphs would be the whole graph. The block graph is then a
cherry graph whose transversals are forests, and a cherry that can be flipped there is a par that
can be flipped. The cherry lemma is proved in `FlippableCherries` (`cherryLemma`), which imports
this module. -/
theorem exists_flippable (hC : CherryLemma.{u, w}) :
    ∀ (G : ParGraph V E Q), G.WellFormed → G.NoCycle →
      (∃ t x y, G.whole.Joined x y ∧ ¬ (G.graph G.pars t).Joined x y) →
        ∃ q ∈ G.pars, G.Flippable q := by
  classical
  intro G
  obtain ⟨n, hn⟩ : ∃ n, G.pars.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    intro hG hH hdis
    by_cases hdeg : ∃ q ∈ G.pars, G.blackGraph.Joined (G.premise q false) (G.premise q true)
    · obtain ⟨q, hq, hjq⟩ := hdeg
      have hlt : (G.contractPar q).pars.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hq
      obtain ⟨t, x, y, hxy, hnxy⟩ := hdis
      obtain ⟨r, hr, hfr⟩ := ih _ hlt (G.contractPar q) rfl (hG.contractPar hq)
        (hH.contractPar hq) ⟨t, x, y, joined_whole_contractPar hG hq hjq hxy,
          fun h => hnxy (joined_graph_of_contractPar hG hq hjq h)⟩
      exact ⟨r, Finset.mem_of_mem_erase hr, Flippable.of_contractPar hG hq hjq hfr⟩
    · simp only [not_exists, not_and] at hdeg
      rcases G.pars.eq_empty_or_nonempty with h0 | hne
      · obtain ⟨t, x, y, hxy, hnxy⟩ := hdis
        refine (hnxy (hxy.mono (G.graph G.pars t) (fun e he => ?_) fun _ _ => rfl)).elim
        rcases mem_whole_edges.1 he with he | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
        · exact mem_graph_edges.2 (Or.inl he)
        · exact absurd hq (h0 ▸ Finset.notMem_empty q)
        · exact absurd hq (h0 ▸ Finset.notMem_empty q)
      · obtain ⟨r, hr, hfr⟩ := hC (Finset V) Q G.blockGraph
          (hG.blockGraph hH hdeg) (hH.blockGraph hG) hne
        exact ⟨r, hr, Flippable.of_blockGraph hG hfr⟩

end ParGraph

end TranscendentalSyntax.Graphs
