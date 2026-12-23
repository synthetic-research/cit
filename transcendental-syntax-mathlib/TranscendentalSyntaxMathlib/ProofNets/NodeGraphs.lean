import Mathlib.Data.Finset.Sum
import TranscendentalSyntaxMathlib.Graphs.CherryGraphs
import TranscendentalSyntaxMathlib.ProofNets.Linkings

/-!
# The par graph of a formula with a linking

Paper III (Logic) at main 1bc4e5e9, Section 5, the paragraph "Formulas and proofs" (before
Section 5.1): mix nets, whose switching graphs are forests (`IsMixNet`, in `Linkings.lean`, read
on the blocks of the switchings). This module reads the same criterion on a graph of the nodes of
the formula, a par graph in the sense of `Graphs/CherryGraphs.lean`, so that pars can be flipped
there.
It prepares a proof of Fleury and Retoré's theorem, which the paper cites in that paragraph and
uses for the clause of Lemma 5.3 (LOG-048) on mix nets.

* **Positions** (`Formula.nodes`, `Formula.tensorEdges`, `Formula.parNodes`, `Formula.leafPos`,
  `Formula.exists_parent`): the root is `[]`, and the premise `b` of the node at `p` is at
  `p ++ [b]`. Every node but the root has its parent edge, from a tensor or from a par.
* **Switchings by positions** (`Switching.choice`, `Switching.ofChoice`,
  `Switching.choice_ofChoice`): a switching keeps a premise at each par, and every choice of
  premises at the pars is the one of a switching.
* **The blocks of the nodes** (`Switching.syntaxEdges`, `Switching.syntaxGraph`,
  `Switching.inRoot`, `Switching.blockAt`, `Switching.blockAt_mem_blocks`,
  `Switching.mem_blockAt_leafPos`, `Switching.joined_iff_blockAt_eq`). The switched syntax tree
  keeps the tensor edges and one edge of each par. The block of a node is the block of the
  switching made of the leaves of its component: two nodes are joined exactly when they have the
  same block, and each leaf lies in the block of its position.
* **Edges to premises form a forest** (`Multigraph.acyclic_of_labels`): without the edge from `p`
  to `p ++ [b]`, the positions that extend `p ++ [b]` are closed under the other edges.
* **The par graph** (`Formula.parGraph`, `Formula.wellFormed_parGraph`,
  `Formula.joined_whole_nil`): its vertices are the nodes, its black edges are the tensor edges
  and the pairs of the linking, and each par has its two edges. The whole graph is connected.
* **Mix nets by the par graph** (`Formula.contracts_blockAt`, `Formula.acyclic_graph_iff`,
  `Formula.isMixNet_iff`, `Formula.exists_not_joined`). Contracting the syntax edges of a
  switching graph of the par graph gives the multigraph of the blocks and the pairs; so the
  switching graph is a forest exactly when the pairs make no cycle on the blocks
  (`Multigraph.Contracts.acyclic_iff`). Hence a linking of distinct leaves is a mix net exactly
  when every switching graph of the par graph is a forest. A switching whose blocks the pairs do
  not connect gives a switching graph that leaves apart two nodes, which the whole graph joins.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `Switching`, `Switching.root`, `Switching.others`, `Switching.blocks`,
`Switching.mem_blocks_of_mem_others`, `Switching.root_mem_blocks`, `Switching.WellFormed`,
`Switching.wellFormed` (from `Switchings`); `IsLinking`, `IsMixNet`, `Switching.PairJoins`,
`Switching.Joined`, `Switching.LinksConnect`, `Switching.LinksAcyclic` (from `Linkings`);
`Multigraph`, `Multigraph.Joins`, `Multigraph.Joined`, `Multigraph.eraseEdge`,
`Multigraph.eraseEdge_edges`, `Multigraph.Joined.symm` (from `Multigraphs`);
`Multigraph.Acyclic`, `Multigraph.Joined.map`, `Multigraph.restrict`, `Multigraph.restrict_edges`,
`Multigraph.contract`, `Multigraph.contract_edges`, `Multigraph.Contracts`,
`Multigraph.Contracts.acyclic_iff`, `Multigraph.Contracts.joined_map` (from `Forests`);
`ParGraph`, `ParGraph.WellFormed`, `ParGraph.graph`, `ParGraph.whole`, `ParGraph.NoCycle`,
`ParGraph.mem_graph_edges`, `ParGraph.mem_whole_edges`, `ParGraph.WellFormed.graph_ends_mem`
(from `CherryGraphs`).
-/

namespace TranscendentalSyntax.ProofNets

open TranscendentalSyntax.Graphs TranscendentalSyntax.Graphs.Multigraph

universe u v

namespace Formula

variable {Sym : Type u}

/-- **The nodes of a formula**, by their positions: the root is `[]`, and the premise `b` of the
node at `p` is at `p ++ [b]`, where `false` is the left premise and `true` the right one. -/
def nodes : Formula Sym → Finset (List Bool)
  | leaf _ => {[]}
  | tensor G H => insert [] (G.nodes.image (List.cons false) ∪ H.nodes.image (List.cons true))
  | par G H => insert [] (G.nodes.image (List.cons false) ∪ H.nodes.image (List.cons true))

/-- **The tensor edges**: `(p, b)` for each tensor at `p` and each side `b`, joining `p` to its
premise `p ++ [b]`. -/
def tensorEdges : Formula Sym → Finset (List Bool × Bool)
  | leaf _ => ∅
  | tensor G H => insert ([], false) (insert ([], true)
      (G.tensorEdges.image (fun e => (false :: e.1, e.2)) ∪
        H.tensorEdges.image fun e => (true :: e.1, e.2)))
  | par G H => G.tensorEdges.image (fun e => (false :: e.1, e.2)) ∪
      H.tensorEdges.image fun e => (true :: e.1, e.2)

/-- **The pars**, by their positions. -/
def parNodes : Formula Sym → Finset (List Bool)
  | leaf _ => ∅
  | tensor G H => G.parNodes.image (List.cons false) ∪ H.parNodes.image (List.cons true)
  | par G H => insert [] (G.parNodes.image (List.cons false) ∪ H.parNodes.image (List.cons true))

theorem nil_mem_nodes : ∀ F : Formula Sym, [] ∈ F.nodes
  | leaf _ => Finset.mem_singleton_self _
  | tensor _ _ => Finset.mem_insert_self _ _
  | par _ _ => Finset.mem_insert_self _ _

/-- The ends of a tensor edge are nodes. -/
theorem mem_nodes_of_mem_tensorEdges :
    ∀ {F : Formula Sym} {e : List Bool × Bool}, e ∈ F.tensorEdges →
      e.1 ∈ F.nodes ∧ e.1 ++ [e.2] ∈ F.nodes
  | leaf _, _, he => by simp [tensorEdges] at he
  | tensor G H, e, he => by
    simp only [tensorEdges, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at he
    rcases he with rfl | rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · simp [nodes, nil_mem_nodes]
    · simp [nodes, nil_mem_nodes]
    · have := mem_nodes_of_mem_tensorEdges he'
      simp [nodes, this]
    · have := mem_nodes_of_mem_tensorEdges he'
      simp [nodes, this]
  | par G H, e, he => by
    simp only [tensorEdges, Finset.mem_union, Finset.mem_image] at he
    rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · have := mem_nodes_of_mem_tensorEdges he'
      simp [nodes, this]
    · have := mem_nodes_of_mem_tensorEdges he'
      simp [nodes, this]

/-- A par and its premises are nodes. -/
theorem mem_nodes_of_mem_parNodes :
    ∀ {F : Formula Sym} {q : List Bool}, q ∈ F.parNodes → q ∈ F.nodes ∧ ∀ b, q ++ [b] ∈ F.nodes
  | leaf _, _, hq => by simp [parNodes] at hq
  | tensor G H, q, hq => by
    simp only [parNodes, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · have := mem_nodes_of_mem_parNodes hq'
      simp [nodes, this]
    · have := mem_nodes_of_mem_parNodes hq'
      simp [nodes, this]
  | par G H, q, hq => by
    simp only [parNodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with rfl | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · refine ⟨nil_mem_nodes _, fun b => ?_⟩
      cases b <;> simp [nodes, nil_mem_nodes]
    · have := mem_nodes_of_mem_parNodes hq'
      simp [nodes, this]
    · have := mem_nodes_of_mem_parNodes hq'
      simp [nodes, this]

/-- A par is not a tensor. -/
theorem not_mem_tensorEdges_of_mem_parNodes :
    ∀ {F : Formula Sym} {q : List Bool}, q ∈ F.parNodes → ∀ b, (q, b) ∉ F.tensorEdges
  | leaf _, _, hq, _ => by simp [parNodes] at hq
  | tensor G H, q, hq, b => by
    simp only [parNodes, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · have := not_mem_tensorEdges_of_mem_parNodes hq' b
      simpa [tensorEdges] using this
    · have := not_mem_tensorEdges_of_mem_parNodes hq' b
      simpa [tensorEdges] using this
  | par G H, q, hq, b => by
    simp only [parNodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with rfl | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · simp [tensorEdges]
    · have := not_mem_tensorEdges_of_mem_parNodes hq' b
      simpa [tensorEdges] using this
    · have := not_mem_tensorEdges_of_mem_parNodes hq' b
      simpa [tensorEdges] using this

/-- **Every node but the root has its parent edge**: a tensor edge, or an edge of a par. -/
theorem exists_parent : ∀ {F : Formula Sym} {x : List Bool}, x ∈ F.nodes → x = [] ∨
    ∃ p b, x = p ++ [b] ∧ ((p, b) ∈ F.tensorEdges ∨ p ∈ F.parNodes)
  | leaf _, _, hx => Or.inl (Finset.mem_singleton.1 hx)
  | tensor G H, x, hx => by
    simp only [nodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact Or.inl rfl
    · rcases exists_parent hr with rfl | ⟨p, b, rfl, h⟩
      · exact Or.inr ⟨[], false, rfl, Or.inl (by simp [tensorEdges])⟩
      · refine Or.inr ⟨false :: p, b, rfl, ?_⟩
        rcases h with h | h
        · exact Or.inl (by simp [tensorEdges, h])
        · exact Or.inr (by simp [parNodes, h])
    · rcases exists_parent hr with rfl | ⟨p, b, rfl, h⟩
      · exact Or.inr ⟨[], true, rfl, Or.inl (by simp [tensorEdges])⟩
      · refine Or.inr ⟨true :: p, b, rfl, ?_⟩
        rcases h with h | h
        · exact Or.inl (by simp [tensorEdges, h])
        · exact Or.inr (by simp [parNodes, h])
  | par G H, x, hx => by
    simp only [nodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact Or.inl rfl
    · rcases exists_parent hr with rfl | ⟨p, b, rfl, h⟩
      · exact Or.inr ⟨[], false, rfl, Or.inr (by simp [parNodes])⟩
      · refine Or.inr ⟨false :: p, b, rfl, ?_⟩
        rcases h with h | h
        · exact Or.inl (by simp [tensorEdges, h])
        · exact Or.inr (by simp [parNodes, h])
    · rcases exists_parent hr with rfl | ⟨p, b, rfl, h⟩
      · exact Or.inr ⟨[], true, rfl, Or.inr (by simp [parNodes])⟩
      · refine Or.inr ⟨true :: p, b, rfl, ?_⟩
        rcases h with h | h
        · exact Or.inl (by simp [tensorEdges, h])
        · exact Or.inr (by simp [parNodes, h])

variable [DecidableEq Sym]

/-- **The position of the leaf `a`** (`[]` if `a` is not a leaf). -/
def leafPos : Formula Sym → Sym → List Bool
  | leaf _, _ => []
  | tensor G H, a => if a ∈ G.leaves then false :: G.leafPos a else true :: H.leafPos a
  | par G H, a => if a ∈ G.leaves then false :: G.leafPos a else true :: H.leafPos a

/-- The position of a leaf is a node. -/
theorem leafPos_mem_nodes : ∀ {F : Formula Sym} {a : Sym}, a ∈ F.leaves → F.leafPos a ∈ F.nodes
  | leaf _, _, _ => Finset.mem_singleton_self _
  | tensor G H, a, ha => by
    by_cases hG : a ∈ G.leaves
    · simp [leafPos, hG, nodes, leafPos_mem_nodes hG]
    · have hH : a ∈ H.leaves := by
        simp only [leaves, Finset.mem_union] at ha
        tauto
      simp [leafPos, hG, nodes, leafPos_mem_nodes hH]
  | par G H, a, ha => by
    by_cases hG : a ∈ G.leaves
    · simp [leafPos, hG, nodes, leafPos_mem_nodes hG]
    · have hH : a ∈ H.leaves := by
        simp only [leaves, Finset.mem_union] at ha
        tauto
      simp [leafPos, hG, nodes, leafPos_mem_nodes hH]

end Formula

namespace Switching

variable {Sym : Type u}

/-- **The premise that a switching keeps** at the par at `p` (`false` at other positions). -/
def choice : {F : Formula Sym} → Switching F → List Bool → Bool
  | _, leaf _, _ => false
  | _, tensor _ _, [] => false
  | _, tensor g _, false :: p => g.choice p
  | _, tensor _ h, true :: p => h.choice p
  | _, left _ _, [] => false
  | _, left g _, false :: p => g.choice p
  | _, left _ h, true :: p => h.choice p
  | _, right _ _, [] => true
  | _, right g _, false :: p => g.choice p
  | _, right _ h, true :: p => h.choice p

/-- **The switching that keeps the premise `t p`** at the par at `p`. -/
def ofChoice : (F : Formula Sym) → (List Bool → Bool) → Switching F
  | .leaf a, _ => .leaf a
  | .tensor G H, t =>
    .tensor (ofChoice G fun p => t (false :: p)) (ofChoice H fun p => t (true :: p))
  | .par G H, t =>
    cond (t []) (.right (ofChoice G fun p => t (false :: p)) (ofChoice H fun p => t (true :: p)))
      (.left (ofChoice G fun p => t (false :: p)) (ofChoice H fun p => t (true :: p)))

/-- The switching of `t` keeps the premise `t q` at each par `q`. -/
theorem choice_ofChoice : ∀ (F : Formula Sym) (t : List Bool → Bool), ∀ q ∈ F.parNodes,
    (ofChoice F t).choice q = t q
  | .leaf _, _, q, hq => by simp [Formula.parNodes] at hq
  | .tensor G H, t, q, hq => by
    simp only [Formula.parNodes, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · exact choice_ofChoice G _ q' hq'
    · exact choice_ofChoice H _ q' hq'
  | .par G H, t, q, hq => by
    simp only [Formula.parNodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hq
    cases ht : t [] <;>
    rcases hq with rfl | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩ <;>
    simp only [ofChoice, ht, Bool.cond_true, Bool.cond_false, choice]
    · exact choice_ofChoice G _ q' hq'
    · exact choice_ofChoice H _ q' hq'
    · exact choice_ofChoice G _ q' hq'
    · exact choice_ofChoice H _ q' hq'

/-- **The edges of the switched syntax tree**: the tensor edges and the kept edge of each par. -/
def syntaxEdges {F : Formula Sym} (w : Switching F) : Finset (List Bool × Bool) :=
  F.tensorEdges ∪ F.parNodes.image fun q => (q, w.choice q)

/-- **The switched syntax tree**, a forest on the nodes. -/
def syntaxGraph {F : Formula Sym} (w : Switching F) : Multigraph (List Bool) (List Bool × Bool) :=
  ⟨F.nodes, w.syntaxEdges, fun e => (e.1, e.1 ++ [e.2])⟩

theorem syntaxEdges_leaf (a : Sym) : (leaf a).syntaxEdges = ∅ := by
  simp [syntaxEdges, Formula.tensorEdges, Formula.parNodes]

theorem syntaxEdges_tensor {G H : Formula Sym} (g : Switching G) (h : Switching H) :
    (tensor g h).syntaxEdges = insert ([], false) (insert ([], true)
      (g.syntaxEdges.image (fun e => (false :: e.1, e.2)) ∪
        h.syntaxEdges.image fun e => (true :: e.1, e.2))) := by
  ext ⟨p, b⟩
  rcases p with _ | ⟨_ | _, p⟩ <;>
  simp [syntaxEdges, Formula.tensorEdges, Formula.parNodes, choice]

theorem syntaxEdges_left {G H : Formula Sym} (g : Switching G) (h : Switching H) :
    (left g h).syntaxEdges = insert ([], false)
      (g.syntaxEdges.image (fun e => (false :: e.1, e.2)) ∪
        h.syntaxEdges.image fun e => (true :: e.1, e.2)) := by
  ext ⟨p, b⟩
  rcases p with _ | ⟨_ | _, p⟩ <;>
  simp [syntaxEdges, Formula.tensorEdges, Formula.parNodes, choice]

theorem syntaxEdges_right {G H : Formula Sym} (g : Switching G) (h : Switching H) :
    (right g h).syntaxEdges = insert ([], true)
      (g.syntaxEdges.image (fun e => (false :: e.1, e.2)) ∪
        h.syntaxEdges.image fun e => (true :: e.1, e.2)) := by
  ext ⟨p, b⟩
  rcases p with _ | ⟨_ | _, p⟩ <;>
  simp [syntaxEdges, Formula.tensorEdges, Formula.parNodes, choice]

/-- **The node at `p` lies in the root component** of the switched syntax tree, the one of the
root (`true` at positions that are not nodes below a leaf). -/
def inRoot : {F : Formula Sym} → Switching F → List Bool → Bool
  | _, leaf _, _ => true
  | _, tensor _ _, [] => true
  | _, tensor g _, false :: p => g.inRoot p
  | _, tensor _ h, true :: p => h.inRoot p
  | _, left _ _, [] => true
  | _, left g _, false :: p => g.inRoot p
  | _, left _ _, true :: _ => false
  | _, right _ _, [] => true
  | _, right _ _, false :: _ => false
  | _, right _ h, true :: p => h.inRoot p

theorem inRoot_nil : ∀ {F : Formula Sym} (w : Switching F), w.inRoot [] = true
  | _, leaf _ => rfl
  | _, tensor _ _ => rfl
  | _, left _ _ => rfl
  | _, right _ _ => rfl

/-- The tensor at the root keeps the edges to both premises. -/
theorem mem_syntaxEdges_tensor_nil {G H : Formula Sym} (g : Switching G) (h : Switching H)
    (b : Bool) : ([], b) ∈ (tensor g h).syntaxEdges := by
  rw [syntaxEdges_tensor]
  cases b <;> simp

/-- A par keeps the edge to its kept premise. -/
theorem mem_syntaxEdges_left_nil {G H : Formula Sym} (g : Switching G) (h : Switching H) :
    ([], false) ∈ (left g h).syntaxEdges := by
  rw [syntaxEdges_left]
  exact Finset.mem_insert_self _ _

theorem mem_syntaxEdges_right_nil {G H : Formula Sym} (g : Switching G) (h : Switching H) :
    ([], true) ∈ (right g h).syntaxEdges := by
  rw [syntaxEdges_right]
  exact Finset.mem_insert_self _ _

theorem cons_mem_syntaxEdges_tensor {G H : Formula Sym} (g : Switching G) (h : Switching H)
    (b : Bool) {e : List Bool × Bool} (he : e ∈ (bif b then h.syntaxEdges else g.syntaxEdges)) :
    (b :: e.1, e.2) ∈ (tensor g h).syntaxEdges := by
  rw [syntaxEdges_tensor]
  cases b <;> simp only [Bool.cond_true, Bool.cond_false] at he <;> simp [he]

theorem cons_mem_syntaxEdges_left {G H : Formula Sym} (g : Switching G) (h : Switching H)
    (b : Bool) {e : List Bool × Bool} (he : e ∈ (bif b then h.syntaxEdges else g.syntaxEdges)) :
    (b :: e.1, e.2) ∈ (left g h).syntaxEdges := by
  rw [syntaxEdges_left]
  cases b <;> simp only [Bool.cond_true, Bool.cond_false] at he <;> simp [he]

theorem cons_mem_syntaxEdges_right {G H : Formula Sym} (g : Switching G) (h : Switching H)
    (b : Bool) {e : List Bool × Bool} (he : e ∈ (bif b then h.syntaxEdges else g.syntaxEdges)) :
    (b :: e.1, e.2) ∈ (right g h).syntaxEdges := by
  rw [syntaxEdges_right]
  cases b <;> simp only [Bool.cond_true, Bool.cond_false] at he <;> simp [he]

/-- **Paths below a premise**: a path of the switched syntax tree of a premise is one of the
formula, one level down. -/
theorem joined_cons {F G : Formula Sym} {w : Switching F} {g : Switching G} (b : Bool)
    (hE : ∀ e ∈ g.syntaxEdges, (b :: e.1, e.2) ∈ w.syntaxEdges) {r r' : List Bool}
    (h : g.syntaxGraph.Joined r r') : w.syntaxGraph.Joined (b :: r) (b :: r') :=
  h.map (List.cons b) fun e he => .single ⟨(b :: e.1, e.2), hE e he, Or.inl rfl⟩

/-- **The nodes of the root component are joined to the root.** -/
theorem joined_nil_of_inRoot {F : Formula Sym} (w : Switching F) :
    ∀ x ∈ F.nodes, w.inRoot x = true → w.syntaxGraph.Joined x [] := by
  induction w with
  | leaf a =>
    intro x hx _
    rw [Finset.mem_singleton.1 hx]
  | @tensor G H g h ihg ihh =>
    intro x hx hr
    simp only [Formula.nodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
    · exact .refl
    · refine (joined_cons false (fun e he => cons_mem_syntaxEdges_tensor g h false he)
        (ihg r hr' hr)).tail ⟨([], false), mem_syntaxEdges_tensor_nil g h false, Or.inr rfl⟩
    · refine (joined_cons true (fun e he => cons_mem_syntaxEdges_tensor g h true he)
        (ihh r hr' hr)).tail ⟨([], true), mem_syntaxEdges_tensor_nil g h true, Or.inr rfl⟩
  | @left G H g h ihg _ =>
    intro x hx hr
    simp only [Formula.nodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
    · exact .refl
    · refine (joined_cons false (fun e he => cons_mem_syntaxEdges_left g h false he)
        (ihg r hr' hr)).tail ⟨([], false), mem_syntaxEdges_left_nil g h, Or.inr rfl⟩
    · simp [inRoot] at hr
  | @right G H g h _ ihh =>
    intro x hx hr
    simp only [Formula.nodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
    · exact .refl
    · simp [inRoot] at hr
    · refine (joined_cons true (fun e he => cons_mem_syntaxEdges_right g h true he)
        (ihh r hr' hr)).tail ⟨([], true), mem_syntaxEdges_right_nil g h, Or.inr rfl⟩

variable [DecidableEq Sym]

/-- **The block of the node at `p`**: the leaves of its component in the switched syntax tree
(`Switching.blocks`). -/
def blockAt : {F : Formula Sym} → Switching F → List Bool → Finset Sym
  | _, leaf a, _ => {a}
  | _, tensor g h, [] => g.root ∪ h.root
  | _, tensor g h, false :: p => if g.inRoot p then g.root ∪ h.root else g.blockAt p
  | _, tensor g h, true :: p => if h.inRoot p then g.root ∪ h.root else h.blockAt p
  | _, left g _, [] => g.root
  | _, left g _, false :: p => g.blockAt p
  | _, left _ h, true :: p => h.blockAt p
  | _, right _ h, [] => h.root
  | _, right g _, false :: p => g.blockAt p
  | _, right _ h, true :: p => h.blockAt p

theorem blockAt_nil : ∀ {F : Formula Sym} (w : Switching F), w.blockAt [] = w.root
  | _, leaf _ => rfl
  | _, tensor _ _ => rfl
  | _, left _ _ => rfl
  | _, right _ _ => rfl

/-- **The block of a node is the root block, or another block**, as the node lies in the root
component or not. -/
theorem blockAt_spec : ∀ {F : Formula Sym} (w : Switching F) (x : List Bool),
    (w.inRoot x = true → w.blockAt x = w.root) ∧ (w.inRoot x = false → w.blockAt x ∈ w.others)
  | _, leaf _, _ => ⟨fun _ => rfl, fun h => by simp [inRoot] at h⟩
  | _, tensor _ _, [] => ⟨fun _ => rfl, fun h => by simp [inRoot] at h⟩
  | _, tensor g h, false :: p => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only [inRoot] at hx
      simp [blockAt, hx, root]
    · simp only [inRoot] at hx
      simp only [blockAt, hx, Bool.false_eq_true, ite_false, others]
      exact Finset.mem_union_left _ ((blockAt_spec g p).2 hx)
  | _, tensor g h, true :: p => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only [inRoot] at hx
      simp [blockAt, hx, root]
    · simp only [inRoot] at hx
      simp only [blockAt, hx, Bool.false_eq_true, ite_false, others]
      exact Finset.mem_union_right _ ((blockAt_spec h p).2 hx)
  | _, left _ _, [] => ⟨fun _ => rfl, fun h => by simp [inRoot] at h⟩
  | _, left g _, false :: p => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · exact (blockAt_spec g p).1 hx
    · exact Finset.mem_union_left _ ((blockAt_spec g p).2 hx)
  | _, left _ h, true :: p => by
    refine ⟨fun hx => by simp [inRoot] at hx, fun _ => ?_⟩
    show h.blockAt p ∈ _ ∪ insert h.root h.others
    cases hp : h.inRoot p
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem ((blockAt_spec h p).2 hp))
    · rw [(blockAt_spec h p).1 hp]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  | _, right _ _, [] => ⟨fun _ => rfl, fun h => by simp [inRoot] at h⟩
  | _, right g _, false :: p => by
    refine ⟨fun hx => by simp [inRoot] at hx, fun _ => ?_⟩
    show g.blockAt p ∈ insert g.root g.others ∪ _
    cases hp : g.inRoot p
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem ((blockAt_spec g p).2 hp))
    · rw [(blockAt_spec g p).1 hp]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  | _, right _ h, true :: p => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · exact (blockAt_spec h p).1 hx
    · exact Finset.mem_union_right _ ((blockAt_spec h p).2 hx)

/-- The block of a node is a block. -/
theorem blockAt_mem_blocks {F : Formula Sym} (w : Switching F) (x : List Bool) :
    w.blockAt x ∈ w.blocks := by
  cases hx : w.inRoot x
  · exact mem_blocks_of_mem_others w ((blockAt_spec w x).2 hx)
  · rw [(blockAt_spec w x).1 hx]
    exact root_mem_blocks w

/-- **A leaf lies in the block of its position.** -/
theorem mem_blockAt_leafPos {F : Formula Sym} (w : Switching F) :
    ∀ {a : Sym}, a ∈ F.leaves → a ∈ w.blockAt (F.leafPos a) := by
  induction w with
  | leaf a => exact fun ha => ha
  | @tensor G H g h ihg ihh =>
    intro a ha
    by_cases hG : a ∈ G.leaves
    · have hg := ihg hG
      simp only [Formula.leafPos, hG, ite_true, blockAt]
      cases hx : g.inRoot (G.leafPos a)
      · simpa using hg
      · rw [(blockAt_spec g _).1 hx] at hg
        simp [hg]
    · have hH : a ∈ H.leaves := by
        simp only [Formula.leaves, Finset.mem_union] at ha
        tauto
      have hh := ihh hH
      simp only [Formula.leafPos, hG, ite_false, blockAt]
      cases hx : h.inRoot (H.leafPos a)
      · simpa using hh
      · rw [(blockAt_spec h _).1 hx] at hh
        simp [hh]
  | @left G H g h ihg ihh =>
    intro a ha
    by_cases hG : a ∈ G.leaves
    · simpa [Formula.leafPos, hG, blockAt] using ihg hG
    · have hH : a ∈ H.leaves := by
        simp only [Formula.leaves, Finset.mem_union] at ha
        tauto
      simpa [Formula.leafPos, hG, blockAt] using ihh hH
  | @right G H g h ihg ihh =>
    intro a ha
    by_cases hG : a ∈ G.leaves
    · simpa [Formula.leafPos, hG, blockAt] using ihg hG
    · have hH : a ∈ H.leaves := by
        simp only [Formula.leaves, Finset.mem_union] at ha
        tauto
      simpa [Formula.leafPos, hG, blockAt] using ihh hH

/-- **An edge of the switched syntax tree stays in one component**: its ends have the same
block. -/
theorem blockAt_eq_of_mem_syntaxEdges {F : Formula Sym} (w : Switching F) :
    ∀ e ∈ w.syntaxEdges,
      w.inRoot e.1 = w.inRoot (e.1 ++ [e.2]) ∧ w.blockAt e.1 = w.blockAt (e.1 ++ [e.2]) := by
  induction w with
  | leaf a => intro e he; simp [syntaxEdges_leaf] at he
  | @tensor G H g h ihg ihh =>
    intro e he
    rw [syntaxEdges_tensor] at he
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at he
    rcases he with rfl | rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · simp [inRoot, blockAt, inRoot_nil]
    · simp [inRoot, blockAt, inRoot_nil]
    · obtain ⟨h1, h2⟩ := ihg e' he'
      simp only [List.cons_append, inRoot, blockAt]
      exact ⟨h1, by rw [h1, h2]⟩
    · obtain ⟨h1, h2⟩ := ihh e' he'
      simp only [List.cons_append, inRoot, blockAt]
      exact ⟨h1, by rw [h1, h2]⟩
  | @left G H g h ihg ihh =>
    intro e he
    rw [syntaxEdges_left] at he
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at he
    rcases he with rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · simp [inRoot, blockAt, inRoot_nil, blockAt_nil]
    · obtain ⟨h1, h2⟩ := ihg e' he'
      simp only [List.cons_append, inRoot, blockAt]
      exact ⟨h1, h2⟩
    · obtain ⟨-, h2⟩ := ihh e' he'
      simp only [List.cons_append, inRoot, blockAt]
      exact ⟨trivial, h2⟩
  | @right G H g h ihg ihh =>
    intro e he
    rw [syntaxEdges_right] at he
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at he
    rcases he with rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · simp [inRoot, blockAt, inRoot_nil, blockAt_nil]
    · obtain ⟨-, h2⟩ := ihg e' he'
      simp only [List.cons_append, inRoot, blockAt]
      exact ⟨trivial, h2⟩
    · obtain ⟨h1, h2⟩ := ihh e' he'
      simp only [List.cons_append, inRoot, blockAt]
      exact ⟨h1, h2⟩

/-- **A node is joined to the leaves of its block** in the switched syntax tree. -/
theorem joined_leafPos {F : Formula Sym} (w : Switching F) (hD : F.DistinctLeaves) :
    ∀ x ∈ F.nodes, ∀ a ∈ w.blockAt x, w.syntaxGraph.Joined x (F.leafPos a) := by
  induction w with
  | leaf a =>
    intro x hx b hb
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hb]
    exact .refl
  | @tensor G H g h ihg ihh =>
    obtain ⟨hDG, hDH, hGH⟩ := hD
    have hEg : ∀ e ∈ g.syntaxEdges, (false :: e.1, e.2) ∈ (tensor g h).syntaxEdges :=
      fun e he => cons_mem_syntaxEdges_tensor g h false he
    have hEh : ∀ e ∈ h.syntaxEdges, (true :: e.1, e.2) ∈ (tensor g h).syntaxEdges :=
      fun e he => cons_mem_syntaxEdges_tensor g h true he
    -- the root is joined to the leaves of the root block
    have hroot : ∀ a ∈ g.root ∪ h.root,
        (tensor g h).syntaxGraph.Joined [] ((Formula.tensor G H).leafPos a) := by
      intro a ha
      rcases Finset.mem_union.1 ha with ha | ha
      · have haG : a ∈ G.leaves :=
          (wellFormed g hDG).subset _ (root_mem_blocks g) ha
        rw [← blockAt_nil] at ha
        simp only [Formula.leafPos, haG, ite_true]
        exact Relation.ReflTransGen.head ⟨([], false), mem_syntaxEdges_tensor_nil g h false,
          Or.inl rfl⟩ (joined_cons false hEg (ihg hDG [] (Formula.nil_mem_nodes G) a ha))
      · have haH : a ∈ H.leaves :=
          (wellFormed h hDH).subset _ (root_mem_blocks h) ha
        have haG : a ∉ G.leaves := fun h' => Finset.disjoint_left.1 hGH h' haH
        rw [← blockAt_nil] at ha
        simp only [Formula.leafPos, haG, ite_false]
        exact Relation.ReflTransGen.head ⟨([], true), mem_syntaxEdges_tensor_nil g h true,
          Or.inl rfl⟩ (joined_cons true hEh (ihh hDH [] (Formula.nil_mem_nodes H) a ha))
    intro x hx a ha
    simp only [Formula.nodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact hroot a ha
    · cases hx : g.inRoot r
      · simp only [blockAt, hx, Bool.false_eq_true, ite_false] at ha
        have haG : a ∈ G.leaves := (wellFormed g hDG).subset _ (blockAt_mem_blocks g r) ha
        simp only [Formula.leafPos, haG, ite_true]
        exact joined_cons false hEg (ihg hDG r hr a ha)
      · simp only [blockAt, hx, ite_true] at ha
        refine Relation.ReflTransGen.trans ?_ (hroot a ha)
        exact joined_nil_of_inRoot (tensor g h) (false :: r) (by simp [Formula.nodes, hr]) hx
    · cases hx : h.inRoot r
      · simp only [blockAt, hx, Bool.false_eq_true, ite_false] at ha
        have haH : a ∈ H.leaves := (wellFormed h hDH).subset _ (blockAt_mem_blocks h r) ha
        have haG : a ∉ G.leaves := fun h' => Finset.disjoint_left.1 hGH h' haH
        simp only [Formula.leafPos, haG, ite_false]
        exact joined_cons true hEh (ihh hDH r hr a ha)
      · simp only [blockAt, hx, ite_true] at ha
        refine Relation.ReflTransGen.trans ?_ (hroot a ha)
        exact joined_nil_of_inRoot (tensor g h) (true :: r) (by simp [Formula.nodes, hr]) hx
  | @left G H g h ihg ihh =>
    obtain ⟨hDG, hDH, hGH⟩ := hD
    have hEg : ∀ e ∈ g.syntaxEdges, (false :: e.1, e.2) ∈ (left g h).syntaxEdges :=
      fun e he => cons_mem_syntaxEdges_left g h false he
    have hEh : ∀ e ∈ h.syntaxEdges, (true :: e.1, e.2) ∈ (left g h).syntaxEdges :=
      fun e he => cons_mem_syntaxEdges_left g h true he
    intro x hx a ha
    simp only [Formula.nodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · have ha' : a ∈ g.blockAt [] := by rw [blockAt_nil]; exact ha
      have haG : a ∈ G.leaves := (wellFormed g hDG).subset _ (blockAt_mem_blocks g []) ha'
      simp only [Formula.leafPos, haG, ite_true]
      exact Relation.ReflTransGen.head ⟨([], false), mem_syntaxEdges_left_nil g h, Or.inl rfl⟩
        (joined_cons false hEg (ihg hDG [] (Formula.nil_mem_nodes G) a ha'))
    · have haG : a ∈ G.leaves := (wellFormed g hDG).subset _ (blockAt_mem_blocks g r) ha
      simp only [Formula.leafPos, haG, ite_true]
      exact joined_cons false hEg (ihg hDG r hr a ha)
    · have haH : a ∈ H.leaves := (wellFormed h hDH).subset _ (blockAt_mem_blocks h r) ha
      have haG : a ∉ G.leaves := fun h' => Finset.disjoint_left.1 hGH h' haH
      simp only [Formula.leafPos, haG, ite_false]
      exact joined_cons true hEh (ihh hDH r hr a ha)
  | @right G H g h ihg ihh =>
    obtain ⟨hDG, hDH, hGH⟩ := hD
    have hEg : ∀ e ∈ g.syntaxEdges, (false :: e.1, e.2) ∈ (right g h).syntaxEdges :=
      fun e he => cons_mem_syntaxEdges_right g h false he
    have hEh : ∀ e ∈ h.syntaxEdges, (true :: e.1, e.2) ∈ (right g h).syntaxEdges :=
      fun e he => cons_mem_syntaxEdges_right g h true he
    intro x hx a ha
    simp only [Formula.nodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · have ha' : a ∈ h.blockAt [] := by rw [blockAt_nil]; exact ha
      have haH : a ∈ H.leaves := (wellFormed h hDH).subset _ (blockAt_mem_blocks h []) ha'
      have haG : a ∉ G.leaves := fun h' => Finset.disjoint_left.1 hGH h' haH
      simp only [Formula.leafPos, haG, ite_false]
      exact Relation.ReflTransGen.head ⟨([], true), mem_syntaxEdges_right_nil g h, Or.inl rfl⟩
        (joined_cons true hEh (ihh hDH [] (Formula.nil_mem_nodes H) a ha'))
    · have haG : a ∈ G.leaves := (wellFormed g hDG).subset _ (blockAt_mem_blocks g r) ha
      simp only [Formula.leafPos, haG, ite_true]
      exact joined_cons false hEg (ihg hDG r hr a ha)
    · have haH : a ∈ H.leaves := (wellFormed h hDH).subset _ (blockAt_mem_blocks h r) ha
      have haG : a ∉ G.leaves := fun h' => Finset.disjoint_left.1 hGH h' haH
      simp only [Formula.leafPos, haG, ite_false]
      exact joined_cons true hEh (ihh hDH r hr a ha)

/-- Nodes joined in the switched syntax tree have the same block. -/
theorem blockAt_eq_of_joined {F : Formula Sym} (w : Switching F) {x y : List Bool}
    (h : w.syntaxGraph.Joined x y) : w.blockAt x = w.blockAt y := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    obtain ⟨e, he, hends | hends⟩ := hst
    · change (e.1, e.1 ++ [e.2]) = _ at hends
      simp only [Prod.mk.injEq] at hends
      rw [ih, ← hends.1, ← hends.2]
      exact (blockAt_eq_of_mem_syntaxEdges w e he).2
    · change (e.1, e.1 ++ [e.2]) = _ at hends
      simp only [Prod.mk.injEq] at hends
      rw [ih, ← hends.1, ← hends.2]
      exact (blockAt_eq_of_mem_syntaxEdges w e he).2.symm

/-- **Two nodes are joined in the switched syntax tree exactly when they have the same
block.** -/
theorem joined_iff_blockAt_eq {F : Formula Sym} (w : Switching F) (hD : F.DistinctLeaves)
    {x y : List Bool} (hx : x ∈ F.nodes) (hy : y ∈ F.nodes) :
    w.syntaxGraph.Joined x y ↔ w.blockAt x = w.blockAt y := by
  refine ⟨blockAt_eq_of_joined w, fun h => ?_⟩
  obtain ⟨a, ha⟩ := (wellFormed w hD).nonempty _ (blockAt_mem_blocks w x)
  exact (joined_leafPos w hD x hx a ha).trans (joined_leafPos w hD y hy a (h ▸ ha)).symm

end Switching

/-! ### Edges from positions to their premises -/

/-- **Edges from positions to their premises form a forest**: if each edge `e` goes from a
position `p` to `p ++ [b]`, where `(p, b)` is its label, and different edges have different
labels, the multigraph is a forest. Without an edge `e`, the positions that extend its second end
are closed under the other edges, and its first end is not one of them. -/
theorem _root_.TranscendentalSyntax.Graphs.Multigraph.acyclic_of_labels {E : Type v}
    [DecidableEq E] (G : Multigraph (List Bool) E) (lab : E → List Bool × Bool)
    (hlab : ∀ e ∈ G.edges, ∀ e' ∈ G.edges, lab e = lab e' → e = e')
    (hends : ∀ e ∈ G.edges, G.ends e = ((lab e).1, (lab e).1 ++ [(lab e).2])) : G.Acyclic := by
  intro e he hj
  have key : ∀ {x y}, (G.eraseEdge e).Joined x y →
      ((lab e).1 ++ [(lab e).2] <+: x ↔ (lab e).1 ++ [(lab e).2] <+: y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Iff.rfl
    | tail _ hst ih =>
      obtain ⟨e', he', hends'⟩ := hst
      obtain ⟨hne, he'⟩ := Finset.mem_erase.1 he'
      have hstep : (lab e).1 ++ [(lab e).2] <+: (lab e').1 ↔
          (lab e).1 ++ [(lab e).2] <+: (lab e').1 ++ [(lab e').2] := by
        refine ⟨fun h => h.trans (List.prefix_append _ _), fun h => ?_⟩
        rcases List.prefix_concat_iff.1 h with h | h
        · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
          exact absurd (hlab e he e' he' (Prod.ext h1 (List.singleton_inj.1 h2))).symm hne
        · exact h
      change G.ends e' = _ ∨ G.ends e' = _ at hends'
      rw [hends e' he'] at hends'
      rcases hends' with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact ih.trans hstep
      · exact ih.trans hstep.symm
  rw [hends e he] at hj
  have h2 := (key hj).2 (List.prefix_refl _)
  have := h2.length_le
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  omega

/-! ### The par graph of a formula with a linking -/

namespace Formula

variable {Sym : Type u} [DecidableEq Sym]

/-- **The par graph of a formula with a linking**: its vertices are the nodes, the tensor edges
and the pairs of the linking are black, and each par has its two edges. -/
def parGraph (F : Formula Sym) (L : Finset (Sym × Sym)) :
    ParGraph (List Bool) ((List Bool × Bool) ⊕ (Sym × Sym)) (List Bool) where
  verts := F.nodes
  ends := Sum.elim (fun e => (e.1, e.1 ++ [e.2])) fun p => (F.leafPos p.1, F.leafPos p.2)
  black := F.tensorEdges.disjSum L
  pars := F.parNodes
  edge q b := .inl (q, b)

/-- The par graph is well formed when the pairs of the linking join leaves. -/
theorem wellFormed_parGraph {F : Formula Sym} {L : Finset (Sym × Sym)}
    (hL : ∀ p ∈ L, p.1 ∈ F.leaves ∧ p.2 ∈ F.leaves) : (F.parGraph L).WellFormed where
  black_mem e he := by
    rcases Finset.mem_disjSum.1 he with ⟨e', he', rfl⟩ | ⟨p, hp, rfl⟩
    · exact mem_nodes_of_mem_tensorEdges he'
    · exact ⟨leafPos_mem_nodes (hL p hp).1, leafPos_mem_nodes (hL p hp).2⟩
  node_mem q hq := (mem_nodes_of_mem_parNodes hq).1
  premise_mem q hq b := (mem_nodes_of_mem_parNodes hq).2 b
  node_eq _ _ _ := rfl
  edge_not_mem q hq b h :=
    not_mem_tensorEdges_of_mem_parNodes hq b (Finset.inl_mem_disjSum.1 h)
  edge_inj _ _ _ _ _ _ h := by simpa [parGraph] using h

variable {F : Formula Sym} {L : Finset (Sym × Sym)}

/-- **The whole par graph is connected**: every node is joined to the root. -/
theorem joined_whole_nil {x : List Bool} (hx : x ∈ F.nodes) :
    (F.parGraph L).whole.Joined x [] := by
  obtain ⟨n, hn⟩ : ∃ n, x.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases exists_parent hx with rfl | ⟨p, b, rfl, hpb⟩
    · exact .refl
    · have hp : p ∈ F.nodes := by
        rcases hpb with h | h
        · exact (mem_nodes_of_mem_tensorEdges h).1
        · exact (mem_nodes_of_mem_parNodes h).1
      have hlt : p.length < n := by
        rw [← hn, List.length_append]
        simp
      refine Relation.ReflTransGen.head ⟨.inl (p, b), ?_, Or.inr rfl⟩ (ih _ hlt hp rfl)
      rcases hpb with h | h
      · exact ParGraph.mem_whole_edges.2 (Or.inl (Finset.inl_mem_disjSum.2 h))
      · cases b
        · exact ParGraph.mem_whole_edges.2 (Or.inr (Or.inl ⟨p, h, rfl⟩))
        · exact ParGraph.mem_whole_edges.2 (Or.inr (Or.inr ⟨p, h, rfl⟩))

section Bridge

variable {t : List Bool → Bool} {w : Switching F}

/-- The syntax edges of a switching graph of the par graph are those of the switched syntax
tree. -/
theorem inl_mem_graph (hw : ∀ q ∈ F.parNodes, w.choice q = t q) {e : List Bool × Bool} :
    Sum.inl e ∈ ((F.parGraph L).graph F.parNodes t).edges ↔ e ∈ w.syntaxEdges := by
  rw [ParGraph.mem_graph_edges]
  simp only [parGraph, Finset.inl_mem_disjSum, Sum.inl.injEq, Switching.syntaxEdges,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, by rw [hw q hq]⟩
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, by rw [hw q hq]⟩

/-- The pairs of a switching graph of the par graph are those of the linking. -/
theorem inr_mem_graph {p : Sym × Sym} :
    Sum.inr p ∈ ((F.parGraph L).graph F.parNodes t).edges ↔ p ∈ L := by
  rw [ParGraph.mem_graph_edges]
  simp [parGraph]

/-- The syntax edges of a switching graph. -/
abbrev syntaxPart (F : Formula Sym) (L : Finset (Sym × Sym)) (t : List Bool → Bool) :
    Finset ((List Bool × Bool) ⊕ (Sym × Sym)) :=
  ((F.parGraph L).graph F.parNodes t).edges.filter fun e => e.isLeft

/-- The syntax edges of a switching graph form a forest. -/
theorem acyclic_syntaxPart :
    (((F.parGraph L).graph F.parNodes t).restrict (F.syntaxPart L t)).Acyclic := by
  refine Multigraph.acyclic_of_labels _ (Sum.elim id fun _ => ([], false)) ?_ ?_
  · intro e he e' he' h
    simp only [Multigraph.restrict_edges, Finset.mem_filter] at he he'
    rcases e with e | e
    · rcases e' with e' | e'
      · simpa using h
      · simp at he'
    · simp at he
  · intro e he
    simp only [Multigraph.restrict_edges, Finset.mem_filter] at he
    rcases e with e | e
    · rfl
    · simp at he

/-- A path of the syntax edges of a switching graph is one of the switched syntax tree, and
conversely. -/
theorem joined_syntaxPart_iff (hw : ∀ q ∈ F.parNodes, w.choice q = t q) {x y : List Bool} :
    (((F.parGraph L).graph F.parNodes t).restrict (F.syntaxPart L t)).Joined x y ↔
      w.syntaxGraph.Joined x y := by
  constructor
  · intro h
    refine h.map id fun e he => ?_
    simp only [Multigraph.restrict_edges, Finset.mem_filter] at he
    rcases e with e | e
    · exact .single ⟨e, (inl_mem_graph hw).1 he.1, Or.inl rfl⟩
    · simp at he
  · intro h
    refine h.map id fun e he => .single ⟨.inl e, ?_, Or.inl rfl⟩
    simp only [Multigraph.restrict_edges, Finset.mem_filter, Sum.isLeft_inl, and_true]
    exact (inl_mem_graph hw).2 he

/-- **The blocks are the contraction of the syntax edges**: two nodes have the same block
exactly when the syntax edges of the switching graph join them. -/
theorem contracts_blockAt (hD : F.DistinctLeaves) (hL : ∀ p ∈ L, p.1 ∈ F.leaves ∧ p.2 ∈ F.leaves)
    (hw : ∀ q ∈ F.parNodes, w.choice q = t q) :
    ((F.parGraph L).graph F.parNodes t).Contracts (F.syntaxPart L t) w.blockAt where
  subset := Finset.filter_subset _ _
  ends_mem := (wellFormed_parGraph hL).graph_ends_mem subset_rfl
  eq_iff x hx y hy := by
    rw [joined_syntaxPart_iff hw]
    exact (Switching.joined_iff_blockAt_eq w hD hx hy).symm

/-- The edges of the contraction are the pairs of the linking. -/
theorem mem_contract_edges {e : (List Bool × Bool) ⊕ (Sym × Sym)} :
    e ∈ (((F.parGraph L).graph F.parNodes t).contract (F.syntaxPart L t) w.blockAt).edges ↔
      ∃ p ∈ L, e = .inr p := by
  simp only [Multigraph.contract_edges, Finset.mem_sdiff, Finset.mem_filter, not_and]
  constructor
  · rintro ⟨he, hl⟩
    rcases e with e | p
    · exact absurd rfl (hl he)
    · exact ⟨p, inr_mem_graph.1 he, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨inr_mem_graph.2 hp, fun _ => by simp⟩

/-- **The leaves of a block have it as the block of their positions.** -/
theorem eq_blockAt_leafPos (hD : F.DistinctLeaves) {a : Sym} (ha : a ∈ F.leaves)
    {b : Finset Sym} (hb : b ∈ w.blocks) (hab : a ∈ b) : b = w.blockAt (F.leafPos a) := by
  by_contra hne
  exact Finset.disjoint_left.1 ((Switching.wellFormed w hD).disjoint _ hb _
    (Switching.blockAt_mem_blocks w _) hne) hab (Switching.mem_blockAt_leafPos w ha)

/-- A step along a pair `p` between blocks goes between the blocks of the positions of the ends
of `p`. -/
theorem pairJoins_iff (hD : F.DistinctLeaves) {p : Sym × Sym}
    (hp : p.1 ∈ F.leaves ∧ p.2 ∈ F.leaves) {b b' : Finset Sym} (hb : b ∈ w.blocks)
    (hb' : b' ∈ w.blocks) :
    Switching.PairJoins p b b' ↔
      (w.blockAt (F.leafPos p.1), w.blockAt (F.leafPos p.2)) = (b, b') ∨
        (w.blockAt (F.leafPos p.1), w.blockAt (F.leafPos p.2)) = (b', b) := by
  simp only [Switching.PairJoins, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · exact Or.inl ⟨(eq_blockAt_leafPos hD hp.1 hb h1).symm,
        (eq_blockAt_leafPos hD hp.2 hb' h2).symm⟩
    · exact Or.inr ⟨(eq_blockAt_leafPos hD hp.1 hb' h1).symm,
        (eq_blockAt_leafPos hD hp.2 hb h2).symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨Switching.mem_blockAt_leafPos w hp.1, Switching.mem_blockAt_leafPos w hp.2⟩
    · exact Or.inr ⟨Switching.mem_blockAt_leafPos w hp.2, Switching.mem_blockAt_leafPos w hp.1⟩

/-- **Paths of the contraction are paths of blocks** along the same pairs. -/
theorem joined_contract_iff (hD : F.DistinctLeaves)
    (hL : ∀ p ∈ L, p.1 ∈ F.leaves ∧ p.2 ∈ F.leaves) (M : Finset (Sym × Sym)) (hM : M ⊆ L)
    {K : Multigraph (Finset Sym) ((List Bool × Bool) ⊕ (Sym × Sym))}
    (hK : ∀ e, e ∈ K.edges ↔ ∃ p ∈ M, e = .inr p)
    (hKe : ∀ p, K.ends (.inr p) = (w.blockAt (F.leafPos p.1), w.blockAt (F.leafPos p.2)))
    {b b' : Finset Sym} (hb : b ∈ w.blocks) :
    K.Joined b b' ↔ w.Joined M b b' := by
  have hstep : ∀ b₁ b₂, b₁ ∈ w.blocks → (K.Joins b₁ b₂ ↔
      b₂ ∈ w.blocks ∧ ∃ p ∈ M, Switching.PairJoins p b₁ b₂) := by
    intro b₁ b₂ hb₁
    constructor
    · rintro ⟨e, he, hends⟩
      obtain ⟨p, hp, rfl⟩ := (hK e).1 he
      rw [hKe] at hends
      have hb₂ : b₂ ∈ w.blocks := by
        rcases hends with h | h <;> simp only [Prod.mk.injEq] at h
        · exact h.2 ▸ Switching.blockAt_mem_blocks w _
        · exact h.1 ▸ Switching.blockAt_mem_blocks w _
      exact ⟨hb₂, p, hp, (pairJoins_iff hD (hL p (hM hp)) hb₁ hb₂).2 hends⟩
    · rintro ⟨hb₂, p, hp, hpj⟩
      exact ⟨.inr p, (hK _).2 ⟨p, hp, rfl⟩,
        (hKe p).symm ▸ (pairJoins_iff hD (hL p (hM hp)) hb₁ hb₂).1 hpj⟩
  constructor
  · intro h
    suffices H : b' ∈ w.blocks ∧ w.Joined M b b' from H.2
    induction h with
    | refl => exact ⟨hb, .refl⟩
    | tail _ hst ih =>
      obtain ⟨hc, hj⟩ := ih
      obtain ⟨hd, hpj⟩ := (hstep _ _ hc).1 hst
      exact ⟨hd, hj.tail ⟨hc, hd, hpj⟩⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hst ih =>
      obtain ⟨hb₁, hb₂, hpj⟩ := hst
      exact ih.tail ((hstep _ _ hb₁).2 ⟨hb₂, hpj⟩)


/-- **A switching graph of the par graph is a forest exactly when the pairs make no cycle on the
blocks of the switching** (`Switching.LinksAcyclic`), for the switching that keeps the same
premises. -/
theorem acyclic_graph_iff (hD : F.DistinctLeaves)
    (hL : ∀ p ∈ L, p.1 ∈ F.leaves ∧ p.2 ∈ F.leaves) (hw : ∀ q ∈ F.parNodes, w.choice q = t q) :
    ((F.parGraph L).graph F.parNodes t).Acyclic ↔ w.LinksAcyclic L := by
  rw [(contracts_blockAt hD hL hw).acyclic_iff acyclic_syntaxPart]
  have hK : ∀ p, ∀ e, e ∈ ((((F.parGraph L).graph F.parNodes t).contract (F.syntaxPart L t)
      w.blockAt).eraseEdge (.inr p)).edges ↔ ∃ p' ∈ L.erase p, e = .inr p' := by
    intro p e
    rw [Multigraph.eraseEdge_edges, Finset.mem_erase, mem_contract_edges]
    constructor
    · rintro ⟨hne, p', hp', rfl⟩
      exact ⟨p', Finset.mem_erase.2 ⟨fun h => hne (congrArg Sum.inr h), hp'⟩, rfl⟩
    · rintro ⟨p', hp', rfl⟩
      obtain ⟨hne, hp'⟩ := Finset.mem_erase.1 hp'
      exact ⟨fun h => hne (Sum.inr.inj h), p', hp', rfl⟩
  constructor
  · intro hA p hp b hb b' hb' h1 h2 hj
    rw [eq_blockAt_leafPos hD (hL p hp).1 hb h1, eq_blockAt_leafPos hD (hL p hp).2 hb' h2] at hj
    refine hA (.inr p) (mem_contract_edges.2 ⟨p, hp, rfl⟩) ?_
    exact (joined_contract_iff hD hL (L.erase p) (Finset.erase_subset _ _) (hK p)
      (fun _ => rfl) (Switching.blockAt_mem_blocks w _)).2 hj
  · intro hLA e he hj
    obtain ⟨p, hp, rfl⟩ := mem_contract_edges.1 he
    refine hLA p hp _ (Switching.blockAt_mem_blocks w _) _ (Switching.blockAt_mem_blocks w _)
      (Switching.mem_blockAt_leafPos w (hL p hp).1) (Switching.mem_blockAt_leafPos w (hL p hp).2)
      ?_
    exact (joined_contract_iff hD hL (L.erase p) (Finset.erase_subset _ _) (hK p)
      (fun _ => rfl) (Switching.blockAt_mem_blocks w _)).1 hj

/-- **A switching that leaves two blocks apart gives a switching graph of the par graph that
leaves apart two nodes**, which the whole par graph joins. -/
theorem exists_not_joined (hD : F.DistinctLeaves)
    (hL : ∀ p ∈ L, p.1 ∈ F.leaves ∧ p.2 ∈ F.leaves) (hc : ¬ w.LinksConnect L) :
    ∃ x y, (F.parGraph L).whole.Joined x y ∧
      ¬ ((F.parGraph L).graph F.parNodes w.choice).Joined x y := by
  simp only [Switching.LinksConnect, not_forall] at hc
  obtain ⟨b, hb, b', hb', hj⟩ := hc
  obtain ⟨a, ha⟩ := (Switching.wellFormed w hD).nonempty _ hb
  obtain ⟨a', ha'⟩ := (Switching.wellFormed w hD).nonempty _ hb'
  have haL : a ∈ F.leaves := (Switching.wellFormed w hD).subset _ hb ha
  have haL' : a' ∈ F.leaves := (Switching.wellFormed w hD).subset _ hb' ha'
  refine ⟨F.leafPos a, F.leafPos a', (joined_whole_nil (leafPos_mem_nodes haL)).trans
    (joined_whole_nil (leafPos_mem_nodes haL')).symm, fun h => hj ?_⟩
  have h' := (contracts_blockAt (t := w.choice) (w := w) hD hL fun _ _ => rfl).joined_map h
  rw [← eq_blockAt_leafPos hD haL hb ha, ← eq_blockAt_leafPos hD haL' hb' ha'] at h'
  exact (joined_contract_iff hD hL L subset_rfl (fun _ => mem_contract_edges) (fun _ => rfl)
    hb).1 h'

end Bridge

/-- **Mix nets by the par graph** (the mix nets of Paper III at main 1bc4e5e9, Section 5, the
paragraph "Formulas and proofs"): a linking of the distinct leaves of a formula is a mix net
exactly when every switching graph of its par graph is a forest. -/
theorem isMixNet_iff {Atom : Type v} {atom : Sym → Atom} {s : Sym → Sign} :
    IsMixNet atom s F L ↔
      F.DistinctLeaves ∧ IsLinking atom s F.leaves L ∧ (F.parGraph L).NoCycle := by
  constructor
  · rintro ⟨hD, hLk, hM⟩
    have hL : ∀ p ∈ L, p.1 ∈ F.leaves ∧ p.2 ∈ F.leaves :=
      fun p hp => ⟨hLk.fst_mem p hp, hLk.snd_mem p hp⟩
    exact ⟨hD, hLk, fun t => (acyclic_graph_iff hD hL (Switching.choice_ofChoice F t)).2 (hM _)⟩
  · rintro ⟨hD, hLk, hN⟩
    have hL : ∀ p ∈ L, p.1 ∈ F.leaves ∧ p.2 ∈ F.leaves :=
      fun p hp => ⟨hLk.fst_mem p hp, hLk.snd_mem p hp⟩
    exact ⟨hD, hLk, fun w =>
      (acyclic_graph_iff (t := w.choice) (w := w) hD hL fun _ _ => rfl).1 (hN w.choice)⟩

end Formula

end TranscendentalSyntax.ProofNets
