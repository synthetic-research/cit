import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-!
# Multigraph trees

A finite multigraph (`Multigraph`) has vertices, edges, and the two ends of each edge; two edges
may have the same ends. It is a tree (`Multigraph.IsTree`) when the ends of its edges are
vertices, every two vertices are joined by a path (`Multigraph.Joined`, the reflexive and
transitive closure of `Multigraph.Joins`), and every edge is a bridge: its ends are not joined
without it (`Multigraph.eraseEdge`). So a tree has no loop and no two edges with the same ends
(`Multigraph.IsTree.ends_ne_of_ne`): two vertices joined by two edges are not a tree
(`Multigraph.not_isTree_parallelEdges`).
Mathlib's `SimpleGraph` has trees and their edge count, but there two edges with the same ends
are one edge; Mathlib's multigraphs (`Graph`) have bridges, but no paths, trees or edge counts
yet.

The proof of sequentialization in `ProofNets/Sequentialization.lean` uses these tree operations.
It gives a proof without mix for every proof net (`IsProofNet.proofLinking`). This is the
direction of Danos and Regnier's theorem used to pass from proof nets to points in the
corollary "Two interpretations" (Paper III, Section 5.6, label `proofs:cor:rec-count`).

* **Paths** (`Multigraph.joins_ends`, `Multigraph.Joins.symm`, `Multigraph.Joined.symm`,
  `Multigraph.Joined.mono`, `Multigraph.Joins.mapVerts`, `Multigraph.Joined.mapVerts`,
  `Multigraph.joined_eraseEdge_or`): an edge joins its ends; paths reverse, stay paths with more
  edges, and map along any map of the vertices (`Multigraph.mapVerts`); what an end of an edge
  `e` is joined to is joined, without `e`, to one of the two ends of `e`.
* **Lifting paths** (`Multigraph.Joined.of_mapVerts`, `Multigraph.Joined.of_mapVerts_or`): a path
  of the image of a multigraph lifts, step by step, when the vertices with the same image are
  joined; or up to a vertex where the map is not injective.
* **Counting** (`Multigraph.induce`, `Multigraph.IsTree.induce`, `Multigraph.IsTree.card`): a tree
  with a vertex has one edge fewer than vertices. Without an edge `e`, the vertices joined to
  either end of `e` induce two trees, which share no vertex and hold all the other edges.
* **Renaming the vertices** (`Multigraph.IsTree.congr`, `Multigraph.IsTree.mapVerts`): a tree is
  given by its vertices, its edges and their ends; its image under a map that is injective on its
  vertices is a tree.
* **Removing a pendant vertex** (`Multigraph.eraseVert`, `Multigraph.IsTree.erasePendant`): a tree
  without a vertex `p` and the only edge at `p` is a tree, as a path through `p` comes and goes
  along that edge.
* **Merging two neighbours of a vertex** (`Multigraph.IsTree.merge`): if the edges `a` and `b` of
  a tree join a vertex `K` to `X` and to `Y`, a map that identifies `X` and `Y` and nothing else
  gives a tree once `b` is removed. A path of the image lifts with the detour from `X` through
  `K` to `Y`; for the edge `a`, the first arrival at the merged vertex would join `K` to `X`
  without `a`, or to `Y` without `b`.

Each operation comes with simp lemmas for its vertices, edges and ends
(`Multigraph.eraseEdge_ends` and the like). No core or package declarations are used.
-/

namespace TranscendentalSyntax.Graphs

universe u v w

/-- **A finite multigraph**: finitely many vertices and edges, and the two ends of each edge. Two
edges may have the same ends, and the ends need not be vertices; `Multigraph.IsTree` asks for
that. -/
structure Multigraph (V : Type u) (E : Type v) where
  /-- The vertices. -/
  verts : Finset V
  /-- The edges. -/
  edges : Finset E
  /-- The two ends of each edge. -/
  ends : E → V × V

namespace Multigraph

variable {V : Type u} {W : Type w} {E : Type v}

/-- **An edge of `G` joins `a` and `b`**, in either order. -/
def Joins (G : Multigraph V E) (a b : V) : Prop :=
  ∃ e ∈ G.edges, G.ends e = (a, b) ∨ G.ends e = (b, a)

/-- **A path of edges of `G` joins `a` to `b`**: the reflexive and transitive closure of
`Joins`. -/
abbrev Joined (G : Multigraph V E) : V → V → Prop :=
  Relation.ReflTransGen G.Joins

/-- **`G` without the edge `e`.** -/
def eraseEdge [DecidableEq E] (G : Multigraph V E) (e : E) : Multigraph V E :=
  ⟨G.verts, G.edges.erase e, G.ends⟩

/-- **`G` without the vertex `p` and the edge `e`**, for an edge `e` that is the only one at
`p`. -/
def eraseVert [DecidableEq V] [DecidableEq E] (G : Multigraph V E) (p : V) (e : E) :
    Multigraph V E :=
  ⟨G.verts.erase p, G.edges.erase e, G.ends⟩

/-- **The image of `G` under a map `φ` of the vertices**: the same edges, with their ends mapped.
Vertices with the same image become one. -/
def mapVerts [DecidableEq W] (G : Multigraph V E) (φ : V → W) : Multigraph W E :=
  ⟨G.verts.image φ, G.edges, fun e => (φ (G.ends e).1, φ (G.ends e).2)⟩

/-- **The multigraph that `G` induces on the vertices `A`**: the edges of `G` with both ends in
`A`. -/
def induce [DecidableEq V] (G : Multigraph V E) (A : Finset V) : Multigraph V E :=
  ⟨A, G.edges.filter fun f => (G.ends f).1 ∈ A ∧ (G.ends f).2 ∈ A, G.ends⟩

/-- **`G` is a tree**: the ends of its edges are vertices, every two vertices are joined by a
path, and every edge is a bridge, its ends not being joined without it. A tree has no edge with
equal ends and no two edges with the same ends. The empty graph satisfies this definition.
The edge count in `IsTree.card` requires a nonempty vertex set. -/
structure IsTree [DecidableEq E] (G : Multigraph V E) : Prop where
  /-- The ends of the edges are vertices. -/
  ends_mem : ∀ e ∈ G.edges, (G.ends e).1 ∈ G.verts ∧ (G.ends e).2 ∈ G.verts
  /-- Every two vertices are joined by a path. -/
  connected : ∀ a ∈ G.verts, ∀ b ∈ G.verts, G.Joined a b
  /-- Every edge is a bridge. -/
  bridge : ∀ e ∈ G.edges, ¬ (G.eraseEdge e).Joined (G.ends e).1 (G.ends e).2

@[simp] theorem eraseEdge_verts [DecidableEq E] (G : Multigraph V E) (e : E) :
    (G.eraseEdge e).verts = G.verts := rfl

@[simp] theorem eraseEdge_edges [DecidableEq E] (G : Multigraph V E) (e : E) :
    (G.eraseEdge e).edges = G.edges.erase e := rfl

@[simp] theorem eraseEdge_ends [DecidableEq E] (G : Multigraph V E) (e : E) :
    (G.eraseEdge e).ends = G.ends := rfl

@[simp] theorem eraseVert_verts [DecidableEq V] [DecidableEq E] (G : Multigraph V E) (p : V)
    (e : E) : (G.eraseVert p e).verts = G.verts.erase p := rfl

@[simp] theorem eraseVert_edges [DecidableEq V] [DecidableEq E] (G : Multigraph V E) (p : V)
    (e : E) : (G.eraseVert p e).edges = G.edges.erase e := rfl

@[simp] theorem eraseVert_ends [DecidableEq V] [DecidableEq E] (G : Multigraph V E) (p : V)
    (e : E) : (G.eraseVert p e).ends = G.ends := rfl

@[simp] theorem mapVerts_verts [DecidableEq W] (G : Multigraph V E) (φ : V → W) :
    (G.mapVerts φ).verts = G.verts.image φ := rfl

@[simp] theorem mapVerts_edges [DecidableEq W] (G : Multigraph V E) (φ : V → W) :
    (G.mapVerts φ).edges = G.edges := rfl

@[simp] theorem mapVerts_ends [DecidableEq W] (G : Multigraph V E) (φ : V → W) (e : E) :
    (G.mapVerts φ).ends e = (φ (G.ends e).1, φ (G.ends e).2) := rfl

@[simp] theorem induce_verts [DecidableEq V] (G : Multigraph V E) (A : Finset V) :
    (G.induce A).verts = A := rfl

@[simp] theorem induce_edges [DecidableEq V] (G : Multigraph V E) (A : Finset V) :
    (G.induce A).edges = G.edges.filter fun f => (G.ends f).1 ∈ A ∧ (G.ends f).2 ∈ A := rfl

@[simp] theorem induce_ends [DecidableEq V] (G : Multigraph V E) (A : Finset V) :
    (G.induce A).ends = G.ends := rfl

/-! ## Paths -/

theorem Joins.symm {G : Multigraph V E} {a b : V} (h : G.Joins a b) : G.Joins b a :=
  let ⟨e, he, h⟩ := h
  ⟨e, he, h.symm⟩

theorem joins_ends {G : Multigraph V E} {e : E} (he : e ∈ G.edges) :
    G.Joins (G.ends e).1 (G.ends e).2 :=
  ⟨e, he, Or.inl rfl⟩

theorem Joined.symm {G : Multigraph V E} {a b : V} (h : G.Joined a b) : G.Joined b a := by
  induction h with
  | refl => exact .refl
  | tail _ hj ih => exact .head hj.symm ih

/-- **Paths stay paths with more edges**, in a multigraph `H` with the same ends on the edges of
`G`. -/
theorem Joined.mono {G : Multigraph V E} {a b : V} (h : G.Joined a b) (H : Multigraph V E)
    (hE : G.edges ⊆ H.edges) (hends : ∀ e ∈ G.edges, G.ends e = H.ends e) : H.Joined a b := by
  induction h with
  | refl => exact .refl
  | tail _ hj ih =>
    obtain ⟨e, he, h'⟩ := hj
    exact ih.tail ⟨e, hE he, hends e he ▸ h'⟩

theorem Joins.mapVerts [DecidableEq W] {G : Multigraph V E} (φ : V → W) {a b : V}
    (h : G.Joins a b) : (G.mapVerts φ).Joins (φ a) (φ b) := by
  obtain ⟨e, he, h | h⟩ := h
  · exact ⟨e, he, Or.inl (by simp [Multigraph.mapVerts, h])⟩
  · exact ⟨e, he, Or.inr (by simp [Multigraph.mapVerts, h])⟩

/-- **Paths map along any map of the vertices.** -/
theorem Joined.mapVerts [DecidableEq W] {G : Multigraph V E} (φ : V → W) {a b : V}
    (h : G.Joined a b) : (G.mapVerts φ).Joined (φ a) (φ b) :=
  Relation.ReflTransGen.lift φ (fun x y (hj : G.Joins x y) => hj.mapVerts φ) _ _ h

/-- **A path from an end of `e`, without `e`**: what the first end of an edge `e` is joined to is
joined, without `e`, to one of the two ends of `e`. -/
theorem joined_eraseEdge_or [DecidableEq E] {G : Multigraph V E} {e : E} {v : V}
    (h : G.Joined (G.ends e).1 v) :
    (G.eraseEdge e).Joined (G.ends e).1 v ∨ (G.eraseEdge e).Joined (G.ends e).2 v := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail b c _ hbc ih =>
    obtain ⟨f, hf, hfbc⟩ := hbc
    by_cases hfe : f = e
    · subst hfe
      rcases hfbc with h | h <;> rw [h]
      · exact Or.inr .refl
      · exact Or.inl .refl
    · have hj : (G.eraseEdge e).Joins b c := ⟨f, Finset.mem_erase.2 ⟨hfe, hf⟩, hfbc⟩
      exact ih.imp (·.tail hj) (·.tail hj)

/-! ## Lifting paths -/

/-- **Lifting a path of an image**: if the ends of the edges of `G₀` lie in `S`, every edge of
`G₀` joins its ends in `G₁`, and any two vertices of `S` with the same image are joined in `G₁`,
then a path of the image of `G₀` from the image of `u ∈ S` ends at the image of a vertex of `S`
joined to `u` in `G₁`. -/
theorem Joined.of_mapVerts [DecidableEq W] {G₀ G₁ : Multigraph V E} {φ : V → W} {S : Finset V}
    (hS : ∀ e ∈ G₀.edges, (G₀.ends e).1 ∈ S ∧ (G₀.ends e).2 ∈ S)
    (h01 : ∀ x y, G₀.Joins x y → G₁.Joins x y)
    (hφ : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → G₁.Joined x y) {u : V} (hu : u ∈ S) {z : W}
    (h : (G₀.mapVerts φ).Joined (φ u) z) : ∃ v ∈ S, φ v = z ∧ G₁.Joined u v := by
  induction h with
  | refl => exact ⟨u, hu, rfl, .refl⟩
  | tail _ hj ih =>
    obtain ⟨v, hv, hvc, huv⟩ := ih
    obtain ⟨f, hf, hfe⟩ := hj
    obtain ⟨hf1, hf2⟩ := hS f hf
    have hjf := h01 _ _ (joins_ends (G := G₀) hf)
    simp only [mapVerts_ends, Prod.mk.injEq] at hfe
    rcases hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, hf2, h2, (huv.trans (hφ v hv _ hf1 (hvc.trans h1.symm))).tail hjf⟩
    · exact ⟨_, hf1, h1, (huv.trans (hφ v hv _ hf2 (hvc.trans h2.symm))).tail hjf.symm⟩

/-- **Lifting a path of an image until the map is not injective**: if the ends of the edges of
`G` lie in `S`, and two vertices of `S` with the same image are equal or both satisfy `P`, then a
path of the image of `G` from the image of `u ∈ S` either passes, in `G`, through a vertex with
`P`, or ends at the image of a vertex of `S` joined to `u`. -/
theorem Joined.of_mapVerts_or [DecidableEq W] {G : Multigraph V E} {φ : V → W} {S : Finset V}
    (hS : ∀ e ∈ G.edges, (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S) {P : V → Prop}
    (hφ : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y ∨ (P x ∧ P y)) {u : V} (hu : u ∈ S) {z : W}
    (h : (G.mapVerts φ).Joined (φ u) z) :
    (∃ x, P x ∧ G.Joined u x) ∨ ∃ v ∈ S, φ v = z ∧ G.Joined u v := by
  induction h with
  | refl => exact Or.inr ⟨u, hu, rfl, .refl⟩
  | tail _ hj ih =>
    rcases ih with hP | ⟨v, hv, hvc, huv⟩
    · exact Or.inl hP
    obtain ⟨f, hf, hfe⟩ := hj
    obtain ⟨hf1, hf2⟩ := hS f hf
    simp only [mapVerts_ends, Prod.mk.injEq] at hfe
    rcases hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hφ v hv _ hf1 (hvc.trans h1.symm) with rfl | ⟨hPv, -⟩
      · exact Or.inr ⟨_, hf2, h2, huv.tail (joins_ends (G := G) hf)⟩
      · exact Or.inl ⟨v, hPv, huv⟩
    · rcases hφ v hv _ hf2 (hvc.trans h2.symm) with rfl | ⟨hPv, -⟩
      · exact Or.inr ⟨_, hf1, h1, huv.tail (joins_ends (G := G) hf).symm⟩
      · exact Or.inl ⟨v, hPv, huv⟩

/-! ## Counting -/

/-- **One side of an edge of a tree induces a tree**: in a tree `G`, the vertices joined to a
vertex `x` without the edge `e` induce a tree. -/
theorem IsTree.induce [DecidableEq V] [DecidableEq E] {G : Multigraph V E} (hG : G.IsTree)
    {e : E} {x : V} {S : Finset V}
    (hS : ∀ v, v ∈ S ↔ v ∈ G.verts ∧ (G.eraseEdge e).Joined x v) : (G.induce S).IsTree := by
  have hlift : ∀ y, (G.eraseEdge e).Joined x y → (G.induce S).Joined x y := by
    intro y h
    induction h with
    | refl => exact .refl
    | @tail c d hxc hcd ih =>
      obtain ⟨f, hf, hfe⟩ := hcd
      simp only [eraseEdge_ends] at hfe
      have hfG := Finset.mem_of_mem_erase hf
      have hc : c ∈ S := (hS c).2 ⟨?_, hxc⟩
      · have hd : d ∈ S := (hS d).2 ⟨?_, hxc.tail ⟨f, hf, hfe⟩⟩
        · refine ih.tail ⟨f, Finset.mem_filter.2 ⟨hfG, ?_⟩, hfe⟩
          rcases hfe with h | h <;> rw [h]
          exacts [⟨hc, hd⟩, ⟨hd, hc⟩]
        · rcases hfe with h | h
          · simpa [h] using (hG.ends_mem f hfG).2
          · simpa [h] using (hG.ends_mem f hfG).1
      · rcases hfe with h | h
        · simpa [h] using (hG.ends_mem f hfG).1
        · simpa [h] using (hG.ends_mem f hfG).2
  refine ⟨fun f hf => (Finset.mem_filter.1 hf).2, fun a ha b hb => ?_, fun f hf h => ?_⟩
  · exact (hlift a ((hS a).1 ha).2).symm.trans (hlift b ((hS b).1 hb).2)
  · exact hG.bridge f (Finset.mem_filter.1 hf).1 (h.mono (G.eraseEdge f)
      (Finset.erase_subset_erase f (Finset.filter_subset _ _)) fun _ _ => rfl)

/-- **A tree with a vertex has one edge fewer than vertices.** Without an edge `e`, the vertices
joined to either end of `e` induce two trees (`IsTree.induce`) that share no vertex, as `e` is a
bridge, and cover the vertices (`joined_eraseEdge_or`); every other edge lies in one of them. -/
theorem IsTree.card [DecidableEq E] {G : Multigraph V E} (hG : G.IsTree)
    (hV : G.verts.Nonempty) : G.edges.card + 1 = G.verts.card := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, G.edges.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    rcases G.edges.eq_empty_or_nonempty with h0 | ⟨e, he⟩
    · obtain ⟨a, ha⟩ := hV
      have hall : ∀ b ∈ G.verts, b = a := fun b hb =>
        (Relation.reflTransGen_iff_eq fun c ⟨f, hf, _⟩ => by simp [h0] at hf).1
          (hG.connected a ha b hb)
      rw [h0, Finset.eq_singleton_iff_unique_mem.2 ⟨ha, hall⟩]
      simp
    obtain ⟨ha, hb⟩ := hG.ends_mem e he
    set a := (G.ends e).1
    set b := (G.ends e).2
    set A := G.verts.filter fun v => (G.eraseEdge e).Joined a v
    set B := G.verts.filter fun v => (G.eraseEdge e).Joined b v
    have hmemA : ∀ v, v ∈ A ↔ v ∈ G.verts ∧ (G.eraseEdge e).Joined a v := fun v =>
      Finset.mem_filter
    have hmemB : ∀ v, v ∈ B ↔ v ∈ G.verts ∧ (G.eraseEdge e).Joined b v := fun v =>
      Finset.mem_filter
    have haA : a ∈ A := (hmemA a).2 ⟨ha, .refl⟩
    have hbB : b ∈ B := (hmemB b).2 ⟨hb, .refl⟩
    have hAB : Disjoint A B := Finset.disjoint_left.2 fun v hvA hvB =>
      hG.bridge e he (((hmemA v).1 hvA).2.trans ((hmemB v).1 hvB).2.symm)
    have hcover : A ∪ B = G.verts := by
      ext v
      rw [Finset.mem_union, hmemA, hmemB]
      refine ⟨fun h => h.elim And.left And.left, fun hv => ?_⟩
      exact (joined_eraseEdge_or (hG.connected a ha v hv)).imp (⟨hv, ·⟩) (⟨hv, ·⟩)
    -- every edge other than `e` lies on one side
    have hside : ∀ f ∈ G.edges, f ≠ e →
        ((G.ends f).1 ∈ A ∧ (G.ends f).2 ∈ A) ∨ ((G.ends f).1 ∈ B ∧ (G.ends f).2 ∈ B) := by
      intro f hf hfe
      obtain ⟨hf1, hf2⟩ := hG.ends_mem f hf
      have hj : (G.eraseEdge e).Joins (G.ends f).1 (G.ends f).2 :=
        ⟨f, Finset.mem_erase.2 ⟨hfe, hf⟩, Or.inl rfl⟩
      have h1 : (G.ends f).1 ∈ A ∪ B := hcover ▸ hf1
      rcases Finset.mem_union.1 h1 with h | h
      · exact Or.inl ⟨h, (hmemA _).2 ⟨hf2, ((hmemA _).1 h).2.tail hj⟩⟩
      · exact Or.inr ⟨h, (hmemB _).2 ⟨hf2, ((hmemB _).1 h).2.tail hj⟩⟩
    have heA : e ∉ (G.induce A).edges := fun h =>
      Finset.disjoint_left.1 hAB (Finset.mem_filter.1 h).2.2 hbB
    have heB : e ∉ (G.induce B).edges := fun h =>
      Finset.disjoint_left.1 hAB haA (Finset.mem_filter.1 h).2.1
    have hsplit : G.edges.erase e = (G.induce A).edges ∪ (G.induce B).edges := by
      ext f
      simp only [Finset.mem_erase, Finset.mem_union, induce_edges, Finset.mem_filter]
      constructor
      · rintro ⟨hfe, hf⟩
        exact (hside f hf hfe).imp (⟨hf, ·⟩) (⟨hf, ·⟩)
      · rintro (⟨hf, hA'⟩ | ⟨hf, hB'⟩)
        · exact ⟨fun h => heA (h ▸ Finset.mem_filter.2 ⟨hf, hA'⟩), hf⟩
        · exact ⟨fun h => heB (h ▸ Finset.mem_filter.2 ⟨hf, hB'⟩), hf⟩
    have hdisjE : Disjoint (G.induce A).edges (G.induce B).edges :=
      Finset.disjoint_left.2 fun f hfA hfB =>
        Finset.disjoint_left.1 hAB (Finset.mem_filter.1 hfA).2.1 (Finset.mem_filter.1 hfB).2.1
    have hcardE : G.edges.card = (G.induce A).edges.card + (G.induce B).edges.card + 1 := by
      rw [← Finset.card_erase_add_one he, hsplit, Finset.card_union_of_disjoint hdisjE]
    have hTA := hG.induce hmemA
    have hTB := hG.induce hmemB
    have hcA := ih _ (by omega) hTA ⟨a, haA⟩ rfl
    have hcB := ih _ (by omega) hTB ⟨b, hbB⟩ rfl
    rw [← hcover, Finset.card_union_of_disjoint hAB]
    change _ = (G.induce A).verts.card + (G.induce B).verts.card
    omega

/-! ## Renaming, pendant vertices and merging -/

/-- **A tree is given by its vertices, its edges and their ends**: a multigraph with the
vertices and the edges of a tree, and the same ends on the edges, is a tree. -/
theorem IsTree.congr [DecidableEq E] {G H : Multigraph V E} (hG : G.IsTree)
    (hV : G.verts = H.verts) (hE : G.edges = H.edges)
    (hends : ∀ e ∈ G.edges, G.ends e = H.ends e) : H.IsTree := by
  refine ⟨fun e he => ?_, fun a ha b hb => ?_, fun e he h => ?_⟩
  · rw [← hE] at he
    rw [← hV, ← hends e he]
    exact hG.ends_mem e he
  · rw [← hV] at ha hb
    exact (hG.connected a ha b hb).mono H hE.subset hends
  · rw [← hE] at he
    refine hG.bridge e he ?_
    rw [hends e he]
    exact h.mono (G.eraseEdge e) (Finset.erase_subset_erase e hE.symm.subset)
      fun f hf => (hends f (hE ▸ Finset.mem_of_mem_erase hf)).symm

/-- **The image of a tree under a map injective on its vertices is a tree.** -/
theorem IsTree.mapVerts [DecidableEq E] [DecidableEq W] {G : Multigraph V E} (hG : G.IsTree)
    (φ : V → W) (hφ : Set.InjOn φ G.verts) : (G.mapVerts φ).IsTree := by
  refine ⟨fun f hf => ⟨Finset.mem_image_of_mem φ (hG.ends_mem f hf).1,
    Finset.mem_image_of_mem φ (hG.ends_mem f hf).2⟩, fun x hx y hy => ?_, fun f hf h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact (hG.connected u hu v hv).mapVerts φ
  · obtain ⟨v, hv, hφv, huv⟩ := Joined.of_mapVerts (G₀ := G.eraseEdge f) (G₁ := G.eraseEdge f)
      (S := G.verts) (fun g hg => hG.ends_mem g (Finset.mem_of_mem_erase hg)) (fun _ _ => id)
      (fun x hx y hy hxy => hφ hx hy hxy ▸ .refl) (hG.ends_mem f hf).1 h
    exact hG.bridge f hf (hφ hv (hG.ends_mem f hf).2 hφv ▸ huv)

/-- **Removing a pendant vertex**: if the edge `e` of a tree joins `p` and `q`, in either order,
and no other edge is at `p`, the tree without `p` and `e` is a tree. A path through `p` comes
from `q` and goes back to `q`. -/
theorem IsTree.erasePendant [DecidableEq V] [DecidableEq E] {G : Multigraph V E} (hG : G.IsTree)
    {e : E} (he : e ∈ G.edges) {p q : V} (hpq : G.ends e = (p, q) ∨ G.ends e = (q, p))
    (hlone : ∀ f ∈ G.edges, f ≠ e → (G.ends f).1 ≠ p ∧ (G.ends f).2 ≠ p) :
    (G.eraseVert p e).IsTree := by
  have hne : q ≠ p := by
    rintro rfl
    rcases hpq with h | h <;> exact hG.bridge e he (h ▸ .refl)
  -- a path of `G` from `u ≠ p` reaches `p` only through `q`
  have key : ∀ {u y}, u ≠ p → G.Joined u y →
      (y = p ∧ (G.eraseVert p e).Joined u q) ∨ (y ≠ p ∧ (G.eraseVert p e).Joined u y) := by
    intro u y hu h
    induction h with
    | refl => exact Or.inr ⟨hu, .refl⟩
    | @tail c d _ hcd ih =>
      obtain ⟨f, hf, hfe⟩ := hcd
      by_cases hfe' : f = e
      · rw [hfe'] at hfe
        have hcd : (c = q ∧ d = p) ∨ (c = p ∧ d = q) := by
          rcases hfe with h | h <;> rcases hpq with h' | h' <;> rw [h'] at h <;>
            simp only [Prod.mk.injEq] at h
          exacts [Or.inr ⟨h.1.symm, h.2.symm⟩, Or.inl ⟨h.1.symm, h.2.symm⟩,
            Or.inl ⟨h.2.symm, h.1.symm⟩, Or.inr ⟨h.2.symm, h.1.symm⟩]
        rcases hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩
        · -- the step goes from `q` to `p`
          rcases ih with ⟨hcp, -⟩ | ⟨-, huc⟩
          · exact absurd (hc.symm.trans hcp) hne
          · exact Or.inl ⟨hd, hc ▸ huc⟩
        · -- the step goes from `p` back to `q`
          rcases ih with ⟨-, huq⟩ | ⟨hcp, -⟩
          · exact Or.inr ⟨hd ▸ hne, hd ▸ huq⟩
          · exact absurd hc hcp
      · obtain ⟨hf1, hf2⟩ := hlone f hf hfe'
        have hj : (G.eraseVert p e).Joins c d := ⟨f, Finset.mem_erase.2 ⟨hfe', hf⟩, hfe⟩
        have hcd : c ≠ p ∧ d ≠ p := by
          rcases hfe with h | h <;> rw [h] at hf1 hf2
          exacts [⟨hf1, hf2⟩, ⟨hf2, hf1⟩]
        rcases ih with ⟨hcp, -⟩ | ⟨-, huc⟩
        · exact absurd hcp hcd.1
        · exact Or.inr ⟨hcd.2, huc.tail hj⟩
  refine ⟨fun f hf => ?_, fun x hx y hy => ?_, fun f hf h => ?_⟩
  · obtain ⟨hfe, hfG⟩ := Finset.mem_erase.1 hf
    obtain ⟨h1, h2⟩ := hG.ends_mem f hfG
    obtain ⟨hp1, hp2⟩ := hlone f hfG hfe
    exact ⟨Finset.mem_erase.2 ⟨hp1, h1⟩, Finset.mem_erase.2 ⟨hp2, h2⟩⟩
  · obtain ⟨hxp, hxG⟩ := Finset.mem_erase.1 hx
    obtain ⟨hyp, hyG⟩ := Finset.mem_erase.1 hy
    rcases key hxp (hG.connected x hxG y hyG) with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hyp
    · exact h
  · exact hG.bridge f (Finset.mem_of_mem_erase hf) (h.mono (G.eraseEdge f)
      (Finset.erase_subset_erase f (Finset.erase_subset e G.edges)) fun _ _ => rfl)

/-- **Merging two neighbours of a vertex**: if the edges `a ≠ b` of a tree join `K` to `X` and to
`Y`, and `φ` identifies `X` and `Y` and is otherwise injective on the vertices, the image without
`b` is a tree. -/
theorem IsTree.merge [DecidableEq E] [DecidableEq W] {G : Multigraph V E} (hG : G.IsTree)
    {a b : E} (ha : a ∈ G.edges) (hb : b ∈ G.edges) (hab : a ≠ b) {K X Y : V}
    (hae : G.ends a = (K, X)) (hbe : G.ends b = (K, Y)) {φ : V → W} (hφ : φ X = φ Y)
    (hinj : ∀ x ∈ G.verts, ∀ y ∈ G.verts, φ x = φ y →
      x = y ∨ ((x = X ∨ x = Y) ∧ (y = X ∨ y = Y))) :
    ((G.mapVerts φ).eraseEdge b).IsTree := by
  have hKX : K ∈ G.verts ∧ X ∈ G.verts := by simpa [hae] using hG.ends_mem a ha
  have hY : Y ∈ G.verts := by simpa [hbe] using (hG.ends_mem b hb).2
  -- every step of the image can avoid `b`, through `a`
  have hstep : ∀ x y, (G.mapVerts φ).Joins x y → ((G.mapVerts φ).eraseEdge b).Joins x y := by
    rintro x y ⟨f, hf, hfe⟩
    by_cases hfb : f = b
    · rw [hfb] at hfe
      refine ⟨a, Finset.mem_erase.2 ⟨hab, ha⟩, ?_⟩
      simp only [eraseEdge_ends, mapVerts_ends, hae, hbe] at hfe ⊢
      rw [hφ]
      exact hfe
    · exact ⟨f, Finset.mem_erase.2 ⟨hfb, hf⟩, hfe⟩
  refine ⟨fun f hf => ?_, fun x hx y hy => ?_, fun f hf h => ?_⟩
  · have hfG := Finset.mem_of_mem_erase hf
    exact ⟨Finset.mem_image_of_mem φ (hG.ends_mem f hfG).1,
      Finset.mem_image_of_mem φ (hG.ends_mem f hfG).2⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact Relation.ReflTransGen.mono hstep _ _ ((hG.connected u hu v hv).mapVerts φ)
  · obtain ⟨hfb, hfG⟩ := Finset.mem_erase.1 hf
    by_cases hfa : f = a
    · -- the first arrival at the merged vertex joins `K` to `X` without `a` or to `Y` without `b`
      rw [hfa] at h
      have h' : (((G.eraseEdge b).eraseEdge a).mapVerts φ).Joined (φ K) (φ X) := by
        simp only [eraseEdge_ends, mapVerts_ends, hae] at h
        exact h
      have hP : ∃ z, (z = X ∨ z = Y) ∧ ((G.eraseEdge b).eraseEdge a).Joined K z := by
        rcases Joined.of_mapVerts_or (G := (G.eraseEdge b).eraseEdge a) (S := G.verts)
            (fun g hg => hG.ends_mem g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)))
            hinj hKX.1 h' with hz | ⟨v, hv, hvX, hKv⟩
        · exact hz
        · rcases hinj v hv X hKX.2 hvX with hvX' | ⟨hvXY, -⟩
          exacts [⟨v, Or.inl hvX', hKv⟩, ⟨v, hvXY, hKv⟩]
      obtain ⟨z, hz | hz, hKz⟩ := hP <;> rw [hz] at hKz
      · have hbr := hG.bridge a ha
        rw [hae] at hbr
        exact hbr (hKz.mono (G.eraseEdge a)
          (Finset.erase_subset_erase a (Finset.erase_subset b G.edges)) fun _ _ => rfl)
      · have hbr := hG.bridge b hb
        rw [hbe] at hbr
        exact hbr (hKz.mono (G.eraseEdge b) (Finset.erase_subset a (G.edges.erase b))
          fun _ _ => rfl)
    · -- otherwise every path lifts, with the detour `X - K - Y` along `a` and `b`
      have hXY : (G.eraseEdge f).Joined X Y :=
        (Relation.ReflTransGen.single (⟨a, Finset.mem_erase.2 ⟨Ne.symm hfa, ha⟩, Or.inr hae⟩ :
          (G.eraseEdge f).Joins X K)).tail ⟨b, Finset.mem_erase.2 ⟨Ne.symm hfb, hb⟩, Or.inl hbe⟩
      have hsame : ∀ x ∈ G.verts, ∀ y ∈ G.verts, φ x = φ y → (G.eraseEdge f).Joined x y := by
        intro x hx y hy hxy
        rcases hinj x hx y hy hxy with rfl | ⟨hx' | hx', hy' | hy'⟩ <;> subst_vars
        exacts [.refl, .refl, hXY, hXY.symm, .refl]
      have h' : (((G.eraseEdge b).eraseEdge f).mapVerts φ).Joined (φ (G.ends f).1)
          (φ (G.ends f).2) := h
      obtain ⟨v, hv, hφv, huv⟩ := Joined.of_mapVerts (G₀ := (G.eraseEdge b).eraseEdge f)
        (G₁ := G.eraseEdge f) (S := G.verts)
        (fun g hg => hG.ends_mem g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)))
        (fun x y ⟨g, hg, hge⟩ => ⟨g, Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hg).1,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)⟩, hge⟩)
        hsame (hG.ends_mem f hfG).1 h'
      exact hG.bridge f hfG (huv.trans (hsame v hv _ (hG.ends_mem f hfG).2 hφv))

/-! ## Two edges with the same ends -/

/-- **A tree has no two edges with the same ends**, in either order: the second edge would join
the ends of the first without it. -/
theorem IsTree.ends_ne_of_ne [DecidableEq E] {G : Multigraph V E} (hG : G.IsTree) {e f : E}
    (he : e ∈ G.edges) (hf : f ∈ G.edges) (hef : e ≠ f) :
    G.ends f ≠ G.ends e ∧ G.ends f ≠ ((G.ends e).2, (G.ends e).1) := by
  have hf' : f ∈ (G.eraseEdge e).edges := Finset.mem_erase.2 ⟨Ne.symm hef, hf⟩
  exact ⟨fun h => hG.bridge e he (Relation.ReflTransGen.single ⟨f, hf', Or.inl h⟩),
    fun h => hG.bridge e he (Relation.ReflTransGen.single ⟨f, hf', Or.inr h⟩)⟩

/-- **Two vertices joined by two edges are not a tree**, a regression example for `IsTree`: the
edges `0` and `1` both join the vertices `0` and `1`. -/
theorem not_isTree_parallelEdges :
    ¬ (⟨{0, 1}, {0, 1}, fun _ => (0, 1)⟩ : Multigraph ℕ ℕ).IsTree := fun h =>
  (h.ends_ne_of_ne (e := 0) (f := 1) (by simp) (by simp) zero_ne_one).1 rfl

end Multigraph

end TranscendentalSyntax.Graphs
