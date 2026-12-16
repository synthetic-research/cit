import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022

/-!
# A simple ray linking graph leaves no saturated diagram with an edge (F5)

ES2022's Definition 2.16 (pp. 12–13): "An A-diagram (or simply diagram when working with all
colours) `δ` on a set of colours `A ⊆ C` over a constellation `Φ` is a graph homomorphism
`δ : G_δ → D[Φ; A]` from a non-empty finite connected multigraph `G_δ`." It then defines the rays
of `δ`, "`IdRays(δ) := {(δ(x), j) | x ∈ V^{G_δ}, j ∈ I_{δ(x)}}` (we keep track of the stars from
which the rays come)", and its ray linking graph: "It is a graph `(V, E)` defined with
`V := IdRays(δ)` such that `(j, j′) ∈ E` when `j` and `j′` are linked in `G_δ`, i.e. when there is
some `e ∈ E^{G_δ}` of label `(j, j′)`. Finally, we require that a diagram has a ray linking graph
which is a simple graph (A graph without loop on vertices and without multiple edges between two
vertices)." Its Definition 2.19 orders diagrams by `⊑` and calls the maximal ones saturated.

Read with the occurrences of rays as the vertices of the ray linking graph, as the paper does
(Section `sec:diagrams`, F5): a vertex is a port of `G_δ`, a vertex of `G_δ` and a position in its
star. The ray linking graph is simple when no edge joins a port to itself and no two edges join the
same two ports (`SimpleDiagram`). Nothing bounds the number of edges at one port. The order `⊑` and
saturation are ES2022's, among these diagrams (`SimpleDiagram.Le`, `SimpleDiagram.Saturated`), as
`Sources/ES2022` states them among ray-injective diagrams.

Then no saturated diagram has an edge (`SimpleDiagram.edgeCount_eq_zero_of_saturated`): an edge
`e₀` from the port `p` to a port of the vertex `w` can be copied onto a fresh vertex labelled like
`w`, joined to `p` (`SimpleDiagram.extend`). The copy is a new edge between two ports no edge joined
before, so the ray linking graph stays simple; the diagram embeds into the extension, which has one
more vertex and so does not embed back (`SimpleDiagram.not_saturated_of_edge`).

The paper's Choice 3 (Definition 2.7, `def:ri`) asks instead that each port carry at most one edge,
as `Sources/ES2022` does; such a diagram has a simple ray linking graph
(`Diagram.toSimpleDiagram`).
-/

namespace TranscendentalSyntax

namespace ES2022

universe u v

variable {Symbol : Type u} {ι : Type v}

/-- A diagram as ES2022's Definition 2.16 prints it, with the ray linking graph read on the
occurrences of rays: the data of `Diagram`, whose ray linking graph has no edge from a port to
itself and no two edges between the same two ports, in place of ray-injectivity. -/
structure SimpleDiagram (Φ : ι → Star Symbol) (A : Colour Symbol → Prop) where
  vertexCount : Nat
  edgeCount : Nat
  star : Fin vertexCount → ι
  ends : Fin edgeCount → Port vertexCount × Port vertexCount
  dependency : ∀ e, DependencyEdge Φ A (star (ends e).1.vertex) (ends e).1.position
    (star (ends e).2.vertex) (ends e).2.position
  nonempty : 0 < vertexCount
  connected : ∀ v w, Joined ends v w
  noLoop : ∀ e, (ends e).1 ≠ (ends e).2
  noMultiple : ∀ e e', SameEnds (ends e) (ends e') → e = e'

namespace SimpleDiagram

variable {Φ : ι → Star Symbol} {A : Colour Symbol → Prop}

/-- An embedding, as for `Diagram`: injective maps on vertices and on edges that preserve the stars
at the vertices and carry the ends of each edge, positions included, to the ends of its image. -/
structure Embedding (δ δ' : SimpleDiagram Φ A) where
  vertex : Fin δ.vertexCount → Fin δ'.vertexCount
  edge : Fin δ.edgeCount → Fin δ'.edgeCount
  vertex_injective : ∀ v w, vertex v = vertex w → v = w
  edge_injective : ∀ e f, edge e = edge f → e = f
  star : ∀ v, δ'.star (vertex v) = δ.star v
  ends : ∀ e, SameEnds (δ'.ends (edge e)) (mapEnds vertex (δ.ends e))

/-- ES2022's order (Definition 2.19): `δ ⊑ δ′` when `δ` embeds into `δ′`. -/
def Le (δ δ' : SimpleDiagram Φ A) : Prop :=
  Nonempty (Embedding δ δ')

/-- A saturated diagram (ES2022, Definition 2.19): maximal for `⊑`. -/
def Saturated (δ : SimpleDiagram Φ A) : Prop :=
  ∀ δ' : SimpleDiagram Φ A, Le δ δ' → Le δ' δ

/-! ## Copying an edge onto a fresh vertex -/

section Extend

variable (δ : SimpleDiagram Φ A) (e₀ : Fin δ.edgeCount)

/-- The stars of the extension: those of `δ`, and at the fresh vertex the star at the second end
of `e₀`. -/
def extendStar (v : Fin (δ.vertexCount + 1)) : ι :=
  if h : v.val < δ.vertexCount then δ.star ⟨v.val, h⟩ else δ.star (δ.ends e₀).2.vertex

/-- The ends of the edges of the extension: those of `δ`, and a new edge from the first end of
`e₀` to the same position of the fresh vertex. -/
def extendEnds (e : Fin (δ.edgeCount + 1)) :
    Port (δ.vertexCount + 1) × Port (δ.vertexCount + 1) :=
  if h : e.val < δ.edgeCount then mapEnds Fin.castSucc (δ.ends ⟨e.val, h⟩)
  else ((δ.ends e₀).1.map Fin.castSucc, ⟨Fin.last δ.vertexCount, (δ.ends e₀).2.position⟩)

theorem extendStar_castSucc (v : Fin δ.vertexCount) :
    extendStar δ e₀ v.castSucc = δ.star v := by
  simp [extendStar]

theorem extendStar_last :
    extendStar δ e₀ (Fin.last δ.vertexCount) = δ.star (δ.ends e₀).2.vertex := by
  simp [extendStar]

theorem extendEnds_castSucc (e : Fin δ.edgeCount) :
    extendEnds δ e₀ e.castSucc = mapEnds Fin.castSucc (δ.ends e) := by
  simp [extendEnds]

theorem extendEnds_last :
    extendEnds δ e₀ (Fin.last δ.edgeCount) =
      ((δ.ends e₀).1.map Fin.castSucc, ⟨Fin.last δ.vertexCount, (δ.ends e₀).2.position⟩) := by
  simp [extendEnds]

private theorem castSucc_injective {n : Nat} : ∀ v w : Fin n, v.castSucc = w.castSucc → v = w :=
  fun _ _ h => Fin.castSucc_inj.mp h

private theorem castSucc_ne_last {n : Nat} (v : Fin n) : v.castSucc ≠ Fin.last n :=
  Fin.ne_of_lt (Fin.castSucc_lt_last v)

private theorem map_castSucc_ne {n : Nat} (p : Port n) (j : Nat) :
    p.map Fin.castSucc ≠ ⟨Fin.last n, j⟩ := by
  intro h
  exact castSucc_ne_last p.vertex (congrArg Port.vertex h)

private theorem cases_edge {m : Nat} (e : Fin (m + 1)) :
    (∃ e' : Fin m, e = e'.castSucc) ∨ e = Fin.last m := by
  by_cases h : e.val < m
  · exact Or.inl ⟨⟨e.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by simp; omega))

theorem joined_castSucc {v w : Fin δ.vertexCount} (h : Joined δ.ends v w) :
    Joined (extendEnds δ e₀) v.castSucc w.castSucc := by
  induction h with
  | refl => exact .refl _
  | step e _ hends ih =>
    refine .step e.castSucc ih ?_
    rw [extendEnds_castSucc]
    rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨congrArg Fin.castSucc h₁, congrArg Fin.castSucc h₂⟩
    · exact Or.inr ⟨congrArg Fin.castSucc h₁, congrArg Fin.castSucc h₂⟩

/-- **The extension**: `δ` with a fresh vertex, labelled like the second end of `e₀`, joined by a
new edge to the first end of `e₀`. -/
def extend : SimpleDiagram Φ A where
  vertexCount := δ.vertexCount + 1
  edgeCount := δ.edgeCount + 1
  star := extendStar δ e₀
  ends := extendEnds δ e₀
  dependency e := by
    rcases cases_edge e with ⟨e', rfl⟩ | rfl
    · rw [extendEnds_castSucc]
      simp only [mapEnds, Port.map_vertex, Port.map_position, extendStar_castSucc]
      exact δ.dependency e'
    · rw [extendEnds_last]
      simp only [Port.map_vertex, Port.map_position, extendStar_castSucc, extendStar_last]
      exact δ.dependency e₀
  nonempty := Nat.succ_pos _
  connected := by
    have hlast : ∀ v : Fin δ.vertexCount,
        Joined (extendEnds δ e₀) (Fin.last δ.vertexCount) v.castSucc := by
      intro v
      have h₀ : Joined (extendEnds δ e₀) (δ.ends e₀).1.vertex.castSucc (Fin.last δ.vertexCount) :=
        .step (Fin.last δ.edgeCount) (.refl _) (Or.inl ⟨by rw [extendEnds_last]; rfl,
          by rw [extendEnds_last]⟩)
      exact h₀.symm.trans (joined_castSucc δ e₀ (δ.connected _ v))
    intro v w
    rcases cases_edge v with ⟨v', rfl⟩ | rfl <;> rcases cases_edge w with ⟨w', rfl⟩ | rfl
    · exact joined_castSucc δ e₀ (δ.connected v' w')
    · exact (hlast v').symm
    · exact hlast w'
    · exact .refl _
  noLoop e := by
    rcases cases_edge e with ⟨e', rfl⟩ | rfl
    · rw [extendEnds_castSucc]
      intro h
      exact δ.noLoop e' (Port.map_injective castSucc_injective h)
    · rw [extendEnds_last]
      exact map_castSucc_ne _ _
  noMultiple e e' h := by
    rcases cases_edge e with ⟨d, rfl⟩ | rfl <;> rcases cases_edge e' with ⟨d', rfl⟩ | rfl
    · rw [extendEnds_castSucc, extendEnds_castSucc] at h
      rw [δ.noMultiple d d' (SameEnds.of_map castSucc_injective h)]
    · rw [extendEnds_castSucc, extendEnds_last] at h
      rcases h with h | h
      · exact absurd (congrArg Prod.snd h) (map_castSucc_ne _ _)
      · exact absurd (congrArg Prod.fst h) (map_castSucc_ne _ _)
    · rw [extendEnds_castSucc, extendEnds_last] at h
      rcases h with h | h
      · exact absurd (congrArg Prod.snd h).symm (map_castSucc_ne _ _)
      · exact absurd (congrArg Prod.snd h).symm (map_castSucc_ne _ _)
    · rfl

/-- `δ` embeds into its extension. -/
def embedExtend : Embedding δ (extend δ e₀) where
  vertex := Fin.castSucc
  edge := Fin.castSucc
  vertex_injective := castSucc_injective
  edge_injective := castSucc_injective
  star v := extendStar_castSucc δ e₀ v
  ends e := by
    show SameEnds (extendEnds δ e₀ e.castSucc) _
    rw [extendEnds_castSucc]
    exact SameEnds.refl _

/-- The extension does not embed into `δ`: it has one more vertex. -/
theorem not_le_extend : ¬ Le (extend δ e₀) δ := by
  rintro ⟨φ⟩
  have := le_of_injective φ.vertex φ.vertex_injective
  exact absurd this (Nat.not_succ_le_self _)

end Extend

/-- **No saturated diagram has an edge** when the ray linking graph is only asked to be simple. -/
theorem not_saturated_of_edge (δ : SimpleDiagram Φ A) (e₀ : Fin δ.edgeCount) : ¬ δ.Saturated :=
  fun h => not_le_extend δ e₀ (h _ ⟨embedExtend δ e₀⟩)

theorem edgeCount_eq_zero_of_saturated {δ : SimpleDiagram Φ A} (h : δ.Saturated) :
    δ.edgeCount = 0 :=
  Classical.byContradiction fun hne =>
    not_saturated_of_edge δ ⟨0, Nat.pos_of_ne_zero hne⟩ h

end SimpleDiagram

/-- A ray-injective diagram (the paper's Choice 3) has a simple ray linking graph: no ray is dual
to itself, and two edges at one port are equal. -/
def Diagram.toSimpleDiagram {Φ : ι → Star Symbol} {A : Colour Symbol → Prop}
    (δ : Diagram Φ A) : SimpleDiagram Φ A where
  vertexCount := δ.vertexCount
  edgeCount := δ.edgeCount
  star := δ.star
  ends := δ.ends
  dependency := δ.dependency
  nonempty := δ.nonempty
  connected := δ.connected
  noLoop e h := by
    obtain ⟨r, r', h₁, h₂, hd⟩ := δ.dual_ends e
    rw [h, h₂] at h₁
    cases h₁
    exact not_dual_self A r hd
  noMultiple e e' h := by
    rcases h with h | h
    · exact δ.rayInjective e e' _ (Or.inl rfl) (Or.inl (congrArg Prod.fst h).symm)
    · exact δ.rayInjective e e' _ (Or.inl rfl) (Or.inr (congrArg Prod.fst h).symm)

end ES2022

end TranscendentalSyntax
