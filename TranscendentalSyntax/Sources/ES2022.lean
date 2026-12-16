import TranscendentalSyntax.Terms.Term
import TranscendentalSyntax.Terms.Unification.FiniteUnification
import TranscendentalSyntax.Terms.Unification.TotalUnification
import TranscendentalSyntax.Terms.Unification.Obstructions
import TranscendentalSyntax.Terms.Unification.TotalExecutableUnifier
import TranscendentalSyntax.Interactions.Literals
import TranscendentalSyntax.Interactions.Interaction
import TranscendentalSyntax.Sources.RankedTerms

/-!
# ES2022's objective fragment, in its own words

Eng and Seiller's definitions of stellar resolution (ES2022, Section 2), restricted to the
objective fragment that the paper studies and stated over the binary terms of `Terms/`.
`Sources/RankedTerms` relates these terms to ES2022's terms, whose function symbols take
lists of arguments. The words of the sources (ray, star, constellation, colour, diagram,
saturated, actualisation) are used here on purpose: this module states the sources'
definitions, and `Sources/Correspondence` relates them to the library's.

* A **colour** (ES2022, Definition 2.1) is a polarity juxtaposed to a symbol, its
  underlying symbol; `op` inverts the polarity.
* A **ray** of the objective fragment is uncoloured, a term, or a colour applied to an
  uncoloured term: "only rays with colours as prefix will be used" (ES2022, Section 2.2;
  the paper's Choice 1 and Definition 2.1 (def:rays), F1). The ranked ray
  `c(t₁, …, tₙ)` is the ray `coloured c [t₁, …, tₙ]`, and its underlying term
  `⌊c⌋(t₁, …, tₙ)` (Definition 2.2) is encoded as `Ray.underlying` says
  (`underlying_ranked`).
* A **star** is a finite list of rays (Definition 2.3), indexed by its positions; a
  **constellation** is a family of stars `Φ : ι → Star Symbol` (Definition 2.6, where the
  index set is countable; here it is any type).
* Two rays are **dual** for a set of colours `A` (Definition 2.11) when both have their
  colour in `A` and `{r = op(r′)}` has a solution once the variables are renamed apart:
  the colours are opposite and the arguments are α-unifiable (Appendix A; Example 2.13
  says "terms are not α-unifiable"; the paper's Definition 2.2 (def:dual)).
  α-unifiability is having a common instance (`alphaUnifiable_iff`). Duality is
  symmetric and irreflexive (Proposition 2.12; `Dual.symm`, `not_dual_self`, F4), and it
  descends from instances (the paper's Fact 2.3 (fact:F1); `Dual.of_subst`, F31).
* Selections are closed under `op` (the paper's Choice 2, F2). For such a selection, a
  colour is in it exactly when its underlying symbol is one of the selection's underlying
  symbols (`OpClosed.mem_iff`).
* A **diagram** on `A` over `Φ` (Definitions 2.14 and 2.16) is a finite, non-empty,
  connected multigraph whose vertices are labelled by indices of stars of `Φ` and whose
  edges each join two ports, a port being a vertex and a position, such that each edge is
  an edge of the dependency graph `D[Φ; A]`: the rays at its two ports are dual for `A`.
  ES2022 asks that the ray linking graph be simple; following the paper's Choice 3
  (Definition 2.7 (def:ri)), a diagram here is instead **ray-injective**: each port carries
  at most one edge.
* An **isomorphism** of diagrams (the paper's Definition 2.6 (def:diagram)) is a
  bijection on vertices and one on edges that preserve incidence, the labels of vertices
  and the positions at the ends of edges. ES2022's order `δ ⊑ δ′` (Definition 2.19) holds
  when `δ` is isomorphic to a subgraph of `δ′` compatibly with the labels, that is, when
  `δ` embeds into `δ′` (`Le`); it is a preorder (Proposition 2.20; `Le.refl`, `Le.trans`).
  A diagram is **saturated** when it is maximal for `⊑` among ray-injective diagrams (the
  paper's Definition 2.9 (def:saturated)).
* A diagram is **correct** (Definitions 2.21 and 2.23) when its underlying problem has a
  solution: one equation per edge, between the underlying terms of the rays at its ports,
  the variable `x` of vertex `v` renamed to `x_v`, here `slot v x`. The underlying term
  erases the colour; for dual rays the problem has the same solutions as the equations
  between arguments (`solves_problem_iff`, F6), the paper's Definition 2.8
  (def:correct). Its **actualisation** is the star of its free rays, ordered by vertex
  and then by position and renamed by their vertex, under a principal solution of its
  problem (`actualisationWith`); `actualisation` uses the certified unifier's, which is
  principal (`solution_principal`).
* The **execution** `Ex_A(Φ)` (Definition 2.27) is taken as classes: the correct saturated
  diagrams up to isomorphism, each class with the actualisation of a representative (the
  paper's Definition 2.11 (def:execution), item 1, F7).
-/

namespace TranscendentalSyntax

namespace ES2022

universe u v

variable {Symbol : Type u}

/-! ## Colours, rays, stars and constellations -/

/-- A colour (ES2022, Definition 2.1): a polarity juxtaposed to a symbol `f`, its
underlying symbol `⌊c⌋`. -/
structure Colour (Symbol : Type u) where
  polarity : Sign
  symbol : Symbol
  deriving DecidableEq, Repr

namespace Colour

/-- The opposite colour: `op(+f) = −f` and `op(−f) = +f` (Definition 2.1). -/
def op (c : Colour Symbol) : Colour Symbol :=
  ⟨c.polarity.flip, c.symbol⟩

@[simp] theorem op_polarity (c : Colour Symbol) : c.op.polarity = c.polarity.flip := rfl

@[simp] theorem op_symbol (c : Colour Symbol) : c.op.symbol = c.symbol := rfl

@[simp] theorem op_op (c : Colour Symbol) : c.op.op = c := by
  cases c
  simp [op]

theorem op_ne (c : Colour Symbol) : c.op ≠ c := fun h =>
  Sign.flip_ne c.polarity (congrArg Colour.polarity h)

end Colour

/-- A ray of the objective fragment (ES2022, Section 2.2; the paper's Definition 2.1
(def:rays)): an uncoloured ray, which is a term, or a colour applied to an uncoloured
term. -/
inductive Ray (Symbol : Type u) where
  | uncoloured : Term Symbol → Ray Symbol
  | coloured : Colour Symbol → Term Symbol → Ray Symbol
  deriving DecidableEq, Repr

namespace Ray

/-- The inverse of a ray (Definition 2.11): its colour, if any, replaced by the opposite
colour. -/
def op : Ray Symbol → Ray Symbol
  | .uncoloured t => .uncoloured t
  | .coloured c t => .coloured c.op t

/-- Apply a substitution to a ray (Notation 2.4). Colours are not variables, so they stay. -/
def subst (θ : Nat → Term Symbol) : Ray Symbol → Ray Symbol
  | .uncoloured t => .uncoloured (t.subst θ)
  | .coloured c t => .coloured c (t.subst θ)

/-- Rename the variables of a ray. -/
def rename (f : Nat → Nat) (r : Ray Symbol) : Ray Symbol :=
  r.subst fun x => .var (f x)

/-- The underlying term of a ray (Definition 2.2): its colour replaced by its underlying
symbol. A coloured ray `c(t)` gives `pair (symbol ⌊c⌋) t`, the encoding of `⌊c⌋(t₁, …, tₙ)`
when `t` is the list `[t₁, …, tₙ]` (`underlying_ranked`). -/
def underlying : Ray Symbol → Term Symbol
  | .uncoloured t => t
  | .coloured c t => .pair (.symbol c.symbol) t

/-- The ray `c(t₁, …, tₙ)` of ES2022's terms, as a ray over the binary terms: the colour
`c` applied to the list `[t₁, …, tₙ]` of the encoded arguments. -/
def ranked (nil : Symbol) (c : Colour Symbol) (ts : List (RankedTerm Symbol)) : Ray Symbol :=
  .coloured c (RankedTerm.encodeList nil ts)

/-- The underlying term of `c(t₁, …, tₙ)` is the encoding of `⌊c⌋(t₁, …, tₙ)`. -/
theorem underlying_ranked (nil : Symbol) (c : Colour Symbol) (ts : List (RankedTerm Symbol)) :
    (ranked nil c ts).underlying = RankedTerm.encode nil (.app c.symbol ts) := rfl

end Ray

/-- A star (ES2022, Definition 2.3): a finite family of rays, indexed by its positions
`0, …, n − 1`. Its variables are local to it. -/
abbrev Star (Symbol : Type u) := List (Ray Symbol)

/-! ## Duality -/

/-- Two terms are α-unifiable (ES2022, Appendix A) when, for some renaming `α`, the
equation `α(t) = u` has a solution. -/
def AlphaUnifiable (t u : Term Symbol) : Prop :=
  ∃ α : Nat → Nat, ∃ θ : Nat → Term Symbol, (t.rename α).subst θ = u.subst θ

/-- Substitutions that agree on the variables of a term agree on the term. -/
theorem subst_congr_occurs {t : Term Symbol} {θ τ : Nat → Term Symbol}
    (h : ∀ x, UnificationObstructions.Occurs x t → θ x = τ x) : t.subst θ = t.subst τ := by
  induction t with
  | var x => exact h x rfl
  | symbol _ => rfl
  | pair a b iha ihb =>
      simp only [Term.subst_pair]
      rw [iha fun x hx => h x (Or.inl hx), ihb fun x hx => h x (Or.inr hx)]

/-- α-unifiability is having a common instance. -/
theorem alphaUnifiable_iff {t u : Term Symbol} :
    AlphaUnifiable t u ↔ ∃ ρ τ : Nat → Term Symbol, t.subst ρ = u.subst τ := by
  constructor
  · rintro ⟨α, θ, h⟩
    exact ⟨fun x => θ (α x), θ, by rw [← h, Term.subst_rename]⟩
  · rintro ⟨ρ, τ, h⟩
    let N := TotalExecutableUnifier.termBound u
    refine ⟨fun x => N + x, fun y => if y < N then τ y else ρ (y - N), ?_⟩
    rw [Term.subst_rename]
    have h₁ : t.subst (fun x => if N + x < N then τ (N + x) else ρ (N + x - N)) = t.subst ρ := by
      congr 1
      funext x
      have hx : ¬ N + x < N := by omega
      simp only [hx, ite_false, Nat.add_sub_cancel_left]
    have h₂ : u.subst (fun y => if y < N then τ y else ρ (y - N)) = u.subst τ :=
      subst_congr_occurs fun x hx => by
        have hxN : x < N := TotalExecutableUnifier.termBound_sound u x hx
        simp only [hxN, ite_true]
    rw [h₁, h₂, h]

theorem AlphaUnifiable.symm {t u : Term Symbol} (h : AlphaUnifiable t u) :
    AlphaUnifiable u t := by
  obtain ⟨ρ, τ, h⟩ := alphaUnifiable_iff.mp h
  exact alphaUnifiable_iff.mpr ⟨τ, ρ, h.symm⟩

/-- Duality for a set of colours `A` (ES2022, Definition 2.11): `r ⋈_A r′` when both rays
have their colour in `A` and `{r = op(r′)}` has a solution once their variables are renamed
apart, that is, their colours are opposite and their arguments are α-unifiable. An
uncoloured ray is dual to nothing. -/
def Dual (A : Colour Symbol → Prop) : Ray Symbol → Ray Symbol → Prop
  | .coloured c t, .coloured c' t' => A c ∧ A c' ∧ c = c'.op ∧ AlphaUnifiable t t'
  | _, _ => False

/-- Duality is symmetric (ES2022, Proposition 2.12). -/
theorem Dual.symm {A : Colour Symbol → Prop} {r r' : Ray Symbol} (h : Dual A r r') :
    Dual A r' r := by
  cases r with
  | uncoloured _ => cases h
  | coloured c t =>
      cases r' with
      | uncoloured _ => cases h
      | coloured c' t' =>
          obtain ⟨hc, hc', hop, hu⟩ := h
          exact ⟨hc', hc, by rw [hop, Colour.op_op], hu.symm⟩

/-- No ray is dual to itself (ES2022, Proposition 2.12; the paper's F4): its colour is not
opposite to itself. -/
theorem not_dual_self (A : Colour Symbol → Prop) (r : Ray Symbol) : ¬ Dual A r r := by
  cases r with
  | uncoloured _ => exact fun h => h
  | coloured c _ => exact fun h => Colour.op_ne c h.2.2.1.symm

/-- Duality descends from instances (the paper's Fact 2.3 (fact:F1), F31): if instances of
two rays are dual, so are the rays. -/
theorem Dual.of_subst {A : Colour Symbol → Prop} {r r' : Ray Symbol}
    {μ ν : Nat → Term Symbol} (h : Dual A (r.subst μ) (r'.subst ν)) : Dual A r r' := by
  cases r with
  | uncoloured _ => cases h
  | coloured c t =>
      cases r' with
      | uncoloured _ => cases h
      | coloured c' t' =>
          obtain ⟨hc, hc', hop, hu⟩ := h
          obtain ⟨ρ, τ, he⟩ := alphaUnifiable_iff.mp hu
          refine ⟨hc, hc', hop, alphaUnifiable_iff.mpr
            ⟨fun x => (μ x).subst ρ, fun x => (ν x).subst τ, ?_⟩⟩
          rw [← Term.subst_comp, ← Term.subst_comp]
          exact he

/-- A selection closed under `op` (the paper's Choice 2, F2): with `+f` it contains `−f`. -/
def OpClosed (A : Colour Symbol → Prop) : Prop :=
  ∀ c, A c → A c.op

/-- The underlying symbols of a set of colours. -/
def underlyingSymbols (A : Colour Symbol → Prop) (f : Symbol) : Prop :=
  ∃ c, A c ∧ c.symbol = f

/-- For a selection closed under `op`, a colour is selected exactly when its underlying
symbol is. -/
theorem OpClosed.mem_iff {A : Colour Symbol → Prop} (hA : OpClosed A) (c : Colour Symbol) :
    A c ↔ underlyingSymbols A c.symbol := by
  constructor
  · exact fun h => ⟨c, h, rfl⟩
  · rintro ⟨⟨p, f⟩, h, hf⟩
    obtain ⟨q, g⟩ := c
    simp only at hf
    subst hf
    by_cases hpq : p = q
    · subst hpq
      exact h
    · have hq : q = p.flip := Sign.ne_iff_eq_flip.mp hpq
      subst hq
      exact hA _ h

/-! ## Diagrams -/

/-- A port of a diagram with `n` vertices: a vertex and a position in its star. -/
structure Port (n : Nat) where
  vertex : Fin n
  position : Nat
  deriving DecidableEq, Repr

namespace Port

/-- The port at the same position of the image vertex. -/
def map {n n' : Nat} (f : Fin n → Fin n') (p : Port n) : Port n' :=
  ⟨f p.vertex, p.position⟩

@[simp] theorem map_vertex {n n' : Nat} (f : Fin n → Fin n') (p : Port n) :
    (p.map f).vertex = f p.vertex := rfl

@[simp] theorem map_position {n n' : Nat} (f : Fin n → Fin n') (p : Port n) :
    (p.map f).position = p.position := rfl

theorem map_map {n n' n'' : Nat} (f : Fin n → Fin n') (g : Fin n' → Fin n'') (p : Port n) :
    (p.map f).map g = p.map (g ∘ f) := rfl

end Port

/-- The ends of an edge, mapped along a map of vertices. -/
def mapEnds {n n' : Nat} (f : Fin n → Fin n') (a : Port n × Port n) : Port n' × Port n' :=
  (a.1.map f, a.2.map f)

/-- Two pairs of ends are the same undirected edge: equal, or equal once exchanged. -/
def SameEnds {n : Nat} (a b : Port n × Port n) : Prop :=
  a = b ∨ a = (b.2, b.1)

theorem SameEnds.refl {n : Nat} (a : Port n × Port n) : SameEnds a a := Or.inl rfl

theorem SameEnds.symm {n : Nat} {a b : Port n × Port n} (h : SameEnds a b) : SameEnds b a := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem SameEnds.trans {n : Nat} {a b c : Port n × Port n} (h : SameEnds a b)
    (h' : SameEnds b c) : SameEnds a c := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem SameEnds.map {n n' : Nat} (f : Fin n → Fin n') {a b : Port n × Port n}
    (h : SameEnds a b) : SameEnds (mapEnds f a) (mapEnds f b) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The edges of the dependency graph `D[Φ; A]` (ES2022, Definition 2.14): its vertices are
the indices of `Φ`, and for each pair of dual rays, at position `j` of star `i` and at
position `j′` of star `i′`, it has an edge between `i` and `i′` labelled `(j, j′)`. -/
def DependencyEdge {ι : Type v} (Φ : ι → Star Symbol) (A : Colour Symbol → Prop)
    (i : ι) (j : Nat) (i' : ι) (j' : Nat) : Prop :=
  ∃ r r', (Φ i)[j]? = some r ∧ (Φ i')[j']? = some r' ∧ Dual A r r'

/-- Two vertices of a multigraph, given by the ends of its edges, are joined by a path
(ES2022, Appendix B, Definitions B.5 to B.7). -/
inductive Joined {n m : Nat} (ends : Fin m → Port n × Port n) : Fin n → Fin n → Prop
  | refl (v : Fin n) : Joined ends v v
  | step {u v w : Fin n} (e : Fin m) : Joined ends u v →
      ((ends e).1.vertex = v ∧ (ends e).2.vertex = w) ∨
        ((ends e).1.vertex = w ∧ (ends e).2.vertex = v) →
      Joined ends u w

/-- A diagram on the colours `A` over the constellation `Φ` (ES2022, Definitions 2.14 and
2.16, with the paper's Choice 3). Its multigraph has the vertices `Fin vertexCount` and the
edges `Fin edgeCount`; vertex `v` is labelled by the index `star v` of a star of `Φ`, and
edge `e` joins the port `(ends e).1` to the port `(ends e).2`. The graph homomorphism into
the dependency graph sends each edge to the edge of `D[Φ; A]` between the stars of its ends,
with the positions of its ports as label: the rays there are dual. The multigraph is
non-empty and connected, and ray-injective: each port carries at most one edge. Loops
(two ports of one vertex) and parallel edges are allowed. -/
structure Diagram {ι : Type v} (Φ : ι → Star Symbol) (A : Colour Symbol → Prop) where
  vertexCount : Nat
  edgeCount : Nat
  star : Fin vertexCount → ι
  ends : Fin edgeCount → Port vertexCount × Port vertexCount
  dependency : ∀ e, DependencyEdge Φ A (star (ends e).1.vertex) (ends e).1.position
    (star (ends e).2.vertex) (ends e).2.position
  nonempty : 0 < vertexCount
  connected : ∀ v w, Joined ends v w
  rayInjective : ∀ e e' (p : Port vertexCount), ((ends e).1 = p ∨ (ends e).2 = p) →
    ((ends e').1 = p ∨ (ends e').2 = p) → e = e'

namespace Diagram

variable {ι : Type v} {Φ : ι → Star Symbol} {A : Colour Symbol → Prop}

/-- The ray at a port: the ray at its position in the star of its vertex. -/
def ray (δ : Diagram Φ A) (p : Port δ.vertexCount) : Option (Ray Symbol) :=
  (Φ (δ.star p.vertex))[p.position]?

/-- The rays at the two ports of an edge exist and are dual. -/
theorem dual_ends (δ : Diagram Φ A) (e : Fin δ.edgeCount) :
    ∃ r r', δ.ray (δ.ends e).1 = some r ∧ δ.ray (δ.ends e).2 = some r' ∧ Dual A r r' :=
  δ.dependency e

/-- The rays at the two ports of an edge are coloured, with opposite colours in `A` and
α-unifiable arguments. -/
theorem coloured_ends (δ : Diagram Φ A) (e : Fin δ.edgeCount) :
    ∃ c t c' t', δ.ray (δ.ends e).1 = some (.coloured c t) ∧
      δ.ray (δ.ends e).2 = some (.coloured c' t') ∧
      A c ∧ A c' ∧ c = c'.op ∧ AlphaUnifiable t t' := by
  obtain ⟨r, r', hr, hr', hd⟩ := δ.dual_ends e
  cases r with
  | uncoloured _ => cases hd
  | coloured c t =>
      cases r' with
      | uncoloured _ => cases hd
      | coloured c' t' => exact ⟨c, t, c', t', hr, hr', hd⟩

/-- A port is free when no edge carries it (ES2022, Notation 2.18; the paper's Definition 2.7
(def:ri)). -/
def Free (δ : Diagram Φ A) (p : Port δ.vertexCount) : Prop :=
  ∀ e, (δ.ends e).1 ≠ p ∧ (δ.ends e).2 ≠ p

instance (δ : Diagram Φ A) (p : Port δ.vertexCount) : Decidable (δ.Free p) := by
  unfold Free
  infer_instance

/-! ### Isomorphism and the order of extension -/

/-- An isomorphism of diagrams (the paper's Definition 2.6 (def:diagram)): mutually inverse
bijections on vertices and on edges that preserve the stars at the vertices and carry the
ends of each edge, positions included, to the ends of its image, in either order. -/
structure Iso (δ δ' : Diagram Φ A) where
  vertex : Fin δ.vertexCount → Fin δ'.vertexCount
  vertexInv : Fin δ'.vertexCount → Fin δ.vertexCount
  edge : Fin δ.edgeCount → Fin δ'.edgeCount
  edgeInv : Fin δ'.edgeCount → Fin δ.edgeCount
  vertexInv_vertex : ∀ v, vertexInv (vertex v) = v
  vertex_vertexInv : ∀ v, vertex (vertexInv v) = v
  edgeInv_edge : ∀ e, edgeInv (edge e) = e
  edge_edgeInv : ∀ e, edge (edgeInv e) = e
  star : ∀ v, δ'.star (vertex v) = δ.star v
  ends : ∀ e, SameEnds (δ'.ends (edge e)) (mapEnds vertex (δ.ends e))

/-- Isomorphic diagrams. -/
def Isomorphic (δ δ' : Diagram Φ A) : Prop :=
  Nonempty (Iso δ δ')

namespace Iso

/-- The identity isomorphism. -/
def refl (δ : Diagram Φ A) : Iso δ δ where
  vertex := id
  vertexInv := id
  edge := id
  edgeInv := id
  vertexInv_vertex _ := rfl
  vertex_vertexInv _ := rfl
  edgeInv_edge _ := rfl
  edge_edgeInv _ := rfl
  star _ := rfl
  ends _ := SameEnds.refl _

/-- The inverse isomorphism. -/
def symm {δ δ' : Diagram Φ A} (φ : Iso δ δ') : Iso δ' δ where
  vertex := φ.vertexInv
  vertexInv := φ.vertex
  edge := φ.edgeInv
  edgeInv := φ.edge
  vertexInv_vertex := φ.vertex_vertexInv
  vertex_vertexInv := φ.vertexInv_vertex
  edgeInv_edge := φ.edge_edgeInv
  edge_edgeInv := φ.edgeInv_edge
  star v := by
    have h := φ.star (φ.vertexInv v)
    rw [φ.vertex_vertexInv] at h
    exact h.symm
  ends e := by
    have h := (φ.ends (φ.edgeInv e)).map φ.vertexInv
    rw [φ.edge_edgeInv] at h
    have hid : mapEnds φ.vertexInv (mapEnds φ.vertex (δ.ends (φ.edgeInv e))) =
        δ.ends (φ.edgeInv e) := by
      simp only [mapEnds, Port.map, φ.vertexInv_vertex]
    rw [hid] at h
    exact h.symm

/-- The composite of two isomorphisms. -/
def trans {δ δ' δ'' : Diagram Φ A} (φ : Iso δ δ') (ψ : Iso δ' δ'') : Iso δ δ'' where
  vertex := ψ.vertex ∘ φ.vertex
  vertexInv := φ.vertexInv ∘ ψ.vertexInv
  edge := ψ.edge ∘ φ.edge
  edgeInv := φ.edgeInv ∘ ψ.edgeInv
  vertexInv_vertex v := by simp [ψ.vertexInv_vertex, φ.vertexInv_vertex]
  vertex_vertexInv v := by simp [φ.vertex_vertexInv, ψ.vertex_vertexInv]
  edgeInv_edge e := by simp [ψ.edgeInv_edge, φ.edgeInv_edge]
  edge_edgeInv e := by simp [φ.edge_edgeInv, ψ.edge_edgeInv]
  star v := by simp [ψ.star, φ.star]
  ends e := by
    have h₁ := ψ.ends (φ.edge e)
    have h₂ := (φ.ends e).map ψ.vertex
    exact h₁.trans h₂

end Iso

theorem Isomorphic.refl (δ : Diagram Φ A) : Isomorphic δ δ := ⟨Iso.refl δ⟩

theorem Isomorphic.symm {δ δ' : Diagram Φ A} (h : Isomorphic δ δ') : Isomorphic δ' δ :=
  h.elim fun φ => ⟨φ.symm⟩

theorem Isomorphic.trans {δ δ' δ'' : Diagram Φ A} (h : Isomorphic δ δ')
    (h' : Isomorphic δ' δ'') : Isomorphic δ δ'' :=
  h.elim fun φ => h'.elim fun ψ => ⟨φ.trans ψ⟩

/-- An embedding of `δ` into `δ′`: injective maps on vertices and on edges that preserve
the stars at the vertices and carry the ends of each edge, positions included, to the ends of
its image, in either order. Its image is a subgraph `H ⊆ G_δ′`, and its inverse on `H` is the
isomorphism `φ` of ES2022's Definition 2.19, with `δ = δ′ ∘ φ`. -/
structure Embedding (δ δ' : Diagram Φ A) where
  vertex : Fin δ.vertexCount → Fin δ'.vertexCount
  edge : Fin δ.edgeCount → Fin δ'.edgeCount
  vertex_injective : ∀ v w, vertex v = vertex w → v = w
  edge_injective : ∀ e f, edge e = edge f → e = f
  star : ∀ v, δ'.star (vertex v) = δ.star v
  ends : ∀ e, SameEnds (δ'.ends (edge e)) (mapEnds vertex (δ.ends e))

namespace Embedding

/-- The identity embedding. -/
def refl (δ : Diagram Φ A) : Embedding δ δ where
  vertex := id
  edge := id
  vertex_injective _ _ h := h
  edge_injective _ _ h := h
  star _ := rfl
  ends _ := SameEnds.refl _

/-- The composite of two embeddings. -/
def trans {δ δ' δ'' : Diagram Φ A} (φ : Embedding δ δ') (ψ : Embedding δ' δ'') :
    Embedding δ δ'' where
  vertex := ψ.vertex ∘ φ.vertex
  edge := ψ.edge ∘ φ.edge
  vertex_injective v w h := φ.vertex_injective v w (ψ.vertex_injective _ _ h)
  edge_injective e f h := φ.edge_injective e f (ψ.edge_injective _ _ h)
  star v := (ψ.star (φ.vertex v)).trans (φ.star v)
  ends e := (ψ.ends (φ.edge e)).trans ((φ.ends e).map ψ.vertex)

end Embedding

/-- An isomorphism is an embedding. -/
def Iso.toEmbedding {δ δ' : Diagram Φ A} (φ : Iso δ δ') : Embedding δ δ' where
  vertex := φ.vertex
  edge := φ.edge
  vertex_injective v w h := by rw [← φ.vertexInv_vertex v, h, φ.vertexInv_vertex]
  edge_injective e f h := by rw [← φ.edgeInv_edge e, h, φ.edgeInv_edge]
  star := φ.star
  ends := φ.ends

/-- ES2022's order on diagrams (Definition 2.19): `δ ⊑ δ′` when `δ′` extends `δ`, that is,
when `δ` embeds into `δ′`. -/
def Le (δ δ' : Diagram Φ A) : Prop :=
  Nonempty (Embedding δ δ')

/-- `⊑` is reflexive (ES2022, Proposition 2.20). -/
theorem Le.refl (δ : Diagram Φ A) : Le δ δ :=
  ⟨Embedding.refl δ⟩

/-- `⊑` is transitive (ES2022, Proposition 2.20). -/
theorem Le.trans {δ δ' δ'' : Diagram Φ A} (h : Le δ δ') (h' : Le δ' δ'') : Le δ δ'' :=
  h.elim fun φ => h'.elim fun ψ => ⟨φ.trans ψ⟩

/-- Isomorphic diagrams extend each other. -/
theorem Iso.le {δ δ' : Diagram Φ A} (φ : Iso δ δ') : Le δ δ' :=
  ⟨φ.toEmbedding⟩

/-- A saturated diagram (ES2022, Definition 2.19, among ray-injective diagrams as the paper's
Definition 2.9 (def:saturated) reads it): every diagram that extends it is extended by it. -/
def Saturated (δ : Diagram Φ A) : Prop :=
  ∀ δ' : Diagram Φ A, Le δ δ' → Le δ' δ

/-! ### Correctness and actualisation -/

/-- The underlying equation of an edge (ES2022, Definition 2.21): the underlying terms of the
rays at its two ports, the variables of the star at vertex `v` renamed by
`α_v(x) = x_v`, here `slot v x`. -/
def equation (δ : Diagram Φ A) (e : Fin δ.edgeCount) :
    Option (FiniteUnification.Equation Symbol) :=
  match δ.ray (δ.ends e).1, δ.ray (δ.ends e).2 with
  | some r, some r' =>
      some (r.underlying.rename (slot (δ.ends e).1.vertex),
        r'.underlying.rename (slot (δ.ends e).2.vertex))
  | _, _ => none

/-- The underlying problem `P(δ)` (ES2022, Definition 2.21): the underlying equations of the
edges. -/
def problem (δ : Diagram Φ A) : List (FiniteUnification.Equation Symbol) :=
  (List.finRange δ.edgeCount).filterMap δ.equation

/-- A correct diagram (ES2022, Definition 2.23): its underlying problem has a solution. -/
def Correct (δ : Diagram Φ A) : Prop :=
  ∃ θ : Nat → Term Symbol, FiniteUnification.Solves δ.problem θ

/-- **ES2022's problem erases colours, which comes to the same as equating arguments** (F6):
a substitution solves the underlying problem exactly when, for each edge, it equates the
arguments of the two rays, renamed by their vertices. -/
theorem solves_problem_iff (δ : Diagram Φ A) (θ : Nat → Term Symbol) :
    FiniteUnification.Solves δ.problem θ ↔
      ∀ e c t c' t', δ.ray (δ.ends e).1 = some (.coloured c t) →
        δ.ray (δ.ends e).2 = some (.coloured c' t') →
        (t.rename (slot (δ.ends e).1.vertex)).subst θ =
          (t'.rename (slot (δ.ends e).2.vertex)).subst θ := by
  constructor
  · intro h e c t c' t' hr hr'
    obtain ⟨c₀, t₀, c₀', t₀', h₀, h₀', -, -, hop, -⟩ := δ.coloured_ends e
    rw [hr] at h₀
    rw [hr'] at h₀'
    cases h₀
    cases h₀'
    have he : δ.equation e = some ((Ray.coloured c t).underlying.rename
        (slot (δ.ends e).1.vertex), (Ray.coloured c' t').underlying.rename
        (slot (δ.ends e).2.vertex)) := by
      simp only [equation, hr, hr']
    have hs := h _ (List.mem_filterMap.mpr ⟨e, List.mem_finRange e, he⟩)
    simp only [Ray.underlying, Term.rename, Term.subst_pair, Term.subst_symbol,
      Term.pair.injEq] at hs
    exact hs.2
  · intro h q hq
    obtain ⟨e, -, he⟩ := List.mem_filterMap.mp hq
    obtain ⟨c, t, c', t', hr, hr', -, -, hop, -⟩ := δ.coloured_ends e
    simp only [equation, hr, hr', Option.some.injEq] at he
    subst he
    have hs := h e c t c' t' hr hr'
    have hsym : c.symbol = c'.symbol := by rw [hop, Colour.op_symbol]
    simp only [Ray.underlying, Term.rename, Term.subst_pair, Term.subst_symbol, hsym]
    exact congrArg _ hs

/-- The ports of a diagram, by vertex and then by position. -/
def ports (δ : Diagram Φ A) : List (Port δ.vertexCount) :=
  (List.finRange δ.vertexCount).flatMap fun v =>
    (List.range (Φ (δ.star v)).length).map fun j => ⟨v, j⟩

/-- The free ports of a diagram, by vertex and then by position: the indices of its
actualisation (ES2022, Definition 2.23). -/
def freePorts (δ : Diagram Φ A) : List (Port δ.vertexCount) :=
  δ.ports.filter fun p => decide (δ.Free p)

/-- The actualisation of a diagram with the substitution `ψ` (ES2022, Definition 2.23): the
star of the rays at its free ports, each renamed by its vertex, with `ψ` applied. With a
principal solution `ψ` of the problem this is the actualisation `⇓δ`. -/
def actualisationWith (δ : Diagram Φ A) (ψ : Nat → Term Symbol) : Star Symbol :=
  δ.freePorts.filterMap fun p => (δ.ray p).map fun r => (r.rename (slot p.vertex)).subst ψ

/-- The principal solution of the underlying problem, if it has a solution, computed by the
certified unifier. ES2022 computes it with the Martelli-Montanari algorithm (Definition
2.23); principal solutions are unique up to renaming (Appendix A, Theorem A.6). -/
def solution [DecidableEq Symbol] (δ : Diagram Φ A) : Option (Nat → Term Symbol) :=
  match TotalExecutableUnifier.solve δ.problem with
  | .solved μ _ => some μ
  | .impossible _ => none

theorem solution_principal [DecidableEq Symbol] {δ : Diagram Φ A} {μ : Nat → Term Symbol}
    (h : δ.solution = some μ) : FiniteUnification.Principal δ.problem μ := by
  unfold solution at h
  split at h
  · rename_i ν d _
    cases h
    exact d.principal
  · cases h

theorem correct_iff_solution [DecidableEq Symbol] {δ : Diagram Φ A} :
    δ.Correct ↔ ∃ μ, δ.solution = some μ := by
  constructor
  · rintro ⟨θ, hθ⟩
    unfold solution
    split
    · exact ⟨_, rfl⟩
    · rename_i r _
      exact absurd hθ (r θ)
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, (solution_principal hμ).1⟩

/-- The actualisation `⇓δ` of a diagram (ES2022, Definition 2.23), with the certified
unifier's principal solution. For a diagram that is not correct it is a placeholder, with the
identity substitution. -/
def actualisation [DecidableEq Symbol] (δ : Diagram Φ A) : Star Symbol :=
  δ.actualisationWith (δ.solution.getD Term.var)

end Diagram

/-! ## Execution -/

/-- Isomorphism of correct saturated diagrams. -/
instance Diagram.correctSaturatedSetoid {ι : Type v} (Φ : ι → Star Symbol)
    (A : Colour Symbol → Prop) : Setoid {δ : Diagram Φ A // δ.Correct ∧ δ.Saturated} where
  r δ δ' := Diagram.Isomorphic δ.1 δ'.1
  iseqv := ⟨fun δ => Diagram.Isomorphic.refl δ.1, Diagram.Isomorphic.symm,
    Diagram.Isomorphic.trans⟩

/-- ES2022's execution `Ex_A(Φ)` (Definition 2.27), as classes: the correct saturated diagrams
on `A` over `Φ` (`CSatDiags_A(Φ)`, Notation 2.26) up to isomorphism. Each class has the
actualisation of a representative (`Execution.actualisation`). -/
def Execution {ι : Type v} (Φ : ι → Star Symbol) (A : Colour Symbol → Prop) : Type v :=
  Quotient (Diagram.correctSaturatedSetoid Φ A)

namespace Execution

variable {ι : Type v} (Φ : ι → Star Symbol) (A : Colour Symbol → Prop)

/-- The class of a correct saturated diagram. -/
def mk (δ : Diagram Φ A) (h : δ.Correct ∧ δ.Saturated) : Execution Φ A :=
  Quotient.mk _ ⟨δ, h⟩

/-- The correct saturated diagram the execution fixes as the representative of a class. -/
noncomputable def out (κ : Execution Φ A) : {δ : Diagram Φ A // δ.Correct ∧ δ.Saturated} :=
  Classical.choose (Quotient.exists_rep κ)

theorem mk_out (κ : Execution Φ A) : Quotient.mk _ (out Φ A κ) = κ :=
  Classical.choose_spec (Quotient.exists_rep κ)

/-- The representative of a class. -/
noncomputable def representative (κ : Execution Φ A) : Diagram Φ A :=
  (out Φ A κ).1

theorem representative_correctSaturated (κ : Execution Φ A) :
    (representative Φ A κ).Correct ∧ (representative Φ A κ).Saturated :=
  (out Φ A κ).2

/-- A correct saturated diagram is isomorphic to the representative of its class. -/
theorem isomorphic_representative (δ : Diagram Φ A) (h : δ.Correct ∧ δ.Saturated) :
    Diagram.Isomorphic δ (representative Φ A (mk Φ A δ h)) :=
  Diagram.Isomorphic.symm (Quotient.exact (mk_out Φ A (mk Φ A δ h)))

/-- The actualisation of a class: the actualisation of its representative, a star of
`Ex_A(Φ)` (ES2022, Definition 2.27; the paper's Definition 2.11 (def:execution), item 1). -/
noncomputable def actualisation [DecidableEq Symbol] (κ : Execution Φ A) : Star Symbol :=
  (representative Φ A κ).actualisation

end Execution

end ES2022

end TranscendentalSyntax
