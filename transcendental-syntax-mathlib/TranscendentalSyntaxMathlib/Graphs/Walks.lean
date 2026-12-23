import TranscendentalSyntaxMathlib.Graphs.Multigraphs

/-!
# Walks, paths and cycles, and their cusps

Walks in a multigraph, as lists of darts, and the cusps of a colouring of its edges. This module
prepares a proof of the cherry lemma (`CherryLemma` in `CherryGraphs`), and so of Fleury and
Retoré's theorem (`IsMixNet.proofLinking` in `MixNets`), which Paper III (Logic) at main 1bc4e5e9
cites in Section 5, the paragraph "Formulas and proofs" (before Section 5.1), and uses for the
clause of Lemma 5.3 (LOG-048) on mix nets. The paper states nothing proved here. The notions
follow R. Di Guardia, O. Laurent, L. Tortora de Falco and L. Vaux Auclair, "Yeo's theorem for
locally colored graphs: the path to sequentialization in linear logic" (arXiv:2603.03262, 2026),
Section 2, for a colouring of the edges.

* **Darts and walks** (`Multigraph.source`, `Multigraph.target`, `Multigraph.opposite`,
  `Multigraph.IsWalk`, `Multigraph.visits`, `Multigraph.isWalk_append`,
  `Multigraph.IsWalk.joined`, `Multigraph.Joined.exists_isWalk`): a dart is an edge with a
  direction, and a walk is a list of darts, each starting where the one before it ends. Two
  vertices are joined exactly when a walk goes from one to the other. Walks map along a map of the
  edges that keeps their ends (`Multigraph.IsWalk.map`), and join their ends in any multigraph
  that joins the ends of each dart (`Multigraph.IsWalk.joined_of_joins`).
* **Paths and cycles** (`Multigraph.IsPath`, `Multigraph.IsCycle`, `Multigraph.IsPath.prefix`,
  `Multigraph.IsPath.suffix`, `Multigraph.IsCycle.isPath_prefix`,
  `Multigraph.IsCycle.isPath_suffix`): a path visits distinct vertices along distinct edges; a
  cycle comes back to its base, with distinct edges and distinct vertices after the base. In a
  cycle one dart ends at each vertex and one starts there (`Multigraph.IsCycle.eq_of_target_eq`,
  `Multigraph.IsCycle.eq_of_source_eq`).
* **Cutting out loops** (`Multigraph.IsWalk.exists_isPath`): a walk contains a path with the same
  ends, made of its darts.
* **Concatenation** (`Multigraph.IsPath.append`, `Multigraph.IsPath.append_isCycle`; DGLV Lemmas
  2.1 and 2.2): two paths that meet only where the first ends and the second starts make a path. A
  path from `x` to `j` and a path from `j` back to `x` make a cycle when they meet only at `x` and
  `j` and share no edge; without the condition on edges, a dart followed by its opposite dart would
  be a counterexample.
* **Reversal** (`Multigraph.reverseDarts`, `Multigraph.IsWalk.reverse`, `Multigraph.IsPath.reverse`,
  `Multigraph.IsCycle.reverse`, `Multigraph.cusps_reverseDarts`,
  `Multigraph.baseCusp_reverseDarts`): the opposite darts in the opposite order make a walk back,
  keep paths, keep a cycle with its base, and keep the cusps.
* **Cusps** (`Multigraph.cusps`, `Multigraph.BaseCusp`, `Multigraph.cusps_append_cons`,
  `Multigraph.cusps_add_le_append`, `Multigraph.exists_first_cusp`): for a colouring `c` of the
  edges, a cusp of a list of darts is a place where two consecutive darts have edges of one
  colour; a closed walk also has a cusp at its base when its last and its first dart do.
* **The first visit to a set** (`Multigraph.IsWalk.exists_cut`): a walk that ends in a set of
  vertices has a first dart that ends there.

Package declarations used: `Multigraph`, `Multigraph.Joins`, `Multigraph.Joined` (from
`Multigraphs`). No core declarations are used.
-/

namespace TranscendentalSyntax.Graphs

universe u v w

namespace Multigraph

variable {V : Type u} {E : Type v} {Q : Type w}

/-! ## Darts -/

section Darts

variable (G : Multigraph V E)

/-- **The ends of a dart.** A dart `(e, b)` is the edge `e` with a direction: from the first end
of `e` to the second if `b` is `true`, and back if `b` is `false`. -/
def dartEnds : E × Bool → V × V
  | (e, true) => G.ends e
  | (e, false) => (G.ends e).swap

/-- **The start of a dart.** -/
def source (d : E × Bool) : V := (G.dartEnds d).1

/-- **The end of a dart.** -/
def target (d : E × Bool) : V := (G.dartEnds d).2

end Darts

/-- **The opposite dart**: the same edge, the other way. -/
def opposite (d : E × Bool) : E × Bool := (d.1, !d.2)

/-- **The reverse of a list of darts**: the opposite darts, in the opposite order. -/
def reverseDarts (l : List (E × Bool)) : List (E × Bool) := (l.map opposite).reverse

variable {G : Multigraph V E}

@[simp] theorem opposite_fst (d : E × Bool) : (opposite d).1 = d.1 := rfl

@[simp] theorem opposite_opposite (d : E × Bool) : opposite (opposite d) = d := by
  simp [opposite]

@[simp] theorem source_opposite (d : E × Bool) : G.source (opposite d) = G.target d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

@[simp] theorem target_opposite (d : E × Bool) : G.target (opposite d) = G.source d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

/-- **Two darts of one edge** have the same ends, in the same order or in the opposite one. -/
theorem ends_of_fst_eq {d d' : E × Bool} (h : d.1 = d'.1) :
    (G.source d = G.source d' ∧ G.target d = G.target d') ∨
      (G.source d = G.target d' ∧ G.target d = G.source d') := by
  obtain ⟨e, b⟩ := d
  obtain ⟨e', b'⟩ := d'
  obtain rfl : e = e' := h
  cases b <;> cases b' <;> simp [source, target, dartEnds]

/-- A dart of an edge of `G` joins its start to its end. -/
theorem joins_source_target {d : E × Bool} (hd : d.1 ∈ G.edges) :
    G.Joins (G.source d) (G.target d) := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact ⟨e, hd, Or.inr rfl⟩
  · exact ⟨e, hd, Or.inl rfl⟩

/-- An edge that joins `a` to `b` has a dart from `a` to `b`. -/
theorem Joins.exists_dart {a b : V} (h : G.Joins a b) :
    ∃ d : E × Bool, d.1 ∈ G.edges ∧ G.source d = a ∧ G.target d = b := by
  obtain ⟨e, he, h | h⟩ := h
  · exact ⟨(e, true), he, by simp [source, dartEnds, h], by simp [target, dartEnds, h]⟩
  · exact ⟨(e, false), he, by simp [source, dartEnds, h], by simp [target, dartEnds, h]⟩

/-! ## Walks, paths and cycles -/

section Walks

variable (G)

/-- **A walk from `x` to `y`**: darts of edges of `G`, the first one starting at `x` and each other
one where the one before it ends; the last one ends at `y`. -/
def IsWalk : V → List (E × Bool) → V → Prop
  | x, [], y => x = y
  | x, d :: l, y => d.1 ∈ G.edges ∧ G.source d = x ∧ IsWalk (G.target d) l y

/-- **The vertices of a walk** from `x` along the darts `l`: `x`, then the end of each dart. -/
def visits (x : V) (l : List (E × Bool)) : List V := x :: l.map G.target

/-- **A path from `x` to `y`**: a walk whose vertices are distinct and whose edges are distinct. -/
def IsPath (x : V) (l : List (E × Bool)) (y : V) : Prop :=
  G.IsWalk x l y ∧ (G.visits x l).Nodup ∧ (l.map Prod.fst).Nodup

/-- **A cycle with base `x`**: a walk with at least one dart, from `x` back to `x`, whose edges are
distinct and whose vertices after the base are distinct. -/
def IsCycle (x : V) (l : List (E × Bool)) : Prop :=
  G.IsWalk x l x ∧ l ≠ [] ∧ (l.map G.target).Nodup ∧ (l.map Prod.fst).Nodup

end Walks

@[simp] theorem isWalk_nil {x y : V} : G.IsWalk x [] y ↔ x = y := Iff.rfl

@[simp] theorem isWalk_cons {x y : V} {d : E × Bool} {l : List (E × Bool)} :
    G.IsWalk x (d :: l) y ↔ d.1 ∈ G.edges ∧ G.source d = x ∧ G.IsWalk (G.target d) l y :=
  Iff.rfl

/-- **Walks split and compose** at any dart. -/
theorem isWalk_append {x z : V} {l₁ l₂ : List (E × Bool)} :
    G.IsWalk x (l₁ ++ l₂) z ↔ ∃ y, G.IsWalk x l₁ y ∧ G.IsWalk y l₂ z := by
  induction l₁ generalizing x with
  | nil => simp
  | cons d l₁ ih =>
    simp only [List.cons_append, isWalk_cons, ih]
    exact ⟨fun ⟨hd, hs, y, h₁, h₂⟩ => ⟨y, ⟨hd, hs, h₁⟩, h₂⟩,
      fun ⟨y, ⟨hd, hs, h₁⟩, h₂⟩ => ⟨hd, hs, y, h₁, h₂⟩⟩

theorem isWalk_singleton {x y : V} {d : E × Bool} :
    G.IsWalk x [d] y ↔ d.1 ∈ G.edges ∧ G.source d = x ∧ G.target d = y := by
  simp

theorem isWalk_append_singleton {x y : V} {l : List (E × Bool)} {d : E × Bool} :
    G.IsWalk x (l ++ [d]) y ↔ G.IsWalk x l (G.source d) ∧ d.1 ∈ G.edges ∧ G.target d = y := by
  rw [isWalk_append]
  constructor
  · rintro ⟨z, h₁, h₂⟩
    obtain ⟨hd, rfl, ht⟩ := isWalk_singleton.1 h₂
    exact ⟨h₁, hd, ht⟩
  · rintro ⟨h₁, hd, ht⟩
    exact ⟨_, h₁, isWalk_singleton.2 ⟨hd, rfl, ht⟩⟩

/-- A walk from `x` along given darts has one end. -/
theorem IsWalk.eq_of_isWalk {x y y' : V} {l : List (E × Bool)} (h : G.IsWalk x l y)
    (h' : G.IsWalk x l y') : y = y' := by
  induction l generalizing x with
  | nil => exact (show x = y from h).symm.trans h'
  | cons d l ih => exact ih h.2.2 h'.2.2

@[simp] theorem visits_nil (x : V) : G.visits x [] = [x] := rfl

@[simp] theorem visits_cons (x : V) (d : E × Bool) (l : List (E × Bool)) :
    G.visits x (d :: l) = x :: G.visits (G.target d) l := rfl

theorem visits_append (x : V) (l₁ l₂ : List (E × Bool)) :
    G.visits x (l₁ ++ l₂) = G.visits x l₁ ++ l₂.map G.target := by
  simp [visits]

/-- The vertices of a walk are the starts of its darts, then its end. -/
theorem IsWalk.visits_eq {x y : V} {l : List (E × Bool)} (h : G.IsWalk x l y) :
    G.visits x l = l.map G.source ++ [y] := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = y := h
    rfl
  | cons d l ih =>
    obtain ⟨-, rfl, h⟩ := h
    rw [visits_cons, ih h, List.map_cons, List.cons_append]

theorem IsWalk.mem_visits {x y : V} {l : List (E × Bool)} (h : G.IsWalk x l y) :
    y ∈ G.visits x l := by
  rw [h.visits_eq]
  exact List.mem_append_right _ (List.mem_singleton_self y)

theorem IsWalk.source_mem_visits {x y : V} {l : List (E × Bool)} (h : G.IsWalk x l y)
    {d : E × Bool} (hd : d ∈ l) : G.source d ∈ G.visits x l := by
  rw [h.visits_eq]
  exact List.mem_append_left _ (List.mem_map_of_mem hd)

theorem target_mem_visits (x : V) {l : List (E × Bool)} {d : E × Bool} (hd : d ∈ l) :
    G.target d ∈ G.visits x l :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem hd)

/-- A walk with a dart ends at the end of one of its darts. -/
theorem IsWalk.mem_map_target {x y : V} {l : List (E × Bool)} (h : G.IsWalk x l y)
    (hl : l ≠ []) : y ∈ l.map G.target := by
  induction l generalizing x with
  | nil => exact absurd rfl hl
  | cons d l ih =>
    obtain ⟨-, -, h⟩ := h
    rcases l with _ | ⟨d', l⟩
    · obtain rfl : G.target d = y := h
      simp
    · exact List.mem_cons_of_mem _ (ih h (List.cons_ne_nil _ _))

/-- **A walk joins its ends.** -/
theorem IsWalk.joined {x y : V} {l : List (E × Bool)} (h : G.IsWalk x l y) : G.Joined x y := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = y := h
    exact .refl
  | cons d l ih =>
    obtain ⟨hd, rfl, h⟩ := h
    exact .head (joins_source_target hd) (ih h)

theorem IsWalk.fst_mem {x y : V} {l : List (E × Bool)} (h : G.IsWalk x l y) {d : E × Bool}
    (hd : d ∈ l) : d.1 ∈ G.edges := by
  induction l generalizing x with
  | nil => simp at hd
  | cons d' l ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h.1
    · exact ih h.2.2 hd

/-- **A walk joins its ends in another multigraph** whose paths join the ends of each of its
darts. -/
theorem IsWalk.joined_of_joins {E' : Type*} {H : Multigraph V E'} {x y : V}
    {l : List (E × Bool)} (h : G.IsWalk x l y)
    (hH : ∀ d ∈ l, H.Joined (G.source d) (G.target d)) : H.Joined x y := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = y := h
    exact .refl
  | cons d l ih =>
    obtain ⟨-, rfl, h⟩ := h
    exact (hH d (List.mem_cons_self ..)).trans
      (ih h fun d' hd' => hH d' (List.mem_cons_of_mem _ hd'))

/-- **Walks along a map of the edges**: if `φ` sends each edge of `G` to an edge of `H` with the
same ends, walks of `G` map to walks of `H`, through the same vertices. -/
theorem IsWalk.map {E' : Type*} {H : Multigraph V E'} (φ : E → E')
    (hφ : ∀ e ∈ G.edges, φ e ∈ H.edges ∧ H.ends (φ e) = G.ends e) {x y : V}
    {l : List (E × Bool)} (h : G.IsWalk x l y) :
    H.IsWalk x (l.map fun d => (φ d.1, d.2)) y ∧
      (l.map fun d => (φ d.1, d.2)).map H.target = l.map G.target := by
  have hst : ∀ d : E × Bool, d.1 ∈ G.edges →
      H.source (φ d.1, d.2) = G.source d ∧ H.target (φ d.1, d.2) = G.target d := by
    rintro ⟨e, b⟩ he
    have := (hφ e he).2
    cases b <;> simp [source, target, dartEnds, this]
  induction l generalizing x with
  | nil => exact ⟨h, rfl⟩
  | cons d l ih =>
    obtain ⟨hd, rfl, h⟩ := h
    obtain ⟨h₁, h₂⟩ := ih h
    refine ⟨⟨(hφ d.1 hd).1, (hst d hd).1, ?_⟩, ?_⟩
    · rw [(hst d hd).2]
      exact h₁
    · simp only [List.map_cons, (hst d hd).2]
      rw [← h₂]

/-- **Joined vertices are joined by a walk.** -/
theorem Joined.exists_isWalk {x y : V} (h : G.Joined x y) : ∃ l, G.IsWalk x l y := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hbc ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨d, hd, hs, ht⟩ := hbc.exists_dart
    exact ⟨l ++ [d], isWalk_append_singleton.2 ⟨hs ▸ hl, hd, ht⟩⟩

theorem isPath_nil (x : V) : G.IsPath x [] x := ⟨rfl, by simp, by simp⟩

/-- The part of a path before a vertex is a path. -/
theorem IsPath.prefix {x y z : V} {s t : List (E × Bool)} (h : G.IsPath x (s ++ t) y)
    (hs : G.IsWalk x s z) : G.IsPath x s z := by
  obtain ⟨-, hv, he⟩ := h
  refine ⟨hs, ?_, ?_⟩
  · rw [visits_append] at hv
    exact hv.of_append_left
  · rw [List.map_append] at he
    exact he.of_append_left

/-- The part of a path after a vertex is a path. -/
theorem IsPath.suffix {x y z : V} {s t : List (E × Bool)} (h : G.IsPath x (s ++ t) y)
    (hs : G.IsWalk x s z) : G.IsPath z t y := by
  obtain ⟨hw, hv, he⟩ := h
  obtain ⟨z', h₁, h₂⟩ := isWalk_append.1 hw
  obtain rfl := hs.eq_of_isWalk h₁
  refine ⟨h₂, ?_, ?_⟩
  · rw [visits_append, hs.visits_eq, List.append_assoc] at hv
    exact hv.of_append_right
  · rw [List.map_append] at he
    exact he.of_append_right

/-- **A path with a dart joins two different vertices.** -/
theorem IsPath.ne {x y : V} {l : List (E × Bool)} (h : G.IsPath x l y) (hl : l ≠ []) :
    x ≠ y := by
  rintro rfl
  exact (List.nodup_cons.1 h.2.1).1 (h.1.mem_map_target hl)

/-- **Cutting out loops**: a walk contains a path with the same ends, made of its darts. -/
theorem IsWalk.exists_isPath {x y : V} {l : List (E × Bool)} (h : G.IsWalk x l y) :
    ∃ l', G.IsPath x l' y ∧ l' ⊆ l := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = y := h
    exact ⟨[], isPath_nil x, List.nil_subset _⟩
  | cons d l ih =>
    obtain ⟨hd, rfl, h⟩ := h
    obtain ⟨l', hl', hsub⟩ := ih h
    by_cases hx : G.source d ∈ G.visits (G.target d) l'
    · -- the start of `d` is visited again: keep the part of `l'` after that visit
      rcases List.mem_cons.1 hx with hx | hx
      · exact ⟨l', hx ▸ hl', hsub.trans (List.subset_cons_self _ _)⟩
      · obtain ⟨e, he, hex⟩ := List.mem_map.1 hx
        obtain ⟨s, t, rfl⟩ := List.append_of_mem he
        have hw : G.IsWalk (G.target d) (s ++ [e]) (G.target e) := by
          obtain ⟨z, h₁, h₂⟩ := isWalk_append.1 hl'.1
          obtain ⟨he', hz, -⟩ := isWalk_cons.1 h₂
          exact isWalk_append_singleton.2 ⟨hz ▸ h₁, he', rfl⟩
        have h' : G.IsPath (G.target d) ((s ++ [e]) ++ t) y := by simpa using hl'
        refine ⟨t, hex ▸ h'.suffix hw, fun a ha => List.mem_cons_of_mem _ (hsub ?_)⟩
        exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
    · refine ⟨d :: l', ⟨⟨hd, rfl, hl'.1⟩, ?_, ?_⟩, List.cons_subset_cons _ hsub⟩
      · rw [visits_cons]
        exact List.nodup_cons.2 ⟨hx, hl'.2.1⟩
      · rw [List.map_cons]
        refine List.nodup_cons.2 ⟨fun hm => hx ?_, hl'.2.2⟩
        obtain ⟨d', hd', hdd'⟩ := List.mem_map.1 hm
        rcases ends_of_fst_eq (G := G) hdd' with ⟨h₁, -⟩ | ⟨-, h₂⟩
        · rw [← h₁]
          exact hl'.1.source_mem_visits hd'
        · rw [← h₂]
          exact target_mem_visits _ hd'

/-- **Concatenation of paths** (DGLV Lemma 2.1): a path from `x` to `j`, then a path from `j` to
`y` that visits no vertex of the first one after `j`, make a path from `x` to `y`. -/
theorem IsPath.append {x j y : V} {p q : List (E × Bool)} (hp : G.IsPath x p j)
    (hq : G.IsPath j q y) (hpq : ∀ v ∈ q.map G.target, v ∉ G.visits x p) :
    G.IsPath x (p ++ q) y := by
  refine ⟨isWalk_append.2 ⟨j, hp.1, hq.1⟩, ?_, ?_⟩
  · rw [visits_append, List.nodup_append]
    exact ⟨hp.2.1, (List.nodup_cons.1 hq.2.1).2, fun a ha b hb hab => hpq b hb (hab ▸ ha)⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hp.2.2, hq.2.2, ?_⟩
    rintro _ ha _ hb rfl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
    obtain ⟨d', hd', hdd'⟩ := List.mem_map.1 hb
    refine hpq (G.target d') (List.mem_map_of_mem hd') ?_
    rcases ends_of_fst_eq (G := G) hdd' with ⟨-, h₂⟩ | ⟨-, h₂⟩
    · rw [h₂]
      exact target_mem_visits x hd
    · rw [h₂]
      exact hp.1.source_mem_visits hd

/-- **Two paths make a cycle** (DGLV Lemma 2.2): a path from `x` to `j` with a dart, and a path
from `j` back to `x`, that meet only at `x` and `j` and share no edge, make a cycle with base
`x`. -/
theorem IsPath.append_isCycle {x j : V} {p q : List (E × Bool)} (hp : G.IsPath x p j)
    (hq : G.IsPath j q x) (hpn : p ≠ [])
    (hpq : ∀ v ∈ q.map G.target, v ≠ x → v ∉ p.map G.target)
    (hedge : ∀ d ∈ p, ∀ d' ∈ q, d.1 ≠ d'.1) : G.IsCycle x (p ++ q) := by
  refine ⟨isWalk_append.2 ⟨j, hp.1, hq.1⟩, by simp [hpn], ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨(List.nodup_cons.1 hp.2.1).2, (List.nodup_cons.1 hq.2.1).2, ?_⟩
    rintro a ha _ hb rfl
    by_cases hax : a = x
    · exact (List.nodup_cons.1 hp.2.1).1 (hax ▸ ha)
    · exact hpq a hb hax ha
  · rw [List.map_append, List.nodup_append]
    refine ⟨hp.2.2, hq.2.2, ?_⟩
    rintro _ ha _ hb rfl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
    obtain ⟨d', hd', hdd'⟩ := List.mem_map.1 hb
    exact hedge d hd d' hd' hdd'.symm

/-- In a cycle, the starts of the darts are their ends, in another order. -/
theorem IsCycle.perm_source {x : V} {l : List (E × Bool)} (h : G.IsCycle x l) :
    (l.map G.source).Perm (l.map G.target) := by
  have h₁ : x :: l.map G.target = l.map G.source ++ [x] := h.1.visits_eq
  have h₂ : (x :: l.map G.target).Perm (x :: l.map G.source) := by
    rw [h₁]
    exact List.perm_append_singleton x _
  exact h₂.cons_inv.symm

theorem IsCycle.nodup_source {x : V} {l : List (E × Bool)} (h : G.IsCycle x l) :
    (l.map G.source).Nodup :=
  h.perm_source.nodup_iff.2 h.2.2.1

/-- **One dart of a cycle ends at each vertex.** -/
theorem IsCycle.eq_of_target_eq {x : V} {l : List (E × Bool)} (h : G.IsCycle x l)
    {d d' : E × Bool} (hd : d ∈ l) (hd' : d' ∈ l) (he : G.target d = G.target d') : d = d' :=
  List.inj_on_of_nodup_map h.2.2.1 hd hd' he

/-- **One dart of a cycle starts at each vertex.** -/
theorem IsCycle.eq_of_source_eq {x : V} {l : List (E × Bool)} (h : G.IsCycle x l)
    {d d' : E × Bool} (hd : d ∈ l) (hd' : d' ∈ l) (he : G.source d = G.source d') : d = d' :=
  List.inj_on_of_nodup_map h.nodup_source hd hd' he

/-- The part of a cycle from its base to a vertex before the end is a path. -/
theorem IsCycle.isPath_prefix {x u : V} {s t : List (E × Bool)} (h : G.IsCycle x (s ++ t))
    (ht : t ≠ []) (hs : G.IsWalk x s u) : G.IsPath x s u := by
  obtain ⟨hw, -, hv, he⟩ := h
  obtain ⟨z, h₁, h₂⟩ := isWalk_append.1 hw
  obtain rfl := hs.eq_of_isWalk h₁
  rw [List.map_append, List.nodup_append] at hv
  rw [List.map_append] at he
  exact ⟨hs, List.nodup_cons.2 ⟨fun hx => hv.2.2 x hx x (h₂.mem_map_target ht) rfl, hv.1⟩,
    he.of_append_left⟩

/-- The part of a cycle from a vertex after the base back to the base is a path. -/
theorem IsCycle.isPath_suffix {x u : V} {s t : List (E × Bool)} (h : G.IsCycle x (s ++ t))
    (hs0 : s ≠ []) (hs : G.IsWalk x s u) : G.IsPath u t x := by
  obtain ⟨hw, -, hv, he⟩ := h
  obtain ⟨z, h₁, h₂⟩ := isWalk_append.1 hw
  obtain rfl := hs.eq_of_isWalk h₁
  rw [List.map_append, List.nodup_append] at hv
  rw [List.map_append] at he
  exact ⟨h₂, List.nodup_cons.2 ⟨fun hu => hv.2.2 u (hs.mem_map_target hs0) u hu rfl, hv.2.1⟩,
    he.of_append_right⟩

/-- **The first visit to a set**: a walk with a dart that ends in a set `S` has a first dart
ending in `S`. -/
theorem IsWalk.exists_cut {x y : V} {l : List (E × Bool)} (h : G.IsWalk x l y) (hl : l ≠ [])
    (S : V → Prop) (hy : S y) :
    ∃ s d t, l = s ++ d :: t ∧ S (G.target d) ∧ ∀ v ∈ s.map G.target, ¬ S v := by
  induction l generalizing x with
  | nil => exact absurd rfl hl
  | cons d l ih =>
    obtain ⟨-, -, h⟩ := h
    by_cases hd : S (G.target d)
    · exact ⟨[], d, l, rfl, hd, by simp⟩
    · rcases l with _ | ⟨d', l⟩
      · exact absurd ((show G.target d = y from h) ▸ hy) hd
      · obtain ⟨s, e, t, hst, he, hs⟩ := ih h (List.cons_ne_nil _ _)
        refine ⟨d :: s, e, t, by rw [hst]; rfl, he, ?_⟩
        simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
        exact ⟨hd, hs⟩

/-! ## Reversal -/

@[simp] theorem reverseDarts_nil : reverseDarts ([] : List (E × Bool)) = [] := rfl

@[simp] theorem reverseDarts_cons (d : E × Bool) (l : List (E × Bool)) :
    reverseDarts (d :: l) = reverseDarts l ++ [opposite d] := by
  simp [reverseDarts]

@[simp] theorem reverseDarts_append (l₁ l₂ : List (E × Bool)) :
    reverseDarts (l₁ ++ l₂) = reverseDarts l₂ ++ reverseDarts l₁ := by
  simp [reverseDarts]

@[simp] theorem reverseDarts_eq_nil_iff {l : List (E × Bool)} : reverseDarts l = [] ↔ l = [] := by
  simp [reverseDarts]

@[simp] theorem reverseDarts_reverseDarts (l : List (E × Bool)) :
    reverseDarts (reverseDarts l) = l := by
  simp [reverseDarts, List.map_reverse, Function.comp_def]

theorem mem_reverseDarts {d : E × Bool} {l : List (E × Bool)} :
    d ∈ reverseDarts l ↔ opposite d ∈ l := by
  simp only [reverseDarts, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨_, h, opposite_opposite d⟩

@[simp] theorem map_fst_reverseDarts (l : List (E × Bool)) :
    (reverseDarts l).map Prod.fst = (l.map Prod.fst).reverse := by
  simp [reverseDarts, List.map_reverse, Function.comp_def]

theorem map_target_reverseDarts (l : List (E × Bool)) :
    (reverseDarts l).map G.target = (l.map G.source).reverse := by
  simp [reverseDarts, List.map_reverse, Function.comp_def]

theorem head?_reverseDarts (l : List (E × Bool)) :
    (reverseDarts l).head? = l.getLast?.map opposite := by
  simp [reverseDarts, List.head?_reverse]

theorem getLast?_reverseDarts (l : List (E × Bool)) :
    (reverseDarts l).getLast? = l.head?.map opposite := by
  simp [reverseDarts, List.getLast?_reverse]

/-- **Walks reverse.** -/
theorem IsWalk.reverse {x y : V} {l : List (E × Bool)} (h : G.IsWalk x l y) :
    G.IsWalk y (reverseDarts l) x := by
  induction l generalizing x with
  | nil => exact (show x = y from h).symm
  | cons d l ih =>
    obtain ⟨hd, rfl, h⟩ := h
    rw [reverseDarts_cons]
    exact isWalk_append_singleton.2 ⟨by simpa using ih h, hd, by simp⟩

/-- **Paths reverse.** -/
theorem IsPath.reverse {x y : V} {l : List (E × Bool)} (h : G.IsPath x l y) :
    G.IsPath y (reverseDarts l) x := by
  refine ⟨h.1.reverse, ?_, ?_⟩
  · have : G.visits y (reverseDarts l) = (G.visits x l).reverse := by
      rw [h.1.visits_eq, visits, map_target_reverseDarts]
      simp
    rw [this, List.nodup_reverse]
    exact h.2.1
  · rw [map_fst_reverseDarts, List.nodup_reverse]
    exact h.2.2

/-- **Cycles reverse**, keeping their base. -/
theorem IsCycle.reverse {x : V} {l : List (E × Bool)} (h : G.IsCycle x l) :
    G.IsCycle x (reverseDarts l) := by
  refine ⟨h.1.reverse, by simpa using h.2.1, ?_, ?_⟩
  · rw [map_target_reverseDarts, List.nodup_reverse]
    exact h.nodup_source
  · rw [map_fst_reverseDarts, List.nodup_reverse]
    exact h.2.2.2

/-! ## Cusps -/

section Cusps

variable (c : E → Q)

/-- **A cusp at the base** of a closed walk: its first dart and its last dart have edges of the
same colour. -/
def BaseCusp (l : List (E × Bool)) : Prop :=
  ∃ d ∈ l.head?, ∃ d' ∈ l.getLast?, c d.1 = c d'.1

theorem baseCusp_iff {l : List (E × Bool)} {a b : E × Bool} (ha : l.head? = some a)
    (hb : l.getLast? = some b) : BaseCusp c l ↔ c a.1 = c b.1 := by
  simp [BaseCusp, ha, hb]

/-- **Reversal keeps a cusp at the base.** -/
theorem baseCusp_reverseDarts {l : List (E × Bool)} :
    BaseCusp c (reverseDarts l) ↔ BaseCusp c l := by
  simp only [BaseCusp, head?_reverseDarts, getLast?_reverseDarts, Option.mem_def,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩
    exact ⟨b, hb, a, ha, h.symm⟩
  · rintro ⟨b, hb, a, ha, h⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h.symm⟩

variable [DecidableEq Q]

/-- **The cusps of a list of darts**, for a colouring `c` of the edges: the places where two
consecutive darts have edges of the same colour. -/
def cusps : List (E × Bool) → ℕ
  | d :: d' :: l => (if c d.1 = c d'.1 then 1 else 0) + cusps (d' :: l)
  | _ => 0

@[simp] theorem cusps_nil : cusps c [] = 0 := rfl

@[simp] theorem cusps_singleton (d : E × Bool) : cusps c [d] = 0 := rfl

@[simp] theorem cusps_cons_cons (d d' : E × Bool) (l : List (E × Bool)) :
    cusps c (d :: d' :: l) = (if c d.1 = c d'.1 then 1 else 0) + cusps c (d' :: l) := rfl

/-- **Cusps add up** around a shared dart. -/
theorem cusps_append_cons (s : List (E × Bool)) (d : E × Bool) (t : List (E × Bool)) :
    cusps c (s ++ d :: t) = cusps c (s ++ [d]) + cusps c (d :: t) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rcases s with _ | ⟨b, s⟩
    · simp
    · simp only [List.cons_append, cusps_cons_cons] at ih ⊢
      rw [ih, Nat.add_assoc]

theorem cusps_append_cons_cons (s : List (E × Bool)) (d d' : E × Bool) (t : List (E × Bool)) :
    cusps c (s ++ d :: d' :: t) =
      cusps c (s ++ [d]) + (if c d.1 = c d'.1 then 1 else 0) + cusps c (d' :: t) := by
  rw [cusps_append_cons, cusps_cons_cons, Nat.add_assoc]

theorem cusps_le_append_singleton (s : List (E × Bool)) (d : E × Bool) :
    cusps c s ≤ cusps c (s ++ [d]) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rcases s with _ | ⟨b, s⟩
    · simp
    · simp only [List.cons_append, cusps_cons_cons] at ih ⊢
      exact Nat.add_le_add_left ih _

/-- The cusps of two lists are cusps of their concatenation. -/
theorem cusps_add_le_append (s t : List (E × Bool)) :
    cusps c s + cusps c t ≤ cusps c (s ++ t) := by
  rcases t with _ | ⟨d, t⟩
  · simp
  · rw [cusps_append_cons]
    exact Nat.add_le_add_right (cusps_le_append_singleton c s d) _

theorem cusps_reverse (l : List (E × Bool)) : cusps c l.reverse = cusps c l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rcases l with _ | ⟨d', l⟩
    · rfl
    · have key : (if c d'.1 = c d.1 then 1 else 0) = (if c d.1 = c d'.1 then 1 else 0) := by
        by_cases h : c d.1 = c d'.1
        · simp [h]
        · simp [h, Ne.symm h]
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        cusps_append_cons_cons, ← List.reverse_cons, ih, cusps_cons_cons, key, cusps_singleton,
        Nat.add_zero, Nat.add_comm]

theorem cusps_map_opposite (l : List (E × Bool)) : cusps c (l.map opposite) = cusps c l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rcases l with _ | ⟨d', l⟩
    · rfl
    · simp only [List.map_cons, cusps_cons_cons, opposite_fst] at ih ⊢
      rw [ih]
      rfl

/-- **Reversal keeps the cusps.** -/
theorem cusps_reverseDarts (l : List (E × Bool)) : cusps c (reverseDarts l) = cusps c l := by
  rw [reverseDarts, cusps_reverse, cusps_map_opposite]

/-- **The first cusp** of a list of darts with a cusp. -/
theorem exists_first_cusp {l : List (E × Bool)} (h : 0 < cusps c l) :
    ∃ s d d' t, l = s ++ d :: d' :: t ∧ c d.1 = c d'.1 ∧ cusps c (s ++ [d]) = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · simp at h
    · by_cases hab : c a.1 = c b.1
      · exact ⟨[], a, b, l, rfl, hab, rfl⟩
      · simp only [cusps_cons_cons, hab, ↓reduceIte, Nat.zero_add] at h
        obtain ⟨s, d, d', t, hl, hdd, hs⟩ := ih h
        refine ⟨a :: s, d, d', t, by rw [hl]; rfl, hdd, ?_⟩
        rcases s with _ | ⟨e, s⟩
        · obtain ⟨rfl, -⟩ := List.cons.inj hl
          simp [hab]
        · obtain ⟨rfl, -⟩ := List.cons.inj hl
          simp only [List.cons_append, cusps_cons_cons, hab, ↓reduceIte, Nat.zero_add] at hs ⊢
          exact hs

end Cusps

end Multigraph

end TranscendentalSyntax.Graphs
