import TranscendentalSyntaxMathlib.Lists.Classical.DeterminantFormula
import TranscendentalSyntaxMathlib.Lists.Classical.GradedGraphs

/-!
# Encodings of graded graphs

Paper II (Algebra) at main 2edd31c72, Section 7.3: Definition 7.12 (*Encoding*, ALG-104) and
Lemma 7.13 (ALG-105), for a family of graded graphs (`GradedGraph`, Definition 7.11) indexed by
any type `D`, where the paper takes a finite set; the graph `G d` has its own type of edges `E d`,
so distinct graphs have disjoint sets of edges. Lemma 7.13 holds over any commutative ring `k`;
the configurations of the edges and the encodings need a field, as `edge` does.
- The family is without triple vertices (`GradedGraph.NoTripleVertices`) when no vertex lies in
  three of its graphs. The sides of a vertex (`GradedGraph.IsSide`) are the graphs `some d` that
  contain it, and the outside `none` when only one graph does; the side `G^v` of `v` other than
  the graph `d` (`GradedGraph.otherSide`) is a side of `v` (`GradedGraph.isSide_otherSide`) and
  never the graph itself (`GradedGraph.otherSide_ne`).
- An encoding (`GradedGraph.Encoding`) gives each vertex `v` and ordered pair `(a, b)` of distinct
  sides of `v` a symbol `v_{ab}`, distinct triples receiving distinct symbols. The paper speaks of
  the ordered pairs of sides of `v`, one symbol for each direction of passage; asking distinct
  symbols only for pairs of distinct sides is weaker, so every encoding of the paper is one here.
  An edge `e` of the graph `d` from `v` to `v'` has the tail symbol `v_{G^v G}` and the head
  symbol `v'_{G G^{v'}}`
  (`GradedGraph.Encoding.tailSym`, `GradedGraph.Encoding.headSym`) and the configuration
  `⟨e⟩ = [v_{G^v G}⁻, v'_{G G^{v'}}⁺]` (`GradedGraph.Encoding.edgeConf`), every argument being a
  fixed ground term `t` in place of `nil`. The encoding of a graph is `enc G = ∑_e ω_G(e) ⟨e⟩`
  (`GradedGraph.Encoding.encode`), in each degree the sum over the finitely many edges of order at
  most `n` (`GradedGraph.Encoding.coeff_encode`), and the cut `A_{GH}` of two graphs
  (`GradedGraph.Encoding.cut`) holds the symbols `v_{GH}` and `v_{HG}` of their shared vertices.
- For `G ≠ H`, the family `𝔇_{GH} = (𝔇 \ {G, H}) ∪ {G ⋈ H}` (`GradedGraph.execFamily`, indexed
  by `GradedGraph.ExecIndex`) is again without triple vertices
  (`GradedGraph.noTripleVertices_execFamily`), and it inherits the encoding
  (`GradedGraph.Encoding.inherit`): at a vertex `v` of `G ⋈ H`, the graph `G ⋈ H` takes the place,
  in the symbols of `v`, of the graph `h(v)` among `G` and `H` that contains `v`
  (`GradedGraph.execHome`).

Lemma 7.13, for a family without triple vertices:
1. the head symbol of `⟨e⟩` is the tail symbol of `⟨e'⟩` exactly when `e` ends where `e'` starts
   and the two edges lie in distinct graphs (`GradedGraph.Encoding.headSym_eq_tailSym_iff`); the
   common symbol is then in the cut of `G ≠ H` exactly when the two graphs are `G` and `H`
   (`GradedGraph.Encoding.mem_cut_iff_of_headSym_eq_tailSym`);
2. for an edge of `G` or `H`, its tail symbol is in their cut exactly when it starts at a vertex
   that they share, and its head symbol exactly when it ends at one
   (`GradedGraph.Encoding.tailSym_mem_cut_iff`, `GradedGraph.Encoding.headSym_mem_cut_iff`);
3. the tail and head symbols of `⟨e⟩` differ (`GradedGraph.Encoding.tailSym_ne_headSym`), so its
   two literals never form a pair, which joins literals with the same symbol.

So a pair on the cut of `G ≠ H`, read on symbols, joins the head of an edge of one of the two
graphs to the tail of an edge of the other, at a vertex that they share
(`GradedGraph.Encoding.pair_mem_cut`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/Classical/`:
`GradedGraph`, `GradedGraph.vertices`, `GradedGraph.src_mem`, `GradedGraph.tgt_mem`,
`GradedGraph.finite_order_le`, `GradedGraph.ExecEdge` and `GradedGraph.graphExecution`
(`GradedGraphs.lean`), and `edge` (`DeterminantFormula.lean`); from
`TranscendentalSyntaxMathlib/Analysis/InteractionGraphs.lean`: `Words.WeightedGraph.src`,
`Words.WeightedGraph.tgt` and `Words.WeightedGraph.weight`; and from
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`: `ConfigurationAlgebra` (`Algebra.lean`)
and `GroundTerm` (`GroundConfigurations.lean`). No core declaration is used.
-/

namespace Contraction

open PowerSeries

universe u w

namespace GradedGraph

section Family

variable {k V D : Type*} [CommRing k] {E : D → Type*} (G : (d : D) → GradedGraph k V (E d))

/-- A family of graded graphs is without triple vertices (Definition 7.12) when no vertex lies in
three of its graphs. -/
def NoTripleVertices : Prop :=
  ∀ (v : V) (d₁ d₂ d₃ : D), v ∈ (G d₁).vertices → v ∈ (G d₂).vertices →
    v ∈ (G d₃).vertices → d₁ = d₂ ∨ d₁ = d₃ ∨ d₂ = d₃

/-- The sides of a vertex `v` (Definition 7.12): the graphs `some d` that contain it, and the
outside `none` when only one graph contains it. -/
def IsSide (v : V) : Option D → Prop
  | some d => v ∈ (G d).vertices
  | none => ∃! d, v ∈ (G d).vertices

open Classical in
/-- The side `G^v` of a vertex `v` other than the graph `d` (Definition 7.12): a graph other than
`d` that contains `v`, the only one when there are no triple vertices, and the outside `none` when
there is none. -/
noncomputable def otherSide (v : V) (d : D) : Option D :=
  if h : ∃ d', d' ≠ d ∧ v ∈ (G d').vertices then some h.choose else none

/-- An encoding of the family (Definition 7.12): a symbol `v_{ab}`, read "at `v`, from `a` to
`b`", for each vertex `v` and ordered pair `(a, b)` of distinct sides of `v`, distinct triples
receiving distinct symbols. -/
structure Encoding (Symbol : Type u) where
  /-- The symbol `v_{ab}`. -/
  sym : V → Option D → Option D → Symbol
  /-- Distinct triples receive distinct symbols. -/
  injective : ∀ ⦃v w : V⦄ ⦃a b a' b' : Option D⦄, IsSide G v a → IsSide G v b → a ≠ b →
    IsSide G w a' → IsSide G w b' → a' ≠ b' → sym v a b = sym w a' b' →
      v = w ∧ a = a' ∧ b = b'

variable {G}

/-- A graph that contains `v` is a side of `v`. -/
theorem isSide_some {v : V} {d : D} (hv : v ∈ (G d).vertices) : IsSide G v (some d) :=
  hv

/-- The other side of a vertex is never the graph itself. -/
theorem otherSide_ne (v : V) (d : D) : otherSide G v d ≠ some d := by
  unfold otherSide
  split_ifs with h
  · exact fun h' => h.choose_spec.1 (Option.some_inj.1 h')
  · simp

/-- In a family without triple vertices, the other side of a vertex `v` of the graph `d` is the
graph `d'` exactly when `d' ≠ d` contains `v`. -/
theorem otherSide_eq_some_iff (hG : NoTripleVertices G) {v : V} {d : D}
    (hv : v ∈ (G d).vertices) {d' : D} :
    otherSide G v d = some d' ↔ d' ≠ d ∧ v ∈ (G d').vertices := by
  unfold otherSide
  split_ifs with h
  · rw [Option.some_inj]
    refine ⟨?_, fun ⟨hd', hvd'⟩ => ?_⟩
    · rintro rfl
      exact h.choose_spec
    · rcases hG v h.choose d' d h.choose_spec.2 hvd' hv with h1 | h1 | h1
      · exact h1
      · exact absurd h1 h.choose_spec.1
      · exact absurd h1 hd'
  · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd ⟨d', h'⟩ h⟩

/-- In a family without triple vertices, the other side of a vertex of the graph `d` is a side
of it. -/
theorem isSide_otherSide (hG : NoTripleVertices G) {v : V} {d : D} (hv : v ∈ (G d).vertices) :
    IsSide G v (otherSide G v d) := by
  rcases h : otherSide G v d with _ | d'
  · show ∃! d'', v ∈ (G d'').vertices
    refine ⟨d, hv, fun d' hd' => ?_⟩
    by_contra hne
    have h' := (otherSide_eq_some_iff hG hv).2 ⟨hne, hd'⟩
    rw [h] at h'
    exact absurd h' (by simp)
  · exact ((otherSide_eq_some_iff hG hv).1 h).2

end Family

section Inheritance

variable {k V D : Type*} [CommRing k] [DecidableEq V] {E : D → Type w}
  (G : (d : D) → GradedGraph k V (E d)) (d₀ d₁ : D)

/-- The index type of the family `𝔇_{GH}` (Definition 7.12), for `G = d₀` and `H = d₁`: `none`
for `G ⋈ H`, then the graphs of the family other than `G` and `H`. -/
abbrev ExecIndex : Type _ :=
  Option {d : D // d ≠ d₀ ∧ d ≠ d₁}

/-- The types of edges of the graphs of `𝔇_{GH}`. -/
def execEdges : ExecIndex d₀ d₁ → Type w
  | none => ExecEdge (G d₀) (G d₁)
  | some d => E d.1

/-- The family `𝔇_{GH} = (𝔇 \ {G, H}) ∪ {G ⋈ H}` (Definition 7.12). -/
noncomputable def execFamily : (d : ExecIndex d₀ d₁) → GradedGraph k V (execEdges G d₀ d₁ d)
  | none => graphExecution (G d₀) (G d₁)
  | some d => G d.1

/-- The graph `h(v)` among `G` and `H` that contains a vertex `v` of `G ⋈ H`
(Definition 7.12). -/
def execHome (v : V) : D :=
  if v ∈ (G d₀).vertices then d₀ else d₁

/-- The graph of `𝔇` that a graph of `𝔇_{GH}` stands for at the vertex `v`: `h(v)` for
`G ⋈ H`, and each other graph for itself. -/
def liftGraph (v : V) : ExecIndex d₀ d₁ → D
  | none => execHome G d₀ d₁ v
  | some d => d.1

/-- The side of `v` in `𝔇` that a side of `v` in `𝔇_{GH}` stands for (Definition 7.12). -/
def liftSide (v : V) : Option (ExecIndex d₀ d₁) → Option D :=
  Option.map (liftGraph G d₀ d₁ v)

variable {G d₀ d₁}

/-- A vertex of `G ⋈ H` lies in `h(v)`. -/
theorem execHome_mem {v : V} (hv : v ∈ symmDiff (G d₀).vertices (G d₁).vertices) :
    v ∈ (G (execHome G d₀ d₁ v)).vertices := by
  by_cases h : v ∈ (G d₀).vertices
  · rw [execHome, ite_eq_left h]
    exact h
  · rw [execHome, ite_eq_right h]
    rcases Finset.mem_symmDiff.1 hv with h' | h'
    · exact absurd h'.1 h
    · exact h'.1

/-- Distinct graphs of `𝔇_{GH}` stand for distinct graphs of `𝔇`, at every vertex. -/
theorem liftGraph_injective (v : V) : Function.Injective (liftGraph G d₀ d₁ v) := by
  have hne : ∀ d : {d : D // d ≠ d₀ ∧ d ≠ d₁}, execHome G d₀ d₁ v ≠ d.1 := by
    intro d h
    unfold execHome at h
    split_ifs at h
    · exact d.2.1 h.symm
    · exact d.2.2 h.symm
  rintro (_ | d) (_ | d') h
  · rfl
  · exact absurd h (hne d')
  · exact absurd h.symm (hne d)
  · exact congrArg some (Subtype.ext h)

/-- Distinct sides of a vertex in `𝔇_{GH}` stand for distinct sides in `𝔇`. -/
theorem liftSide_injective (v : V) : Function.Injective (liftSide G d₀ d₁ v) :=
  Option.map_injective (liftGraph_injective v)

/-- A vertex of a graph of `𝔇_{GH}` lies in the graph of `𝔇` that it stands for. -/
theorem mem_liftGraph {v : V} {a : ExecIndex d₀ d₁} (ha : v ∈ (execFamily G d₀ d₁ a).vertices) :
    v ∈ (G (liftGraph G d₀ d₁ v a)).vertices := by
  rcases a with _ | d
  · exact execHome_mem ha
  · exact ha

/-- `𝔇_{GH}` is again without triple vertices (Definition 7.12). -/
theorem noTripleVertices_execFamily (hG : NoTripleVertices G) :
    NoTripleVertices (execFamily G d₀ d₁) := by
  intro v a b c ha hb hc
  rcases hG v _ _ _ (mem_liftGraph ha) (mem_liftGraph hb) (mem_liftGraph hc) with h | h | h
  · exact Or.inl (liftGraph_injective v h)
  · exact Or.inr (Or.inl (liftGraph_injective v h))
  · exact Or.inr (Or.inr (liftGraph_injective v h))

/-- A side of a vertex in `𝔇_{GH}` stands for a side of it in `𝔇`, for `G ≠ H`. -/
theorem isSide_liftSide (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁) {v : V}
    {a : Option (ExecIndex d₀ d₁)} (ha : IsSide (execFamily G d₀ d₁) v a) :
    IsSide G v (liftSide G d₀ d₁ v a) := by
  rcases a with _ | a
  · obtain ⟨d', hvd', huniq⟩ : ∃! d', v ∈ (execFamily G d₀ d₁ d').vertices := ha
    show ∃! d, v ∈ (G d).vertices
    refine ⟨liftGraph G d₀ d₁ v d', mem_liftGraph hvd', fun d hd => ?_⟩
    by_cases hd01 : d ≠ d₀ ∧ d ≠ d₁
    · rw [← huniq (some ⟨d, hd01⟩) hd]
      rfl
    have hd01' : d = d₀ ∨ d = d₁ := by tauto
    have hnone : d' = none := by
      rcases d' with _ | ⟨d₂, hd₂⟩
      · rfl
      exfalso
      have hv₂ : v ∈ (G d₂).vertices := hvd'
      by_cases hs : v ∈ symmDiff (G d₀).vertices (G d₁).vertices
      · exact absurd (huniq none hs) (by simp)
      have hboth : v ∈ (G d₀).vertices ∧ v ∈ (G d₁).vertices := by
        rw [Finset.mem_symmDiff] at hs
        rcases hd01' with rfl | rfl <;> tauto
      rcases hG v d₂ d₀ d₁ hv₂ hboth.1 hboth.2 with h | h | h
      · exact hd₂.1 h
      · exact hd₂.2 h
      · exact h01 h
    subst hnone
    have hs : v ∈ symmDiff (G d₀).vertices (G d₁).vertices := hvd'
    show d = execHome G d₀ d₁ v
    rw [Finset.mem_symmDiff] at hs
    unfold execHome
    split_ifs with h0
    · rcases hd01' with rfl | rfl
      · rfl
      · tauto
    · rcases hd01' with rfl | rfl
      · exact absurd hd h0
      · rfl
  · exact mem_liftGraph ha

end Inheritance

namespace Encoding

section Symbols

variable {k V D : Type*} [CommRing k] {E : D → Type*} {G : (d : D) → GradedGraph k V (E d)}
  {Symbol : Type u} (enc : Encoding G Symbol)

/-- The tail symbol `v_{G^v G}` of an edge `e` of the graph `d`, from `v` (Definition 7.12). -/
noncomputable def tailSym {d : D} (e : E d) : Symbol :=
  enc.sym ((G d).src e) (otherSide G ((G d).src e) d) (some d)

/-- The head symbol `v'_{G G^{v'}}` of an edge `e` of the graph `d`, to `v'`
(Definition 7.12). -/
noncomputable def headSym {d : D} (e : E d) : Symbol :=
  enc.sym ((G d).tgt e) (some d) (otherSide G ((G d).tgt e) d)

/-- The cut `A_{GH}` of the graphs `d` and `d'` (Definition 7.12): the symbols `v_{GH}` and
`v_{HG}` of the vertices `v` that they share. -/
def cut (d d' : D) : Set Symbol :=
  {s | ∃ v, v ∈ (G d).vertices ∧ v ∈ (G d').vertices ∧
    (s = enc.sym v (some d) (some d') ∨ s = enc.sym v (some d') (some d))}

/-- **Lemma 7.13(1)**, first part: the head symbol of `⟨e⟩` is the tail symbol of `⟨e'⟩`
exactly when `e` ends where `e'` starts and the two edges lie in distinct graphs. -/
theorem headSym_eq_tailSym_iff (hG : NoTripleVertices G) {d₁ d₂ : D} (e : E d₁) (e' : E d₂) :
    enc.headSym e = enc.tailSym e' ↔ (G d₁).tgt e = (G d₂).src e' ∧ d₁ ≠ d₂ := by
  have h1 := (G d₁).tgt_mem e
  have h2 := (G d₂).src_mem e'
  refine ⟨fun h => ?_, fun ⟨hv, hd⟩ => ?_⟩
  · obtain ⟨hv, ha, -⟩ := enc.injective (isSide_some h1) (isSide_otherSide hG h1)
      (otherSide_ne _ _).symm (isSide_otherSide hG h2) (isSide_some h2) (otherSide_ne _ _) h
    refine ⟨hv, fun hd => ?_⟩
    subst hd
    exact otherSide_ne _ _ ha.symm
  · have h1' : (G d₂).src e' ∈ (G d₁).vertices := hv ▸ h1
    have ha : otherSide G ((G d₂).src e') d₂ = some d₁ :=
      (otherSide_eq_some_iff hG h2).2 ⟨hd, h1'⟩
    have hb : otherSide G ((G d₂).src e') d₁ = some d₂ :=
      (otherSide_eq_some_iff hG h1').2 ⟨Ne.symm hd, h2⟩
    simp only [headSym, tailSym, hv, ha, hb]

/-- **Lemma 7.13(1)**, second part: when the head symbol of an edge `e` of the graph `d₁` is the
tail symbol of an edge `e'` of the graph `d₂`, it lies in the cut of `d ≠ d'` exactly when the
graphs `d₁` and `d₂` are `d` and `d'`. -/
theorem mem_cut_iff_of_headSym_eq_tailSym (hG : NoTripleVertices G) {d₁ d₂ : D} {e : E d₁}
    {e' : E d₂} (h : enc.headSym e = enc.tailSym e') {d d' : D} (hdd : d ≠ d') :
    enc.headSym e ∈ enc.cut d d' ↔ d₁ = d ∧ d₂ = d' ∨ d₁ = d' ∧ d₂ = d := by
  obtain ⟨hv, hd⟩ := (enc.headSym_eq_tailSym_iff hG e e').1 h
  have h1 := (G d₁).tgt_mem e
  have h2 : (G d₁).tgt e ∈ (G d₂).vertices := hv ▸ (G d₂).src_mem e'
  have hb : otherSide G ((G d₁).tgt e) d₁ = some d₂ :=
    (otherSide_eq_some_iff hG h1).2 ⟨Ne.symm hd, h2⟩
  have hs : enc.headSym e = enc.sym ((G d₁).tgt e) (some d₁) (some d₂) := by
    rw [headSym, hb]
  have hne : ∀ {a b : D}, a ≠ b → some a ≠ some b := fun hab h' => hab (Option.some_inj.1 h')
  rw [hs]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, hw', hw'' | hw''⟩
    · obtain ⟨-, ha, hb'⟩ := enc.injective (isSide_some h1) (isSide_some h2) (hne hd)
        (isSide_some hw) (isSide_some hw') (hne hdd) hw''
      exact Or.inl ⟨Option.some_inj.1 ha, Option.some_inj.1 hb'⟩
    · obtain ⟨-, ha, hb'⟩ := enc.injective (isSide_some h1) (isSide_some h2) (hne hd)
        (isSide_some hw') (isSide_some hw) (hne (Ne.symm hdd)) hw''
      exact Or.inr ⟨Option.some_inj.1 ha, Option.some_inj.1 hb'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, h1, h2, Or.inl rfl⟩
    · exact ⟨_, h2, h1, Or.inr rfl⟩

/-- **Lemma 7.13(2)**, tails: the tail symbol of an edge `e` of one of the graphs `d ≠ d'` lies
in their cut exactly when `e` starts at a vertex that they share. -/
theorem tailSym_mem_cut_iff (hG : NoTripleVertices G) {d d' : D} (hdd : d ≠ d') {d₁ : D}
    (hd₁ : d₁ = d ∨ d₁ = d') (e : E d₁) :
    enc.tailSym e ∈ enc.cut d d' ↔
      (G d₁).src e ∈ (G d).vertices ∧ (G d₁).src e ∈ (G d').vertices := by
  have h1 := (G d₁).src_mem e
  have hne : some d ≠ some d' := fun h' => hdd (Option.some_inj.1 h')
  refine ⟨?_, fun ⟨hv, hv'⟩ => ?_⟩
  · rintro ⟨w, hw, hw', hs | hs⟩
    · obtain ⟨rfl, -, -⟩ := enc.injective (isSide_otherSide hG h1) (isSide_some h1)
        (otherSide_ne _ _) (isSide_some hw) (isSide_some hw') hne hs
      exact ⟨hw, hw'⟩
    · obtain ⟨rfl, -, -⟩ := enc.injective (isSide_otherSide hG h1) (isSide_some h1)
        (otherSide_ne _ _) (isSide_some hw') (isSide_some hw) hne.symm hs
      exact ⟨hw, hw'⟩
  · rcases hd₁ with h | h
    · subst d
      have hb : otherSide G ((G d₁).src e) d₁ = some d' :=
        (otherSide_eq_some_iff hG h1).2 ⟨Ne.symm hdd, hv'⟩
      exact ⟨_, hv, hv', Or.inr (by rw [tailSym, hb])⟩
    · subst d'
      have hb : otherSide G ((G d₁).src e) d₁ = some d :=
        (otherSide_eq_some_iff hG h1).2 ⟨hdd, hv⟩
      exact ⟨_, hv, hv', Or.inl (by rw [tailSym, hb])⟩

/-- **Lemma 7.13(2)**, heads: the head symbol of an edge `e` of one of the graphs `d ≠ d'` lies
in their cut exactly when `e` ends at a vertex that they share. -/
theorem headSym_mem_cut_iff (hG : NoTripleVertices G) {d d' : D} (hdd : d ≠ d') {d₁ : D}
    (hd₁ : d₁ = d ∨ d₁ = d') (e : E d₁) :
    enc.headSym e ∈ enc.cut d d' ↔
      (G d₁).tgt e ∈ (G d).vertices ∧ (G d₁).tgt e ∈ (G d').vertices := by
  have h1 := (G d₁).tgt_mem e
  have hne : some d ≠ some d' := fun h' => hdd (Option.some_inj.1 h')
  refine ⟨?_, fun ⟨hv, hv'⟩ => ?_⟩
  · rintro ⟨w, hw, hw', hs | hs⟩
    · obtain ⟨rfl, -, -⟩ := enc.injective (isSide_some h1) (isSide_otherSide hG h1)
        (otherSide_ne _ _).symm (isSide_some hw) (isSide_some hw') hne hs
      exact ⟨hw, hw'⟩
    · obtain ⟨rfl, -, -⟩ := enc.injective (isSide_some h1) (isSide_otherSide hG h1)
        (otherSide_ne _ _).symm (isSide_some hw') (isSide_some hw) hne.symm hs
      exact ⟨hw, hw'⟩
  · rcases hd₁ with h | h
    · subst d
      have hb : otherSide G ((G d₁).tgt e) d₁ = some d' :=
        (otherSide_eq_some_iff hG h1).2 ⟨Ne.symm hdd, hv'⟩
      exact ⟨_, hv, hv', Or.inl (by rw [headSym, hb])⟩
    · subst d'
      have hb : otherSide G ((G d₁).tgt e) d₁ = some d :=
        (otherSide_eq_some_iff hG h1).2 ⟨hdd, hv⟩
      exact ⟨_, hv, hv', Or.inr (by rw [headSym, hb])⟩

/-- **Lemma 7.13(3)**: the tail and head symbols of `⟨e⟩` differ, so its two literals never form
a pair, which joins literals with the same symbol. -/
theorem tailSym_ne_headSym (hG : NoTripleVertices G) {d : D} (e : E d) :
    enc.tailSym e ≠ enc.headSym e := by
  intro h
  obtain ⟨-, ha, -⟩ := enc.injective (isSide_otherSide hG ((G d).src_mem e))
    (isSide_some ((G d).src_mem e)) (otherSide_ne _ _) (isSide_some ((G d).tgt_mem e))
    (isSide_otherSide hG ((G d).tgt_mem e)) (otherSide_ne _ _).symm h
  exact otherSide_ne _ _ ha

/-- **Lemma 7.13**, closing sentence, on symbols: when the head symbol of an edge `e` of the graph
`d₁` is the tail symbol of an edge `e'` of the graph `d₂` and lies in the cut of `d ≠ d'`, one
edge lies in `d` and the other in `d'`, and `e` ends where `e'` starts, at a vertex that `d` and
`d'` share. A pair joins a positive and a negative literal with the same symbol, and the heads
are the positive literals of the edges. -/
theorem pair_mem_cut (hG : NoTripleVertices G) {d₁ d₂ : D} {e : E d₁} {e' : E d₂}
    (h : enc.headSym e = enc.tailSym e') {d d' : D} (hdd : d ≠ d')
    (hA : enc.headSym e ∈ enc.cut d d') :
    (d₁ = d ∧ d₂ = d' ∨ d₁ = d' ∧ d₂ = d) ∧ (G d₁).tgt e = (G d₂).src e' ∧
      (G d₁).tgt e ∈ (G d).vertices ∧ (G d₁).tgt e ∈ (G d').vertices := by
  have h12 := (enc.mem_cut_iff_of_headSym_eq_tailSym hG h hdd).1 hA
  obtain ⟨hv, -⟩ := (enc.headSym_eq_tailSym_iff hG e e').1 h
  have h1 := (G d₁).tgt_mem e
  have h2 : (G d₁).tgt e ∈ (G d₂).vertices := hv ▸ (G d₂).src_mem e'
  refine ⟨h12, hv, ?_⟩
  rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

end Symbols

section Inheritance

variable {k V D : Type*} [CommRing k] [DecidableEq V] {E : D → Type w}
  {G : (d : D) → GradedGraph k V (E d)} {d₀ d₁ : D} {Symbol : Type u}

/-- The encoding that `𝔇_{GH}` inherits, for `G ≠ H` (Definition 7.12): at a vertex `v` of
`G ⋈ H`, the graph `G ⋈ H` takes the place of `h(v)` in the symbols of `v`, and the symbols of
`𝔇` stay everywhere else; distinct triples still receive distinct symbols. -/
noncomputable def inherit (enc : Encoding G Symbol) (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁) :
    Encoding (execFamily G d₀ d₁) Symbol where
  sym v a b := enc.sym v (liftSide G d₀ d₁ v a) (liftSide G d₀ d₁ v b)
  injective := by
    intro v w a b a' b' ha hb hab ha' hb' hab' h
    obtain ⟨rfl, h1, h2⟩ := enc.injective (isSide_liftSide hG h01 ha)
      (isSide_liftSide hG h01 hb) ((liftSide_injective v).ne hab) (isSide_liftSide hG h01 ha')
      (isSide_liftSide hG h01 hb') ((liftSide_injective w).ne hab') h
    exact ⟨rfl, liftSide_injective v h1, liftSide_injective v h2⟩

end Inheritance

section Series

variable {k V D : Type*} [Field k] {E : D → Type*} {G : (d : D) → GradedGraph k V (E d)}
  {Symbol : Type u} (enc : Encoding G Symbol) (t : GroundTerm Symbol)

/-- The configuration `⟨e⟩ = [v_{G^v G}⁻, v'_{G G^{v'}}⁺]` of an edge `e` (Definition 7.12),
with the ground term `t` as every argument, in place of `nil`. -/
noncomputable def edgeConf {d : D} (e : E d) : ConfigurationAlgebra k Symbol :=
  edge k (enc.tailSym e, t) (enc.headSym e, t)

/-- The encoding `enc G = ∑_e ω_G(e) ⟨e⟩` of the graph `d` (Definition 7.12), a sum taken in
each degree (`coeff_encode`). -/
noncomputable def encode (d : D) : PowerSeries (ConfigurationAlgebra k Symbol) :=
  PowerSeries.mk fun n => ∑ᶠ e : E d, coeff n ((G d).weight e) • enc.edgeConf t e

/-- The coefficient of degree `n` of the encoding of a graph is the sum over its finitely many
edges of order at most `n`. -/
theorem coeff_encode (d : D) (n : ℕ) :
    coeff n (enc.encode t d) = ∑ e ∈ ((G d).finite_order_le n).toFinset,
      coeff n ((G d).weight e) • enc.edgeConf t e := by
  rw [encode, coeff_mk]
  refine finsum_eq_sum_of_support_subset _ fun e he => ?_
  rw [Function.mem_support] at he
  simpa using order_le n (left_ne_zero_of_smul he)

end Series

end Encoding

end GradedGraph

end Contraction
