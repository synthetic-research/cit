import TranscendentalSyntaxMathlib.Analysis.PrimitiveWords
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Interaction graphs and the circuits of the merging test

Paper II (Algebra) at main c21fa109, Definition 7.10 (*Interaction graphs*, ALG-102), after
Seiller's *Interaction graphs: multiplicatives*, with weights in a type `W`: real numbers here,
series for the graded graphs of Definition 7.11 (ALG-103):
- a graph (`Words.WeightedGraph`) has edges, each with a source and a target among its vertices,
  and a weight; loops and parallel edges are allowed. With real weights, its merged graph
  (`Words.WeightedGraph.merged`) has one edge from `v` to `v'` when it has some, with the sum of
  their weights (item (1)). The sum is a `tsum`: for countably many edges whose weights have a
  divergent sum, it is `0` here, where the paper has `∞`. The test has finitely many edges;
- two edges of the union of `F` and `G` follow each other in an alternating path
  (`Words.Follows`) when they come from different graphs and the first ends where the second
  starts. The alternating 1-circuits `Circ(F, G)` (`Words.Circuit`) are the cycles of edges up to
  rotation, Mathlib's `Cycle`, whose consecutive edges, the last and the first included, follow
  each other, and which are not the concatenation of `d ≥ 2` copies of a list
  (`Words.IsPrimitiveCycle`; the copies of a list that make a cycle are cycles). The weight
  `ω(ξ)` of a circuit is the product of the weights of its edges (`Words.circuitWeight`)
  (items (2) and (3));
- with real weights, the measurement `⟦F, G⟧_m` is the sum of `m(ω(ξ))` over these circuits
  (`Words.graphMeasurement`), with values in any commutative topological monoid (item (5)).

The graphs of Proposition 7.19 (ALG-111): `F` has one edge, of weight `1`, from `v'` to `v`
(`Words.WeightedGraph.oneEdge`), and the edges `ι` of `G` all go from `v` to `v'`
(`Words.WeightedGraph.parallel`). An alternating cycle takes an edge of `G` and the edge of `F`
in turn, so it is determined by its word in the edges of `G`, and it is a 1-cycle exactly when
this word is primitive, as the paragraph before Proposition 7.19 reads it: the alternating
1-circuits of `F` and `G` are the primitive words over `ι` up to rotation (`Words.circuitEquiv`),
with the same weights (`Words.circuitWeight_circuitEquiv`). So `⟦F, G⟧_m` is the sum of `m` over
the primitive words up to rotation at their weights (`Words.graphMeasurement_eq_tsum`), with the
same absolute convergence (`Words.summable_circuit_iff`). The merged `G` has one edge, of weight
`∑ w`, and `F` and it have one circuit, so `⟦F, Ĝ⟧_m = m(∑ w)`
(`Words.graphMeasurement_merged_parallel`).

The proof: a word `i₁ ⋯ iₙ` gives the list of edges `i₁, F, i₂, F, …, iₙ, F`
(`Words.interleave`). Its rotation by `2 s` is the list of the word rotated by `s`
(`Words.rotate_interleave_two_mul`), and its rotation by an odd number starts with the edge of `F`
(`Words.rotate_interleave_odd`), so it is no such list. Hence the list is primitive exactly when
the word is (`Words.isPrimitive_interleave_iff`), two such lists are rotations of each other
exactly when the words are (`Words.isRotated_interleave_iff`), and every alternating list that
starts with an edge of `G` is such a list (`Words.eq_interleave_of_isChain`). The core's
`QuantitativeCycle.word` interleaves in the same way, by indices over `Option ι`, and it has
rotations, though no primitivity: `QuantitativeCycle.word_rotation` and
`QuantitativeCycle.word_iso_iff`, through `QuantitativeCycle.isomorphic_iff_rotation`, relate the
rotations of words `Fin n → ι` to the isomorphisms of their cycles of interactions, by maps on
positions. This module works on lists instead, with `List.rotate` and Mathlib's `Cycle`, so it
repeats none of them.

The package declarations used are, from `TranscendentalSyntaxMathlib/Analysis/PrimitiveWords.lean`:
`Words.IsPrimitive`, `Words.IsPrimitive.ne_nil`, `Words.isPrimitive_iff_rotate`,
`Words.isPrimitive_singleton`, `Words.isPrimitive_replicate_iff`, `Words.IsPrimitiveCycle`,
`Words.isPrimitiveCycle_coe`, `Words.exists_coe`, `Words.PrimitiveCycle`, `Words.weight` and
`Words.weight_coe`. No core declaration is used.
-/

namespace Contraction
namespace Words

/-! ## Graphs -/

/-- A graph of Paper II (Algebra) at main c21fa109, Definition 7.10(1) (ALG-102), with weights in
`W`: edges in `E`, each with a source and a target among the vertices `V`, and a weight. Loops
and parallel edges are allowed. Seiller's graphs have real weights; the graded graphs of
Definition 7.11 (ALG-103) have series. -/
structure WeightedGraph (V E W : Type*) where
  /-- The source of an edge. -/
  src : E → V
  /-- The target of an edge. -/
  tgt : E → V
  /-- The weight of an edge. -/
  weight : E → W

namespace WeightedGraph

variable {V E W ι : Type*}

/-- The edges of the merged graph: the pairs `(v, v')` of vertices such that `G` has an edge from
`v` to `v'`. -/
abbrev MergedEdge (G : WeightedGraph V E W) : Type _ :=
  {p : V × V // ∃ e, G.src e = p.1 ∧ G.tgt e = p.2}

/-- The merged graph `Ĝ` of Definition 7.10(1) for real weights: one edge from `v` to `v'` when
`G` has an edge from `v` to `v'`, with the sum of the weights of the edges of `G` from `v` to `v'`,
a `tsum`; for finitely many edges, as in the test, it is the finite sum. For countably many edges
whose weights have a divergent sum, the `tsum` is `0`, where the paper has `∞`. -/
noncomputable def merged (G : WeightedGraph V E ℝ) : WeightedGraph V G.MergedEdge ℝ where
  src p := p.1.1
  tgt p := p.1.2
  weight p := ∑' e : {e : E // G.src e = p.1.1 ∧ G.tgt e = p.1.2}, G.weight e

/-- The graph `F` of Proposition 7.19 (ALG-111): one edge, of weight `1`, from `v'` to `v`. -/
def oneEdge (v' v : V) : WeightedGraph V Unit ℝ := ⟨fun _ => v', fun _ => v, fun _ => 1⟩

/-- The graph `G` of Proposition 7.19: the edges `ι`, all from `v` to `v'`, with the weights
`w`. -/
def parallel (v v' : V) (w : ι → ℝ) : WeightedGraph V ι ℝ := ⟨fun _ => v, fun _ => v', w⟩

end WeightedGraph

variable {V E E' W ι : Type*}

/-! ## Alternating circuits and the measurement -/

/-- Two edges of the union of `F` and `G` follow each other in an alternating path (Definition
7.10(2) and (3)): they come from different graphs, and the first ends where the second starts. -/
def Follows (F : WeightedGraph V E W) (G : WeightedGraph V E' W) : E ⊕ E' → E ⊕ E' → Prop
  | .inl e, .inr e' => F.tgt e = G.src e'
  | .inr e', .inl e => G.tgt e' = F.src e
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

/-- The alternating 1-circuits `Circ(F, G)` of Definition 7.10(3): the cycles of edges of the
union of `F` and `G` up to rotation whose consecutive edges, the last and the first included,
follow each other, and which are not the concatenation of `d ≥ 2` copies of a list. -/
abbrev Circuit (F : WeightedGraph V E W) (G : WeightedGraph V E' W) : Type _ :=
  {c : Cycle (E ⊕ E') // c.Chain (Follows F G) ∧ IsPrimitiveCycle c}

/-- The weight `ω(ξ)` of a circuit (Definition 7.10(2)): the product of the weights of its
edges. -/
def circuitWeight [CommMonoid W] {F : WeightedGraph V E W} {G : WeightedGraph V E' W}
    (ξ : Circuit F G) : W :=
  weight (Sum.elim F.weight G.weight) ξ.1

/-- The measurement `⟦F, G⟧_m = ∑_ξ m(ω(ξ))` of Definition 7.10(5) for real weights, over the
alternating 1-circuits, for `m` with values in a commutative topological monoid: `[0, ∞]`, `ℝ` or
a normed space. For values of any sign, the test asks for absolute convergence separately. -/
noncomputable def graphMeasurement {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (m : ℝ → M) (F : WeightedGraph V E ℝ) (G : WeightedGraph V E' ℝ) : M :=
  ∑' ξ : Circuit F G, m (circuitWeight ξ)

/-! ## Words as alternating lists -/

/-- Edges of `Unit ⊕ ι` alternate when they lie on different sides. -/
def Alternate : Unit ⊕ ι → Unit ⊕ ι → Prop
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

/-- If `F` has one edge, from `v'` to `v`, and the edges of `G` all go from `v` to `v'`, two edges
follow each other exactly when they alternate. -/
theorem follows_eq_alternate {v v' : V} {F : WeightedGraph V Unit W} {G : WeightedGraph V ι W}
    (hF : F.src () = v' ∧ F.tgt () = v) (hG : ∀ i, G.src i = v ∧ G.tgt i = v') :
    Follows F G = Alternate := by
  funext a b
  rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b <;> simp [Follows, Alternate, hF, hG]

/-- The list of edges of a word over the edges `ι` of `G`: each letter `i` becomes the edge `i`
of `G` followed by the edge of `F`. -/
def interleave (u : List ι) : List (Unit ⊕ ι) := u.flatMap fun i => [.inr i, .inl ()]

/-- The empty word gives the empty list. -/
@[simp] theorem interleave_nil : interleave ([] : List ι) = [] := rfl

/-- A letter `i` puts the edge `i` of `G` and the edge of `F` in front of the list. -/
@[simp] theorem interleave_cons (i : ι) (u : List ι) :
    interleave (i :: u) = .inr i :: .inl () :: interleave u := rfl

/-- The list of a concatenation of words is the concatenation of their lists. -/
theorem interleave_append (u u' : List ι) :
    interleave (u ++ u') = interleave u ++ interleave u' := by
  simp [interleave, List.flatMap_append]

/-- The list of a word is twice as long as the word. -/
@[simp] theorem length_interleave (u : List ι) : (interleave u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [interleave_cons, List.length_cons, List.length_cons, ih, List.length_cons]
    ring

/-- Different words have different lists. -/
theorem interleave_injective : Function.Injective (interleave (ι := ι)) := by
  intro u u' h
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => rfl
    | cons j u' => exact absurd h (by simp)
  | cons i u ih =>
    cases u' with
    | nil => exact absurd h (by simp)
    | cons j u' =>
      rw [interleave_cons, interleave_cons] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      obtain ⟨-, h3⟩ := List.cons.inj h2
      rw [Sum.inr.inj h1, ih h3]

/-- The rotation by `2` of the list of a word is the list of the word rotated by `1`. -/
theorem rotate_two_interleave (u : List ι) :
    (interleave u).rotate 2 = interleave (u.rotate 1) := by
  cases u with
  | nil => rfl
  | cons i u =>
    have h : (interleave (i :: u)).rotate 2 = interleave u ++ [.inr i, .inl ()] :=
      List.rotate_append_length_eq [Sum.inr i, Sum.inl ()] (interleave u)
    have h' : (i :: u).rotate 1 = u ++ [i] := List.rotate_append_length_eq [i] u
    rw [h, h', interleave_append]
    rfl

/-- The rotation by `2 s` of the list of a word is the list of the word rotated by `s`. -/
theorem rotate_interleave_two_mul (u : List ι) (s : ℕ) :
    (interleave u).rotate (2 * s) = interleave (u.rotate s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 * s + 2 by ring, ← List.rotate_rotate, ih, rotate_two_interleave,
      List.rotate_rotate]

/-- The rotation by an odd number of the list of a nonempty word starts with the edge of `F`. -/
theorem rotate_interleave_odd {u : List ι} (hu : u ≠ []) (s : ℕ) :
    ∃ t, (interleave u).rotate (2 * s + 1) = .inl () :: t := by
  have hne : u.rotate s ≠ [] := fun h => hu (List.rotate_eq_nil_iff.mp h)
  obtain ⟨j, u', hju⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨interleave u' ++ [.inr j], ?_⟩
  rw [← List.rotate_rotate, rotate_interleave_two_mul, hju]
  exact List.rotate_append_length_eq [Sum.inr j] (Sum.inl () :: interleave u')

/-- The rotation by an odd number of the list of a nonempty word is the list of no word. -/
theorem rotate_interleave_odd_ne {u : List ι} (hu : u ≠ []) (s : ℕ) (u' : List ι) :
    (interleave u).rotate (2 * s + 1) ≠ interleave u' := by
  obtain ⟨t, ht⟩ := rotate_interleave_odd hu s
  rw [ht]
  cases u' with
  | nil => simp
  | cons j u' => simp

/-- The list of a word is primitive exactly when the word is. -/
theorem isPrimitive_interleave_iff {u : List ι} :
    IsPrimitive (interleave u) ↔ IsPrimitive u := by
  rcases eq_or_ne u [] with rfl | hu
  · exact ⟨fun h => (h.ne_nil interleave_nil).elim, fun h => (h.ne_nil rfl).elim⟩
  have hu' : interleave u ≠ [] := fun h => hu (interleave_injective (h.trans interleave_nil.symm))
  rw [isPrimitive_iff_rotate hu', isPrimitive_iff_rotate hu, length_interleave]
  constructor
  · intro h r hr
    have h2 := h (2 * r) (by rw [rotate_interleave_two_mul, hr])
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h2
  · intro h r hr
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' r
    · rw [rotate_interleave_two_mul] at hr
      exact mul_dvd_mul_left 2 (h s (interleave_injective hr))
    · exact absurd hr (rotate_interleave_odd_ne hu s u)

/-- The lists of two words are rotations of each other exactly when the words are. -/
theorem isRotated_interleave_iff {u u' : List ι} :
    interleave u ~r interleave u' ↔ u ~r u' := by
  constructor
  · rintro ⟨r, hr⟩
    rcases eq_or_ne u [] with rfl | hu
    · have h0 : interleave u' = interleave [] := by
        rw [← hr]
        simp
      obtain rfl := interleave_injective h0
      exact List.IsRotated.refl _
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' r
    · rw [rotate_interleave_two_mul] at hr
      exact ⟨s, interleave_injective hr⟩
    · exact absurd hr (rotate_interleave_odd_ne hu s u')
  · rintro ⟨s, rfl⟩
    exact ⟨2 * s, rotate_interleave_two_mul u s⟩

/-- The list of a word, followed by an edge of `G`, alternates. -/
theorem isChain_interleave_append (u : List ι) (j : ι) :
    List.IsChain Alternate (interleave u ++ [.inr j]) := by
  induction u with
  | nil => exact List.IsChain.singleton _
  | cons i u ih =>
    simp only [interleave_cons, List.cons_append]
    refine List.IsChain.cons_cons trivial ?_
    cases u with
    | nil => exact List.IsChain.cons_cons trivial (List.IsChain.singleton _)
    | cons i' u =>
      simp only [interleave_cons, List.cons_append] at ih ⊢
      exact List.IsChain.cons_cons trivial ih

/-- An alternating list that starts with an edge `i` of `G` and closes up through an edge `j` of
`G` is the list of its word. -/
theorem eq_interleave_of_isChain : ∀ (i j : ι) (t : List (Unit ⊕ ι)),
    List.IsChain Alternate (.inr i :: (t ++ [.inr j])) →
      .inr i :: t = interleave (i :: t.filterMap Sum.getRight?)
  | _, _, [], h => by simp [Alternate] at h
  | _, _, [.inl ()], _ => rfl
  | _, _, .inl () :: .inl () :: _, h => by simp [Alternate] at h
  | _, _, .inr _ :: _, h => by simp [Alternate] at h
  | i, j, .inl () :: .inr i' :: t, h => by
    have ih := eq_interleave_of_isChain i' j t (by
      simp only [List.cons_append, List.isChain_cons_cons] at h
      exact h.2.2)
    show Sum.inr i :: Sum.inl () :: Sum.inr i' :: t =
      Sum.inr i :: Sum.inl () :: interleave (i' :: t.filterMap Sum.getRight?)
    rw [← ih]

/-! ## Words up to rotation as circuits -/

/-- `interleave` on words up to rotation. -/
def interleaveCycle : Cycle ι → Cycle (Unit ⊕ ι) :=
  Quotient.map' interleave fun _ _ h => isRotated_interleave_iff.mpr h

/-- On the cycle of a word, `interleaveCycle` is the cycle of the list of the word. -/
@[simp] theorem interleaveCycle_coe (u : List ι) :
    interleaveCycle (u : Cycle ι) = (interleave u : Cycle (Unit ⊕ ι)) := rfl

/-- The cycle of a word alternates, its last edge and its first included. -/
theorem chain_interleaveCycle (c : Cycle ι) : (interleaveCycle c).Chain Alternate := by
  obtain ⟨u, rfl⟩ := exists_coe c
  rw [interleaveCycle_coe]
  cases u with
  | nil => exact Cycle.Chain.nil _
  | cons i u =>
    rw [interleave_cons, Cycle.chain_coe_cons]
    exact isChain_interleave_append (i :: u) i

/-- Words that are not rotations of each other have different cycles. -/
theorem interleaveCycle_injective : Function.Injective (interleaveCycle (ι := ι)) := by
  intro c d h
  obtain ⟨u, rfl⟩ := exists_coe c
  obtain ⟨u', rfl⟩ := exists_coe d
  rw [interleaveCycle_coe, interleaveCycle_coe, Cycle.coe_eq_coe] at h
  exact Cycle.coe_eq_coe.mpr (isRotated_interleave_iff.mp h)

/-- The cycle of a word up to rotation is primitive exactly when the word is. -/
theorem isPrimitiveCycle_interleaveCycle_iff {c : Cycle ι} :
    IsPrimitiveCycle (interleaveCycle c) ↔ IsPrimitiveCycle c := by
  obtain ⟨u, rfl⟩ := exists_coe c
  rw [interleaveCycle_coe, isPrimitiveCycle_coe, isPrimitiveCycle_coe]
  exact isPrimitive_interleave_iff

/-- Every alternating cycle is the cycle of a word. -/
theorem exists_interleaveCycle_eq {c : Cycle (Unit ⊕ ι)} (hc : c.Chain Alternate) :
    ∃ d : Cycle ι, interleaveCycle d = c := by
  obtain ⟨l, rfl⟩ := exists_coe c
  rcases l with _ | ⟨a, t⟩
  · exact ⟨(([] : List ι) : Cycle ι), rfl⟩
  rcases a with ⟨⟩ | i
  · rcases t with _ | ⟨b, t⟩
    · simp [Alternate] at hc
    rcases b with ⟨⟩ | i
    · rw [Cycle.chain_coe_cons] at hc
      simp [Alternate] at hc
    rw [Cycle.coe_cons_eq_coe_append, List.cons_append] at hc ⊢
    rw [Cycle.chain_coe_cons] at hc
    exact ⟨((i :: (t ++ [Sum.inl ()]).filterMap Sum.getRight? : List ι) : Cycle ι),
      congrArg (fun l : List (Unit ⊕ ι) => (l : Cycle (Unit ⊕ ι)))
        (eq_interleave_of_isChain i i _ hc).symm⟩
  · rw [Cycle.chain_coe_cons] at hc
    exact ⟨((i :: t.filterMap Sum.getRight? : List ι) : Cycle ι),
      congrArg (fun l : List (Unit ⊕ ι) => (l : Cycle (Unit ⊕ ι)))
        (eq_interleave_of_isChain i i t hc).symm⟩

/-- With the weight `1` on the edge of `F`, the product of the weights along the list of a word
is that along the word. -/
theorem prod_map_interleave (f : ι → ℝ) (u : List ι) :
    ((interleave u).map (Sum.elim (fun _ : Unit => (1 : ℝ)) f)).prod = (u.map f).prod := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [ih]

/-- With the weight `1` on the edge of `F`, the cycle of a word has the weight of the word. -/
theorem weight_interleaveCycle (f : ι → ℝ) (c : Cycle ι) :
    weight (Sum.elim (fun _ : Unit => (1 : ℝ)) f) (interleaveCycle c) = weight f c := by
  obtain ⟨u, rfl⟩ := exists_coe c
  rw [interleaveCycle_coe, weight_coe, weight_coe, prod_map_interleave]

/-! ## The circuits of the test -/

section Test

variable {v v' : V} {F : WeightedGraph V Unit ℝ} {G : WeightedGraph V ι ℝ}

/-- **The circuits of the test** (Paper II (Algebra) at main c21fa109, the paragraph before
Proposition 7.19, ALG-111): if `F` has one edge, from `v'` to `v`, and the edges `ι` of `G` all go
from `v` to `v'`, the alternating 1-circuits of `F` and `G` are the primitive words over `ι` up to
rotation, an edge of `G` and the edge of `F` in turn. -/
noncomputable def circuitEquiv (hF : F.src () = v' ∧ F.tgt () = v)
    (hG : ∀ i, G.src i = v ∧ G.tgt i = v') : PrimitiveCycle ι ≃ Circuit F G :=
  Equiv.ofBijective
    (fun c => ⟨interleaveCycle c.1, by
        rw [follows_eq_alternate hF hG]
        exact chain_interleaveCycle c.1,
      isPrimitiveCycle_interleaveCycle_iff.mpr c.2⟩)
    ⟨fun _ _ h => Subtype.ext (interleaveCycle_injective (congrArg Subtype.val h)), fun ξ => by
      have hc : ξ.1.Chain Alternate := by
        rw [← follows_eq_alternate hF hG]
        exact ξ.2.1
      obtain ⟨d, hd⟩ := exists_interleaveCycle_eq hc
      have hp : IsPrimitiveCycle d := by
        rw [← isPrimitiveCycle_interleaveCycle_iff, hd]
        exact ξ.2.2
      exact ⟨⟨d, hp⟩, Subtype.ext hd⟩⟩

/-- With the edge of `F` of weight `1`, a circuit has the weight of its word. -/
theorem circuitWeight_circuitEquiv (hF : F.src () = v' ∧ F.tgt () = v)
    (hG : ∀ i, G.src i = v ∧ G.tgt i = v') (h1 : F.weight () = 1) (c : PrimitiveCycle ι) :
    circuitWeight (circuitEquiv hF hG c) = weight G.weight c.1 := by
  show weight (Sum.elim F.weight G.weight) (interleaveCycle c.1) = _
  rw [show F.weight = fun _ => 1 from funext fun _ => h1]
  exact weight_interleaveCycle G.weight c.1

/-- `⟦F, G⟧_m` is the sum of `m` over the primitive words up to rotation at their weights. -/
theorem graphMeasurement_eq_tsum {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (m : ℝ → M)
    (hF : F.src () = v' ∧ F.tgt () = v) (hG : ∀ i, G.src i = v ∧ G.tgt i = v')
    (h1 : F.weight () = 1) :
    graphMeasurement m F G = ∑' c : PrimitiveCycle ι, m (weight G.weight c.1) := by
  rw [graphMeasurement, ← (circuitEquiv hF hG).tsum_eq]
  simp only [circuitWeight_circuitEquiv hF hG h1]

/-- The sum over the circuits converges exactly when the sum over the words does. -/
theorem summable_circuit_iff {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (g : ℝ → M)
    (hF : F.src () = v' ∧ F.tgt () = v) (hG : ∀ i, G.src i = v ∧ G.tgt i = v')
    (h1 : F.weight () = 1) :
    Summable (fun ξ : Circuit F G => g (circuitWeight ξ)) ↔
      Summable (fun c : PrimitiveCycle ι => g (weight G.weight c.1)) := by
  rw [← (circuitEquiv hF hG).summable_iff]
  simp only [Function.comp_def, circuitWeight_circuitEquiv hF hG h1]

/-- Over a type with at most one element, the only primitive word up to rotation is a letter. -/
theorem tsum_primitiveCycle_subsingleton {α M : Type*} [Subsingleton α] [AddCommMonoid M]
    [TopologicalSpace M] (a : α) (f : PrimitiveCycle α → M) :
    ∑' c, f c = f ⟨(([a] : List α) : Cycle α), isPrimitive_singleton a⟩ := by
  refine tsum_eq_single _ fun c hne => absurd ?_ hne
  obtain ⟨c, hc⟩ := c
  obtain ⟨l, rfl⟩ := exists_coe c
  have hl : l = List.replicate l.length a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun b _ => Subsingleton.elim b a⟩
  have h1 : l.length = 1 := by
    rw [isPrimitiveCycle_coe, hl, isPrimitive_replicate_iff] at hc
    exact hc
  have hla : l = [a] := by
    rw [h1] at hl
    exact hl
  subst hla
  rfl

/-- The merged edge of `G` goes from `v` to `v'`. -/
theorem merged_parallel_src_tgt (w : ι → ℝ) (p : (WeightedGraph.parallel v v' w).MergedEdge) :
    (WeightedGraph.parallel v v' w).merged.src p = v ∧
      (WeightedGraph.parallel v v' w).merged.tgt p = v' := by
  obtain ⟨⟨a, b⟩, e, h1, h2⟩ := p
  exact ⟨h1.symm, h2.symm⟩

/-- The merged `G` has at most one edge. -/
theorem subsingleton_mergedEdge_parallel (w : ι → ℝ) :
    Subsingleton (WeightedGraph.parallel v v' w).MergedEdge :=
  ⟨fun ⟨⟨_, _⟩, _, h1, h2⟩ ⟨⟨_, _⟩, _, h1', h2'⟩ =>
    Subtype.ext (Prod.ext (h1.symm.trans h1') (h2.symm.trans h2'))⟩

/-- The merged edge of `G` has the sum of the weights. -/
theorem merged_parallel_weight (w : ι → ℝ) (p : (WeightedGraph.parallel v v' w).MergedEdge) :
    (WeightedGraph.parallel v v' w).merged.weight p = ∑' i, w i := by
  obtain ⟨⟨a, b⟩, e, h1, h2⟩ := p
  have hall : ∀ e' : ι, (WeightedGraph.parallel v v' w).src e' = a ∧
      (WeightedGraph.parallel v v' w).tgt e' = b := fun _ => ⟨h1, h2⟩
  exact (Equiv.subtypeUnivEquiv hall).tsum_eq w

/-- **Merging the test graph** (Paper II (Algebra) at main c21fa109, the paragraph before
Proposition 7.19, ALG-111): the merged `G` has one edge, of weight `∑ w`, and `F` and it have one
circuit, so `⟦F, Ĝ⟧_m = m(∑ w)`. -/
theorem graphMeasurement_merged_parallel {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (m : ℝ → M) (hF : F.src () = v' ∧ F.tgt () = v) (h1 : F.weight () = 1) [Nonempty ι]
    (w : ι → ℝ) :
    graphMeasurement m F (WeightedGraph.parallel v v' w).merged = m (∑' i, w i) := by
  rw [graphMeasurement_eq_tsum m hF (merged_parallel_src_tgt w) h1]
  obtain ⟨e₀⟩ := ‹Nonempty ι›
  have := subsingleton_mergedEdge_parallel (v := v) (v' := v') w
  rw [tsum_primitiveCycle_subsingleton
      (⟨(v, v'), e₀, rfl, rfl⟩ : (WeightedGraph.parallel v v' w).MergedEdge),
    weight_coe, List.map_singleton, List.prod_singleton, merged_parallel_weight]

end Test

end Words
end Contraction
