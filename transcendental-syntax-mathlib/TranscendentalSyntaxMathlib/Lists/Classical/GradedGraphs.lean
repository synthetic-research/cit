import TranscendentalSyntaxMathlib.Analysis.InteractionGraphs
import TranscendentalSyntaxMathlib.Algebra.Matrix.FormalLogDet
import Mathlib.Data.Set.Finite.List
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Graded graphs

Paper II (Algebra) at main 2edd31c72, Section 7.3: Definition 7.11 (*Graded graphs*, ALG-103),
after Seiller's *Interaction graphs: multiplicatives*, and the first sentence of Lemma A.15
(ALG-120):
- a graded graph (`GradedGraph`) is a graph of Definition 7.10(1) (`Words.WeightedGraph`) on a
  finite set of vertices, with weights in `z k[[z]]`, only finitely many of them of order at most
  `n`, for each `n`; so in each degree only finitely many weights have a nonzero coefficient
  (`GradedGraph.finite_support_coeff`). The edges form any type: the paper's edges are finitely
  or countably many, and here the edges of nonzero weight are, by the finiteness condition,
  while edges of weight `0` add nothing to any sum. A finite graph with weights `ω` in `k` is
  read with the weights `ω z` (`GradedGraph.ofFinite`);
- the total weight from `v` to `v'` (`GradedGraph.totalWeight`) is the sum of the weights of the
  edges from `v` to `v'`, and the merged graph `Ĝ` (`GradedGraph.merged`) has one edge from `v`
  to `v'` when `G` has one, of that total weight;
- the alternating paths of `F` and `G` (`GradedGraph.AltPath`) are the nonempty lists of edges in
  which each edge follows the one before (`Words.Follows`), and the graph execution `F ⋈ G`
  (`GradedGraph.graphExecution`) has the vertices `V(F) ∆ V(G)` and, as edges from `v` to `v'`,
  the alternating paths from `v` to `v'` (`GradedGraph.ExecEdge`), with the products of the
  weights of their edges;
- the alternating 1-circuits are Seiller's (`Words.Circuit`), at the products of the weights of
  their edges (`Words.circuitWeight`), and the graded measurement is
  `⟦F, G⟧_z = ∑_ξ -log(1 - ω(ξ))` (`GradedGraph.gradedMeasurement`), with `-log(1 - a)` the
  series `MatrixSeries.negLogOneSub`, in `z k[[z]]`
  (`GradedGraph.constantCoeff_gradedMeasurement`).

Sums over edges and circuits are taken in each degree, as `∑ᶠ`; each coefficient is a sum over
the finitely many edges or circuits of order at most `n` (`GradedGraph.coeff_totalWeight`,
`GradedGraph.coeff_gradedMeasurement`), so no value rests on a sum over an infinite support.

Lemma A.15, first sentence: only finitely many alternating paths and 1-circuits have a weight of
order at most `n` (`GradedGraph.finite_altPath_order_le`, `GradedGraph.finite_circuit_order_le`);
so `F ⋈ G` and `Ĝ` are graded graphs, and in each degree `⟦F, G⟧_z` has finitely many nonzero
terms (`GradedGraph.finite_support_coeff_negLogOneSub`). The field of the paper is any
commutative ring here, a `ℚ`-algebra for the measurement. The rest of Lemma A.15, on weights with
nonnegative coefficients and their values at `1`, is not formalised here.

The package declarations used are, from `TranscendentalSyntaxMathlib/Analysis/`:
`Words.WeightedGraph`, `Words.WeightedGraph.src`, `Words.WeightedGraph.tgt`,
`Words.WeightedGraph.weight`, `Words.WeightedGraph.MergedEdge`, `Words.Follows`, `Words.Circuit`
and `Words.circuitWeight` (`InteractionGraphs.lean`), and `Words.weight_coe` and `Words.coe_out`
(`PrimitiveWords.lean`); and from `TranscendentalSyntaxMathlib/Algebra/Matrix/FormalLogDet.lean`,
in the namespace `MatrixSeries`: `negLogOneSub` and `coeff_negLogOneSub`. No core declaration is
used.
-/

namespace Contraction

open PowerSeries

/-- A graded graph (Definition 7.11): a graph of Definition 7.10(1) on a finite set of vertices
`V(G)`, with weights in `z k[[z]]`, only finitely many of them of order at most `n`, for each
`n`. -/
structure GradedGraph (k V E : Type*) [CommRing k] extends
    Words.WeightedGraph V E (PowerSeries k) where
  /-- The vertices `V(G)`. -/
  vertices : Finset V
  /-- Each edge starts at a vertex of the graph. -/
  src_mem : ∀ e, src e ∈ vertices
  /-- Each edge ends at a vertex of the graph. -/
  tgt_mem : ∀ e, tgt e ∈ vertices
  /-- The weights lie in `z k[[z]]`. -/
  constantCoeff_weight : ∀ e, constantCoeff (weight e) = 0
  /-- Only finitely many weights have order at most `n`, for each `n`. -/
  finite_order_le : ∀ n : ℕ, {e | (weight e).order ≤ n}.Finite

namespace GradedGraph

variable {k V E E' : Type*} [CommRing k]

/-- In each degree only finitely many weights of a graded graph have a nonzero coefficient. -/
theorem finite_support_coeff (G : GradedGraph k V E) (n : ℕ) :
    (Function.support fun e => coeff n (G.weight e)).Finite :=
  (G.finite_order_le n).subset fun _ he => order_le n (Function.mem_support.1 he)

/-- A finite graph with weights `ω` in `k`, read with the weights `ω z`, so that `z` counts the
edges (Definition 7.11). -/
noncomputable def ofFinite [Finite E] (G : Words.WeightedGraph V E k) (vertices : Finset V)
    (hsrc : ∀ e, G.src e ∈ vertices) (htgt : ∀ e, G.tgt e ∈ vertices) : GradedGraph k V E where
  src := G.src
  tgt := G.tgt
  weight e := C (G.weight e) * X
  vertices := vertices
  src_mem := hsrc
  tgt_mem := htgt
  constantCoeff_weight _ := by simp
  finite_order_le _ := Set.toFinite _

/-! ## Total weights and merging -/

/-- The total weight from `v` to `v'` (Definition 7.11): the sum of the weights of the edges from
`v` to `v'`, in each degree a finite sum (`coeff_totalWeight`). -/
noncomputable def totalWeight (G : GradedGraph k V E) (v v' : V) : PowerSeries k :=
  PowerSeries.mk fun n => ∑ᶠ (e : E) (_ : G.src e = v ∧ G.tgt e = v'), coeff n (G.weight e)

/-- The coefficient of degree `n` of the total weight from `v` to `v'` is the sum over the
finitely many edges from `v` to `v'` of order at most `n`. -/
theorem coeff_totalWeight [DecidableEq V] (G : GradedGraph k V E) (v v' : V) (n : ℕ) :
    coeff n (G.totalWeight v v') = ∑ e ∈ (G.finite_order_le n).toFinset,
      if G.src e = v ∧ G.tgt e = v' then coeff n (G.weight e) else 0 := by
  rw [totalWeight, coeff_mk]
  simp_rw [finsum_eq_if]
  refine finsum_eq_sum_of_support_subset _ fun e he => ?_
  rw [Function.mem_support] at he
  split_ifs at he with h
  · simpa using order_le n he
  · exact absurd rfl he

/-- A total weight has no constant term. -/
theorem constantCoeff_totalWeight (G : GradedGraph k V E) (v v' : V) :
    constantCoeff (G.totalWeight v v') = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, totalWeight, coeff_mk]
  simp [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_weight]

/-- The merged graph has finitely many edges, at most one for each pair of vertices. -/
instance finite_mergedEdge (G : GradedGraph k V E) : Finite G.toWeightedGraph.MergedEdge := by
  refine Finite.of_injective (β := ↥(G.vertices ×ˢ G.vertices)) (fun p => ⟨p.1, ?_⟩) ?_
  · obtain ⟨e, h1, h2⟩ := p.2
    exact Finset.mem_product.2 ⟨h1 ▸ G.src_mem e, h2 ▸ G.tgt_mem e⟩
  · intro p q h
    exact Subtype.ext (by simpa using h)

/-- The merged graph `Ĝ` (Definitions 7.10(1) and 7.11): one edge from `v` to `v'` when `G` has
an edge from `v` to `v'`, with the total weight from `v` to `v'`. -/
noncomputable def merged (G : GradedGraph k V E) :
    GradedGraph k V G.toWeightedGraph.MergedEdge where
  src p := p.1.1
  tgt p := p.1.2
  weight p := G.totalWeight p.1.1 p.1.2
  vertices := G.vertices
  src_mem p := by
    obtain ⟨e, h, -⟩ := p.2
    exact h ▸ G.src_mem e
  tgt_mem p := by
    obtain ⟨e, -, h⟩ := p.2
    exact h ▸ G.tgt_mem e
  constantCoeff_weight p := G.constantCoeff_totalWeight _ _
  finite_order_le _ := Set.toFinite _

/-! ## Orders of products -/

/-- A product of series without constant term has order at least the number of its factors, and
at least the order of each factor. -/
theorem le_order_prod_list {l : List (PowerSeries k)} (hl : ∀ a ∈ l, constantCoeff a = 0) :
    (l.length : ℕ∞) ≤ l.prod.order ∧ ∀ a ∈ l, a.order ≤ l.prod.order := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 1 ≤ a.order := one_le_order_iff_constCoeff_eq_zero.2 (hl a List.mem_cons_self)
    obtain ⟨h1, h2⟩ := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    have hmul := le_order_mul a l.prod
    rw [List.prod_cons]
    refine ⟨?_, fun b hb => ?_⟩
    · calc ((a :: l).length : ℕ∞) = 1 + l.length := by
            rw [List.length_cons, Nat.cast_succ, add_comm]
        _ ≤ a.order + l.prod.order := add_le_add ha h1
        _ ≤ (a * l.prod).order := hmul
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact le_self_add.trans hmul
      · exact ((h2 b hb).trans le_add_self).trans hmul

/-- The lists of length at most `n` with entries in a finite set are finitely many. -/
theorem finite_lists_length_le {α : Type*} {s : Set α} (hs : s.Finite) (n : ℕ) :
    {l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ s}.Finite := by
  have : Finite s := hs.to_subtype
  refine ((List.finite_length_le s n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hn, hl⟩
  refine ⟨l.pmap Subtype.mk hl, by simpa using hn, ?_⟩
  simp [List.map_pmap]

/-- The edges of `F` and of `G` of order at most `n`, finitely many. -/
theorem finite_sum_order_le (F : GradedGraph k V E) (G : GradedGraph k V E') (n : ℕ) :
    {x : E ⊕ E' | (Sum.elim F.weight G.weight x).order ≤ n}.Finite := by
  have h : {x : E ⊕ E' | (Sum.elim F.weight G.weight x).order ≤ n} =
      Sum.inl '' {e | (F.weight e).order ≤ n} ∪ Sum.inr '' {e | (G.weight e).order ≤ n} := by
    ext x
    rcases x with e | e <;> simp
  rw [h]
  exact ((F.finite_order_le n).image _).union ((G.finite_order_le n).image _)

/-- The weights of the edges of `F` and `G` have no constant term. -/
theorem constantCoeff_sum_elim (F : GradedGraph k V E) (G : GradedGraph k V E') (x : E ⊕ E') :
    constantCoeff (Sum.elim F.weight G.weight x) = 0 := by
  rcases x with e | e
  · exact F.constantCoeff_weight e
  · exact G.constantCoeff_weight e

/-- A list of edges of `F` and `G` whose product of weights has order at most `n` has at most `n`
edges, each of order at most `n`. -/
theorem mem_lists_of_order_prod_le (F : GradedGraph k V E) (G : GradedGraph k V E')
    {l : List (E ⊕ E')} {n : ℕ} (h : (l.map (Sum.elim F.weight G.weight)).prod.order ≤ n) :
    l.length ≤ n ∧ ∀ x ∈ l, x ∈ {x : E ⊕ E' | (Sum.elim F.weight G.weight x).order ≤ n} := by
  have hc : ∀ a ∈ l.map (Sum.elim F.weight G.weight), constantCoeff a = 0 := by
    intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    exact constantCoeff_sum_elim F G x
  obtain ⟨h1, h2⟩ := le_order_prod_list hc
  refine ⟨?_, fun x hx => (h2 _ (List.mem_map_of_mem hx)).trans h⟩
  have := h1.trans h
  simpa using this

/-! ## Alternating paths and graph execution -/

/-- The alternating paths of `F` and `G` (Definitions 7.10(2) and (3), read in Definition 7.11):
the nonempty lists of edges of `F` and `G` in which each edge follows the one before. -/
abbrev AltPath (F : GradedGraph k V E) (G : GradedGraph k V E') : Type _ :=
  {l : List (E ⊕ E') // l ≠ [] ∧ l.IsChain (Words.Follows F.toWeightedGraph G.toWeightedGraph)}

namespace AltPath

variable {F : GradedGraph k V E} {G : GradedGraph k V E'}

/-- Where an alternating path starts: at the source of its first edge. -/
def src (ξ : AltPath F G) : V := Sum.elim F.src G.src (ξ.1.head ξ.2.1)

/-- Where an alternating path ends: at the target of its last edge. -/
def tgt (ξ : AltPath F G) : V := Sum.elim F.tgt G.tgt (ξ.1.getLast ξ.2.1)

/-- The weight of an alternating path: the product of the weights of its edges. -/
noncomputable def weight (ξ : AltPath F G) : PowerSeries k :=
  (ξ.1.map (Sum.elim F.weight G.weight)).prod

/-- The weight of an alternating path has no constant term. -/
theorem constantCoeff_weight (ξ : AltPath F G) : constantCoeff ξ.weight = 0 := by
  obtain ⟨l, hl, hc⟩ := ξ
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    simp only [weight, List.map_cons, List.prod_cons, map_mul, constantCoeff_sum_elim, zero_mul]

end AltPath

/-- **Lemma A.15**, first sentence, for paths: only finitely many alternating paths of `F` and `G`
have a weight of order at most `n`. -/
theorem finite_altPath_order_le (F : GradedGraph k V E) (G : GradedGraph k V E') (n : ℕ) :
    {ξ : AltPath F G | ξ.weight.order ≤ n}.Finite :=
  ((finite_lists_length_le (finite_sum_order_le F G n) n).preimage
    Subtype.val_injective.injOn).subset fun _ hξ => mem_lists_of_order_prod_le F G hξ

/-- The edges of the graph execution `F ⋈ G` (Definition 7.10(4), read in Definition 7.11): the
alternating paths that start and end in `V(F) ∆ V(G)`. -/
abbrev ExecEdge [DecidableEq V] (F : GradedGraph k V E) (G : GradedGraph k V E') : Type _ :=
  {ξ : AltPath F G // ξ.src ∈ symmDiff F.vertices G.vertices ∧
    ξ.tgt ∈ symmDiff F.vertices G.vertices}

/-- The graph execution `F ⋈ G` (Definition 7.10(4), read in Definition 7.11): the vertices
`V(F) ∆ V(G)` and, as edges from `v` to `v'`, the alternating paths from `v` to `v'`, with the
products of the weights of their edges; a graded graph by Lemma A.15
(`finite_altPath_order_le`). -/
noncomputable def graphExecution [DecidableEq V] (F : GradedGraph k V E)
    (G : GradedGraph k V E') : GradedGraph k V (ExecEdge F G) where
  src ξ := ξ.1.src
  tgt ξ := ξ.1.tgt
  weight ξ := ξ.1.weight
  vertices := symmDiff F.vertices G.vertices
  src_mem ξ := ξ.2.1
  tgt_mem ξ := ξ.2.2
  constantCoeff_weight ξ := ξ.1.constantCoeff_weight
  finite_order_le n := (finite_altPath_order_le F G n).preimage Subtype.val_injective.injOn

/-! ## Circuits and the graded measurement -/

/-- **Lemma A.15**, first sentence, for circuits: only finitely many alternating 1-circuits of `F`
and `G` have a weight of order at most `n`. -/
theorem finite_circuit_order_le (F : GradedGraph k V E) (G : GradedGraph k V E') (n : ℕ) :
    {ξ : Words.Circuit F.toWeightedGraph G.toWeightedGraph |
      (Words.circuitWeight ξ).order ≤ n}.Finite := by
  refine (((finite_lists_length_le (finite_sum_order_le F G n) n).image
    (fun l : List (E ⊕ E') => (l : Cycle (E ⊕ E')))).preimage
      Subtype.val_injective.injOn).subset ?_
  intro ξ hξ
  refine ⟨Quotient.out ξ.1, mem_lists_of_order_prod_le F G ?_, Words.coe_out ξ.1⟩
  have hw : Words.circuitWeight ξ =
      ((Quotient.out ξ.1 : List (E ⊕ E')).map (Sum.elim F.weight G.weight)).prod := by
    rw [Words.circuitWeight, ← Words.weight_coe, Words.coe_out]
  rw [← hw]
  exact hξ

variable [Algebra ℚ k]

/-- If the coefficient of degree `n` of `-log(1 - a)` is not zero, then `a` has order at most
`n`. -/
theorem order_le_of_coeff_negLogOneSub_ne_zero {a : PowerSeries k} {n : ℕ}
    (h : coeff n (MatrixSeries.negLogOneSub a) ≠ 0) : a.order ≤ n := by
  by_contra hlt
  rw [not_le] at hlt
  apply h
  rw [MatrixSeries.coeff_negLogOneSub]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hj
  · rfl
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [coeff_of_lt_order, mul_zero]
    calc (n : ℕ∞) < a.order := hlt
      _ ≤ (j' + 1) • a.order := by
        rw [succ_nsmul]
        exact le_add_self
      _ ≤ (a ^ (j' + 1)).order := le_order_pow a (j' + 1)

/-- The graded measurement `⟦F, G⟧_z = ∑_ξ -log(1 - ω(ξ))` over the alternating 1-circuits
(Definition 7.11), in each degree a finite sum (`coeff_gradedMeasurement`). -/
noncomputable def gradedMeasurement (F : GradedGraph k V E) (G : GradedGraph k V E') :
    PowerSeries k :=
  PowerSeries.mk fun n => ∑ᶠ ξ : Words.Circuit F.toWeightedGraph G.toWeightedGraph,
    coeff n (MatrixSeries.negLogOneSub (Words.circuitWeight ξ))

/-- **Lemma A.15**, first sentence, for the measurement: in each degree the graded measurement has
finitely many nonzero terms. -/
theorem finite_support_coeff_negLogOneSub (F : GradedGraph k V E) (G : GradedGraph k V E')
    (n : ℕ) : (Function.support fun ξ : Words.Circuit F.toWeightedGraph G.toWeightedGraph =>
      coeff n (MatrixSeries.negLogOneSub (Words.circuitWeight ξ))).Finite :=
  (finite_circuit_order_le F G n).subset fun _ hξ =>
    order_le_of_coeff_negLogOneSub_ne_zero (Function.mem_support.1 hξ)

/-- The coefficient of degree `n` of the graded measurement is the sum over the finitely many
alternating 1-circuits of order at most `n`. -/
theorem coeff_gradedMeasurement (F : GradedGraph k V E) (G : GradedGraph k V E') (n : ℕ) :
    coeff n (gradedMeasurement F G) = ∑ ξ ∈ (finite_circuit_order_le F G n).toFinset,
      coeff n (MatrixSeries.negLogOneSub (Words.circuitWeight ξ)) := by
  rw [gradedMeasurement, coeff_mk]
  refine finsum_eq_sum_of_support_subset _ fun ξ hξ => ?_
  simpa using order_le_of_coeff_negLogOneSub_ne_zero (Function.mem_support.1 hξ)

/-- The graded measurement lies in `z k[[z]]` (Definition 7.11). -/
theorem constantCoeff_gradedMeasurement (F : GradedGraph k V E) (G : GradedGraph k V E') :
    constantCoeff (gradedMeasurement F G) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, gradedMeasurement, coeff_mk]
  simp [MatrixSeries.coeff_negLogOneSub]

end GradedGraph

end Contraction
