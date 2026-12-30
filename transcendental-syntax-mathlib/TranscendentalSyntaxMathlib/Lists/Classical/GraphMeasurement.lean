import TranscendentalSyntaxMathlib.Lists.Classical.GraphEncodings
import TranscendentalSyntaxMathlib.Algebra.Matrix.ClosedWalks
import TranscendentalSyntaxMathlib.Analysis.ClosedChains
import TranscendentalSyntaxMathlib.Algebra.PowerSeries

/-!
# The measurement of two graphs, read off their encodings

Paper II, Theorem 7.14 (ALG-106), the determinant step of its proof: for an encoding of a family
of graded graphs without triple vertices and two distinct graphs `G` and `H` of it,
`-log det(1 - Ω_AA)` is the graded measurement `⟦G, H⟧_z`, where `Ω` is the matrix of their edges
on a finite set of symbols that contains theirs and `A` is their cut. Theorem 7.6
(`hide_seriesOfEdges`) gives `-log det(1 - Ω_AA)` as the coefficient of the empty configuration in
`(enc G + enc H)_A` once `enc G + enc H` is written as the series of `Ω`; that identification is
not proved here.

- The tail and head symbols of the edges of the union of the two graphs
  (`GradedGraph.Encoding.unionTailSym`, `GradedGraph.Encoding.unionHeadSym`): the head symbol of an
  edge is the tail symbol of another exactly when the second follows the first in an alternating
  path (`GradedGraph.Encoding.unionHeadSym_eq_unionTailSym_iff`, from Lemma 7.13(1)), and it then
  lies in the cut (`GradedGraph.Encoding.unionHeadSym_mem_cut`).
- The matrix `Ω` of the edges on a finite set of symbols (`GradedGraph.Encoding.symbolMatrix`),
  whose entries have no constant term (`GradedGraph.Encoding.constantCoeff_symbolMatrix`).
- The two logarithms of the package agree: for a series `h` with constant coefficient `1`,
  `-seriesLog h = negLogOneSub (1 - h)` (`neg_seriesLog_eq_negLogOneSub`). This module is the
  first to import both.
- The determinant step (`GradedGraph.Encoding.neg_seriesLog_det_symbolMatrix`). By
  `MatrixSeries.harmonic_eq_negLogDet`, `-log det(1 - Ω_AA)` is the harmonic trace
  `∑_{k ≥ 1} tr(Ω_AA^k) / k`. In degree `N`, `Ω_AA` agrees with the weight matrix of the finitely
  many edges of order at most `N` whose symbols lie in the cut
  (`MatrixSeries.coeff_harmonic_congr`). The harmonic trace of that matrix expands over closed
  walks (`MatrixSeries.coeff_harmonic_weightMatrix`), which group by primitive cycles
  (`Words.sum_range_finsum_closedChain`). Along the inclusion of these edges, the primitive cycles
  are, by Lemma 7.13, the alternating 1-circuits of order at most `N`, with the same weights
  (`Words.cycleMap_injective`, `Words.isPrimitiveCycle_map`, `Words.weight_map`): each edge of
  such a circuit has a successor and a predecessor in it (`Words.exists_rel_of_chain`), so its
  symbols lie in the cut.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/Classical/`:
`GradedGraph`, `GradedGraph.toWeightedGraph`, `GradedGraph.constantCoeff_sum_elim`,
`GradedGraph.finite_sum_order_le`, `GradedGraph.mem_lists_of_order_prod_le`,
`GradedGraph.order_le_of_coeff_negLogOneSub_ne_zero` and `GradedGraph.gradedMeasurement`
(`GradedGraphs.lean`), and `GradedGraph.NoTripleVertices`, `GradedGraph.Encoding`,
`GradedGraph.Encoding.tailSym`, `GradedGraph.Encoding.headSym`, `GradedGraph.Encoding.cut`,
`GradedGraph.Encoding.headSym_eq_tailSym_iff` and
`GradedGraph.Encoding.mem_cut_iff_of_headSym_eq_tailSym` (`GraphEncodings.lean`); from
`TranscendentalSyntaxMathlib/Analysis/`: `Words.WeightedGraph.weight`, `Words.Follows`,
`Words.Circuit` and `Words.circuitWeight` (`InteractionGraphs.lean`), `Words.IsPrimitiveCycle`,
`Words.weight`, `Words.weight_coe`, `Words.exists_coe`, `Words.isPrimitiveCycle_map`,
`Words.cycleMap_injective` and `Words.weight_map` (`PrimitiveWords.lean`), and
`Words.exists_rel_of_chain` and `Words.sum_range_finsum_closedChain` (`ClosedChains.lean`); and
from `TranscendentalSyntaxMathlib/Algebra/`: `seriesLog` and `coeff_seriesLog`
(`PowerSeries.lean`), `MatrixSeries.negLogOneSub`, `MatrixSeries.coeff_negLogOneSub`,
`MatrixSeries.constantCoeff_det_one_sub` and `MatrixSeries.harmonic_eq_negLogDet`
(`Matrix/FormalLogDet.lean`), and `CyclicWord.Trace.weightMatrix`,
`CyclicWord.Trace.weightMatrix_apply`, `MatrixSeries.coeff_harmonic_congr`,
`MatrixSeries.coeff_harmonic_weightMatrix` and `MatrixSeries.coeff_negLogOneSub_eq_sum_range`
(`Matrix/ClosedWalks.lean`). No core declaration is used.
-/

open PowerSeries

universe u

namespace Contraction

/-- The two logarithms of the package agree: for a series `H` with constant coefficient `1`,
`-seriesLog H` is `negLogOneSub (1 - H)`, the series `-log(1 - a)` at `a = 1 - H`. The lemma lives
here because this module is the first to import both `Algebra/PowerSeries.lean` and
`Algebra/Matrix/FormalLogDet.lean`. -/
theorem neg_seriesLog_eq_negLogOneSub {B : Type*} [CommRing B] [Algebra ℚ B] {H : PowerSeries B}
    (hH : constantCoeff H = 1) : -seriesLog H = MatrixSeries.negLogOneSub (1 - H) := by
  ext n
  rw [map_neg, coeff_seriesLog hH, MatrixSeries.coeff_negLogOneSub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · simp [hj]
  · rw [ite_eq_right hj, ite_eq_right hj, show H - 1 = -(1 - H) by ring, neg_pow (1 - H) j,
      show ((-1 : PowerSeries B) ^ j) = C (algebraMap ℚ B ((-1) ^ j)) by simp, coeff_C_mul,
      ← mul_assoc, ← map_mul, ← neg_mul, ← map_neg]
    congr 2
    rw [div_mul_eq_mul_div, ← pow_add, show j + 1 + j = 2 * j + 1 by ring, pow_succ, pow_mul,
      neg_one_sq, one_pow, one_mul, neg_div, neg_neg, one_div]

namespace GradedGraph
namespace Encoding

variable {k V D : Type*} [CommRing k] {E : D → Type*} {G : (d : D) → GradedGraph k V (E d)}
  {Symbol : Type u} (enc : Encoding G Symbol) (d₀ d₁ : D)

/-- The tail symbol of an edge of the union of the graphs `d₀` and `d₁` (Definition 7.12). -/
noncomputable abbrev unionTailSym : E d₀ ⊕ E d₁ → Symbol :=
  Sum.elim (enc.tailSym (d := d₀)) (enc.tailSym (d := d₁))

/-- The head symbol of an edge of the union of the graphs `d₀` and `d₁` (Definition 7.12). -/
noncomputable abbrev unionHeadSym : E d₀ ⊕ E d₁ → Symbol :=
  Sum.elim (enc.headSym (d := d₀)) (enc.headSym (d := d₁))

variable {d₀ d₁}

/-- **Lemma 7.13(1)** for two distinct graphs: the head symbol of an edge `x` is the tail symbol of
an edge `y` exactly when `y` follows `x` in an alternating path. -/
theorem unionHeadSym_eq_unionTailSym_iff (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    (x y : E d₀ ⊕ E d₁) :
    enc.unionHeadSym d₀ d₁ x = enc.unionTailSym d₀ d₁ y ↔
      Words.Follows (G d₀).toWeightedGraph (G d₁).toWeightedGraph x y := by
  rcases x with e | e <;> rcases y with e' | e'
  · simp [Words.Follows, enc.headSym_eq_tailSym_iff hG]
  · simp [Words.Follows, enc.headSym_eq_tailSym_iff hG, h01]
  · simp [Words.Follows, enc.headSym_eq_tailSym_iff hG, Ne.symm h01]
  · simp [Words.Follows, enc.headSym_eq_tailSym_iff hG]

/-- If an edge `y` follows an edge `x` in an alternating path, the head symbol of `x`, which is the
tail symbol of `y`, lies in the cut. -/
theorem unionHeadSym_mem_cut (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁) {x y : E d₀ ⊕ E d₁}
    (h : Words.Follows (G d₀).toWeightedGraph (G d₁).toWeightedGraph x y) :
    enc.unionHeadSym d₀ d₁ x ∈ enc.cut d₀ d₁ := by
  have hxy := (enc.unionHeadSym_eq_unionTailSym_iff hG h01 x y).2 h
  rcases x with e | e <;> rcases y with e' | e'
  · simp [Words.Follows] at h
  · exact (enc.mem_cut_iff_of_headSym_eq_tailSym hG hxy h01).2 (Or.inl ⟨rfl, rfl⟩)
  · exact (enc.mem_cut_iff_of_headSym_eq_tailSym hG hxy h01).2 (Or.inr ⟨rfl, rfl⟩)
  · simp [Words.Follows] at h

variable (d₀ d₁)

open Classical in
/-- The matrix `Ω` of the edges of the graphs `d₀` and `d₁` on a finite set `T` of symbols
(Definition 7.5, for the encodings of Definition 7.12): at `(s, s')`, the sum of the weights of the
edges with tail symbol `s` and head symbol `s'`, a sum taken in each degree. -/
noncomputable def symbolMatrix (T : Finset Symbol) : Matrix T T (PowerSeries k) :=
  fun s s' => PowerSeries.mk fun n => ∑ᶠ x : E d₀ ⊕ E d₁,
    if enc.unionTailSym d₀ d₁ x = s ∧ enc.unionHeadSym d₀ d₁ x = s' then
      coeff n (Sum.elim (G d₀).weight (G d₁).weight x) else 0

/-- The entries of the matrix of the edges have no constant term. -/
theorem constantCoeff_symbolMatrix (T : Finset Symbol) (s s' : T) :
    constantCoeff (enc.symbolMatrix d₀ d₁ T s s') = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, symbolMatrix, coeff_mk]
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_sum_elim, ite_self]

open Classical in
/-- The determinant step of the proof of **Theorem 7.14**: for two distinct graphs of a family
without vertices in three graphs, and a finite set `T` of symbols that contains those of their
edges, `-log det(1 - Ω_AA)` is the graded measurement `⟦G, H⟧_z`, where `Ω` is the matrix of their
edges on `T` and `A` their cut. -/
theorem neg_seriesLog_det_symbolMatrix [Algebra ℚ k] (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    {T : Finset Symbol} (hT : ∀ x, enc.unionTailSym d₀ d₁ x ∈ T ∧ enc.unionHeadSym d₀ d₁ x ∈ T) :
    -seriesLog (1 - (enc.symbolMatrix d₀ d₁ T).submatrix
        (Subtype.val : {s : T // s.1 ∈ enc.cut d₀ d₁} → T) Subtype.val).det =
      gradedMeasurement (G d₀) (G d₁) := by
  set M := (enc.symbolMatrix d₀ d₁ T).submatrix
    (Subtype.val : {s : T // s.1 ∈ enc.cut d₀ d₁} → T) Subtype.val with hMdef
  have hM : ∀ i j, constantCoeff (M i j) = 0 := fun i j =>
    enc.constantCoeff_symbolMatrix d₀ d₁ T _ _
  rw [neg_seriesLog_eq_negLogOneSub (MatrixSeries.constantCoeff_det_one_sub M hM),
    ← MatrixSeries.harmonic_eq_negLogDet M hM]
  ext N
  set w : E d₀ ⊕ E d₁ → PowerSeries k := Sum.elim (G d₀).weight (G d₁).weight with hw
  -- The edges of order at most `N` whose symbols lie in the cut, finitely many.
  let I := {x : E d₀ ⊕ E d₁ // (w x).order ≤ N ∧ enc.unionTailSym d₀ d₁ x ∈ enc.cut d₀ d₁ ∧
    enc.unionHeadSym d₀ d₁ x ∈ enc.cut d₀ d₁}
  have hfin : {x : E d₀ ⊕ E d₁ | (w x).order ≤ N ∧ enc.unionTailSym d₀ d₁ x ∈ enc.cut d₀ d₁ ∧
      enc.unionHeadSym d₀ d₁ x ∈ enc.cut d₀ d₁}.Finite :=
    (finite_sum_order_le (G d₀) (G d₁) N).subset fun _ hx => hx.1
  have : Finite I := hfin.to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  let tail : I → {s : T // s.1 ∈ enc.cut d₀ d₁} := fun x => ⟨⟨_, (hT x.1).1⟩, x.2.2.1⟩
  let head : I → {s : T // s.1 ∈ enc.cut d₀ d₁} := fun x => ⟨⟨_, (hT x.1).2⟩, x.2.2.2⟩
  let wI : I → PowerSeries k := fun x => w x.1
  have hwI : ∀ x, constantCoeff (wI x) = 0 := fun x => constantCoeff_sum_elim _ _ x.1
  rw [MatrixSeries.coeff_harmonic_congr (B := CyclicWord.Trace.weightMatrix tail head wI) ?trunc,
    MatrixSeries.coeff_harmonic_weightMatrix]
  case trunc =>
    intro i j m hm
    rw [CyclicWord.Trace.weightMatrix_apply, map_sum]
    simp only [hMdef, Matrix.submatrix_apply, symbolMatrix, coeff_mk]
    rw [finsum_eq_sum_of_support_subset _ (s := (Finset.univ.filter
      fun e : I => tail e = i ∧ head e = j).map (Function.Embedding.subtype _)) ?_,
      Finset.sum_map]
    · refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨hti, hhj⟩ := (Finset.mem_filter.1 he).2
      rw [Function.Embedding.coe_subtype,
        ite_eq_left ⟨congrArg (fun s => s.1.1) hti, congrArg (fun s => s.1.1) hhj⟩]
    · intro x hx
      rw [Function.mem_support] at hx
      by_cases hc : enc.unionTailSym d₀ d₁ x = i.1.1 ∧ enc.unionHeadSym d₀ d₁ x = j.1.1
      · rw [ite_eq_left hc] at hx
        have hord : (w x).order ≤ N := (order_le m hx).trans (by exact_mod_cast hm)
        have hti : enc.unionTailSym d₀ d₁ x ∈ enc.cut d₀ d₁ := by rw [hc.1]; exact i.2
        have hhj : enc.unionHeadSym d₀ d₁ x ∈ enc.cut d₀ d₁ := by rw [hc.2]; exact j.2
        refine Finset.mem_coe.2 (Finset.mem_map.2 ⟨⟨x, hord, hti, hhj⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩)
        · exact Subtype.ext (Subtype.ext hc.1)
        · exact Subtype.ext (Subtype.ext hc.2)
      · rw [ite_eq_right hc] at hx
        exact absurd rfl hx
  refine (Words.sum_range_finsum_closedChain (fun e e' : I => head e = tail e') wI hwI N).trans ?_
  rw [gradedMeasurement, coeff_mk]
  simp_rw [← MatrixSeries.coeff_negLogOneSub_eq_sum_range]
  -- Carry the primitive cycles of closed walks to the alternating 1-circuits.
  have hR : ∀ e e' : I, head e = tail e' ↔
      Words.Follows (G d₀).toWeightedGraph (G d₁).toWeightedGraph e.1 e'.1 := fun e e' => by
    rw [← enc.unionHeadSym_eq_unionTailSym_iff hG h01]
    exact ⟨fun h => congrArg (fun s => s.1.1) h, fun h => Subtype.ext (Subtype.ext h)⟩
  let φ : {c : Cycle I // c.Chain (fun e e' => head e = tail e') ∧ Words.IsPrimitiveCycle c} →
      Words.Circuit (G d₀).toWeightedGraph (G d₁).toWeightedGraph := fun c =>
    ⟨c.1.map Subtype.val, (Cycle.chain_map Subtype.val).2 (c.2.1.imp fun e e' h => (hR e e').1 h),
      (Words.isPrimitiveCycle_map Subtype.val_injective c.1).2 c.2.2⟩
  have hφ : Function.Injective φ := fun c c' h =>
    Subtype.ext (Words.cycleMap_injective Subtype.val_injective (congrArg Subtype.val h))
  have hwφ : ∀ c, Words.circuitWeight (φ c) = Words.weight wI c.1 := fun c => by
    simp only [Words.circuitWeight, φ]
    rw [Words.weight_map]
    rfl
  have hsupp : Function.support (fun ξ : Words.Circuit (G d₀).toWeightedGraph
      (G d₁).toWeightedGraph => coeff N (MatrixSeries.negLogOneSub (Words.circuitWeight ξ))) ⊆
      Set.range φ := by
    intro ξ hξ
    have hord := order_le_of_coeff_negLogOneSub_ne_zero (Function.mem_support.1 hξ)
    obtain ⟨l, hl⟩ := Words.exists_coe ξ.1
    have hw' : Words.circuitWeight ξ = (l.map w).prod := by
      rw [Words.circuitWeight, ← hl, Words.weight_coe]
    have hlo := (mem_lists_of_order_prod_le (G d₀) (G d₁) (by rw [← hw']; exact hord)).2
    have hmem : ∀ x ∈ l, (w x).order ≤ N ∧ enc.unionTailSym d₀ d₁ x ∈ enc.cut d₀ d₁ ∧
        enc.unionHeadSym d₀ d₁ x ∈ enc.cut d₀ d₁ := by
      intro x hx
      have hxs : x ∈ ξ.1 := by rw [← hl]; exact Cycle.mem_coe_iff.2 hx
      obtain ⟨⟨y, -, hxy⟩, ⟨z, -, hzx⟩⟩ := Words.exists_rel_of_chain ξ.2.1 hxs
      refine ⟨hlo x hx, ?_, enc.unionHeadSym_mem_cut hG h01 hxy⟩
      rw [← (enc.unionHeadSym_eq_unionTailSym_iff hG h01 z x).2 hzx]
      exact enc.unionHeadSym_mem_cut hG h01 hzx
    lift l to List I using hmem
    refine ⟨⟨(l : Cycle I), ?_, ?_⟩, Subtype.ext ?_⟩
    · have h := ξ.2.1
      rw [← hl, ← Cycle.map_coe, Cycle.chain_map] at h
      exact h.imp fun e e' h => (hR e e').2 h
    · have h := ξ.2.2
      rw [← hl, ← Cycle.map_coe] at h
      exact (Words.isPrimitiveCycle_map Subtype.val_injective _).1 h
    · simp only [φ]
      rw [Cycle.map_coe]
      exact hl
  rw [← finsum_mem_univ (fun ξ : Words.Circuit (G d₀).toWeightedGraph (G d₁).toWeightedGraph =>
      coeff N (MatrixSeries.negLogOneSub (Words.circuitWeight ξ))),
    ← finsum_mem_inter_support_eq' _ (Set.range φ) Set.univ
      (fun ξ hξ => ⟨fun _ => Set.mem_univ _, fun _ => hsupp hξ⟩),
    finsum_mem_range hφ]
  exact finsum_congr fun c => by rw [hwφ c]

end Encoding
end GradedGraph

end Contraction
