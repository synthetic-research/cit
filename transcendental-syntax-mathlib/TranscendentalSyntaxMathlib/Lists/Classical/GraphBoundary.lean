import TranscendentalSyntaxMathlib.Lists.Classical.GraphMeasurement

/-!
# The boundary of two graphs, read off their encodings

Paper II, Theorem 7.14 (ALG-106), the boundary step of its proof: for an encoding of a family of
graded graphs without triple vertices and two distinct graphs `G` and `H` of it, the effective
boundary `Ω^∂ = Ω_∂∂ + Ω_∂A (1 - Ω_AA)⁻¹ Ω_A∂` has at `(f, g)` the sum of the weights of the edges
`ξ` of the graph execution `G ⋈ H` with `f = f_ξ` and `g = g_ξ`, the tail symbol of the first edge
of `ξ` and the head symbol of its last edge. Here `Ω` is the matrix of the edges of `G` and `H` on
a finite set of symbols that contains theirs, `A` is their cut, and `∂` stands for the symbols
outside the cut.

The paper expands `(1 - Ω_AA)⁻¹` into the sequences of edges whose consecutive symbols agree and
lie in the cut, which Lemma 7.13 identifies with the alternating paths. Here the matrix `P` of all
the alternating paths, indexed by their tail and head symbols, satisfies the first-step equation
`P = Ω + Ω_{·A} P_{A·}`: a path is one edge, or an edge followed by a path, the symbol between them
lying in the cut. The elimination lemma `MatrixSeries.submatrix_eq_effectiveBoundary_of` then gives
`P_∂∂ = Ω^∂`, and the paths whose tail and head symbols lie outside the cut are the edges of
`G ⋈ H`, by Lemma 7.13(2). The statement is the same as the paper's. That `Ω^∂` is the encoding of
`G ⋈ H` with the inherited symbols, and the rest of Theorem 7.14, are not proved here.

- The alternating path of one edge and that of an edge followed by a path
  (`GradedGraph.AltPath.single`, `GradedGraph.AltPath.cons`), with their weights, and a sum over
  the paths taken by their first edge (`GradedGraph.AltPath.finsum_eq_add`).
- The tail and head symbols of a path (`GradedGraph.Encoding.pathTailSym`,
  `GradedGraph.Encoding.pathHeadSym`), and the matrix `P` of the paths on a finite set of symbols
  (`GradedGraph.Encoding.pathMatrix`), whose entries are sums taken in each degree; up to degree
  `n`, such a sum agrees with a finite sum over the terms of order at most `n`
  (`coeff_mk_finsum_eq_coeff_sum`).
- The first-step equation `P = Ω + Ω_{·A} P_{A·}` (`GradedGraph.Encoding.pathMatrix_eq_add_mul`),
  from Lemma 7.13(1), and its consequence `P_∂∂ = Ω^∂`
  (`GradedGraph.Encoding.submatrix_pathMatrix_eq_effectiveBoundary`).
- Lemma 7.13(2) for the edges of the union of the two graphs: a tail or head symbol lies outside
  the cut exactly when its vertex lies in one of the two graphs only
  (`GradedGraph.Encoding.unionTailSym_notMem_cut_iff`,
  `GradedGraph.Encoding.unionHeadSym_notMem_cut_iff`); so at symbols outside the cut, `P` sums
  over the edges of `G ⋈ H` (`GradedGraph.Encoding.pathMatrix_apply_of_notMem_cut`).
- The boundary step (`GradedGraph.Encoding.effectiveBoundary_symbolMatrix_apply`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/Classical/`:
`GradedGraph`, `GradedGraph.toWeightedGraph`, `GradedGraph.vertices`, `GradedGraph.src_mem`,
`GradedGraph.tgt_mem`, `GradedGraph.AltPath`, `GradedGraph.AltPath.weight`,
`GradedGraph.ExecEdge`, `GradedGraph.finite_sum_order_le` and
`GradedGraph.finite_altPath_order_le` (`GradedGraphs.lean`), `GradedGraph.NoTripleVertices`,
`GradedGraph.Encoding`, `GradedGraph.Encoding.cut`, `GradedGraph.Encoding.tailSym_mem_cut_iff`
and `GradedGraph.Encoding.headSym_mem_cut_iff` (`GraphEncodings.lean`), and
`GradedGraph.Encoding.unionTailSym`, `GradedGraph.Encoding.unionHeadSym`,
`GradedGraph.Encoding.unionHeadSym_eq_unionTailSym_iff`,
`GradedGraph.Encoding.unionHeadSym_mem_cut`, `GradedGraph.Encoding.symbolMatrix` and
`GradedGraph.Encoding.constantCoeff_symbolMatrix`
(`GraphMeasurement.lean`); from `TranscendentalSyntaxMathlib/Analysis/`:
`Words.WeightedGraph.src`, `Words.WeightedGraph.tgt`, `Words.WeightedGraph.weight` and
`Words.Follows` (`InteractionGraphs.lean`); and from `TranscendentalSyntaxMathlib/Algebra/`:
`FormalSeries.coeff_mul_congr` (`Matrix/FormalGeometric.lean`), and
`MatrixSeries.effectiveBoundary` and `MatrixSeries.submatrix_eq_effectiveBoundary_of`
(`Matrix/Boundary/Elimination.lean`). No core declaration is used.
-/

open PowerSeries

universe u

namespace Contraction

/-- A sum taken in each degree of the series `w x` with `P x` has, in each degree `i ≤ n`, the
coefficient of the finite sum of these series over any finite set `S` that contains every index
whose series has order at most `n`. -/
theorem coeff_mk_finsum_eq_coeff_sum {k I : Type*} [Semiring k] (P : I → Prop) [DecidablePred P]
    (w : I → PowerSeries k) {S : Finset I} {n i : ℕ} (hS : ∀ x, (w x).order ≤ n → x ∈ S)
    (hi : i ≤ n) :
    coeff i (PowerSeries.mk fun m => ∑ᶠ x, if P x then coeff m (w x) else 0) =
      coeff i (∑ x ∈ S, if P x then w x else 0) := by
  rw [coeff_mk, map_sum, finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  · intro x hx
    rw [Function.mem_support] at hx
    by_cases hP : P x
    · rw [ite_eq_left hP] at hx
      exact Finset.mem_coe.2 (hS x ((order_le i hx).trans (by exact_mod_cast hi)))
    · rw [ite_eq_right hP] at hx
      exact absurd rfl hx

namespace GradedGraph

namespace AltPath

variable {k V E E' : Type*} [CommRing k] {F : GradedGraph k V E} {G : GradedGraph k V E'}

/-- The alternating path of one edge `x`. -/
def single (x : E ⊕ E') : AltPath F G :=
  ⟨[x], List.cons_ne_nil x [], List.isChain_singleton x⟩

/-- The alternating path `x ξ`: the edge `x`, then the alternating path `ξ`, whose first edge
follows `x`. -/
def cons (x : E ⊕ E') (ξ : AltPath F G)
    (h : Words.Follows F.toWeightedGraph G.toWeightedGraph x (ξ.1.head ξ.2.1)) : AltPath F G :=
  ⟨x :: ξ.1, List.cons_ne_nil x ξ.1, ξ.2.2.cons fun y hy => by
    rw [List.head?_eq_some_head ξ.2.1, Option.mem_some_iff] at hy
    exact hy ▸ h⟩

/-- The weight of the path of one edge is the weight of the edge. -/
theorem weight_single (x : E ⊕ E') :
    (single x : AltPath F G).weight = Sum.elim F.weight G.weight x := by
  simp [single, weight]

/-- The weight of the path `x ξ` is the weight of `x` times the weight of `ξ`. -/
theorem weight_cons (x : E ⊕ E') (ξ : AltPath F G)
    (h : Words.Follows F.toWeightedGraph G.toWeightedGraph x (ξ.1.head ξ.2.1)) :
    (cons x ξ h).weight = Sum.elim F.weight G.weight x * ξ.weight := by
  simp [cons, weight]

/-- Distinct edges give distinct paths of one edge. -/
theorem single_injective : Function.Injective (single : E ⊕ E' → AltPath F G) :=
  fun x y h => by simpa [single] using congrArg Subtype.val h

/-- Distinct pairs give distinct paths `x ξ`. -/
theorem cons_injective :
    Function.Injective fun q : {q : (E ⊕ E') × AltPath F G //
        Words.Follows F.toWeightedGraph G.toWeightedGraph q.1 (q.2.1.head q.2.2.1)} =>
      cons q.1.1 q.1.2 q.2 := by
  rintro ⟨⟨x, ξ⟩, h⟩ ⟨⟨y, η⟩, h'⟩ he
  obtain ⟨rfl, hξη⟩ := List.cons.inj (congrArg Subtype.val he)
  obtain rfl : ξ = η := Subtype.ext hξη
  rfl

/-- Every alternating path is a path of one edge or a path `x ξ`. -/
theorem range_single_union_range_cons :
    Set.range (single : E ⊕ E' → AltPath F G) ∪
      Set.range (fun q : {q : (E ⊕ E') × AltPath F G //
          Words.Follows F.toWeightedGraph G.toWeightedGraph q.1 (q.2.1.head q.2.2.1)} =>
        cons q.1.1 q.1.2 q.2) = Set.univ := by
  refine Set.eq_univ_of_forall fun ⟨l, hl, hc⟩ => ?_
  match l, hl, hc with
  | [], hl, _ => exact absurd rfl hl
  | [x], _, _ => exact Or.inl ⟨x, rfl⟩
  | x :: y :: l, _, hc =>
    exact Or.inr ⟨⟨(x, ⟨y :: l, List.cons_ne_nil y l, hc.tail⟩),
      (List.isChain_cons_cons.1 hc).1⟩, rfl⟩

/-- No path of one edge is a path `x ξ`. -/
theorem disjoint_range_single_range_cons :
    Disjoint (Set.range (single : E ⊕ E' → AltPath F G))
      (Set.range fun q : {q : (E ⊕ E') × AltPath F G //
          Words.Follows F.toWeightedGraph G.toWeightedGraph q.1 (q.2.1.head q.2.2.1)} =>
        cons q.1.1 q.1.2 q.2) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨q, hq⟩
  exact q.1.2.2.1 (List.cons.inj (congrArg Subtype.val hq)).2

open Classical in
/-- A sum over the alternating paths, taken by their first edge: the paths of one edge `x`, then
the paths `x ξ` of an edge `x` and a path `ξ` whose first edge follows `x`, the term of `x ξ`
being given as `g (x, ξ)`. -/
theorem finsum_eq_add {M : Type*} [AddCommMonoid M] (f : AltPath F G → M)
    (hf : (Function.support f).Finite) (g : (E ⊕ E') × AltPath F G → M)
    (hg : ∀ x ξ h, f (cons x ξ h) = g (x, ξ)) :
    ∑ᶠ ξ, f ξ = ∑ᶠ x, f (single x) +
      ∑ᶠ p : (E ⊕ E') × AltPath F G,
        if Words.Follows F.toWeightedGraph G.toWeightedGraph p.1 (p.2.1.head p.2.2.1) then g p
        else 0 := by
  rw [← finsum_mem_univ f, ← range_single_union_range_cons,
    finsum_mem_union' disjoint_range_single_range_cons (hf.subset Set.inter_subset_right)
      (hf.subset Set.inter_subset_right), finsum_mem_range single_injective,
    finsum_mem_range cons_injective]
  congr 1
  refine (finsum_congr fun q => hg _ _ q.2).trans ?_
  exact (finsum_subtype_eq_finsum_cond (f := g) _).trans (finsum_congr fun p => finsum_eq_if)

end AltPath

namespace Encoding

variable {k V D : Type*} [CommRing k] {E : D → Type*} {G : (d : D) → GradedGraph k V (E d)}
  {Symbol : Type u} (enc : Encoding G Symbol) (d₀ d₁ : D)

/-- The tail symbol of an alternating path of the graphs `d₀` and `d₁`: the tail symbol of its
first edge. -/
noncomputable def pathTailSym (ξ : AltPath (G d₀) (G d₁)) : Symbol :=
  enc.unionTailSym d₀ d₁ (ξ.1.head ξ.2.1)

/-- The head symbol of an alternating path of the graphs `d₀` and `d₁`: the head symbol of its last
edge. -/
noncomputable def pathHeadSym (ξ : AltPath (G d₀) (G d₁)) : Symbol :=
  enc.unionHeadSym d₀ d₁ (ξ.1.getLast ξ.2.1)

open Classical in
/-- The matrix of the alternating paths of the graphs `d₀` and `d₁` on a finite set `T` of
symbols: at `(s, s')`, the sum of the weights of the alternating paths with tail symbol `s` and
head symbol `s'`, a sum taken in each degree. -/
noncomputable def pathMatrix (T : Finset Symbol) : Matrix T T (PowerSeries k) :=
  fun s s' => PowerSeries.mk fun n => ∑ᶠ ξ : AltPath (G d₀) (G d₁),
    if enc.pathTailSym d₀ d₁ ξ = s ∧ enc.pathHeadSym d₀ d₁ ξ = s' then coeff n ξ.weight else 0

variable {d₀ d₁}

/-- The tail symbol of the path of one edge is the tail symbol of the edge. -/
@[simp] theorem pathTailSym_single (x : E d₀ ⊕ E d₁) :
    enc.pathTailSym d₀ d₁ (AltPath.single x) = enc.unionTailSym d₀ d₁ x := rfl

/-- The head symbol of the path of one edge is the head symbol of the edge. -/
@[simp] theorem pathHeadSym_single (x : E d₀ ⊕ E d₁) :
    enc.pathHeadSym d₀ d₁ (AltPath.single x) = enc.unionHeadSym d₀ d₁ x := rfl

/-- The tail symbol of the path `x ξ` is the tail symbol of `x`. -/
@[simp] theorem pathTailSym_cons (x : E d₀ ⊕ E d₁) (ξ : AltPath (G d₀) (G d₁))
    (h : Words.Follows (G d₀).toWeightedGraph (G d₁).toWeightedGraph x (ξ.1.head ξ.2.1)) :
    enc.pathTailSym d₀ d₁ (AltPath.cons x ξ h) = enc.unionTailSym d₀ d₁ x := rfl

/-- The head symbol of the path `x ξ` is the head symbol of `ξ`. -/
@[simp] theorem pathHeadSym_cons (x : E d₀ ⊕ E d₁) (ξ : AltPath (G d₀) (G d₁))
    (h : Words.Follows (G d₀).toWeightedGraph (G d₁).toWeightedGraph x (ξ.1.head ξ.2.1)) :
    enc.pathHeadSym d₀ d₁ (AltPath.cons x ξ h) = enc.pathHeadSym d₀ d₁ ξ :=
  congrArg (enc.unionHeadSym d₀ d₁) (List.getLast_cons ξ.2.1)

open Classical in
/-- The first-step equation behind the boundary step of **Theorem 7.14**: for two distinct graphs
of a family without triple vertices and a finite set `T` of symbols that contains those of their
edges, an alternating path is one edge, or an edge followed by an alternating path, the symbol
between them lying in the cut (Lemma 7.13(1)); so the matrix `P` of the paths is
`Ω + Ω_{·A} P_{A·}`, where `Ω` is the matrix of the edges and `A` the cut. -/
theorem pathMatrix_eq_add_mul (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁) {T : Finset Symbol}
    (hT : ∀ x, enc.unionTailSym d₀ d₁ x ∈ T ∧ enc.unionHeadSym d₀ d₁ x ∈ T) :
    enc.pathMatrix d₀ d₁ T = enc.symbolMatrix d₀ d₁ T +
      (enc.symbolMatrix d₀ d₁ T).submatrix id (Subtype.val : {s : T // s.1 ∈ enc.cut d₀ d₁} → T) *
        (enc.pathMatrix d₀ d₁ T).submatrix Subtype.val id := by
  ext s s' n
  let Xn := (finite_sum_order_le (G d₀) (G d₁) n).toFinset
  let Pn := (finite_altPath_order_le (G d₀) (G d₁) n).toFinset
  have hXn : ∀ x, (Sum.elim (G d₀).weight (G d₁).weight x).order ≤ n → x ∈ Xn :=
    fun x hx => (Set.Finite.mem_toFinset _).2 hx
  have hPn : ∀ ξ : AltPath (G d₀) (G d₁), ξ.weight.order ≤ n → ξ ∈ Pn :=
    fun ξ hξ => (Set.Finite.mem_toFinset _).2 hξ
  rw [Matrix.add_apply, map_add, Matrix.mul_apply, map_sum]
  simp only [Matrix.submatrix_apply, id]
  rw [pathMatrix, coeff_mk, AltPath.finsum_eq_add _ ?hfin (fun p =>
      if enc.unionTailSym d₀ d₁ p.1 = s ∧ enc.pathHeadSym d₀ d₁ p.2 = s' then
        coeff n (Sum.elim (G d₀).weight (G d₁).weight p.1 * p.2.weight) else 0) ?hg]
  case hfin =>
    refine (finite_altPath_order_le (G d₀) (G d₁) n).subset fun ξ hξ => ?_
    rw [Function.mem_support] at hξ
    by_cases hc : enc.pathTailSym d₀ d₁ ξ = s ∧ enc.pathHeadSym d₀ d₁ ξ = s'
    · rw [ite_eq_left hc] at hξ
      exact order_le n hξ
    · rw [ite_eq_right hc] at hξ
      exact absurd rfl hξ
  case hg =>
    intro x ξ h
    simp only [pathTailSym_cons, pathHeadSym_cons, AltPath.weight_cons]
  congr 1
  · -- The paths of one edge are the edges.
    rw [symbolMatrix, coeff_mk]
    exact finsum_congr fun x => by rw [AltPath.weight_single]; rfl
  · -- The paths `x ξ`, through the symbol between `x` and `ξ`.
    rw [finsum_eq_sum_of_support_subset _ (s := Xn ×ˢ Pn) ?_, Finset.sum_product]
    · have hentry : ∀ c : {s : T // s.1 ∈ enc.cut d₀ d₁},
          coeff n (enc.symbolMatrix d₀ d₁ T s c.1 * enc.pathMatrix d₀ d₁ T c.1 s') =
            ∑ x ∈ Xn, ∑ ξ ∈ Pn, coeff n
              ((if enc.unionTailSym d₀ d₁ x = s ∧ enc.unionHeadSym d₀ d₁ x = c.1 then
                  Sum.elim (G d₀).weight (G d₁).weight x else 0) *
                (if enc.pathTailSym d₀ d₁ ξ = c.1 ∧ enc.pathHeadSym d₀ d₁ ξ = s' then ξ.weight
                  else 0)) := by
        intro c
        simp only [symbolMatrix, pathMatrix]
        rw [FormalSeries.coeff_mul_congr _ _ _ _ n
            (fun i hi => coeff_mk_finsum_eq_coeff_sum _ _ hXn hi)
            (fun j hj => coeff_mk_finsum_eq_coeff_sum _ _ hPn hj),
          Finset.sum_mul_sum, map_sum]
        exact Finset.sum_congr rfl fun x _ => map_sum _ _ _
      rw [Finset.sum_congr rfl fun c _ => hentry c]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      dsimp only
      by_cases hR : Words.Follows (G d₀).toWeightedGraph (G d₁).toWeightedGraph x (ξ.1.head ξ.2.1)
      · have hc : enc.pathTailSym d₀ d₁ ξ = enc.unionHeadSym d₀ d₁ x :=
          ((enc.unionHeadSym_eq_unionTailSym_iff hG h01 x _).2 hR).symm
        rw [ite_eq_left hR, Finset.sum_eq_single
          ⟨⟨enc.unionHeadSym d₀ d₁ x, (hT x).2⟩, enc.unionHeadSym_mem_cut hG h01 hR⟩]
        · by_cases h1 : enc.unionTailSym d₀ d₁ x = s <;>
            by_cases h2 : enc.pathHeadSym d₀ d₁ ξ = s' <;> simp [h1, h2, hc]
        · intro c _ hne
          have h1 : enc.unionHeadSym d₀ d₁ x ≠ c.1 :=
            fun h => hne (Subtype.ext (Subtype.ext h.symm))
          simp [h1]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hR]
        refine (Finset.sum_eq_zero fun c _ => ?_).symm
        by_cases h1 : enc.unionHeadSym d₀ d₁ x = c.1
        · by_cases h2 : enc.pathTailSym d₀ d₁ ξ = c.1
          · exact absurd ((enc.unionHeadSym_eq_unionTailSym_iff hG h01 x _).1
              (h1.trans h2.symm)) hR
          · simp [h2]
        · simp [h1]
    · intro p hp
      rw [Function.mem_support] at hp
      have hne : coeff n (Sum.elim (G d₀).weight (G d₁).weight p.1 * p.2.weight) ≠ 0 := by
        intro h0
        apply hp
        simp [h0]
      have hord := (le_order_mul _ _).trans (order_le n hne)
      exact Finset.mem_coe.2 (Finset.mem_product.2
        ⟨hXn _ (le_self_add.trans hord), hPn _ (le_add_self.trans hord)⟩)

/-- **Lemma 7.13(2)** for the edges of the union of two distinct graphs: the tail symbol of an edge
lies outside the cut exactly when its source lies in one of the two graphs only. -/
theorem unionTailSym_notMem_cut_iff [DecidableEq V] (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    (x : E d₀ ⊕ E d₁) :
    enc.unionTailSym d₀ d₁ x ∉ enc.cut d₀ d₁ ↔
      Sum.elim (G d₀).src (G d₁).src x ∈ symmDiff (G d₀).vertices (G d₁).vertices := by
  rcases x with e | e
  · simp [enc.tailSym_mem_cut_iff hG h01 (Or.inl rfl) e, Finset.mem_symmDiff, (G d₀).src_mem e]
  · simp [enc.tailSym_mem_cut_iff hG h01 (Or.inr rfl) e, Finset.mem_symmDiff, (G d₁).src_mem e]

/-- **Lemma 7.13(2)** for the edges of the union of two distinct graphs: the head symbol of an edge
lies outside the cut exactly when its target lies in one of the two graphs only. -/
theorem unionHeadSym_notMem_cut_iff [DecidableEq V] (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    (x : E d₀ ⊕ E d₁) :
    enc.unionHeadSym d₀ d₁ x ∉ enc.cut d₀ d₁ ↔
      Sum.elim (G d₀).tgt (G d₁).tgt x ∈ symmDiff (G d₀).vertices (G d₁).vertices := by
  rcases x with e | e
  · simp [enc.headSym_mem_cut_iff hG h01 (Or.inl rfl) e, Finset.mem_symmDiff, (G d₀).tgt_mem e]
  · simp [enc.headSym_mem_cut_iff hG h01 (Or.inr rfl) e, Finset.mem_symmDiff, (G d₁).tgt_mem e]

open Classical in
/-- At symbols outside the cut, the matrix of the alternating paths counts the edges of the graph
execution `G ⋈ H` (Definition 7.10(4)): an alternating path whose tail and head symbols lie outside
the cut starts and ends in `V(G) ∆ V(H)`, by Lemma 7.13(2). -/
theorem pathMatrix_apply_of_notMem_cut [DecidableEq V] (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    {T : Finset Symbol} {s s' : T} (hs : s.1 ∉ enc.cut d₀ d₁) (hs' : s'.1 ∉ enc.cut d₀ d₁) :
    enc.pathMatrix d₀ d₁ T s s' = PowerSeries.mk fun n => ∑ᶠ ξ : ExecEdge (G d₀) (G d₁),
      if enc.pathTailSym d₀ d₁ ξ.1 = s ∧ enc.pathHeadSym d₀ d₁ ξ.1 = s' then coeff n ξ.1.weight
      else 0 := by
  ext n
  rw [pathMatrix, coeff_mk, coeff_mk,
    ← finsum_mem_univ (fun ξ : AltPath (G d₀) (G d₁) =>
      if enc.pathTailSym d₀ d₁ ξ = s ∧ enc.pathHeadSym d₀ d₁ ξ = s' then coeff n ξ.weight else 0),
    ← finsum_mem_inter_support_eq' _
      (Set.range (Subtype.val : ExecEdge (G d₀) (G d₁) → AltPath (G d₀) (G d₁))) Set.univ ?_,
    finsum_mem_range Subtype.val_injective]
  intro ξ hξ
  rw [Function.mem_support] at hξ
  by_cases hc : enc.pathTailSym d₀ d₁ ξ = s ∧ enc.pathHeadSym d₀ d₁ ξ = s'
  · have ht : enc.pathTailSym d₀ d₁ ξ ∉ enc.cut d₀ d₁ := by rw [hc.1]; exact hs
    have hh : enc.pathHeadSym d₀ d₁ ξ ∉ enc.cut d₀ d₁ := by rw [hc.2]; exact hs'
    exact ⟨fun _ => Set.mem_univ _, fun _ => ⟨⟨ξ, (enc.unionTailSym_notMem_cut_iff hG h01 _).1 ht,
      (enc.unionHeadSym_notMem_cut_iff hG h01 _).1 hh⟩, rfl⟩⟩
  · rw [ite_eq_right hc] at hξ
    exact absurd rfl hξ

open Classical in
/-- The block of the matrix of the alternating paths on the symbols outside the cut is the
effective boundary `Ω^∂ = Ω_∂∂ + Ω_∂A (1 - Ω_AA)⁻¹ Ω_A∂` of the matrix `Ω` of the edges
(`MatrixSeries.submatrix_eq_effectiveBoundary_of`, from `pathMatrix_eq_add_mul`). -/
theorem submatrix_pathMatrix_eq_effectiveBoundary (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    {T : Finset Symbol}
    (hT : ∀ x, enc.unionTailSym d₀ d₁ x ∈ T ∧ enc.unionHeadSym d₀ d₁ x ∈ T) :
    (enc.pathMatrix d₀ d₁ T).submatrix (Subtype.val : {s : T // s.1 ∉ enc.cut d₀ d₁} → T)
        Subtype.val =
      MatrixSeries.effectiveBoundary ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val)
        ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val
          (Subtype.val : {s : T // s.1 ∈ enc.cut d₀ d₁} → T))
        ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val)
        ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val) :=
  MatrixSeries.submatrix_eq_effectiveBoundary_of _ _ (enc.constantCoeff_symbolMatrix d₀ d₁ T)
    (enc.pathMatrix_eq_add_mul hG h01 hT)

open Classical in
/-- The boundary step of the proof of **Theorem 7.14**: for two distinct graphs of a family without
triple vertices and a finite set `T` of symbols that contains those of their edges, the effective
boundary `Ω^∂ = Ω_∂∂ + Ω_∂A (1 - Ω_AA)⁻¹ Ω_A∂` has at `(f, g)` the sum of the weights of the edges
`ξ` of the graph execution `G ⋈ H` with tail symbol `f` and head symbol `g`, those of the first and
last edges of `ξ`; here `Ω` is the matrix of the edges on `T` and `A` the cut. -/
theorem effectiveBoundary_symbolMatrix_apply [DecidableEq V] (hG : NoTripleVertices G)
    (h01 : d₀ ≠ d₁) {T : Finset Symbol}
    (hT : ∀ x, enc.unionTailSym d₀ d₁ x ∈ T ∧ enc.unionHeadSym d₀ d₁ x ∈ T)
    (f g : {s : T // s.1 ∉ enc.cut d₀ d₁}) :
    MatrixSeries.effectiveBoundary ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val)
        ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val
          (Subtype.val : {s : T // s.1 ∈ enc.cut d₀ d₁} → T))
        ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val)
        ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val) f g =
      PowerSeries.mk fun n => ∑ᶠ ξ : ExecEdge (G d₀) (G d₁),
        if enc.pathTailSym d₀ d₁ ξ.1 = f.1 ∧ enc.pathHeadSym d₀ d₁ ξ.1 = g.1 then
          coeff n ξ.1.weight else 0 := by
  rw [← enc.submatrix_pathMatrix_eq_effectiveBoundary hG h01 hT, Matrix.submatrix_apply]
  exact enc.pathMatrix_apply_of_notMem_cut hG h01 f.2 g.2

end Encoding

end GradedGraph

end Contraction
