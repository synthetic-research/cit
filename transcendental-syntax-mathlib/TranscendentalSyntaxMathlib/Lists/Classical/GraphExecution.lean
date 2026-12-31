import TranscendentalSyntaxMathlib.Lists.Classical.GraphBoundary

/-!
# The execution of two graphs, read off their encodings

Paper II, Theorem 7.14 (ALG-106): for an encoding of a family of graded graphs without triple
vertices and two distinct graphs `G` and `H` of it, `(enc G + enc H)_{A_GH} = ⟦G, H⟧_z [] +
enc(G ⋈ H)`, with `G ⋈ H` encoded by the inherited symbols; an edge `ξ` of `G ⋈ H` is then
`⟨ξ⟩ = [f_ξ⁻, g_ξ⁺]`, with `f_ξ` the tail symbol of the first edge of `ξ` and `g_ξ` the head
symbol of its last edge. The statement is the paper's, with a fixed ground term `t` as every
argument in place of `nil`, and with the family indexed by any type, each graph with its own type
of edges.

The proof is the paper's. On the finite set of the symbols of the vertices of `G` and `H`,
`enc G + enc H` is the series of edges `∑_{f,g} Ω_{fg} [f⁻, g⁺]` of the matrix `Ω` of their
edges, and Theorem 7.6 (`hide_seriesOfEdges`) applies on the cut `A_GH`. Its determinant term is
`⟦G, H⟧_z []` by the step "The determinant" (`GradedGraph.Encoding.neg_seriesLog_det_symbolMatrix`,
in `GraphMeasurement.lean`). Its boundary term has the entries of the step "The boundary"
(`GradedGraph.Encoding.effectiveBoundary_symbolMatrix_apply`, in `GraphBoundary.lean`), and the
step "The inherited symbols" makes it `enc(G ⋈ H)`.

- A sum with finitely many nonzero terms over a sum type (`finsum_sum_type`), a double sum whose
  only nonzero term sits at the indices of two given values (`sum_sum_ite_smul`), and the
  coefficients of a series of edges (`coeff_seriesOfEdges`).
- The symbols of the vertices of two graphs, a finite set that contains the tail and head symbols
  of their edges (`GradedGraph.Encoding.vertexSymbols`,
  `GradedGraph.Encoding.unionSym_mem_vertexSymbols`), and `enc G + enc H` as the series of edges
  of `Ω` (`GradedGraph.Encoding.encode_add_encode_eq_seriesOfEdges`).
- The inherited symbols: at a vertex `v` of `G ⋈ H`, its side other than `G ⋈ H` stands for its
  side other than the graph `h(v)` of `G` and `H` that contains it
  (`GradedGraph.Encoding.liftSide_otherSide_execFamily`);
  so an edge `ξ` of `G ⋈ H` has the tail symbol `f_ξ` and the head symbol `g_ξ`
  (`GradedGraph.Encoding.tailSym_inherit`, `GradedGraph.Encoding.headSym_inherit`), and
  `⟨ξ⟩ = [f_ξ⁻, g_ξ⁺]` (`GradedGraph.Encoding.edgeConf_inherit`).
- The boundary term is `enc(G ⋈ H)`
  (`GradedGraph.Encoding.seriesOfEdges_effectiveBoundary_eq_encode`), and Theorem 7.14 follows
  (`GradedGraph.Encoding.hide_encode_add_encode`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/Classical/`:
`seriesOfEdges` and `hide_seriesOfEdges` (`DeterminantFormula.lean`), `GradedGraph`,
`GradedGraph.vertices`, `GradedGraph.src_mem`, `GradedGraph.tgt_mem`, `GradedGraph.AltPath.weight`,
`GradedGraph.ExecEdge`, `GradedGraph.finite_order_le`, `GradedGraph.finite_sum_order_le` and
`GradedGraph.gradedMeasurement` (`GradedGraphs.lean`), `GradedGraph.Encoding.pathTailSym`,
`GradedGraph.Encoding.pathHeadSym`, `GradedGraph.Encoding.unionTailSym_notMem_cut_iff`,
`GradedGraph.Encoding.unionHeadSym_notMem_cut_iff` and
`GradedGraph.Encoding.effectiveBoundary_symbolMatrix_apply` (`GraphBoundary.lean`),
`GradedGraph.NoTripleVertices`, `GradedGraph.otherSide`, `GradedGraph.otherSide_eq_some_iff`,
`GradedGraph.execFamily`, `GradedGraph.noTripleVertices_execFamily`, `GradedGraph.execHome`,
`GradedGraph.execHome_mem`, `GradedGraph.liftSide`, `GradedGraph.Encoding`,
`GradedGraph.Encoding.sym`, `GradedGraph.Encoding.tailSym`, `GradedGraph.Encoding.headSym`,
`GradedGraph.Encoding.cut`, `GradedGraph.Encoding.inherit`, `GradedGraph.Encoding.edgeConf`,
`GradedGraph.Encoding.encode` and `GradedGraph.Encoding.coeff_encode` (`GraphEncodings.lean`), and
`GradedGraph.Encoding.unionTailSym`, `GradedGraph.Encoding.unionHeadSym`,
`GradedGraph.Encoding.symbolMatrix`, `GradedGraph.Encoding.constantCoeff_symbolMatrix` and
`GradedGraph.Encoding.neg_seriesLog_det_symbolMatrix` (`GraphMeasurement.lean`); from
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`: `ConfigurationAlgebra` (`Algebra.lean`),
`hide` (`Expectation.lean`), and `GroundTerm`, `GroundLocation` and `edge`
(`GroundConfigurations.lean`);
from `TranscendentalSyntaxMathlib/Analysis/`: `Words.WeightedGraph.src`, `Words.WeightedGraph.tgt`
and `Words.WeightedGraph.weight` (`InteractionGraphs.lean`); and from
`TranscendentalSyntaxMathlib/Algebra/`: `MatrixSeries.effectiveBoundary`
(`Matrix/Boundary/Elimination.lean`). No core declaration is used.
-/

open PowerSeries

universe u w

namespace Contraction

/-- A sum with finitely many nonzero terms over a sum type: the sum over the left summand plus the
sum over the right summand. -/
theorem finsum_sum_type {α β M : Type*} [AddCommMonoid M] {f : α ⊕ β → M}
    (hf : (Function.support f).Finite) :
    ∑ᶠ x, f x = ∑ᶠ a, f (Sum.inl a) + ∑ᶠ b, f (Sum.inr b) := by
  rw [← finsum_mem_univ f, ← Set.range_inl_union_range_inr,
    finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hf.subset Set.inter_subset_right)
      (hf.subset Set.inter_subset_right),
    finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective]

open Classical in
/-- A double sum over the pairs of indices of a finite type, read through an injective map `val`,
whose only nonzero term is at the pair of indices of two given values `a` and `b`. -/
theorem sum_sum_ite_smul {α ι R M : Type*} [Fintype ι] [Semiring R] [AddCommMonoid M]
    [Module R M] {val : ι → α} (hval : Function.Injective val) {a b : α} {i₀ j₀ : ι}
    (ha : val i₀ = a) (hb : val j₀ = b) (c : R) (e : α → α → M) :
    ∑ i, ∑ j, (if a = val i ∧ b = val j then c else 0) • e (val i) (val j) = c • e a b := by
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀, ite_eq_left ⟨ha.symm, hb.symm⟩, ha, hb]
  · intro j _ hj
    rw [ite_eq_right fun h => hj (hval (h.2.symm.trans hb.symm)), zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right fun h => hi (hval (h.1.symm.trans ha.symm)), zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

section SeriesOfEdges

variable {Symbol : Type u} {k : Type*} [Field k]

/-- The coefficient of degree `n` of the series of edges `∑_{i,j} Ω_{ij} [λ_i⁻, λ_j⁺]`
(Definition 7.5) is `∑_{i,j} Ω_{ij,n} [λ_i⁻, λ_j⁺]`. -/
theorem coeff_seriesOfEdges {ι : Type*} [Fintype ι] (loc : ι → GroundLocation Symbol)
    (Ω : Matrix ι ι (PowerSeries k)) (n : ℕ) :
    coeff n (seriesOfEdges loc Ω) = ∑ i, ∑ j, coeff n (Ω i j) • edge k (loc i) (loc j) := by
  simp only [seriesOfEdges, map_sum, coeff_mul_C, coeff_map, Algebra.smul_def]

end SeriesOfEdges

namespace GradedGraph

namespace Encoding

section Symbols

variable {k V D : Type*} [CommRing k] {E : D → Type*} {G : (d : D) → GradedGraph k V (E d)}
  {Symbol : Type u} (enc : Encoding G Symbol) (d₀ d₁ : D)

open Classical in
/-- The symbols `v_{G^v G}` and `v_{G G^v}` of the vertices `v` of the graphs `d₀` and `d₁`: a
finite set of symbols that contains the tail and head symbols of their edges
(`unionSym_mem_vertexSymbols`). -/
noncomputable def vertexSymbols : Finset Symbol :=
  ((G d₀).vertices.image fun v => enc.sym v (otherSide G v d₀) (some d₀)) ∪
    ((G d₀).vertices.image fun v => enc.sym v (some d₀) (otherSide G v d₀)) ∪
    (((G d₁).vertices.image fun v => enc.sym v (otherSide G v d₁) (some d₁)) ∪
      ((G d₁).vertices.image fun v => enc.sym v (some d₁) (otherSide G v d₁)))

variable {d₀ d₁}

/-- The tail and head symbols of the edges of the graphs `d₀` and `d₁` lie in
`vertexSymbols`. -/
theorem unionSym_mem_vertexSymbols (x : E d₀ ⊕ E d₁) :
    enc.unionTailSym d₀ d₁ x ∈ enc.vertexSymbols d₀ d₁ ∧
      enc.unionHeadSym d₀ d₁ x ∈ enc.vertexSymbols d₀ d₁ := by
  classical
  rcases x with e | e
  · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ ((G d₀).src_mem e))),
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ ((G d₀).tgt_mem e)))⟩
  · exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ ((G d₁).src_mem e))),
      Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ ((G d₁).tgt_mem e)))⟩

end Symbols

section Link

variable {k V D : Type*} [Field k] {E : D → Type*} {G : (d : D) → GradedGraph k V (E d)}
  {Symbol : Type u} (enc : Encoding G Symbol) (t : GroundTerm Symbol) {d₀ d₁ : D}

open Classical in
/-- The second sentence of the proof of **Theorem 7.14**: `enc G + enc H` is the series of edges
`∑_{s,s'} Ω_{ss'} [s⁻, s'⁺]` (Definition 7.5) of the matrix `Ω` of the edges of `G` and `H` on a
finite set `T` of symbols that contains their symbols, with the ground term `t` as every
argument. -/
theorem encode_add_encode_eq_seriesOfEdges {T : Finset Symbol}
    (hT : ∀ x, enc.unionTailSym d₀ d₁ x ∈ T ∧ enc.unionHeadSym d₀ d₁ x ∈ T) :
    enc.encode t d₀ + enc.encode t d₁ =
      seriesOfEdges (fun s : T => ((s : Symbol), t)) (enc.symbolMatrix d₀ d₁ T) := by
  refine PowerSeries.ext fun n => ?_
  let Xn := (finite_sum_order_le (G d₀) (G d₁) n).toFinset
  have hXn : ∀ x, coeff n (Sum.elim (G d₀).weight (G d₁).weight x) ≠ 0 → x ∈ Xn :=
    fun x hx => (Set.Finite.mem_toFinset _).2 (order_le n hx)
  have hsupp : Function.support (fun x : E d₀ ⊕ E d₁ =>
      coeff n (Sum.elim (G d₀).weight (G d₁).weight x) •
        edge k (enc.unionTailSym d₀ d₁ x, t) (enc.unionHeadSym d₀ d₁ x, t)) ⊆ Xn :=
    fun x hx => hXn x (left_ne_zero_of_smul hx)
  have hΩ : ∀ s s' : T, coeff n (enc.symbolMatrix d₀ d₁ T s s') = ∑ x ∈ Xn,
      if enc.unionTailSym d₀ d₁ x = s ∧ enc.unionHeadSym d₀ d₁ x = s' then
        coeff n (Sum.elim (G d₀).weight (G d₁).weight x) else 0 := by
    intro s s'
    rw [symbolMatrix, coeff_mk]
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    rw [Function.mem_support] at hx
    by_cases hc : enc.unionTailSym d₀ d₁ x = s ∧ enc.unionHeadSym d₀ d₁ x = s'
    · rw [ite_eq_left hc] at hx
      exact hXn x hx
    · rw [ite_eq_right hc] at hx
      exact absurd rfl hx
  rw [map_add, encode, encode, coeff_mk, coeff_mk, coeff_seriesOfEdges]
  refine (finsum_sum_type (Xn.finite_toSet.subset hsupp)).symm.trans ?_
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp only [hΩ, Finset.sum_smul]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun x _ => (sum_sum_ite_smul Subtype.val_injective
    (i₀ := ⟨_, (hT x).1⟩) (j₀ := ⟨_, (hT x).2⟩) rfl rfl _
      (fun s s' => edge k (s, t) (s', t))).symm

end Link

section Inheritance

variable {k V D : Type*} [CommRing k] [DecidableEq V] {E : D → Type w}
  {G : (d : D) → GradedGraph k V (E d)} {d₀ d₁ : D}

/-- At a vertex `v` of `G ⋈ H`, the side of `v` other than `G ⋈ H` in `𝔇_{GH}` stands for the
side of `v` other than `h(v)` in `𝔇` (Definition 7.12). -/
theorem liftSide_otherSide_execFamily (hG : NoTripleVertices G) {v : V}
    (hv : v ∈ symmDiff (G d₀).vertices (G d₁).vertices) :
    liftSide G d₀ d₁ v (otherSide (execFamily G d₀ d₁) v none) =
      otherSide G v (execHome G d₀ d₁ v) := by
  have hh : v ∈ (G (execHome G d₀ d₁ v)).vertices := execHome_mem hv
  have hG' : NoTripleVertices (execFamily G d₀ d₁) := noTripleVertices_execFamily hG
  have hn : v ∈ (execFamily G d₀ d₁ none).vertices := hv
  have hne : ∀ K : {d : D // d ≠ d₀ ∧ d ≠ d₁}, K.1 ≠ execHome G d₀ d₁ v := by
    intro K h
    unfold execHome at h
    split_ifs at h
    · exact K.2.1 h
    · exact K.2.2 h
  rcases h : otherSide G v (execHome G d₀ d₁ v) with _ | K
  · rcases h' : otherSide (execFamily G d₀ d₁) v none with _ | a
    · rfl
    · obtain ⟨ha, hva⟩ := (otherSide_eq_some_iff hG' hn).1 h'
      rcases a with _ | K'
      · exact absurd rfl ha
      · have h'' := (otherSide_eq_some_iff hG hh).2 ⟨hne K', hva⟩
        rw [h] at h''
        exact absurd h''.symm (Option.some_ne_none _)
  · obtain ⟨hK, hvK⟩ := (otherSide_eq_some_iff hG hh).1 h
    have hK01 : K ≠ d₀ ∧ K ≠ d₁ := by
      rw [Finset.mem_symmDiff] at hv
      unfold execHome at hK
      split_ifs at hK with h0
      · refine ⟨hK, fun h1 => ?_⟩
        rw [h1] at hvK
        rcases hv with hv | hv
        · exact hv.2 hvK
        · exact hv.2 h0
      · exact ⟨fun h1 => h0 (h1 ▸ hvK), hK⟩
    rw [(otherSide_eq_some_iff hG' hn (d' := some ⟨K, hK01⟩)).2 ⟨Option.some_ne_none _, hvK⟩]
    rfl

variable {Symbol : Type u} (enc : Encoding G Symbol)

/-- **The inherited symbols** (the proof of Theorem 7.14): for the encoding that `𝔇_{GH}`
inherits, the tail symbol of an edge `ξ` of `G ⋈ H` is the tail symbol `f_ξ` of the first edge of
`ξ`. -/
theorem tailSym_inherit (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    (ξ : ExecEdge (G d₀) (G d₁)) :
    (enc.inherit hG h01).tailSym (d := none) ξ = enc.pathTailSym d₀ d₁ ξ.1 := by
  obtain ⟨⟨l, hl, hc⟩, hs, ht⟩ := ξ
  cases l with
  | nil => exact absurd rfl hl
  | cons x l =>
    have hv : Sum.elim (G d₀).src (G d₁).src x ∈ symmDiff (G d₀).vertices (G d₁).vertices := hs
    show enc.sym (Sum.elim (G d₀).src (G d₁).src x)
        (liftSide G d₀ d₁ (Sum.elim (G d₀).src (G d₁).src x)
          (otherSide (execFamily G d₀ d₁) (Sum.elim (G d₀).src (G d₁).src x) none))
        (some (execHome G d₀ d₁ (Sum.elim (G d₀).src (G d₁).src x))) =
      enc.unionTailSym d₀ d₁ x
    rw [liftSide_otherSide_execFamily hG hv]
    rcases x with e | e
    · show enc.sym ((G d₀).src e)
          (otherSide G ((G d₀).src e) (execHome G d₀ d₁ ((G d₀).src e)))
          (some (execHome G d₀ d₁ ((G d₀).src e))) =
        enc.sym ((G d₀).src e) (otherSide G ((G d₀).src e) d₀) (some d₀)
      rw [execHome, ite_eq_left ((G d₀).src_mem e)]
    · have hv0 : (G d₁).src e ∉ (G d₀).vertices := fun h0 => by
        rcases Finset.mem_symmDiff.1 hv with h | h
        · exact h.2 ((G d₁).src_mem e)
        · exact h.2 h0
      show enc.sym ((G d₁).src e)
          (otherSide G ((G d₁).src e) (execHome G d₀ d₁ ((G d₁).src e)))
          (some (execHome G d₀ d₁ ((G d₁).src e))) =
        enc.sym ((G d₁).src e) (otherSide G ((G d₁).src e) d₁) (some d₁)
      rw [execHome, ite_eq_right hv0]

/-- **The inherited symbols** (the proof of Theorem 7.14): for the encoding that `𝔇_{GH}`
inherits, the head symbol of an edge `ξ` of `G ⋈ H` is the head symbol `g_ξ` of the last edge of
`ξ`. -/
theorem headSym_inherit (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    (ξ : ExecEdge (G d₀) (G d₁)) :
    (enc.inherit hG h01).headSym (d := none) ξ = enc.pathHeadSym d₀ d₁ ξ.1 := by
  obtain ⟨y, hy⟩ : ∃ y, ξ.1.1.getLast ξ.1.2.1 = y := ⟨_, rfl⟩
  have hv : Sum.elim (G d₀).tgt (G d₁).tgt y ∈ symmDiff (G d₀).vertices (G d₁).vertices := by
    rw [← hy]
    exact ξ.2.2
  have hL : (enc.inherit hG h01).headSym (d := none) ξ =
      enc.sym (Sum.elim (G d₀).tgt (G d₁).tgt y)
        (some (execHome G d₀ d₁ (Sum.elim (G d₀).tgt (G d₁).tgt y)))
        (liftSide G d₀ d₁ (Sum.elim (G d₀).tgt (G d₁).tgt y)
          (otherSide (execFamily G d₀ d₁) (Sum.elim (G d₀).tgt (G d₁).tgt y) none)) := by
    rw [← hy]
    rfl
  have hR : enc.pathHeadSym d₀ d₁ ξ.1 = enc.unionHeadSym d₀ d₁ y := by
    rw [← hy]
    rfl
  rw [hL, hR, liftSide_otherSide_execFamily hG hv]
  rcases y with e | e
  · show enc.sym ((G d₀).tgt e) (some (execHome G d₀ d₁ ((G d₀).tgt e)))
        (otherSide G ((G d₀).tgt e) (execHome G d₀ d₁ ((G d₀).tgt e))) =
      enc.sym ((G d₀).tgt e) (some d₀) (otherSide G ((G d₀).tgt e) d₀)
    rw [execHome, ite_eq_left ((G d₀).tgt_mem e)]
  · have hv0 : (G d₁).tgt e ∉ (G d₀).vertices := fun h0 => by
      rcases Finset.mem_symmDiff.1 hv with h | h
      · exact h.2 ((G d₁).tgt_mem e)
      · exact h.2 h0
    show enc.sym ((G d₁).tgt e) (some (execHome G d₀ d₁ ((G d₁).tgt e)))
        (otherSide G ((G d₁).tgt e) (execHome G d₀ d₁ ((G d₁).tgt e))) =
      enc.sym ((G d₁).tgt e) (some d₁) (otherSide G ((G d₁).tgt e) d₁)
    rw [execHome, ite_eq_right hv0]

end Inheritance

section Execution

variable {k V D : Type*} [Field k] [DecidableEq V] {E : D → Type w}
  {G : (d : D) → GradedGraph k V (E d)} {Symbol : Type u} (enc : Encoding G Symbol)
  (t : GroundTerm Symbol) {d₀ d₁ : D}

/-- The second sentence of **Theorem 7.14**: for the encoding that `𝔇_{GH}` inherits, an edge `ξ`
of `G ⋈ H` has the configuration `⟨ξ⟩ = [f_ξ⁻, g_ξ⁺]`, with `f_ξ` the tail symbol of the first
edge of `ξ` and `g_ξ` the head symbol of its last edge. -/
theorem edgeConf_inherit (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    (ξ : ExecEdge (G d₀) (G d₁)) :
    (enc.inherit hG h01).edgeConf t (d := none) ξ =
      edge k (enc.pathTailSym d₀ d₁ ξ.1, t) (enc.pathHeadSym d₀ d₁ ξ.1, t) := by
  show edge k ((enc.inherit hG h01).tailSym (d := none) ξ, t)
      ((enc.inherit hG h01).headSym (d := none) ξ, t) = _
  rw [tailSym_inherit, headSym_inherit]

open Classical in
/-- The boundary part of **Theorem 7.14**: for two distinct graphs `G` and `H` of a family without
triple vertices and a finite set `T` of symbols that contains those of their edges, the series of
edges of the effective boundary `Ω^∂`, on the symbols of `T` outside the cut, is `enc(G ⋈ H)` for
the encoding that `𝔇_{GH}` inherits (the steps "The boundary" and "The inherited symbols"). -/
theorem seriesOfEdges_effectiveBoundary_eq_encode (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    {T : Finset Symbol}
    (hT : ∀ x, enc.unionTailSym d₀ d₁ x ∈ T ∧ enc.unionHeadSym d₀ d₁ x ∈ T) :
    seriesOfEdges (fun f : {s : T // s.1 ∉ enc.cut d₀ d₁} => ((f.1 : Symbol), t))
        (MatrixSeries.effectiveBoundary
          ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val)
          ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val
            (Subtype.val : {s : T // s.1 ∈ enc.cut d₀ d₁} → T))
          ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val)
          ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val)) =
      (enc.inherit hG h01).encode t none := by
  refine PowerSeries.ext fun n => ?_
  let Sn : Finset (ExecEdge (G d₀) (G d₁)) :=
    ((execFamily G d₀ d₁ none).finite_order_le n).toFinset
  have hSn : ∀ ξ : ExecEdge (G d₀) (G d₁), coeff n ξ.1.weight ≠ 0 → ξ ∈ Sn :=
    fun ξ hξ => (Set.Finite.mem_toFinset _).2 (order_le n hξ)
  have hB : ∀ f g : {s : T // s.1 ∉ enc.cut d₀ d₁},
      coeff n (MatrixSeries.effectiveBoundary
          ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val)
          ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val
            (Subtype.val : {s : T // s.1 ∈ enc.cut d₀ d₁} → T))
          ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val)
          ((enc.symbolMatrix d₀ d₁ T).submatrix Subtype.val Subtype.val) f g) =
        ∑ ξ ∈ Sn, if enc.pathTailSym d₀ d₁ ξ.1 = f.1 ∧ enc.pathHeadSym d₀ d₁ ξ.1 = g.1 then
          coeff n ξ.1.weight else 0 := by
    intro f g
    rw [enc.effectiveBoundary_symbolMatrix_apply hG h01 hT f g, coeff_mk]
    refine finsum_eq_sum_of_support_subset _ fun ξ hξ => ?_
    rw [Function.mem_support] at hξ
    by_cases hc : enc.pathTailSym d₀ d₁ ξ.1 = f.1 ∧ enc.pathHeadSym d₀ d₁ ξ.1 = g.1
    · rw [ite_eq_left hc] at hξ
      exact hSn ξ hξ
    · rw [ite_eq_right hc] at hξ
      exact absurd rfl hξ
  rw [coeff_seriesOfEdges, coeff_encode]
  simp only [hB, Finset.sum_smul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [edgeConf_inherit]
  exact sum_sum_ite_smul (Subtype.val_injective.comp Subtype.val_injective)
    (i₀ := ⟨⟨enc.pathTailSym d₀ d₁ ξ.1, (hT (ξ.1.1.head ξ.1.2.1)).1⟩,
      (enc.unionTailSym_notMem_cut_iff hG h01 (ξ.1.1.head ξ.1.2.1)).2 ξ.2.1⟩)
    (j₀ := ⟨⟨enc.pathHeadSym d₀ d₁ ξ.1, (hT (ξ.1.1.getLast ξ.1.2.1)).2⟩,
      (enc.unionHeadSym_notMem_cut_iff hG h01 (ξ.1.1.getLast ξ.1.2.1)).2 ξ.2.2⟩) rfl rfl _
    (fun s s' => edge k (s, t) (s', t))

open Classical in
/-- **Theorem 7.14** (graph execution and measurement): for an encoding of a family of graded
graphs without triple vertices and two distinct graphs `G` and `H` of it, with the ground term `t`
as every argument, `(enc G + enc H)_{A_GH} = ⟦G, H⟧_z [] + enc(G ⋈ H)`, where `A_GH` is the cut
and `G ⋈ H` is encoded by the inherited symbols (`edgeConf_inherit`). -/
theorem hide_encode_add_encode [CharZero k] (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁) :
    hide k (enc.cut d₀ d₁) (enc.encode t d₀ + enc.encode t d₁) =
      map (algebraMap k (ConfigurationAlgebra k Symbol)) (gradedMeasurement (G d₀) (G d₁)) +
        (enc.inherit hG h01).encode t none := by
  have hT := enc.unionSym_mem_vertexSymbols (d₀ := d₀) (d₁ := d₁)
  rw [enc.encode_add_encode_eq_seriesOfEdges t hT,
    hide_seriesOfEdges (enc.cut d₀ d₁)
      (loc := fun s : enc.vertexSymbols d₀ d₁ => ((s : Symbol), t))
      (fun a b h => Subtype.ext (congrArg Prod.fst h)) (enc.constantCoeff_symbolMatrix d₀ d₁ _)]
  congr 1
  · exact congrArg (map (algebraMap k (ConfigurationAlgebra k Symbol)))
      (enc.neg_seriesLog_det_symbolMatrix d₀ d₁ hG h01 hT)
  · exact enc.seriesOfEdges_effectiveBoundary_eq_encode t hG h01 hT

end Execution

end Encoding

end GradedGraph

end Contraction
