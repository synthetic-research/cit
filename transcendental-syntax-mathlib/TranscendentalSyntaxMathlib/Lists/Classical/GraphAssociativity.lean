import TranscendentalSyntaxMathlib.Lists.Classical.GraphTrefoil

/-!
# Associativity of graph execution, up to total weights

Paper II, Theorem 7.16 (ALG-108), its total weights: for the graphs `F`, `G` and `H` at three
distinct indices of a family of graded graphs without triple vertices, the three iterated graph
executions `(F ⋈ G) ⋈ H`, `(G ⋈ H) ⋈ F` and `(H ⋈ F) ⋈ G` have the same total weight from `v`
to `v'`, for all vertices `v` and `v'`. The statement is the paper's, with the family read as an
indexed family, as in `GraphEncodings.lean`; the paper's set `{F, G, H}` is the family indexed
by itself. It takes no encoding: the proof encodes the family by the triples themselves. The
weights lie in a field of characteristic zero, as in the paper; the proof needs it through the
display. The last sentence of the theorem, on the case `z = 1`, is not proved here.

The proof is the paper's. The first line of the display of Theorem 7.16 in two orders, the
independence of `S_A` from the order and the trefoil identity (`GraphTrefoil.lean`) give
`enc((F ⋈ G) ⋈ H) = enc((G ⋈ H) ⋈ F)`, each in its twice inherited encoding. In each iterated
graph execution a vertex `w` lies in exactly one graph `h(w)` among `F`, `G` and `H`, and its
inherited symbols are those of `w` in `h(w)`, whatever the order; by the injectivity of the
encoding they determine `w`. So in each degree the coefficient of `[s⁻, s'⁺]` in either encoding,
for the tail symbol `s` of `v` and the head symbol `s'` of `v'` in their graphs, is the total
weight from `v` to `v'`; and a vertex in none of `F`, `G` and `H` has no edge.

- Configurations: `[λ⁻, λ'⁺]` determines `λ` and `λ'` (`eq_and_eq_of_mk_literal_pair`).
- Total weights vanish from a vertex that no edge leaves and to one that no edge enters
  (`GradedGraph.totalWeight_eq_zero_of_forall_src_ne`,
  `GradedGraph.totalWeight_eq_zero_of_forall_tgt_ne`), and the coefficients of an encoding at
  `[s⁻, s'⁺]` are total weights when the symbols `s` and `s'` single out the edges from `v` and
  those to `v'` (`GradedGraph.Encoding.coeff_coeff_encode_eq_coeff_totalWeight`).
- The graph `h(w)`: a vertex `w` of `(V(F) ∆ V(G)) ∆ V(H)` lies in one of `F`, `G` and `H`
  (`GradedGraph.exists_mem_of_mem_symmDiff_symmDiff`), and only one, without triple vertices
  (`GradedGraph.eq_of_mem_symmDiff_symmDiff`).
- The twice inherited symbols: in `(𝔇_{FG})_{(F ⋈ G) H}` the graph `(F ⋈ G) ⋈ H` stands for
  `h(w)` (`GradedGraph.Encoding.liftSide_liftSide_some_none`) and the other side of `w` for its
  side other than `h(w)` (`GradedGraph.Encoding.liftSide_liftSide_otherSide`), so the tail and
  head symbols of an edge are those of its ends in their graphs, and they determine the ends
  (`GradedGraph.Encoding.tailSym_inherit_inherit_eq_iff`,
  `GradedGraph.Encoding.headSym_inherit_inherit_eq_iff`).
- Theorem 7.16, total weights: in two orders (`GradedGraph.totalWeight_graphExecution_rotate`)
  and in the three (`GradedGraph.totalWeight_graphExecution_graphExecution`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/Classical/`:
`GradedGraph`, `GradedGraph.vertices`, `GradedGraph.totalWeight`, `GradedGraph.coeff_totalWeight`,
`GradedGraph.AltPath.src`, `GradedGraph.AltPath.tgt`, `GradedGraph.ExecEdge` and
`GradedGraph.graphExecution` (`GradedGraphs.lean`), `GradedGraph.NoTripleVertices`,
`GradedGraph.IsSide`, `GradedGraph.otherSide`, `GradedGraph.otherSide_ne`,
`GradedGraph.isSide_otherSide`, `GradedGraph.execFamily`, `GradedGraph.execHome`,
`GradedGraph.execHome_mem`, `GradedGraph.liftGraph`, `GradedGraph.liftSide`,
`GradedGraph.noTripleVertices_execFamily`, `GradedGraph.Encoding`, `GradedGraph.Encoding.sym`,
`GradedGraph.Encoding.injective`, `GradedGraph.Encoding.tailSym`, `GradedGraph.Encoding.headSym`,
`GradedGraph.Encoding.inherit`, `GradedGraph.Encoding.encode` and
`GradedGraph.Encoding.coeff_encode` (`GraphEncodings.lean`),
`GradedGraph.Encoding.liftSide_otherSide_execFamily` (`GraphExecution.lean`),
`GradedGraph.Encoding.liftSide_otherSide_execFamily_some` (`GraphInheritance.lean`), and
`GradedGraph.Encoding.ofTriples`, `GradedGraph.Encoding.hide_encode_add_encode_add_encode`,
`GradedGraph.Encoding.hide_encode_add_encode_add_encode_rotate` and `GradedGraph.trefoil`
(`GraphTrefoil.lean`); from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`Configuration.mk` and `Configuration.ofMultiset_coe` (`Configuration.lean`), and `GroundTerm`,
`GroundLocation`, `GroundItem`, `GroundLocation.literal`, `GroundLocation.literal_eq_literal_iff`,
`groundConfiguration` and `groundConfiguration_injective` (`GroundConfigurations.lean`); and from
`TranscendentalSyntaxMathlib/Analysis/`: `Words.WeightedGraph.src`, `Words.WeightedGraph.tgt` and
`Words.WeightedGraph.weight` (`InteractionGraphs.lean`). The core declarations used are
`Sign.neg`, `Sign.pos` and `Term.symbol`.
-/

universe u w

open PowerSeries

namespace Contraction

section Pairs

variable {Symbol : Type u}

/-- The configuration `[λ⁻, λ'⁺]` determines `λ` and `λ'`. -/
theorem eq_and_eq_of_mk_literal_pair {l l' m m' : GroundLocation Symbol}
    (h : Configuration.mk [(GroundLocation.literal .neg l).1, (GroundLocation.literal .pos l').1] =
      Configuration.mk [(GroundLocation.literal .neg m).1, (GroundLocation.literal .pos m').1]) :
    l = m ∧ l' = m' := by
  have key : ∀ a b : GroundItem Symbol,
      Configuration.mk [a.1, b.1] = groundConfiguration (↑[a, b] : Multiset (GroundItem Symbol)) :=
    fun a b => by
      rw [groundConfiguration, Multiset.map_coe, Configuration.ofMultiset_coe]
      rfl
  rw [key, key] at h
  have hm := groundConfiguration_injective h
  have ha : GroundLocation.literal .neg l ∈
      [GroundLocation.literal .neg m, GroundLocation.literal .pos m'] := by
    rw [← Multiset.mem_coe, ← hm]
    simp
  have hb : GroundLocation.literal .pos l' ∈
      [GroundLocation.literal .neg m, GroundLocation.literal .pos m'] := by
    rw [← Multiset.mem_coe, ← hm]
    simp
  rw [List.mem_cons, List.mem_singleton] at ha hb
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact absurd (GroundLocation.literal_eq_literal_iff.1 hb).1 (by decide)
    · exact ⟨(GroundLocation.literal_eq_literal_iff.1 ha).2,
        (GroundLocation.literal_eq_literal_iff.1 hb).2⟩
  · exact absurd (GroundLocation.literal_eq_literal_iff.1 ha).1 (by decide)

end Pairs

namespace GradedGraph

section Weights

variable {k V E : Type*} [CommRing k]

/-- The total weight from a vertex that no edge leaves is `0`. -/
theorem totalWeight_eq_zero_of_forall_src_ne (K : GradedGraph k V E) {v : V} (v' : V)
    (h : ∀ e, K.src e ≠ v) : K.totalWeight v v' = 0 := by
  classical
  refine PowerSeries.ext fun n => ?_
  rw [coeff_totalWeight, map_zero]
  exact Finset.sum_eq_zero fun e _ => ite_eq_right fun he => h e he.1

/-- The total weight to a vertex that no edge enters is `0`. -/
theorem totalWeight_eq_zero_of_forall_tgt_ne (K : GradedGraph k V E) (v : V) {v' : V}
    (h : ∀ e, K.tgt e ≠ v') : K.totalWeight v v' = 0 := by
  classical
  refine PowerSeries.ext fun n => ?_
  rw [coeff_totalWeight, map_zero]
  exact Finset.sum_eq_zero fun e _ => ite_eq_right fun he => h e he.2

end Weights

section ThreeGraphs

variable {k V D : Type*} [CommRing k] [DecidableEq V] {E : D → Type w}
  {G : (d : D) → GradedGraph k V (E d)}

/-- A vertex of `(V(F) ∆ V(G)) ∆ V(H)` lies in one of `F`, `G` and `H`. -/
theorem exists_mem_of_mem_symmDiff_symmDiff {d₀ d₁ d₂ : D} {w : V}
    (hw : w ∈ symmDiff (symmDiff (G d₀).vertices (G d₁).vertices) (G d₂).vertices) :
    ∃ d, (d = d₀ ∨ d = d₁ ∨ d = d₂) ∧ w ∈ (G d).vertices := by
  simp only [Finset.mem_symmDiff] at hw
  rcases hw with ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩ | ⟨h, -⟩
  exacts [⟨d₀, Or.inl rfl, h⟩, ⟨d₁, Or.inr (Or.inl rfl), h⟩, ⟨d₂, Or.inr (Or.inr rfl), h⟩]

/-- Without triple vertices, a vertex of `(V(F) ∆ V(G)) ∆ V(H)` lies in only one of `F`, `G` and
`H`: the graph `h(v)` of the proof of **Theorem 7.16**. -/
theorem eq_of_mem_symmDiff_symmDiff (hG : NoTripleVertices G) {d₀ d₁ d₂ : D} (h01 : d₀ ≠ d₁)
    (h12 : d₁ ≠ d₂) (h20 : d₂ ≠ d₀) {w : V}
    (hw : w ∈ symmDiff (symmDiff (G d₀).vertices (G d₁).vertices) (G d₂).vertices) {d d' : D}
    (hd : d = d₀ ∨ d = d₁ ∨ d = d₂) (hd' : d' = d₀ ∨ d' = d₁ ∨ d' = d₂)
    (h : w ∈ (G d).vertices) (h' : w ∈ (G d').vertices) : d = d' := by
  have h3 : ¬ (w ∈ (G d₀).vertices ∧ w ∈ (G d₁).vertices ∧ w ∈ (G d₂).vertices) := by
    rintro ⟨a, b, c⟩
    rcases hG w d₀ d₁ d₂ a b c with e | e | e
    exacts [h01 e, h20 e.symm, h12 e]
  simp only [Finset.mem_symmDiff] at hw
  rcases hd with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl <;>
    first | rfl | (exfalso; tauto)

end ThreeGraphs

namespace Encoding

section Coefficients

variable {k V D : Type*} [Field k] {E : D → Type w}
  {G : (d : D) → GradedGraph k V (E d)} {Symbol : Type u} (enc : Encoding G Symbol)
  (t : GroundTerm Symbol)

/-- In each degree, the coefficient of the configuration `[s⁻, s'⁺]` in `enc K` is that of the
total weight from `v` to `v'`, when the edges of `K` with the tail symbol `s` are those from `v`
and those with the head symbol `s'` are those to `v'`. -/
theorem coeff_coeff_encode_eq_coeff_totalWeight (d : D) {v v' : V} {s s' : Symbol}
    (hs : ∀ e : E d, enc.tailSym e = s ↔ (G d).src e = v)
    (hs' : ∀ e : E d, enc.headSym e = s' ↔ (G d).tgt e = v') (n : ℕ) :
    (coeff n (enc.encode t d)).coeff (Configuration.mk [(GroundLocation.literal .neg (s, t)).1,
        (GroundLocation.literal .pos (s', t)).1]) =
      coeff n ((G d).totalWeight v v') := by
  classical
  rw [coeff_encode, MonoidAlgebra.coeff_sum, sum_apply, coeff_totalWeight]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MonoidAlgebra.coeff_smul_apply]
  show coeff n ((G d).weight e) • (MonoidAlgebra.single (Configuration.mk
      [(GroundLocation.literal .neg (enc.tailSym e, t)).1,
        (GroundLocation.literal .pos (enc.headSym e, t)).1]) (1 : k)).coeff _ = _
  rw [MonoidAlgebra.coeff_single]
  by_cases h : (G d).src e = v ∧ (G d).tgt e = v'
  · rw [ite_eq_left h, (hs e).2 h.1, (hs' e).2 h.2, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]
  · rw [ite_eq_right h, Finsupp.single_eq_of_ne' ?_, smul_zero]
    intro hc
    obtain ⟨h1, h2⟩ := eq_and_eq_of_mk_literal_pair hc
    exact h ⟨(hs e).1 (congrArg Prod.fst h1), (hs' e).1 (congrArg Prod.fst h2)⟩

end Coefficients

section Twice

variable {k V D : Type*} [CommRing k] [DecidableEq V] {E : D → Type w}
  {G : (d : D) → GradedGraph k V (E d)} {Symbol : Type u}

/-- In `(𝔇_{FG})_{(F ⋈ G) H}`, at a vertex `w` of `(F ⋈ G) ⋈ H`, the graph `(F ⋈ G) ⋈ H` stands
for the graph `h(w)` among `F`, `G` and `H` that contains `w`. -/
theorem liftSide_liftSide_some_none (hG : NoTripleVertices G) {d₀ d₁ d₂ : D} (h01 : d₀ ≠ d₁)
    (h12 : d₁ ≠ d₂) (h20 : d₂ ≠ d₀) {w : V}
    (hw : w ∈ symmDiff (symmDiff (G d₀).vertices (G d₁).vertices) (G d₂).vertices) {d : D}
    (hd : d = d₀ ∨ d = d₁ ∨ d = d₂) (hwd : w ∈ (G d).vertices) :
    liftSide G d₀ d₁ w
        (liftSide (execFamily G d₀ d₁) none (some ⟨d₂, h20, h12.symm⟩) w (some none)) =
      some d := by
  by_cases hFG : w ∈ symmDiff (G d₀).vertices (G d₁).vertices
  · have he : execHome (execFamily G d₀ d₁) none (some ⟨d₂, h20, h12.symm⟩) w = none := by
      rw [execHome]
      exact ite_eq_left hFG
    show some (liftGraph G d₀ d₁ w (execHome (execFamily G d₀ d₁) none (some _) w)) = some d
    rw [he]
    have hh : execHome G d₀ d₁ w = d₀ ∨ execHome G d₀ d₁ w = d₁ ∨ execHome G d₀ d₁ w = d₂ := by
      rw [execHome]
      split_ifs
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    exact congrArg some
      (eq_of_mem_symmDiff_symmDiff hG h01 h12 h20 hw hh hd (execHome_mem hFG) hwd)
  · have hH : w ∈ (G d₂).vertices := ((Finset.mem_symmDiff.1 hw).resolve_left fun h => hFG h.1).1
    have he : execHome (execFamily G d₀ d₁) none (some ⟨d₂, h20, h12.symm⟩) w =
        some ⟨d₂, h20, h12.symm⟩ := by
      rw [execHome]
      exact ite_eq_right hFG
    show some (liftGraph G d₀ d₁ w (execHome (execFamily G d₀ d₁) none (some _) w)) = some d
    rw [he]
    exact congrArg some
      (eq_of_mem_symmDiff_symmDiff hG h01 h12 h20 hw (Or.inr (Or.inr rfl)) hd hH hwd)

/-- In `(𝔇_{FG})_{(F ⋈ G) H}`, at a vertex `w` of `(F ⋈ G) ⋈ H`, its side other than
`(F ⋈ G) ⋈ H` stands for its side other than `h(w)` in `𝔇`. -/
theorem liftSide_liftSide_otherSide (hG : NoTripleVertices G) {d₀ d₁ d₂ : D} (h01 : d₀ ≠ d₁)
    (h12 : d₁ ≠ d₂) (h20 : d₂ ≠ d₀) {w : V}
    (hw : w ∈ symmDiff (symmDiff (G d₀).vertices (G d₁).vertices) (G d₂).vertices) {d : D}
    (hd : d = d₀ ∨ d = d₁ ∨ d = d₂) (hwd : w ∈ (G d).vertices) :
    liftSide G d₀ d₁ w (liftSide (execFamily G d₀ d₁) none (some ⟨d₂, h20, h12.symm⟩) w
        (otherSide (execFamily (execFamily G d₀ d₁) none (some ⟨d₂, h20, h12.symm⟩)) w none)) =
      otherSide G w d := by
  have hw' : w ∈ symmDiff (execFamily G d₀ d₁ none).vertices
      (execFamily G d₀ d₁ (some ⟨d₂, h20, h12.symm⟩)).vertices := hw
  rw [liftSide_otherSide_execFamily (noTripleVertices_execFamily hG) hw']
  by_cases hFG : w ∈ symmDiff (G d₀).vertices (G d₁).vertices
  · have hFG' : w ∈ (execFamily G d₀ d₁ none).vertices := hFG
    rw [execHome, ite_eq_left hFG', liftSide_otherSide_execFamily hG hFG]
    have hh : execHome G d₀ d₁ w = d₀ ∨ execHome G d₀ d₁ w = d₁ ∨ execHome G d₀ d₁ w = d₂ := by
      rw [execHome]
      split_ifs
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    exact congrArg (otherSide G w)
      (eq_of_mem_symmDiff_symmDiff hG h01 h12 h20 hw hh hd (execHome_mem hFG) hwd)
  · have hH : w ∈ (G d₂).vertices := ((Finset.mem_symmDiff.1 hw).resolve_left fun h => hFG h.1).1
    have hFG' : w ∉ (execFamily G d₀ d₁ none).vertices := hFG
    rw [execHome, ite_eq_right hFG',
      liftSide_otherSide_execFamily_some hG h01 ⟨d₂, h20, h12.symm⟩ hH]
    exact congrArg (otherSide G w)
      (eq_of_mem_symmDiff_symmDiff hG h01 h12 h20 hw (Or.inr (Or.inr rfl)) hd hH hwd)

/-- **Theorem 7.16**, the proof: in the encoding that `(𝔇_{FG})_{(F ⋈ G) H}` inherits, an edge of
`(F ⋈ G) ⋈ H` has the tail symbol `v_{K^v K}` of a vertex `v` of a graph `K` among `F`, `G` and
`H` exactly when it leaves `v`: its tail symbol is that of its source `w` in the graph `h(w)`,
`w_{out h(w)}` in the paper's family `{F, G, H}`, and the encoding is injective. -/
theorem tailSym_inherit_inherit_eq_iff (enc : Encoding G Symbol) (hG : NoTripleVertices G)
    {d₀ d₁ d₂ : D} (h01 : d₀ ≠ d₁) (h12 : d₁ ≠ d₂) (h20 : d₂ ≠ d₀)
    (ξ : ExecEdge (graphExecution (G d₀) (G d₁)) (G d₂)) {v : V} {d : D}
    (hd : d = d₀ ∨ d = d₁ ∨ d = d₂) (hv : v ∈ (G d).vertices) :
    ((enc.inherit hG h01).inherit (noTripleVertices_execFamily hG)
        (Option.some_ne_none (⟨d₂, h20, h12.symm⟩ : {d // d ≠ d₀ ∧ d ≠ d₁})).symm).tailSym
        (d := none) ξ = enc.sym v (otherSide G v d) (some d) ↔ ξ.1.src = v := by
  have hw : ξ.1.src ∈ symmDiff (symmDiff (G d₀).vertices (G d₁).vertices) (G d₂).vertices :=
    ξ.2.1
  obtain ⟨d', hd', hw'⟩ := exists_mem_of_mem_symmDiff_symmDiff hw
  have key : ((enc.inherit hG h01).inherit (noTripleVertices_execFamily hG)
      (Option.some_ne_none (⟨d₂, h20, h12.symm⟩ : {d // d ≠ d₀ ∧ d ≠ d₁})).symm).tailSym
      (d := none) ξ = enc.sym ξ.1.src (otherSide G ξ.1.src d') (some d') := by
    show enc.sym ξ.1.src
        (liftSide G d₀ d₁ ξ.1.src (liftSide (execFamily G d₀ d₁) none
          (some ⟨d₂, h20, h12.symm⟩) ξ.1.src (otherSide _ ξ.1.src none)))
        (liftSide G d₀ d₁ ξ.1.src (liftSide (execFamily G d₀ d₁) none
          (some ⟨d₂, h20, h12.symm⟩) ξ.1.src (some none))) = _
    rw [liftSide_liftSide_otherSide hG h01 h12 h20 hw hd' hw',
      liftSide_liftSide_some_none hG h01 h12 h20 hw hd' hw']
  rw [key]
  have hb : IsSide G ξ.1.src (some d') := hw'
  have hb' : IsSide G v (some d) := hv
  constructor
  · intro h
    exact (enc.injective (isSide_otherSide hG hw') hb (otherSide_ne _ _)
      (isSide_otherSide hG hv) hb' (otherSide_ne _ _) h).1
  · rintro rfl
    rw [eq_of_mem_symmDiff_symmDiff hG h01 h12 h20 hw hd' hd hw' hv]

/-- **Theorem 7.16**, the proof: in the encoding that `(𝔇_{FG})_{(F ⋈ G) H}` inherits, an edge of
`(F ⋈ G) ⋈ H` has the head symbol `v_{K K^v}` of a vertex `v` of a graph `K` among `F`, `G` and
`H` exactly when it enters `v`: its head symbol is that of its target `w` in the graph `h(w)`,
`w_{h(w) out}` in the paper's family `{F, G, H}`, and the encoding is injective. -/
theorem headSym_inherit_inherit_eq_iff (enc : Encoding G Symbol) (hG : NoTripleVertices G)
    {d₀ d₁ d₂ : D} (h01 : d₀ ≠ d₁) (h12 : d₁ ≠ d₂) (h20 : d₂ ≠ d₀)
    (ξ : ExecEdge (graphExecution (G d₀) (G d₁)) (G d₂)) {v : V} {d : D}
    (hd : d = d₀ ∨ d = d₁ ∨ d = d₂) (hv : v ∈ (G d).vertices) :
    ((enc.inherit hG h01).inherit (noTripleVertices_execFamily hG)
        (Option.some_ne_none (⟨d₂, h20, h12.symm⟩ : {d // d ≠ d₀ ∧ d ≠ d₁})).symm).headSym
        (d := none) ξ = enc.sym v (some d) (otherSide G v d) ↔ ξ.1.tgt = v := by
  have hw : ξ.1.tgt ∈ symmDiff (symmDiff (G d₀).vertices (G d₁).vertices) (G d₂).vertices :=
    ξ.2.2
  obtain ⟨d', hd', hw'⟩ := exists_mem_of_mem_symmDiff_symmDiff hw
  have key : ((enc.inherit hG h01).inherit (noTripleVertices_execFamily hG)
      (Option.some_ne_none (⟨d₂, h20, h12.symm⟩ : {d // d ≠ d₀ ∧ d ≠ d₁})).symm).headSym
      (d := none) ξ = enc.sym ξ.1.tgt (some d') (otherSide G ξ.1.tgt d') := by
    show enc.sym ξ.1.tgt
        (liftSide G d₀ d₁ ξ.1.tgt (liftSide (execFamily G d₀ d₁) none
          (some ⟨d₂, h20, h12.symm⟩) ξ.1.tgt (some none)))
        (liftSide G d₀ d₁ ξ.1.tgt (liftSide (execFamily G d₀ d₁) none
          (some ⟨d₂, h20, h12.symm⟩) ξ.1.tgt (otherSide _ ξ.1.tgt none))) = _
    rw [liftSide_liftSide_otherSide hG h01 h12 h20 hw hd' hw',
      liftSide_liftSide_some_none hG h01 h12 h20 hw hd' hw']
  rw [key]
  have hb : IsSide G ξ.1.tgt (some d') := hw'
  have hb' : IsSide G v (some d) := hv
  constructor
  · intro h
    exact (enc.injective hb (isSide_otherSide hG hw') (otherSide_ne _ _).symm
      hb' (isSide_otherSide hG hv) (otherSide_ne _ _).symm h).1
  · rintro rfl
    rw [eq_of_mem_symmDiff_symmDiff hG h01 h12 h20 hw hd' hd hw' hv]

end Twice

end Encoding

section Associativity

variable {k V D : Type*} [Field k] [DecidableEq V] {E : D → Type w}
  {G : (d : D) → GradedGraph k V (E d)}

/-- **Theorem 7.16**, total weights, for two of the three orders: `(F ⋈ G) ⋈ H` and
`(G ⋈ H) ⋈ F` have the same total weight from `v` to `v'`, for all vertices `v` and `v'`.
The proof encodes the family by the triples themselves. -/
theorem totalWeight_graphExecution_rotate [CharZero k] (hG : NoTripleVertices G)
    {d₀ d₁ d₂ : D} (h01 : d₀ ≠ d₁) (h12 : d₁ ≠ d₂) (h20 : d₂ ≠ d₀) (v v' : V) :
    (graphExecution (graphExecution (G d₀) (G d₁)) (G d₂)).totalWeight v v' =
      (graphExecution (graphExecution (G d₁) (G d₂)) (G d₀)).totalWeight v v' := by
  have enc := Encoding.ofTriples G
  have t : GroundTerm (Option (V × Option D × Option D)) := ⟨.symbol none, rfl⟩
  have hrot : ∀ {d : D}, (d = d₀ ∨ d = d₁ ∨ d = d₂) ↔ (d = d₁ ∨ d = d₂ ∨ d = d₀) := by
    intro d
    constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true]
  by_cases hv : ∃ d, (d = d₀ ∨ d = d₁ ∨ d = d₂) ∧ v ∈ (G d).vertices
  · by_cases hv' : ∃ d, (d = d₀ ∨ d = d₁ ∨ d = d₂) ∧ v' ∈ (G d).vertices
    · obtain ⟨d, hd, hvd⟩ := hv
      obtain ⟨d', hd', hvd'⟩ := hv'
      have hE : ((enc.inherit hG h01).inherit (noTripleVertices_execFamily hG)
            (Option.some_ne_none (⟨d₂, h20, h12.symm⟩ : {d // d ≠ d₀ ∧ d ≠ d₁})).symm).encode
            t none =
          ((enc.inherit hG h12).inherit (noTripleVertices_execFamily hG)
            (Option.some_ne_none (⟨d₀, h01, h20.symm⟩ : {d // d ≠ d₁ ∧ d ≠ d₂})).symm).encode
            t none := by
        have h1 := enc.hide_encode_add_encode_add_encode t hG h01 h12 h20
        have h2 := enc.hide_encode_add_encode_add_encode t hG h12 h20 h01
        rw [enc.hide_encode_add_encode_add_encode_rotate t d₀ d₁ d₂, h2,
          (trefoil hG h01 h12 h20).1] at h1
        exact (add_left_cancel h1).symm
      refine PowerSeries.ext fun n => ?_
      have h₁ := ((enc.inherit hG h01).inherit (noTripleVertices_execFamily hG)
        (Option.some_ne_none (⟨d₂, h20, h12.symm⟩ : {d // d ≠ d₀ ∧ d ≠ d₁})).symm
        ).coeff_coeff_encode_eq_coeff_totalWeight t none
        (fun ξ => enc.tailSym_inherit_inherit_eq_iff hG h01 h12 h20 ξ hd hvd)
        (fun ξ => enc.headSym_inherit_inherit_eq_iff hG h01 h12 h20 ξ hd' hvd') n
      have h₂ := ((enc.inherit hG h12).inherit (noTripleVertices_execFamily hG)
        (Option.some_ne_none (⟨d₀, h01, h20.symm⟩ : {d // d ≠ d₁ ∧ d ≠ d₂})).symm
        ).coeff_coeff_encode_eq_coeff_totalWeight t none
        (fun ξ => enc.tailSym_inherit_inherit_eq_iff hG h12 h20 h01 ξ (hrot.1 hd) hvd)
        (fun ξ => enc.headSym_inherit_inherit_eq_iff hG h12 h20 h01 ξ (hrot.1 hd') hvd') n
      rw [hE] at h₁
      exact h₁.symm.trans h₂
    · have h₁ : ∀ ξ, (graphExecution (graphExecution (G d₀) (G d₁)) (G d₂)).tgt ξ ≠ v' := by
        intro ξ h
        have hw : ξ.1.tgt ∈ symmDiff (symmDiff (G d₀).vertices (G d₁).vertices)
            (G d₂).vertices := ξ.2.2
        obtain ⟨d, hd, hw⟩ := exists_mem_of_mem_symmDiff_symmDiff hw
        have h' : ξ.1.tgt = v' := h
        exact hv' ⟨d, hd, h' ▸ hw⟩
      have h₂ : ∀ ξ, (graphExecution (graphExecution (G d₁) (G d₂)) (G d₀)).tgt ξ ≠ v' := by
        intro ξ h
        have hw : ξ.1.tgt ∈ symmDiff (symmDiff (G d₁).vertices (G d₂).vertices)
            (G d₀).vertices := ξ.2.2
        obtain ⟨d, hd, hw⟩ := exists_mem_of_mem_symmDiff_symmDiff hw
        have h' : ξ.1.tgt = v' := h
        exact hv' ⟨d, hrot.2 hd, h' ▸ hw⟩
      rw [totalWeight_eq_zero_of_forall_tgt_ne _ v h₁, totalWeight_eq_zero_of_forall_tgt_ne _ v h₂]
  · have h₁ : ∀ ξ, (graphExecution (graphExecution (G d₀) (G d₁)) (G d₂)).src ξ ≠ v := by
      intro ξ h
      have hw : ξ.1.src ∈ symmDiff (symmDiff (G d₀).vertices (G d₁).vertices)
          (G d₂).vertices := ξ.2.1
      obtain ⟨d, hd, hw⟩ := exists_mem_of_mem_symmDiff_symmDiff hw
      have h' : ξ.1.src = v := h
      exact hv ⟨d, hd, h' ▸ hw⟩
    have h₂ : ∀ ξ, (graphExecution (graphExecution (G d₁) (G d₂)) (G d₀)).src ξ ≠ v := by
      intro ξ h
      have hw : ξ.1.src ∈ symmDiff (symmDiff (G d₁).vertices (G d₂).vertices)
          (G d₀).vertices := ξ.2.1
      obtain ⟨d, hd, hw⟩ := exists_mem_of_mem_symmDiff_symmDiff hw
      have h' : ξ.1.src = v := h
      exact hv ⟨d, hrot.2 hd, h' ▸ hw⟩
    rw [totalWeight_eq_zero_of_forall_src_ne _ v' h₁, totalWeight_eq_zero_of_forall_src_ne _ v' h₂]

/-- **Theorem 7.16**, total weights: for the graphs `F`, `G` and `H` at three distinct indices of
a family without triple vertices, the three iterated graph executions `(F ⋈ G) ⋈ H`,
`(G ⋈ H) ⋈ F` and `(H ⋈ F) ⋈ G` have the same total weight from `v` to `v'`, for all vertices
`v` and `v'`. It takes no encoding. -/
theorem totalWeight_graphExecution_graphExecution [CharZero k] (hG : NoTripleVertices G)
    {d₀ d₁ d₂ : D} (h01 : d₀ ≠ d₁) (h12 : d₁ ≠ d₂) (h20 : d₂ ≠ d₀) (v v' : V) :
    (graphExecution (graphExecution (G d₀) (G d₁)) (G d₂)).totalWeight v v' =
        (graphExecution (graphExecution (G d₁) (G d₂)) (G d₀)).totalWeight v v' ∧
      (graphExecution (graphExecution (G d₁) (G d₂)) (G d₀)).totalWeight v v' =
        (graphExecution (graphExecution (G d₂) (G d₀)) (G d₁)).totalWeight v v' := by
  exact ⟨totalWeight_graphExecution_rotate hG h01 h12 h20 v v',
    totalWeight_graphExecution_rotate hG h12 h20 h01 v v'⟩

end Associativity

end GradedGraph

end Contraction
