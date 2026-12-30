import TranscendentalSyntaxMathlib.Lists.Classical.GraphEncodings

/-!
# The inherited encoding seen from a third graph

Paper II, Lemma A.16 (ALG-121): for an encoding of a family `𝔇` of graded graphs without triple
vertices, distinct graphs `F`, `G` and `H` of it, and the encoding that `𝔇_{FG}` inherits,
`A_{(F ⋈ G) H} = A_{FH} ∪ A_{GH}`, and `enc H` is the same in both encodings. The statement is the
paper's, with a fixed ground term `t` as every argument in place of `nil`, and with `𝔇` and
`𝔇_{FG}` read as indexed families, as in `GraphEncodings.lean`: `F` and `G` are two distinct
indices, `H` is an index `K` other than both, and `𝔇_{FG}` keeps `H` at the index `some K`.

The proof is the paper's. No vertex lies in `F`, `G` and `H`, so the vertices that `F ⋈ G` shares
with `H` are those that `F` or `G` shares with `H`, and at such a vertex `v` the inherited symbols
are `v_{(F ⋈ G) H} = v_{FH}` and `v_{H (F ⋈ G)} = v_{HF}`, or likewise with `G`. At every vertex
of `H`, the side other than `H` in `𝔇_{FG}` stands for the same side in `𝔇`, so the edges of `H`
keep their symbols.

- At a vertex `v` of `H`, the side of `v` other than `H` in `𝔇_{FG}` stands for its side other
  than `H` in `𝔇` (`GradedGraph.Encoding.liftSide_otherSide_execFamily_some`).
- The cut (`GradedGraph.Encoding.cut_inherit`).
- The edges of `H` keep their tail and head symbols (`GradedGraph.Encoding.tailSym_inherit_some`,
  `GradedGraph.Encoding.headSym_inherit_some`), so `enc H` is the same in both encodings
  (`GradedGraph.Encoding.encode_inherit_some`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/Classical/`: `edge`
(`DeterminantFormula.lean`), `GradedGraph`, `GradedGraph.vertices`, `GradedGraph.src_mem` and
`GradedGraph.tgt_mem` (`GradedGraphs.lean`), and `GradedGraph.NoTripleVertices`,
`GradedGraph.otherSide`, `GradedGraph.otherSide_eq_some_iff`, `GradedGraph.execFamily`,
`GradedGraph.noTripleVertices_execFamily`, `GradedGraph.execHome`, `GradedGraph.liftSide`,
`GradedGraph.Encoding`, `GradedGraph.Encoding.sym`, `GradedGraph.Encoding.tailSym`,
`GradedGraph.Encoding.headSym`, `GradedGraph.Encoding.cut`, `GradedGraph.Encoding.inherit`,
`GradedGraph.Encoding.edgeConf` and `GradedGraph.Encoding.encode` (`GraphEncodings.lean`); from
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`: `GroundTerm`
(`GroundConfigurations.lean`); and from `TranscendentalSyntaxMathlib/Analysis/`:
`Words.WeightedGraph.src`, `Words.WeightedGraph.tgt` and `Words.WeightedGraph.weight`
(`InteractionGraphs.lean`). No core declaration is used.
-/

open PowerSeries

universe u w

namespace Contraction

namespace GradedGraph

namespace Encoding

section Inheritance

variable {k V D : Type*} [CommRing k] [DecidableEq V] {E : D → Type w}
  {G : (d : D) → GradedGraph k V (E d)} {d₀ d₁ : D}

/-- At a vertex `v` of a graph `K` of `𝔇` other than `G` and `H`, the side of `v` other than `K`
in `𝔇_{GH}` stands for the side of `v` other than `K` in `𝔇` (Definition 7.12). -/
theorem liftSide_otherSide_execFamily_some (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    (K : {d : D // d ≠ d₀ ∧ d ≠ d₁}) {v : V} (hv : v ∈ (G K.1).vertices) :
    liftSide G d₀ d₁ v (otherSide (execFamily G d₀ d₁) v (some K)) = otherSide G v K.1 := by
  have hG' : NoTripleVertices (execFamily G d₀ d₁) := noTripleVertices_execFamily hG
  have hn : v ∈ (execFamily G d₀ d₁ (some K)).vertices := hv
  have hnot : ∀ {a b : D}, a ≠ b → a ≠ K.1 → b ≠ K.1 → v ∈ (G a).vertices →
      v ∉ (G b).vertices := by
    intro a b hab ha hb hva hvb
    rcases hG v a b K.1 hva hvb hv with h | h | h
    · exact hab h
    · exact ha h
    · exact hb h
  rcases h : otherSide G v K.1 with _ | d'
  · rcases h' : otherSide (execFamily G d₀ d₁) v (some K) with _ | a
    · rfl
    · exfalso
      obtain ⟨ha, hva⟩ := (otherSide_eq_some_iff hG' hn).1 h'
      rcases a with _ | K'
      · have hva' : v ∈ symmDiff (G d₀).vertices (G d₁).vertices := hva
        rcases Finset.mem_symmDiff.1 hva' with ⟨h0, -⟩ | ⟨h1, -⟩
        · have h'' := (otherSide_eq_some_iff hG hv (d' := d₀)).2 ⟨K.2.1.symm, h0⟩
          rw [h] at h''
          exact Option.some_ne_none _ h''.symm
        · have h'' := (otherSide_eq_some_iff hG hv (d' := d₁)).2 ⟨K.2.2.symm, h1⟩
          rw [h] at h''
          exact Option.some_ne_none _ h''.symm
      · have hK' : K'.1 ≠ K.1 := fun hc => ha (congrArg some (Subtype.ext hc))
        have h'' := (otherSide_eq_some_iff hG hv (d' := K'.1)).2 ⟨hK', hva⟩
        rw [h] at h''
        exact Option.some_ne_none _ h''.symm
  · obtain ⟨hd', hvd'⟩ := (otherSide_eq_some_iff hG hv).1 h
    by_cases h0 : d' = d₀
    · rw [h0] at hvd'
      have hv1 : v ∉ (G d₁).vertices := hnot h01 K.2.1.symm K.2.2.symm hvd'
      have hs : v ∈ (execFamily G d₀ d₁ none).vertices :=
        Finset.mem_symmDiff.2 (Or.inl ⟨hvd', hv1⟩)
      rw [(otherSide_eq_some_iff hG' hn (d' := none)).2 ⟨(Option.some_ne_none _).symm, hs⟩,
        h0]
      show some (execHome G d₀ d₁ v) = some d₀
      rw [execHome, ite_eq_left hvd']
    · by_cases h1 : d' = d₁
      · rw [h1] at hvd'
        have hv0 : v ∉ (G d₀).vertices := hnot (Ne.symm h01) K.2.2.symm K.2.1.symm hvd'
        have hs : v ∈ (execFamily G d₀ d₁ none).vertices :=
          Finset.mem_symmDiff.2 (Or.inr ⟨hvd', hv0⟩)
        rw [(otherSide_eq_some_iff hG' hn (d' := none)).2 ⟨(Option.some_ne_none _).symm, hs⟩,
          h1]
        show some (execHome G d₀ d₁ v) = some d₁
        rw [execHome, ite_eq_right hv0]
      · have hK : (⟨d', h0, h1⟩ : {d : D // d ≠ d₀ ∧ d ≠ d₁}) ≠ K := fun hc =>
          hd' (congrArg Subtype.val hc)
        rw [(otherSide_eq_some_iff hG' hn (d' := some ⟨d', h0, h1⟩)).2
          ⟨fun hc => hK (Option.some_injective _ hc), hvd'⟩]
        rfl

variable {Symbol : Type u} (enc : Encoding G Symbol)

/-- **Lemma A.16**, the cut: for distinct graphs `F`, `G` and `H` of `𝔇`, the cut of `F ⋈ G` and
`H` for the encoding that `𝔇_{FG}` inherits is `A_{(F ⋈ G) H} = A_{FH} ∪ A_{GH}`. -/
theorem cut_inherit (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    (K : {d : D // d ≠ d₀ ∧ d ≠ d₁}) :
    (enc.inherit hG h01).cut none (some K) = enc.cut d₀ K.1 ∪ enc.cut d₁ K.1 := by
  ext s
  constructor
  · rintro ⟨v, hv, hvK, hs⟩
    have hv' : v ∈ symmDiff (G d₀).vertices (G d₁).vertices := hv
    have hvK' : v ∈ (G K.1).vertices := hvK
    have hs' : s = enc.sym v (some (execHome G d₀ d₁ v)) (some K.1) ∨
        s = enc.sym v (some K.1) (some (execHome G d₀ d₁ v)) := hs
    by_cases h0 : v ∈ (G d₀).vertices
    · rw [execHome, ite_eq_left h0] at hs'
      exact Or.inl ⟨v, h0, hvK', hs'⟩
    · have h1 : v ∈ (G d₁).vertices := by
        rcases Finset.mem_symmDiff.1 hv' with h | h
        · exact absurd h.1 h0
        · exact h.1
      rw [execHome, ite_eq_right h0] at hs'
      exact Or.inr ⟨v, h1, hvK', hs'⟩
  · rintro (⟨v, h0, hvK, hs⟩ | ⟨v, h1, hvK, hs⟩)
    · have h1 : v ∉ (G d₁).vertices := fun h1 => by
        rcases hG v d₀ d₁ K.1 h0 h1 hvK with h | h | h
        · exact h01 h
        · exact K.2.1 h.symm
        · exact K.2.2 h.symm
      refine ⟨v, Finset.mem_symmDiff.2 (Or.inl ⟨h0, h1⟩), hvK, ?_⟩
      show s = enc.sym v (some (execHome G d₀ d₁ v)) (some K.1) ∨
        s = enc.sym v (some K.1) (some (execHome G d₀ d₁ v))
      rw [execHome, ite_eq_left h0]
      exact hs
    · have h0 : v ∉ (G d₀).vertices := fun h0 => by
        rcases hG v d₀ d₁ K.1 h0 h1 hvK with h | h | h
        · exact h01 h
        · exact K.2.1 h.symm
        · exact K.2.2 h.symm
      refine ⟨v, Finset.mem_symmDiff.2 (Or.inr ⟨h1, h0⟩), hvK, ?_⟩
      show s = enc.sym v (some (execHome G d₀ d₁ v)) (some K.1) ∨
        s = enc.sym v (some K.1) (some (execHome G d₀ d₁ v))
      rw [execHome, ite_eq_right h0]
      exact hs

/-- **Lemma A.16**, tails: for the encoding that `𝔇_{FG}` inherits, an edge of a graph `H` of
`𝔇` other than `F` and `G` keeps its tail symbol. -/
theorem tailSym_inherit_some (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    (K : {d : D // d ≠ d₀ ∧ d ≠ d₁}) (e : E K.1) :
    (enc.inherit hG h01).tailSym (d := some K) e = enc.tailSym e := by
  show enc.sym ((G K.1).src e)
      (liftSide G d₀ d₁ ((G K.1).src e)
        (otherSide (execFamily G d₀ d₁) ((G K.1).src e) (some K))) (some K.1) =
    enc.sym ((G K.1).src e) (otherSide G ((G K.1).src e) K.1) (some K.1)
  rw [liftSide_otherSide_execFamily_some hG h01 K ((G K.1).src_mem e)]

/-- **Lemma A.16**, heads: for the encoding that `𝔇_{FG}` inherits, an edge of a graph `H` of
`𝔇` other than `F` and `G` keeps its head symbol. -/
theorem headSym_inherit_some (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    (K : {d : D // d ≠ d₀ ∧ d ≠ d₁}) (e : E K.1) :
    (enc.inherit hG h01).headSym (d := some K) e = enc.headSym e := by
  show enc.sym ((G K.1).tgt e) (some K.1)
      (liftSide G d₀ d₁ ((G K.1).tgt e)
        (otherSide (execFamily G d₀ d₁) ((G K.1).tgt e) (some K))) =
    enc.sym ((G K.1).tgt e) (some K.1) (otherSide G ((G K.1).tgt e) K.1)
  rw [liftSide_otherSide_execFamily_some hG h01 K ((G K.1).tgt_mem e)]

end Inheritance

section Series

variable {k V D : Type*} [Field k] [DecidableEq V] {E : D → Type w}
  {G : (d : D) → GradedGraph k V (E d)} {Symbol : Type u} (enc : Encoding G Symbol)
  (t : GroundTerm Symbol) {d₀ d₁ : D}

/-- **Lemma A.16**, the encoding: for distinct graphs `F`, `G` and `H` of `𝔇`, `enc H` is the
same for the encoding of `𝔇` and for the one that `𝔇_{FG}` inherits. -/
theorem encode_inherit_some (hG : NoTripleVertices G) (h01 : d₀ ≠ d₁)
    (K : {d : D // d ≠ d₀ ∧ d ≠ d₁}) :
    (enc.inherit hG h01).encode t (some K) = enc.encode t K.1 := by
  have h : ∀ e : E K.1, (enc.inherit hG h01).edgeConf t (d := some K) e = enc.edgeConf t e :=
    fun e => by
      show edge k ((enc.inherit hG h01).tailSym (d := some K) e, t)
          ((enc.inherit hG h01).headSym (d := some K) e, t) =
        edge k (enc.tailSym e, t) (enc.headSym e, t)
      rw [tailSym_inherit_some, headSym_inherit_some]
  show (PowerSeries.mk fun n => ∑ᶠ e : E K.1,
      coeff n ((G K.1).weight e) • (enc.inherit hG h01).edgeConf t (d := some K) e) =
    PowerSeries.mk fun n => ∑ᶠ e : E K.1, coeff n ((G K.1).weight e) • enc.edgeConf t e
  simp only [h]

end Series

end Encoding

end GradedGraph

end Contraction
