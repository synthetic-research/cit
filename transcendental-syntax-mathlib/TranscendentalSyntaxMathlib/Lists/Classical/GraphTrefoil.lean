import TranscendentalSyntaxMathlib.Lists.Classical.GraphExecution
import TranscendentalSyntaxMathlib.Lists.Classical.GraphInheritance
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Staging

/-!
# Trefoil and associativity

Paper II, Theorem 7.16 (ALG-108), its display and its trefoil identity: for the graphs `F`, `G`
and `H` at three distinct indices of a family of graded graphs without triple vertices, an
encoding of the family, `S := enc F + enc G + enc H` and `A := A_{FG} ∪ A_{GH} ∪ A_{HF}`,
`S_A = (⟦F, G⟧_z + ⟦F ⋈ G, H⟧_z) [] + enc((F ⋈ G) ⋈ H)` with the inherited symbols, and likewise
in the other two orders; hence the trefoil identity
`⟦F, G⟧_z + ⟦F ⋈ G, H⟧_z = ⟦G, H⟧_z + ⟦G ⋈ H, F⟧_z = ⟦H, F⟧_z + ⟦H ⋈ F, G⟧_z`. The statement is
the paper's, with a fixed ground term `t` as every argument in place of `nil`, and with `𝔇`,
`𝔇_{FG}` and `(𝔇_{FG})_{(F ⋈ G) H}` read as indexed families, as in `GraphEncodings.lean`; the
paper's set `{F, G, H}` is the family indexed by itself. The trefoil identity takes no encoding:
the proof encodes the family by the triples themselves. The theorem's last two sentences, on the
total weights of the three iterated graph executions and on the case `z = 1`, are not proved here.

The proof is the paper's, except for its first step: `enc H` has no literal on `A_{FG}`, since
the symbols of the edges of `H` have the side `H` and those of `A_{FG}` the sides `F` and `G`,
by the injectivity of the encoding; the paper argues that no vertex of `H` is in `V(F) ∩ V(G)`.
Staging (Corollary 5.18), Theorem 7.14, independent parts (Corollary 5.17(3)) and Lemma A.16 give
`S_A = ((enc F + enc G)_{A_{FG}} + enc H)_{A_{FH} ∪ A_{GH}}`
`= ⟦F, G⟧_z [] + (enc(F ⋈ G) + enc H)_{A_{(F ⋈ G) H}}`,
and Theorem 7.14 in `𝔇_{FG}` gives the first line. The encodings contain no `[]`, so comparing the
coefficients of `[]` in the three lines gives the trefoil identity.

- Series in `k` times `[]`: without constant term, such a series is a programme
  (`isProgramme_map_algebraMap`), and it has no literal on any set of symbols
  (`isFreeSeries_map_algebraMap`).
- The encoding of a family by the triples themselves (`GradedGraph.Encoding.ofTriples`).
- The cut does not depend on the order of the two graphs (`GradedGraph.Encoding.cut_comm`), and an
  edge of `H` has its tail and head symbols outside `A_{FG}`
  (`GradedGraph.Encoding.tailSym_notMem_cut`, `GradedGraph.Encoding.headSym_notMem_cut`).
- The encoding of a graph is a programme (`GradedGraph.Encoding.isProgramme_encode`) with no
  literal on a set that contains none of its symbols
  (`GradedGraph.Encoding.edgeConf_mem_freeSubmodule`, `GradedGraph.Encoding.isFreeSeries_encode`),
  so `enc H` has none on `A_{FG}` (`GradedGraph.Encoding.isFreeSeries_encode_cut`). Its
  configurations `⟨e⟩` are not empty (`GradedGraph.Encoding.coeff_edgeConf_one`), so the
  coefficient of `[]` in `m [] + enc K` is that of `m`
  (`GradedGraph.Encoding.coeff_coeff_map_add_encode`).
- Theorem 7.16: the first line (`GradedGraph.Encoding.hide_encode_add_encode_add_encode`); the
  other two are the same theorem in the other orders, since `S_A` does not depend on the order
  (`GradedGraph.Encoding.hide_encode_add_encode_add_encode_rotate`); and the trefoil identity
  (`GradedGraph.trefoil`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/Classical/`:
`GradedGraph`, `GradedGraph.src_mem`, `GradedGraph.tgt_mem`, `GradedGraph.constantCoeff_weight`,
`GradedGraph.graphExecution`, `GradedGraph.gradedMeasurement` and
`GradedGraph.constantCoeff_gradedMeasurement` (`GradedGraphs.lean`),
`GradedGraph.NoTripleVertices`, `GradedGraph.IsSide`, `GradedGraph.otherSide`,
`GradedGraph.otherSide_ne`, `GradedGraph.isSide_otherSide`,
`GradedGraph.noTripleVertices_execFamily`, `GradedGraph.Encoding`, `GradedGraph.Encoding.sym`,
`GradedGraph.Encoding.injective`, `GradedGraph.Encoding.tailSym`, `GradedGraph.Encoding.headSym`,
`GradedGraph.Encoding.cut`, `GradedGraph.Encoding.inherit`, `GradedGraph.Encoding.edgeConf`,
`GradedGraph.Encoding.encode` and `GradedGraph.Encoding.coeff_encode` (`GraphEncodings.lean`),
`GradedGraph.Encoding.hide_encode_add_encode` (`GraphExecution.lean`), and
`GradedGraph.Encoding.cut_inherit` and `GradedGraph.Encoding.encode_inherit_some`
(`GraphInheritance.lean`); from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`ConfigurationAlgebra`, `Configuration.free_mk`, `Configuration.free_one` and `freeSubmodule`
(`Algebra.lean`), `Configuration.mk` (`Configuration.lean`), `hide`, `IsFreeSeries`,
`single_mem_freeSubmodule` and `one_mem_freeSubmodule` (`Expectation.lean`), `GroundTerm` and
`GroundLocation.literal` (`GroundConfigurations.lean`), `IsProgramme` (`Series.lean`), and
`hide_hide_add` and `hide_add_of_isFreeSeries` (`Staging.lean`); and from
`TranscendentalSyntaxMathlib/Analysis/`: `Words.WeightedGraph.src` and `Words.WeightedGraph.tgt`
(`InteractionGraphs.lean`). The core declarations used are `Sign.neg`, `Sign.pos` and
`Term.symbol`.
-/

universe u w

open PowerSeries

namespace Contraction

section Constants

variable {Symbol : Type u} {k : Type*} [Field k]

/-- A series in `k` without constant term, times the empty configuration, is a programme. -/
theorem isProgramme_map_algebraMap {f : PowerSeries k} (hf : constantCoeff f = 0) :
    IsProgramme (map (algebraMap k (ConfigurationAlgebra k Symbol)) f) := by
  rw [IsProgramme, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, hf, map_zero]

/-- A series in `k`, times the empty configuration, has no literal on any set of symbols. -/
theorem isFreeSeries_map_algebraMap (A : Set Symbol) (f : PowerSeries k) :
    IsFreeSeries k A (map (algebraMap k (ConfigurationAlgebra k Symbol)) f) := fun n => by
  rw [coeff_map, Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (one_mem_freeSubmodule A)

end Constants

namespace GradedGraph

namespace Encoding

section Triples

variable {k V D : Type*} [CommRing k] {E : D → Type w}

/-- The encoding of a family by the triples themselves, `v_{ab} := (v, a, b)`. -/
def ofTriples (G : (d : D) → GradedGraph k V (E d)) :
    Encoding G (Option (V × Option D × Option D)) where
  sym v a b := some (v, a, b)
  injective := by
    intro v w a b a' b' _ _ _ _ _ _ h
    simpa only [Option.some.injEq, Prod.mk.injEq] using h

end Triples

section Symbols

variable {k V D : Type*} [CommRing k] {E : D → Type w} {G : (d : D) → GradedGraph k V (E d)}
  {Symbol : Type u} (enc : Encoding G Symbol)

/-- The cut of two graphs does not depend on their order, `A_{GH} = A_{HG}` (Definition 7.12). -/
theorem cut_comm (d d' : D) : enc.cut d d' = enc.cut d' d := by
  ext s
  simp only [cut, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨v, h, h', hs⟩ <;> exact ⟨v, h', h, hs.symm⟩

/-- An edge of a graph `H` other than `F` and `G` has its tail symbol outside the cut `A_{FG}`:
the symbols of the cut have the sides `F` and `G`, and the tail symbol has the side `H`. -/
theorem tailSym_notMem_cut (hG : NoTripleVertices G) {d₀ d₁ d : D} (h01 : d₀ ≠ d₁)
    (h0 : d ≠ d₀) (h1 : d ≠ d₁) (e : E d) : enc.tailSym e ∉ enc.cut d₀ d₁ := by
  have ha : IsSide G ((G d).src e) (otherSide G ((G d).src e) d) :=
    isSide_otherSide hG ((G d).src_mem e)
  have hb : IsSide G ((G d).src e) (some d) := (G d).src_mem e
  rintro ⟨v, hv0, hv1, hs | hs⟩
  · have hv0' : IsSide G v (some d₀) := hv0
    have hv1' : IsSide G v (some d₁) := hv1
    exact h1 (Option.some_injective _ (enc.injective ha hb (otherSide_ne _ _) hv0' hv1'
      (fun h => h01 (Option.some_injective _ h)) hs).2.2)
  · have hv0' : IsSide G v (some d₀) := hv0
    have hv1' : IsSide G v (some d₁) := hv1
    exact h0 (Option.some_injective _ (enc.injective ha hb (otherSide_ne _ _) hv1' hv0'
      (fun h => h01 (Option.some_injective _ h).symm) hs).2.2)

/-- An edge of a graph `H` other than `F` and `G` has its head symbol outside the cut `A_{FG}`.
-/
theorem headSym_notMem_cut (hG : NoTripleVertices G) {d₀ d₁ d : D} (h01 : d₀ ≠ d₁)
    (h0 : d ≠ d₀) (h1 : d ≠ d₁) (e : E d) : enc.headSym e ∉ enc.cut d₀ d₁ := by
  have ha : IsSide G ((G d).tgt e) (some d) := (G d).tgt_mem e
  have hb : IsSide G ((G d).tgt e) (otherSide G ((G d).tgt e) d) :=
    isSide_otherSide hG ((G d).tgt_mem e)
  rintro ⟨v, hv0, hv1, hs | hs⟩
  · have hv0' : IsSide G v (some d₀) := hv0
    have hv1' : IsSide G v (some d₁) := hv1
    exact h0 (Option.some_injective _ (enc.injective ha hb (otherSide_ne _ _).symm hv0' hv1'
      (fun h => h01 (Option.some_injective _ h)) hs).2.1)
  · have hv0' : IsSide G v (some d₀) := hv0
    have hv1' : IsSide G v (some d₁) := hv1
    exact h1 (Option.some_injective _ (enc.injective ha hb (otherSide_ne _ _).symm hv1' hv0'
      (fun h => h01 (Option.some_injective _ h).symm) hs).2.1)

end Symbols

section Series

variable {k V D : Type*} [Field k] {E : D → Type w} {G : (d : D) → GradedGraph k V (E d)}
  {Symbol : Type u} (enc : Encoding G Symbol) (t : GroundTerm Symbol)

/-- The encoding of a graph has no constant term: it is a programme. -/
theorem isProgramme_encode (d : D) : IsProgramme (enc.encode t d) := by
  rw [IsProgramme, ← coeff_zero_eq_constantCoeff_apply, coeff_encode]
  exact Finset.sum_eq_zero fun e _ => by
    rw [coeff_zero_eq_constantCoeff_apply, (G d).constantCoeff_weight e, zero_smul]

/-- The configuration `⟨e⟩` of an edge has no literal on a set of symbols that contains neither
its tail symbol nor its head symbol. -/
theorem edgeConf_mem_freeSubmodule {A : Set Symbol} {d : D} (e : E d) (ht : enc.tailSym e ∉ A)
    (hh : enc.headSym e ∉ A) : enc.edgeConf t e ∈ freeSubmodule k A := by
  refine single_mem_freeSubmodule ?_
  rw [Configuration.free_mk]
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ht
  · obtain rfl := List.mem_singleton.1 hx
    exact hh

/-- The encoding of a graph has no literal on a set of symbols that contains none of the tail and
head symbols of its edges. -/
theorem isFreeSeries_encode {A : Set Symbol} {d : D} (ht : ∀ e : E d, enc.tailSym e ∉ A)
    (hh : ∀ e : E d, enc.headSym e ∉ A) : IsFreeSeries k A (enc.encode t d) := fun n => by
  rw [coeff_encode]
  exact sum_mem fun e _ =>
    Submodule.smul_mem _ _ (enc.edgeConf_mem_freeSubmodule t e (ht e) (hh e))

/-- The encoding of a graph `H` other than `F` and `G` has no literal on the cut `A_{FG}`. -/
theorem isFreeSeries_encode_cut (hG : NoTripleVertices G) {d₀ d₁ d : D} (h01 : d₀ ≠ d₁)
    (h0 : d ≠ d₀) (h1 : d ≠ d₁) : IsFreeSeries k (enc.cut d₀ d₁) (enc.encode t d) :=
  enc.isFreeSeries_encode t (enc.tailSym_notMem_cut hG h01 h0 h1)
    (enc.headSym_notMem_cut hG h01 h0 h1)

/-- The configuration `⟨e⟩` of an edge is not empty, so its coefficient of `[]` is zero. -/
theorem coeff_edgeConf_one {d : D} (e : E d) : (enc.edgeConf t e).coeff 1 = 0 := by
  have hne : Configuration.mk [(GroundLocation.literal .neg (enc.tailSym e, t)).1,
      (GroundLocation.literal .pos (enc.headSym e, t)).1] ≠ 1 := by
    intro h
    have h1 := Configuration.free_one (Symbol := Symbol) Set.univ
    rw [← h, Configuration.free_mk] at h1
    exact h1 _ (List.mem_cons.2 (Or.inl rfl)) (Set.mem_univ _)
  show (MonoidAlgebra.single _ (1 : k)).coeff 1 = 0
  rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' hne]

/-- In each degree, the coefficient of `[]` in `m [] + enc K` is that of `m`: the configurations
`⟨e⟩` are not empty. -/
theorem coeff_coeff_map_add_encode (m : PowerSeries k) (d : D) (n : ℕ) :
    (coeff n (map (algebraMap k (ConfigurationAlgebra k Symbol)) m + enc.encode t d)).coeff 1 =
      coeff n m := by
  rw [map_add, coeff_map, coeff_encode, MonoidAlgebra.coeff_add, add_apply,
    MonoidAlgebra.coeff_sum, sum_apply, Finset.sum_eq_zero, add_zero,
    MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  intro e _
  rw [MonoidAlgebra.coeff_smul_apply, enc.coeff_edgeConf_one t e, smul_zero]

/-- `S_A` in **Theorem 7.16** does not depend on which of the three graphs comes first. -/
theorem hide_encode_add_encode_add_encode_rotate [CharZero k] (d₀ d₁ d₂ : D) :
    hide k (enc.cut d₀ d₁ ∪ enc.cut d₁ d₂ ∪ enc.cut d₂ d₀)
        (enc.encode t d₀ + enc.encode t d₁ + enc.encode t d₂) =
      hide k (enc.cut d₁ d₂ ∪ enc.cut d₂ d₀ ∪ enc.cut d₀ d₁)
        (enc.encode t d₁ + enc.encode t d₂ + enc.encode t d₀) := by
  rw [add_rotate, Set.union_assoc, Set.union_comm (enc.cut d₀ d₁)]

end Series

section Trefoil

variable {k V D : Type*} [Field k] [DecidableEq V] {E : D → Type w}
  {G : (d : D) → GradedGraph k V (E d)} {Symbol : Type u} (enc : Encoding G Symbol)
  (t : GroundTerm Symbol)

/-- **Theorem 7.16**, the first line: for the graphs `F`, `G` and `H` at three distinct indices of
a family without triple vertices, `S := enc F + enc G + enc H` and `A := A_{FG} ∪ A_{GH} ∪ A_{HF}`,
`S_A = (⟦F, G⟧_z + ⟦F ⋈ G, H⟧_z) [] + enc((F ⋈ G) ⋈ H)`, with `(F ⋈ G) ⋈ H` encoded by the
symbols that `𝔇_{FG}` inherits and then those that `(𝔇_{FG})_{(F ⋈ G) H}` inherits. -/
theorem hide_encode_add_encode_add_encode [CharZero k] (hG : NoTripleVertices G)
    {d₀ d₁ d₂ : D} (h01 : d₀ ≠ d₁) (h12 : d₁ ≠ d₂) (h20 : d₂ ≠ d₀) :
    hide k (enc.cut d₀ d₁ ∪ enc.cut d₁ d₂ ∪ enc.cut d₂ d₀)
        (enc.encode t d₀ + enc.encode t d₁ + enc.encode t d₂) =
      map (algebraMap k (ConfigurationAlgebra k Symbol))
          (gradedMeasurement (G d₀) (G d₁) +
            gradedMeasurement (graphExecution (G d₀) (G d₁)) (G d₂)) +
        ((enc.inherit hG h01).inherit (noTripleVertices_execFamily hG)
          (Option.some_ne_none (⟨d₂, h20, h12.symm⟩ : {d // d ≠ d₀ ∧ d ≠ d₁})).symm).encode
            t none := by
  have hP01 : IsProgramme (enc.encode t d₀ + enc.encode t d₁) := by
    rw [IsProgramme, map_add, enc.isProgramme_encode t d₀, enc.isProgramme_encode t d₁,
      add_zero]
  have hA : enc.cut d₀ d₁ ∪ enc.cut d₁ d₂ ∪ enc.cut d₂ d₀ =
      enc.cut d₀ d₁ ∪ (enc.inherit hG h01).cut none (some ⟨d₂, h20, h12.symm⟩) := by
    rw [enc.cut_inherit hG h01 ⟨d₂, h20, h12.symm⟩, enc.cut_comm d₂ d₀, Set.union_assoc,
      Set.union_comm (enc.cut d₁ d₂)]
  have hP : IsProgramme ((enc.inherit hG h01).encode t none +
      (enc.inherit hG h01).encode t (some ⟨d₂, h20, h12.symm⟩)) := by
    rw [IsProgramme, map_add, (enc.inherit hG h01).isProgramme_encode t none,
      (enc.inherit hG h01).isProgramme_encode t (some _), add_zero]
  have h714 : hide k ((enc.inherit hG h01).cut none (some ⟨d₂, h20, h12.symm⟩))
        ((enc.inherit hG h01).encode t none +
          (enc.inherit hG h01).encode t (some ⟨d₂, h20, h12.symm⟩)) =
      map (algebraMap k (ConfigurationAlgebra k Symbol))
          (gradedMeasurement (graphExecution (G d₀) (G d₁)) (G d₂)) +
        ((enc.inherit hG h01).inherit (noTripleVertices_execFamily hG)
          (Option.some_ne_none (⟨d₂, h20, h12.symm⟩ : {d // d ≠ d₀ ∧ d ≠ d₁})).symm).encode
            t none :=
    (enc.inherit hG h01).hide_encode_add_encode t (noTripleVertices_execFamily hG)
      (Option.some_ne_none (⟨d₂, h20, h12.symm⟩ : {d // d ≠ d₀ ∧ d ≠ d₁})).symm
  rw [hA, ← hide_hide_add _ _ hP01 (enc.isProgramme_encode t d₂)
      (enc.isFreeSeries_encode_cut t hG h01 h20 h12.symm),
    enc.hide_encode_add_encode t hG h01, ← enc.encode_inherit_some t hG h01 ⟨d₂, h20, h12.symm⟩,
    add_rotate, hide_add_of_isFreeSeries _ hP
      (isProgramme_map_algebraMap (constantCoeff_gradedMeasurement (G d₀) (G d₁)))
      (isFreeSeries_map_algebraMap _ _), h714, map_add]
  abel

end Trefoil

end Encoding

section Identity

variable {k V D : Type*} [Field k] [DecidableEq V] {E : D → Type w}
  {G : (d : D) → GradedGraph k V (E d)}

/-- **Theorem 7.16**, the trefoil identity: for the graphs `F`, `G` and `H` at three distinct
indices of a family without triple vertices,
`⟦F, G⟧_z + ⟦F ⋈ G, H⟧_z = ⟦G, H⟧_z + ⟦G ⋈ H, F⟧_z = ⟦H, F⟧_z + ⟦H ⋈ F, G⟧_z`. No encoding is
needed: the proof encodes the family by the triples themselves. -/
theorem trefoil [CharZero k] (hG : NoTripleVertices G) {d₀ d₁ d₂ : D} (h01 : d₀ ≠ d₁)
    (h12 : d₁ ≠ d₂) (h20 : d₂ ≠ d₀) :
    gradedMeasurement (G d₀) (G d₁) + gradedMeasurement (graphExecution (G d₀) (G d₁)) (G d₂) =
        gradedMeasurement (G d₁) (G d₂) +
          gradedMeasurement (graphExecution (G d₁) (G d₂)) (G d₀) ∧
      gradedMeasurement (G d₁) (G d₂) + gradedMeasurement (graphExecution (G d₁) (G d₂)) (G d₀) =
        gradedMeasurement (G d₂) (G d₀) +
          gradedMeasurement (graphExecution (G d₂) (G d₀)) (G d₁) := by
  have enc := Encoding.ofTriples G
  have t : GroundTerm (Option (V × Option D × Option D)) := ⟨.symbol none, rfl⟩
  have key : ∀ {a b c : D}, a ≠ b → b ≠ c → c ≠ a → ∀ n : ℕ,
      coeff n (gradedMeasurement (G a) (G b) +
          gradedMeasurement (graphExecution (G a) (G b)) (G c)) =
        (coeff n (hide k (enc.cut a b ∪ enc.cut b c ∪ enc.cut c a)
          (enc.encode t a + enc.encode t b + enc.encode t c))).coeff 1 := by
    intro a b c hab hbc hca n
    rw [enc.hide_encode_add_encode_add_encode t hG hab hbc hca, Encoding.coeff_coeff_map_add_encode]
  refine ⟨PowerSeries.ext fun n => ?_, PowerSeries.ext fun n => ?_⟩
  · rw [key h01 h12 h20, key h12 h20 h01, enc.hide_encode_add_encode_add_encode_rotate t]
  · rw [key h12 h20 h01, key h20 h01 h12, enc.hide_encode_add_encode_add_encode_rotate t]

end Identity

end GradedGraph

end Contraction
