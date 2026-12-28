import TranscendentalSyntaxMathlib.ContractionSystems.ContractionOrderTwo
import TranscendentalSyntaxMathlib.ContractionSystems.FlowOperators

/-!
# The contraction flow on the configuration algebra

Paper II (Algebra) at main c21fa109, Section 4.4, in a linear contraction system (Definition 3.1,
ALG-013), on the configuration algebra `Λ(𝕂)` (the paragraph after Lemma 3.2, ALG-014), when the
type of positions is infinite:

* `paramContraction τ`: the operator `D_τ = ∑_f τ_f D_{{f}}` of a parameter vector `τ` with values
  in the field (the paragraph before Theorem 4.18, ALG-038), the operator `D_c` with the weight
  `τ_f` on the edges with the symbol `f` (`paramWeight`, `classWeighted`). On a configuration it is
  the finite sum `∑_f τ_f D_{{f}}` over any finite set of symbols that contains those of its types
  (`weighted_paramWeight_single`, and on classes under (C2) `paramContraction_single`). It is
  linear in `τ` (`paramContraction_add`, `paramContraction_smul`, `paramContraction_zero`), and
  `D_{1_B} = D_B` (`paramContraction_indicator`). Under (C2) it is locally nilpotent
  (`locallyNilpotent_paramContraction`); with no axiom it sends `1` to `0`
  (`paramContraction_one`, `classContraction_apply_one`); under (C1), (C2) and (C4) any two
  commute (`commute_paramContraction`), in particular `D_B D_{B'} = D_{B'} D_B`,
  Proposition 3.13(1) (ALG-020) on `Λ(𝕂)` (`commute_classContraction`).
* `classProject R B`: the requirement projection `cp_{B,R}` on `Λ(𝕂)` (Definition 3.7,
  ALG-015), an idempotent algebra homomorphism with `cp_{B,R} cp_{B',R} = cp_{B ∪ B',R}`
  (`classProject_comp_classProject`, `classProject_classProject`): the paragraph after
  Definition 3.7, which carries Proposition 2.11(1) (ALG-012) over to `Λ(𝕂)`. No axiom is used.
  Under (C2), `E_{B,R} = cp_{B,R} e^{D_B}` on `Λ(𝕂)` (`algebraExpectation_eq`), as Definition 4.1
  (ALG-027) defines the expectation.
* `paramFlow τ S`: the flow `Φ_τ(S) = log(e^{D_τ} e^S)` of Theorem 4.18 (ALG-038), for a parameter
  vector `τ` with values in the field. **Theorem 4.18(1)**: `paramFlow_zero`, `Φ_0(S) = S`, with
  no axiom; `paramFlow_paramFlow`, `Φ_τ(Φ_{τ'}(S)) = Φ_{τ+τ'}(S)`, under (C1), (C2) and (C4); and,
  along one vector `σ`, `paramFlow_smul_paramFlow_smul`, `Φ_{sσ}(Φ_{tσ}(S)) = Φ_{(s+t)σ}(S)`,
  under (C2) alone, for every `σ`, `1_B` among them (`paramFlow_smul_indicator`).
  **Theorem 4.18(3)**: `seriesLog_algebraExpectation_seriesExp`,
  `log E_{B,R}[e^S] = cp_{B,R} Φ_{1_B}(S)`, under (C2).
* `locExp_paramContraction_mul_locExp`: the operator identity `e^{D_{τ'}} e^{D_τ} = e^{D_{τ+τ'}}`
  behind part (1) is the case `R = ∅`, `B = B' = ∅` of Theorem 5.7 (ALG-047), *Staging adds
  multiplicities*: with no requirement and no symbol nothing is forced or projected away, and
  `E_{(τ,∅),∅} = e^{D_τ}` (`expectation_empty`, `forcedWeight_empty`, `freeWeight_empty`), so that
  `D_τ` is `D^free_τ` of Definition 5.4(2) (ALG-045) for the empty requirement set.
* **Corollary 4.19** (ALG-039), with `Φ^(j)` the coefficient of `τʲ` (`paramCoeff`) of the flow
  `Φ_τ(S) = log(e^{τ D_B} e^S)` with a formal parameter `τ` (`flow`): `paramCoeff_zero_classFlow`,
  `Φ^(0) = S`, with no axiom; `paramCoeff_succ_classFlow`, the recursion
  `(j + 1) Φ^(j+1) = D_B Φ^(j) + ½ ∑_{i + i' = j} {Φ^(i), Φ^(i')}_B`, under (C2) and (C3);
  `finite_support_coeff_paramCoeff_classFlow`, only finitely many `Φ^(j)` nonzero in each degree
  in `z`, under (C2); `paramFlow_indicator_eq_finsum`, `Φ_{1_B}(S) = ∑_j Φ^(j)`, and
  `seriesLog_algebraExpectation_eq_finsum`, `log E_{B,R}[e^S] = cp_{B,R} ∑_j Φ^(j)`, under (C2).

The paragraph after Theorem 4.18, "Which properties of contraction does the flow use?", reads here
as follows. Part (1) uses that the operators `D_τ` are locally nilpotent, send `1` to `0` and
commute; commutation rests on (C1) and (C4), and (C2) puts `D_τ` on `Λ(𝕂)`. It uses neither (C3)
nor order two. Along one vector it needs no commutation, so it uses (C2) only, and it holds along
every vector, not only along `1_B`. Part (3) uses that `cp_{B,R}` is a homomorphism, with no
axiom, and (C2), which makes `E_{B,R}` equal `cp_{B,R} e^{D_B}` on `Λ(𝕂)`; it does not use (C3).
In Corollary 4.19 only the recursion uses (C3). Nothing here uses (U) or (R).

The package declarations used are `LinearContractionSystem` with its fields `positions_smul`,
`positions_one` and `isSome_sym`, and with `TypesKept`, `Natural`, `Local` and `Staged`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `weighted`,
`weighted_single`, `weighted_add`, `weighted_zero`, `linearMap_ext_single`, `selected`,
`contraction`, `pairs`, `mem_pairs`, `edge`, `edgeSymbol`, `edgeSymbol_edge`, `EdgeOn`,
`locallyNilpotent_weighted`, `weighted_comm`, `Kept`, `kept_union_iff`, `project`,
`project_single_of_kept`, `project_single_of_not_kept`, `project_empty`, `forcedWeight`,
`freeWeight`, `forced`, `free`, `expectation` and `expectation_mul_expectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `IsFree`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `Orbits`, `toOrbits`,
`toOrbits_surjective`, `descend`, `descend_toOrbits`, `descend_add`, `descend_zero`,
`descend_locExp`, `commute_descend`, `locallyNilpotent_descend`, `equivariant_locExp`,
`weighted_equivariant` and `kept_smul_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `weighted_single_eq_zero`,
`kept_of_positions_eq_empty` and `edgeOn_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `kept_mul_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLaw.lean`); `Classes`, `classOf`, `rep`,
`classOf_rep`, `classOf_eq_classOf_iff`, `exists_classOf_eq`, `classOf_mul_classOf`,
`classOf_one`, `ClassAlgebra`, `toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `algebraExpectation` and
`algebraExpectation_toClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`);
`classContraction`, `classContraction_toClassAlgebra` and `orderAtMostTwo_classContraction`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`); `fusionBracket` and
`flow` (`TranscendentalSyntaxMathlib/ContractionSystems/OrderTwoOperators.lean`);
`MultiplicityOperators.coefficientwise` and `coefficientwise_mul`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `LocallyNilpotent`
and `locExp` (`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`); `seriesExp` and
`seriesLog` (`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`); and `flowAt`,
`flowAt_zero`, `flowAt_flowAt`, `flowAt_smul_flowAt_smul`,
`seriesLog_map_coefficientwise_locExp`, `coefficientwise_toLinearMap`, `LocallyNilpotent.conj`,
`commute_conj`, `locExp_conj`, `paramCoeff`, `paramCoeff_zero_flow`,
`OrderAtMostTwo.paramCoeff_succ_flow`, `finite_support_coeff_paramCoeff_flow` and
`flowAt_eq_finsum` (`TranscendentalSyntaxMathlib/ContractionSystems/FlowOperators.lean`). No core
declaration is used.
-/

namespace Contraction

open Finset PowerSeries MultiplicityOperators

section Descent

variable {k : Type*} [Field k] {G X : Type*} [Group G] [MulAction G X]

/-- Descent to the classes commutes with multiples. -/
theorem descend_smul (a : k) (T : Module.End k (X →₀ k)) :
    descend G (a • T) = a • descend G T :=
  Finsupp.lhom_ext fun c b => by
    simp [descend, Finsupp.linearCombination_single, smul_smul, mul_comm]

/-- Descent on a class: `T` of its representative, read in classes. -/
theorem descend_single (T : Module.End k (X →₀ k)) (c : Orbits G X) (a : k) :
    descend G T (Finsupp.single c a) = a • toOrbits (T (Finsupp.single c.out 1)) := by
  rw [descend, Finsupp.linearCombination_single]

end Descent

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## Contraction with weights on the configuration algebra -/

theorem weighted_smul (a : k) (c : Sym2 Ty → k) : K.weighted (a • c) = a • K.weighted c :=
  linearMap_ext_single fun C => by
    rw [LinearMap.smul_apply, weighted_single, weighted_single, smul_sum]
    exact sum_congr rfl fun P _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- The operator `D_c` with a weight `c` on the edges, on the configuration algebra `Λ(𝕂)`: `D_c`
of formal combinations of configurations, read in classes. Under (C2) it sends `[C]` to
`∑_P c(P) [C/P]` (`classWeighted_toClassAlgebra`). -/
noncomputable def classWeighted (c : Sym2 Ty → k) : Module.End k K.ClassAlgebra :=
  (MonoidAlgebra.coeffLinearEquiv k).symm.conj (descend (Equiv.Perm Pos) (K.weighted c))

/-- `D_B` is `D_c` for the indicator of the edges on `B`. -/
theorem classContraction_eq_classWeighted (B : Set Sym) :
    K.classContraction B = K.classWeighted ({e | K.EdgeOn B e}.indicator 1) :=
  rfl

/-- On a class, `D_c` of its representative, read in classes. No axiom is used. -/
theorem classWeighted_single (c : Sym2 Ty → k) (x : K.Classes) (a : k) :
    K.classWeighted c (MonoidAlgebra.single x a) =
      a • K.toClassAlgebra (K.weighted c (Finsupp.single (K.rep x) 1)) :=
  congrArg (MonoidAlgebra.ofCoeff (M := K.Classes))
    (descend_single (G := Equiv.Perm Pos) (K.weighted c) x a)

/-- Under (C2), `D_c` on `Λ(𝕂)` is induced by `D_c` on formal combinations of configurations. -/
theorem classWeighted_toClassAlgebra (h2 : K.Natural) (c : Sym2 Ty → k) (w : Conf →₀ k) :
    K.classWeighted c (K.toClassAlgebra w) = K.toClassAlgebra (K.weighted c w) := by
  change MonoidAlgebra.ofCoeff (M := K.Classes)
      (descend (Equiv.Perm Pos) (K.weighted c) (toOrbits w)) =
    MonoidAlgebra.ofCoeff (M := K.Classes) (toOrbits (G := Equiv.Perm Pos) (K.weighted c w))
  rw [descend_toOrbits (K.weighted_equivariant h2 c)]

theorem classWeighted_add (c c' : Sym2 Ty → k) :
    K.classWeighted (c + c') = K.classWeighted c + K.classWeighted c' := by
  simp only [classWeighted, weighted_add, descend_add]
  exact map_add _ _ _

theorem classWeighted_zero : K.classWeighted (0 : Sym2 Ty → k) = 0 := by
  simp only [classWeighted, weighted_zero, descend_zero]
  exact map_zero _

theorem classWeighted_smul (a : k) (c : Sym2 Ty → k) :
    K.classWeighted (a • c) = a • K.classWeighted c := by
  simp only [classWeighted, weighted_smul, descend_smul]
  exact map_smul _ _ _

/-- Under (C2), `D_c` is locally nilpotent on `Λ(𝕂)`: each contraction removes two positions. -/
theorem locallyNilpotent_classWeighted (h2 : K.Natural) (c : Sym2 Ty → k) :
    LocallyNilpotent (K.classWeighted c) :=
  (locallyNilpotent_descend (K.weighted_equivariant h2 c) (K.locallyNilpotent_weighted c)).conj _

/-- Under (C1), (C2) and (C4), the operators `D_c` commute on `Λ(𝕂)`: Paper II (Algebra) at main
c21fa109, Proposition 3.13(1) (ALG-020), with weights. -/
theorem commute_classWeighted (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (c c' : Sym2 Ty → k) : Commute (K.classWeighted c) (K.classWeighted c') :=
  commute_conj (commute_descend (K.weighted_equivariant h2 c) (K.weighted_equivariant h2 c')
    (K.weighted_comm h1 h4 c c')) _

/-- **Proposition 3.13(1)** (Paper II (Algebra) at main c21fa109, ALG-020) on `Λ(𝕂)`: under (C1),
(C2) and (C4), `D_B D_{B'} = D_{B'} D_B`. -/
theorem commute_classContraction (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (B B' : Set Sym) : Commute (K.classContraction B) (K.classContraction B') :=
  K.commute_classWeighted h1 h2 h4 _ _

/-- Under (C2), `e^{D_c}` on `Λ(𝕂)` is induced by `e^{D_c}` on formal combinations of
configurations. -/
theorem locExp_classWeighted_toClassAlgebra (h2 : K.Natural) (c : Sym2 Ty → k)
    (w : Conf →₀ k) :
    locExp (K.classWeighted c) (K.toClassAlgebra w) =
      K.toClassAlgebra (locExp (K.weighted c) w) := by
  have he := K.weighted_equivariant h2 c
  have hn := K.locallyNilpotent_weighted c
  refine (LinearMap.congr_fun (locExp_conj (locallyNilpotent_descend he hn)
    (MonoidAlgebra.coeffLinearEquiv k).symm) (K.toClassAlgebra w)).trans ?_
  rw [← descend_locExp he hn]
  change MonoidAlgebra.ofCoeff (M := K.Classes)
      (descend (Equiv.Perm Pos) (locExp (K.weighted c)) (toOrbits w)) =
    MonoidAlgebra.ofCoeff (M := K.Classes)
      (toOrbits (G := Equiv.Perm Pos) (locExp (K.weighted c) w))
  rw [descend_toOrbits (equivariant_locExp he hn)]

/-- Every element of `Λ(𝕂)` is the class of a formal combination of configurations. -/
theorem toClassAlgebra_surjective : Function.Surjective K.toClassAlgebra := fun x => by
  obtain ⟨w, hw⟩ := toOrbits_surjective (k := k) (G := Equiv.Perm Pos) (X := Conf) x.coeff
  refine ⟨w, ?_⟩
  change MonoidAlgebra.ofCoeff (M := K.Classes) (toOrbits (G := Equiv.Perm Pos) w) = x
  rw [hw]

/-! ## Parameter vectors -/

/-- The weight of a parameter vector `τ`: `τ_f` on the edges with the symbol `f`, and `0` on the
edges with no symbol. -/
noncomputable def paramWeight (τ : Sym → k) (e : Sym2 Ty) : k :=
  (K.edgeSymbol e).elim 0 τ

theorem paramWeight_of_edgeSymbol_eq_some {τ : Sym → k} {e : Sym2 Ty} {f : Sym}
    (h : K.edgeSymbol e = some f) : K.paramWeight τ e = τ f := by
  rw [paramWeight, h]
  rfl

theorem paramWeight_add (τ τ' : Sym → k) :
    K.paramWeight (τ + τ') = K.paramWeight τ + K.paramWeight τ' := by
  funext e
  simp only [paramWeight, Pi.add_apply]
  cases K.edgeSymbol e <;> simp

theorem paramWeight_smul (a : k) (τ : Sym → k) :
    K.paramWeight (a • τ) = a • K.paramWeight τ := by
  funext e
  simp only [paramWeight, Pi.smul_apply]
  cases K.edgeSymbol e <;> simp

theorem paramWeight_zero : K.paramWeight (0 : Sym → k) = 0 := by
  funext e
  simp only [paramWeight, Pi.zero_apply]
  cases K.edgeSymbol e <;> simp

/-- The weight of `1_B` is the indicator of the edges on `B`. -/
theorem paramWeight_indicator (B : Set Sym) :
    K.paramWeight (B.indicator 1) = {e | K.EdgeOn B e}.indicator 1 := by
  funext e
  cases h : K.edgeSymbol e with
  | none =>
    rw [paramWeight, h, Set.indicator_of_notMem]
    · rfl
    · rintro ⟨f, -, hf⟩
      rw [h] at hf
      cases hf
  | some f =>
    rw [K.paramWeight_of_edgeSymbol_eq_some h]
    by_cases hf : f ∈ B
    · rw [Set.indicator_of_mem hf, Set.indicator_of_mem ((K.edgeOn_iff h B).2 hf), Pi.one_apply,
        Pi.one_apply]
    · rw [Set.indicator_of_notMem hf,
        Set.indicator_of_notMem fun he => hf ((K.edgeOn_iff h B).1 he)]

/-- `D_τ = ∑_f τ_f D_{{f}}` on a configuration, a finite sum (the paragraph before Theorem 4.18,
Paper II (Algebra) at main c21fa109, ALG-038): the sum may run over any finite set of symbols `F`
that contains the symbols of the types of the configuration. No axiom is used. -/
theorem weighted_paramWeight_single (τ : Sym → k) (C : Conf) (F : Finset Sym)
    (hF : ∀ p ∈ K.positions C, ∀ f, K.sym (K.typ C p) = some f → f ∈ F) :
    K.weighted (K.paramWeight τ) (Finsupp.single C 1) =
      ∑ f ∈ F, τ f • K.contraction {f} (Finsupp.single C 1) := by
  simp only [contraction, selected, weighted_single, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P hP => ?_
  have hP' := (K.mem_pairs).1 hP
  obtain ⟨p, hp⟩ : ∃ p, p ∈ P := ⟨_, Sym2.out_fst_mem P⟩
  obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 hp
  have hpq : p ≠ q := fun h => hP'.1 (by rw [h, Sym2.mk_isDiag_iff])
  have hc := hP'.2.2 p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q) hpq
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (K.isSome_sym hc)
  have hsym : K.edgeSymbol (K.edge C s(p, q)) = some f := by
    rw [K.edgeSymbol_edge hP' (Sym2.mem_mk_left p q), hf]
  have hfF : f ∈ F := hF p (hP'.2.1 p (Sym2.mem_mk_left p q)) f hf
  rw [K.paramWeight_of_edgeSymbol_eq_some hsym, sum_eq_single f]
  · rw [Set.indicator_of_mem ((K.edgeOn_iff hsym {f}).2 (Set.mem_singleton f)), Pi.one_apply,
      one_smul]
  · intro g _ hgf
    rw [Set.indicator_of_notMem fun h =>
      hgf (Set.mem_singleton_iff.1 ((K.edgeOn_iff hsym {g}).1 h)).symm, zero_smul, smul_zero]
  · exact fun h => absurd hfF h

/-- **The operator of a parameter vector** `D_τ := ∑_f τ_f D_{{f}}` on `Λ(𝕂)` (the paragraph before
Theorem 4.18, Paper II (Algebra) at main c21fa109, ALG-038), for a parameter vector `τ` with values
in the field: `D_c` with the weight `τ_f` on the edges with the symbol `f`. -/
noncomputable def paramContraction (τ : Sym → k) : Module.End k K.ClassAlgebra :=
  K.classWeighted (K.paramWeight τ)

/-- `D_{1_B} = D_B`. -/
theorem paramContraction_indicator (B : Set Sym) :
    K.paramContraction (B.indicator 1) = K.classContraction B := by
  rw [paramContraction, paramWeight_indicator]
  rfl

theorem paramContraction_add (τ τ' : Sym → k) :
    K.paramContraction (τ + τ') = K.paramContraction τ + K.paramContraction τ' := by
  rw [paramContraction, paramWeight_add, classWeighted_add]
  rfl

theorem paramContraction_smul (a : k) (τ : Sym → k) :
    K.paramContraction (a • τ) = a • K.paramContraction τ := by
  rw [paramContraction, paramWeight_smul, classWeighted_smul]
  rfl

theorem paramContraction_zero : K.paramContraction (0 : Sym → k) = 0 := by
  rw [paramContraction, paramWeight_zero, classWeighted_zero]

/-- Under (C2), `D_τ [C] = ∑_f τ_f D_{{f}} [C]` on `Λ(𝕂)`, over any finite set of symbols `F` that
contains the symbols of the types of `C` (the paragraph before Theorem 4.18, Paper II (Algebra) at
main c21fa109, ALG-038). -/
theorem paramContraction_single (h2 : K.Natural) (τ : Sym → k) (C : Conf) (F : Finset Sym)
    (hF : ∀ p ∈ K.positions C, ∀ f, K.sym (K.typ C p) = some f → f ∈ F) :
    K.paramContraction τ (MonoidAlgebra.single (K.classOf C) 1) =
      ∑ f ∈ F, τ f • K.classContraction {f} (MonoidAlgebra.single (K.classOf C) 1) := by
  rw [← K.toClassAlgebra_single, paramContraction, K.classWeighted_toClassAlgebra h2,
    K.weighted_paramWeight_single τ C F hF, map_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [map_smul, K.classContraction_toClassAlgebra h2]

/-- Under (C2), `D_τ` is locally nilpotent on `Λ(𝕂)`. -/
theorem locallyNilpotent_paramContraction (h2 : K.Natural) (τ : Sym → k) :
    LocallyNilpotent (K.paramContraction τ) :=
  K.locallyNilpotent_classWeighted h2 _

/-- Under (C1), (C2) and (C4), the operators `D_τ` commute: Proposition 3.13(1) (Paper II
(Algebra) at main c21fa109, ALG-020), with parameter vectors. -/
theorem commute_paramContraction (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (τ τ' : Sym → k) : Commute (K.paramContraction τ) (K.paramContraction τ') :=
  K.commute_classWeighted h1 h2 h4 _ _

/-- Under (C2), `D_B` is locally nilpotent on `Λ(𝕂)`. -/
theorem locallyNilpotent_classContraction (h2 : K.Natural) (B : Set Sym) :
    LocallyNilpotent (K.classContraction B) :=
  K.locallyNilpotent_classWeighted h2 _

/-! ## Theorem 4.18(1) as a case of Theorem 5.7 -/

/-- With no symbol, no edge is forced. -/
theorem forcedWeight_empty (R : Set Ty) : K.forcedWeight R ∅ = 0 := by
  funext e
  rw [forcedWeight, Set.indicator_of_notMem, Pi.zero_apply]
  rintro ⟨-, f, hf, -⟩
  exact hf

/-- With the empty requirement set every edge is free, and `D^free_τ` is `D_τ`. -/
theorem freeWeight_empty (τ : Sym → k) : K.freeWeight ∅ τ = K.paramWeight τ := by
  funext e
  rw [freeWeight, ite_eq_left (show IsFree ∅ e from fun a _ => Set.notMem_empty a)]
  rfl

/-- `E_{(τ,∅),∅} = e^{D_τ}` on formal combinations of configurations: with no requirement and no
symbol, nothing is forced and nothing is projected away. -/
theorem expectation_empty (τ : Sym → k) :
    K.expectation ∅ τ ∅ = locExp (K.weighted (K.paramWeight τ)) := by
  rw [expectation, project_empty, one_mul, forced, forcedWeight_empty, weighted_zero, zero_add,
    free, freeWeight_empty]

/-- **Theorem 4.18(1) from Theorem 5.7** (Paper II (Algebra) at main c21fa109, ALG-038 and
ALG-047): under (C1), (C2) and (C4), `e^{D_{τ'}} e^{D_τ} = e^{D_{τ+τ'}}` on `Λ(𝕂)`, the operator
identity behind part (1), is the case `R = ∅`, `B = B' = ∅` of *Staging adds multiplicities*,
`E_{(τ',∅),∅} E_{(τ,∅),∅} = E_{(τ+τ',∅),∅}`, since `E_{(τ,∅),∅} = e^{D_τ}`. -/
theorem locExp_paramContraction_mul_locExp [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (τ τ' : Sym → k) :
    locExp (K.paramContraction τ') * locExp (K.paramContraction τ) =
      locExp (K.paramContraction (τ + τ')) := by
  have h := K.expectation_mul_expectation h1 h4 ∅ τ τ' ∅ ∅
  rw [Set.union_self, expectation_empty, expectation_empty, expectation_empty] at h
  refine LinearMap.ext fun x => ?_
  obtain ⟨w, rfl⟩ := K.toClassAlgebra_surjective x
  simp only [paramContraction]
  rw [mul_apply_eq_comp, K.locExp_classWeighted_toClassAlgebra h2,
    K.locExp_classWeighted_toClassAlgebra h2, K.locExp_classWeighted_toClassAlgebra h2,
    ← LinearMap.congr_fun h w, mul_apply_eq_comp]

/-- The class of a transport keeps no position required on `B` exactly when the configuration
keeps none. -/
theorem kept_rep_classOf_iff {R : Set Ty} {B : Set Sym} (C : Conf) :
    K.Kept R B (K.rep (K.classOf C)) ↔ K.Kept R B C := by
  obtain ⟨π, hπ⟩ := K.classOf_eq_classOf_iff.1 (K.classOf_rep (K.classOf C))
  rw [← hπ, K.kept_smul_iff]

variable [Infinite Pos]

/-- The configurations in the unit class have no position. -/
theorem positions_rep_one : K.positions (K.rep 1) = ∅ := by
  obtain ⟨π, hπ⟩ := K.classOf_eq_classOf_iff.1 ((K.classOf_rep 1).trans K.classOf_one.symm)
  rw [← hπ, K.positions_smul, K.positions_one, Finset.map_empty]

/-- `D_c(1) = 0`: the unit is the class of the configuration on no position, which has no pair.
No axiom is used. -/
theorem classWeighted_one (c : Sym2 Ty → k) : K.classWeighted c 1 = 0 := by
  rw [MonoidAlgebra.one_def, classWeighted_single, K.weighted_single_eq_zero, map_zero, smul_zero]
  rw [positions_rep_one, Finset.card_empty]
  exact zero_le_one

/-- `D_τ(1) = 0`, with no axiom. -/
theorem paramContraction_one (τ : Sym → k) : K.paramContraction τ 1 = 0 :=
  K.classWeighted_one _

/-- `D_B(1) = 0`, with no axiom (the paragraph after Definition 3.7, Paper II (Algebra) at main
c21fa109, ALG-015); `classContraction_one` derives it from order two, under (C2) and (C3). -/
theorem classContraction_apply_one (B : Set Sym) : K.classContraction B 1 = 0 :=
  K.classWeighted_one _

/-! ## The requirement projection on the configuration algebra -/

open Classical in
/-- On a class: the class itself when its configurations have no position required on `B`
relative to `R`, and `0` otherwise; a homomorphism of monoids, as the positions of a product are
those of its factors, with their types. -/
noncomputable def classKept (R : Set Ty) (B : Set Sym) : K.Classes →* K.ClassAlgebra where
  toFun x := if K.Kept R B (K.rep x) then MonoidAlgebra.of k K.Classes x else 0
  map_one' := by
    rw [ite_eq_left (K.kept_of_positions_eq_empty K.positions_rep_one R B), map_one]
  map_mul' x y := by
    obtain ⟨C, rfl⟩ : ∃ C, K.classOf C = x := ⟨K.rep x, K.classOf_rep x⟩
    obtain ⟨D, hd, rfl⟩ := K.exists_classOf_eq C y
    have h : K.Kept R B (K.rep (K.classOf C * K.classOf D)) ↔ K.Kept R B C ∧ K.Kept R B D := by
      rw [K.classOf_mul_classOf hd, kept_rep_classOf_iff, K.kept_mul_iff hd]
    by_cases hC : K.Kept R B C
    · by_cases hD : K.Kept R B D
      · rw [ite_eq_left (h.2 ⟨hC, hD⟩), ite_eq_left ((K.kept_rep_classOf_iff C).2 hC),
          ite_eq_left ((K.kept_rep_classOf_iff D).2 hD), map_mul]
      · rw [ite_eq_right fun h' => hD (h.1 h').2,
          ite_eq_right fun h' => hD ((K.kept_rep_classOf_iff D).1 h'), mul_zero]
    · rw [ite_eq_right fun h' => hC (h.1 h').1,
        ite_eq_right fun h' => hC ((K.kept_rep_classOf_iff C).1 h'), zero_mul]

/-- **The requirement projection** `cp_{B,R}` on `Λ(𝕂)` (Definition 3.7, Paper II (Algebra) at main
c21fa109, ALG-015): it keeps the classes with no position required on `B` relative to `R` and sends
the others to `0`. It is an algebra homomorphism by construction (the paragraph after
Definition 3.7, and Proposition 2.11(1), ALG-012). No axiom is used. -/
noncomputable def classProject (R : Set Ty) (B : Set Sym) :
    K.ClassAlgebra →ₐ[k] K.ClassAlgebra :=
  MonoidAlgebra.lift k K.ClassAlgebra K.Classes (K.classKept R B)

open Classical in
theorem classProject_single (R : Set Ty) (B : Set Sym) (C : Conf) (a : k) :
    K.classProject R B (MonoidAlgebra.single (K.classOf C) a) =
      if K.Kept R B C then MonoidAlgebra.single (K.classOf C) a else 0 := by
  rw [classProject, MonoidAlgebra.lift_single]
  change a • (if K.Kept R B (K.rep (K.classOf C)) then
    MonoidAlgebra.of k K.Classes (K.classOf C) else 0) = _
  rw [K.kept_rep_classOf_iff]
  split_ifs
  · rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]
  · rw [smul_zero]

/-- `cp_{B,R}` on `Λ(𝕂)` is induced by `cp_{B,R}` on formal combinations of configurations. No axiom
is used. -/
theorem classProject_toClassAlgebra (R : Set Ty) (B : Set Sym) (w : Conf →₀ k) :
    K.classProject R B (K.toClassAlgebra w) = K.toClassAlgebra (K.project R B w) := by
  have h : (K.classProject R B).toLinearMap ∘ₗ K.toClassAlgebra =
      K.toClassAlgebra ∘ₗ K.project R B := linearMap_ext_single fun C => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      toClassAlgebra_single, classProject_single]
    by_cases hC : K.Kept R B C
    · rw [ite_eq_left hC, K.project_single_of_kept hC, toClassAlgebra_single]
    · rw [ite_eq_right hC, K.project_single_of_not_kept hC, map_zero]
  exact LinearMap.congr_fun h w

/-- `cp_{B,R} cp_{B',R} = cp_{B ∪ B',R}` on `Λ(𝕂)` (the paragraph after Definition 3.7, and
Proposition 2.11(1), Paper II (Algebra) at main c21fa109, ALG-012). No axiom is used. -/
theorem classProject_comp_classProject (R : Set Ty) (B B' : Set Sym) :
    (K.classProject R B).comp (K.classProject R B') = K.classProject R (B ∪ B') := by
  refine MonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  obtain ⟨C, rfl⟩ : ∃ C, K.classOf C = x := ⟨K.rep x, K.classOf_rep x⟩
  rw [AlgHom.comp_apply, classProject_single, classProject_single]
  by_cases hB' : K.Kept R B' C
  · rw [ite_eq_left hB', classProject_single]
    by_cases hB : K.Kept R B C
    · rw [ite_eq_left hB, ite_eq_left (K.kept_union_iff.2 ⟨hB, hB'⟩)]
    · rw [ite_eq_right hB, ite_eq_right fun h => hB (K.kept_union_iff.1 h).1]
  · rw [ite_eq_right hB', map_zero, ite_eq_right fun h => hB' (K.kept_union_iff.1 h).2]

/-- `cp_{B,R}` is idempotent on `Λ(𝕂)`. No axiom is used. -/
theorem classProject_classProject (R : Set Ty) (B : Set Sym) (x : K.ClassAlgebra) :
    K.classProject R B (K.classProject R B x) = K.classProject R B x := by
  rw [← AlgHom.comp_apply, classProject_comp_classProject, Set.union_self]

/-- Under (C2), the expectation on `Λ(𝕂)` is `E_{B,R} = cp_{B,R} e^{D_B}`, with the requirement
projection and the contraction operator of `Λ(𝕂)`, as Definition 4.1 (Paper II (Algebra) at main
c21fa109, ALG-027) defines it. -/
theorem algebraExpectation_eq (h2 : K.Natural) (R : Set Ty) (B : Set Sym) :
    K.algebraExpectation R B =
      (K.classProject R B).toLinearMap * locExp (K.classContraction B) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨w, rfl⟩ := K.toClassAlgebra_surjective x
  rw [K.algebraExpectation_toClassAlgebra h2, mul_apply_eq_comp, AlgHom.toLinearMap_apply,
    classContraction_eq_classWeighted, K.locExp_classWeighted_toClassAlgebra h2,
    classProject_toClassAlgebra]
  rfl

/-! ## Theorem 4.18, parts (1) and (3) -/

variable [CharZero k]

/-- **The contraction flow at a parameter vector** `Φ_τ(S) = log(e^{D_τ} e^S)` (Theorem 4.18,
Paper II (Algebra) at main c21fa109, ALG-038), for a parameter vector `τ` with values in the
field. -/
noncomputable def paramFlow (τ : Sym → k) (S : PowerSeries K.ClassAlgebra) :
    PowerSeries K.ClassAlgebra :=
  flowAt (K.paramContraction τ) S

/-- **Theorem 4.18(1)** (Paper II (Algebra) at main c21fa109, ALG-038), the first identity:
`Φ_0(S) = S`. No axiom is used. -/
theorem paramFlow_zero {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    K.paramFlow 0 S = S := by
  rw [paramFlow, paramContraction_zero, flowAt_zero hS]

/-- **Theorem 4.18(1)** (Paper II (Algebra) at main c21fa109, ALG-038), the composition: under
(C1), (C2) and (C4), `Φ_τ(Φ_{τ'}(S)) = Φ_{τ+τ'}(S)` for all parameter vectors `τ` and `τ'` with
values in the field. The operators `D_τ` and `D_{τ'}` commute (Proposition 3.13(1), ALG-020), so
`e^{D_τ} e^{D_{τ'}} = e^{D_{τ+τ'}}`. Neither (C3) nor order two is used. -/
theorem paramFlow_paramFlow (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (τ τ' : Sym → k) {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    K.paramFlow τ (K.paramFlow τ' S) = K.paramFlow (τ + τ') S := by
  rw [paramFlow, paramFlow, flowAt_flowAt (K.locallyNilpotent_paramContraction h2 τ)
    (K.locallyNilpotent_paramContraction h2 τ') (K.paramContraction_one τ')
    (K.commute_paramContraction h1 h2 h4 τ τ') hS, paramFlow, paramContraction_add]

/-- **Theorem 4.18(1) along one vector** (Paper II (Algebra) at main c21fa109, ALG-038, and the
paragraph after it): under (C2) alone, `Φ_{sσ}(Φ_{tσ}(S)) = Φ_{(s+t)σ}(S)` for every parameter
vector `σ` and all `s` and `t` in the field, since `D_{sσ} = s D_σ` and `D_{tσ}` commute. -/
theorem paramFlow_smul_paramFlow_smul (h2 : K.Natural) (σ : Sym → k) (s t : k)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    K.paramFlow (s • σ) (K.paramFlow (t • σ) S) = K.paramFlow ((s + t) • σ) S := by
  simp only [paramFlow, paramContraction_smul]
  exact flowAt_smul_flowAt_smul (K.locallyNilpotent_paramContraction h2 σ)
    (K.paramContraction_one σ) s t hS

/-- A scalar `t` stands for the vector `t 1_B`: `Φ_{t 1_B}(S) = log(e^{t D_B} e^S)`. -/
theorem paramFlow_smul_indicator (B : Set Sym) (t : k) (S : PowerSeries K.ClassAlgebra) :
    K.paramFlow (t • B.indicator 1) S = flowAt (t • K.classContraction B) S := by
  rw [paramFlow, paramContraction_smul, paramContraction_indicator]

/-- **Theorem 4.18(3)** (Paper II (Algebra) at main c21fa109, ALG-038): under (C2), for every
requirement set `R`, `log E_{B,R}[e^S] = cp_{B,R} Φ_{1_B}(S)`. The requirement projection is an
algebra homomorphism (`classProject`), so it commutes with the logarithm. -/
theorem seriesLog_algebraExpectation_seriesExp (h2 : K.Natural) (R : Set Ty) (B : Set Sym)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    seriesLog (coefficientwise (K.algebraExpectation R B) (seriesExp S)) =
      map (K.classProject R B).toRingHom (K.paramFlow (B.indicator 1) S) := by
  rw [K.algebraExpectation_eq h2, coefficientwise_mul, coefficientwise_toLinearMap,
    seriesLog_map_coefficientwise_locExp _ (K.locallyNilpotent_classContraction h2 B)
      (K.classContraction_apply_one B) hS, paramFlow, paramContraction_indicator]

/-! ## Corollary 4.19 -/

/-- **Corollary 4.19** (Paper II (Algebra) at main c21fa109, ALG-039), the start: `Φ^(0) = S`.
No axiom is used. -/
theorem paramCoeff_zero_classFlow (B : Set Sym) {S : PowerSeries K.ClassAlgebra}
    (hS : constantCoeff S = 0) : paramCoeff 0 (flow (K.classContraction B) S) = S :=
  paramCoeff_zero_flow (K.classContraction_apply_one B) hS

/-- **Corollary 4.19** (Paper II (Algebra) at main c21fa109, ALG-039), the recursion: under (C2)
and (C3), `(j + 1) Φ^(j+1) = D_B Φ^(j) + ½ ∑_{i + i' = j} {Φ^(i), Φ^(i')}_B`. -/
theorem paramCoeff_succ_classFlow (h2 : K.Natural) (h3 : K.Local) (B : Set Sym)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) (j : ℕ) :
    (j + 1) • paramCoeff (j + 1) (flow (K.classContraction B) S) =
      coefficientwise (K.classContraction B) (paramCoeff j (flow (K.classContraction B) S)) +
        (1 / 2 : ℚ) • ∑ p ∈ antidiagonal j,
          fusionBracket (coefficientwise (K.classContraction B))
            (paramCoeff p.1 (flow (K.classContraction B) S))
            (paramCoeff p.2 (flow (K.classContraction B) S)) :=
  (K.orderAtMostTwo_classContraction h2 h3 B).paramCoeff_succ_flow hS j

/-- **Corollary 4.19** (Paper II (Algebra) at main c21fa109, ALG-039), finiteness: under (C2), in
each degree in `z` only finitely many `Φ^(j)` are nonzero. -/
theorem finite_support_coeff_paramCoeff_classFlow (h2 : K.Natural) (B : Set Sym)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) (n : ℕ) :
    (Function.support fun j => coeff n (paramCoeff j (flow (K.classContraction B) S))).Finite :=
  finite_support_coeff_paramCoeff_flow (K.locallyNilpotent_classContraction h2 B)
    (K.classContraction_apply_one B) hS n

/-- Under (C2), `Φ_{1_B}(S) = ∑_j Φ^(j)`, a finite sum in each degree in `z`: the flow with a
formal parameter has polynomial coefficients, whose values at `1` are those of the flow at `1_B`
(the proof of Corollary 4.19, Paper II (Algebra) at main c21fa109, ALG-039). -/
theorem paramFlow_indicator_eq_finsum (h2 : K.Natural) (B : Set Sym)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    K.paramFlow (B.indicator 1) S =
      PowerSeries.mk fun n => ∑ᶠ j, coeff n (paramCoeff j (flow (K.classContraction B) S)) := by
  rw [paramFlow, paramContraction_indicator]
  exact flowAt_eq_finsum (K.locallyNilpotent_classContraction h2 B)
    (K.classContraction_apply_one B) hS

/-- **Corollary 4.19** (Paper II (Algebra) at main c21fa109, ALG-039), the identity: under (C2),
for every requirement set `R`, `log E_{B,R}[e^S] = cp_{B,R} ∑_j Φ^(j)`, a finite sum in each degree
in `z`. -/
theorem seriesLog_algebraExpectation_eq_finsum (h2 : K.Natural) (R : Set Ty) (B : Set Sym)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    seriesLog (coefficientwise (K.algebraExpectation R B) (seriesExp S)) =
      map (K.classProject R B).toRingHom
        (PowerSeries.mk fun n => ∑ᶠ j, coeff n (paramCoeff j (flow (K.classContraction B) S))) := by
  rw [K.seriesLog_algebraExpectation_seriesExp h2 R B hS, K.paramFlow_indicator_eq_finsum h2 B hS]

end LinearContractionSystem

end Contraction
