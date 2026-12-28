import TranscendentalSyntaxMathlib.ContractionSystems.ContractionCorrespondence
import TranscendentalSyntaxMathlib.ContractionSystems.SeriesLaws

/-!
# Staging counts free links

Paper II (Algebra) at main 83b00627, Proposition 5.11, *Matching identity with multiplicities*
(ALG-050), and Corollary 5.12, *Staging counts free links* (ALG-051), for a linear contraction
system, on the class algebra `Λ(𝕂)` over a field of characteristic `0`, with Corollary 5.8,
*Execution is an action of multiplicities* (ALG-048), on `Λ(𝕂)`.

* `MultiplicityOperators.conj`: operators of multiplicities carried along a linear equivalence,
  whose expectations are the carried ones (`MultiplicityOperators.conj_expectation` and
  `MultiplicityOperators.conj_multiplicityExpectation`).
* `algebraOperators`: the operators of multiplicities of `Λ(𝕂)`, those of the classes of
  configurations (`classOperators`) read on `Λ(𝕂)` through its coefficients (`ofCoeffEquiv`); their
  expectations of multiplicities are the `E_{m,R}` of `Λ(𝕂)`
  (`algebraOperators_multiplicityExpectation`).

* `selectionAt` and `multiplicitySelection`: the selections `σ_R(τ, B)` and `σ_R(m, |m|)` of
  Definition 5.4(4) (ALG-045), with `E_{(τ,B),R} = E_{σ_R(τ,B)}`
  (`algebraExpectationAt_eq_algebraSelectionExpectation`) and `E_{m,R} = E_{σ_R(m,|m|)}`
  (`algebraMultiplicityExpectation_eq_algebraSelectionExpectation`). Their marks are `m_f` on a free
  complementary pair on `f`, `1` on a forced one on `|m|` and `0` on the others
  (`multiplicitySelection_marks`): the factor `linkFactor` of the pair on `|m|`, and `0` off `|m|`.
* `matchingFactor`: `c_m(M)`, the product of `m_f` over the free pairs of `M`;
  `markProd_multiplicitySelection`: the product of the marks of `M` is `c_m(M)` when its pairs lie
  on `|m|`, and `0` otherwise.
* **Proposition 5.11**: under (C1), (C2) and (C4), `e^{D_{m,R}} [C] = ∑_M c_m(M) [C/M]` over the
  matchings of `C` on `|m|` (`locExp_classWeighted_multiplicitySelection_single`), and
  `E_{m,R}[C] = ∑_{M'} c_m(M') [C/M']` over those that contain every position of `C` required on
  `|m|` (`algebraMultiplicityExpectation_single`): Proposition 3.14 and its form for selections
  (`locExp_classWeighted_single` and `selectionExpectation_single`) with `val(C, M) = [C/M]` under
  (C4).
* The executions `S_m := log E_{m,R}[e^S]` on the series of `Λ(𝕂)`
  (`algebraMultiplicityExecution`), with `S_{1_B} = S_B`, are those of `algebraOperators`
  (`algebraOperators_execution`). Under (C2), `E_σ` fixes `1`
  (`algebraSelectionExpectation_apply_one`), so the laws of operators of multiplicities give
  Corollary 5.8 on `Λ(𝕂)`, under (C1), (C2) and (C4): (1) `S_0 = S` and `(S_m)_{m'} = S_{m + m'}`
  (`algebraMultiplicityExecution_zero`, `algebraMultiplicityExecution_comp`); (2) executing in
  stages on `A₁, …, Aₙ` is executing with `m = 1_{A₁} + ⋯ + 1_{Aₙ}` (`foldl_algebraExecution`),
  and staging commutes (`algebraExecution_comm`); and (3)
  `(S_A)_B = log cp_{A ∪ B,R} e^{D_{A ∪ B} + D^free_{A ∩ B}} e^S`
  (`algebraExecution_algebraExecution_eq`), also with the contraction operator `D_{A ∪ B}` of
  `Λ(𝕂)` (`algebraExecution_algebraExecution_eq_classContraction`), since
  `D_B = D^forced_B + D^free_{1_B}` on `Λ(𝕂)` (`algebraOperators_operator_indicator`).
* **Corollary 5.12**, for a groupoid `X` over `R_k`: the interactions of `σ_R(m, |m|)` are those on
  `|m|` complete for `R ∩ 𝕋_{|m|}` (`GroupoidOver.isInteraction_multiplicitySelection_iff`), with
  the weight `c_m(Γ) w(Γ)` (`GroupoidOver.connectedValued_multiplicitySelection_weight`), and
  Theorem 3.15 for this selection gives
  `log E_{m,R}[e^{μ(X)}] = ∑_{[Γ]} c_m(Γ) w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ)`
  (`GroupoidOver.seriesLog_coefficientwise_algebraMultiplicityExpectation`); the stages
  (`GroupoidOver.foldl_algebraExecution_series`, and for two stages
  `GroupoidOver.algebraExecution_algebraExecution_series`); and with two stages, on `A` and then on
  `B`, `c_m(Γ) = 2^{k(Γ)}`, with `k(Γ)` the number of free links of `Γ` on `A ∩ B`
  (`GroupoidOver.famLinkFactor_indicator_add` and
  `GroupoidOver.connectedValued_indicator_add_weight`).

The package declarations used are `Selection` with the fields `marks` and `required`, and `IsFree`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `locExp` and
`locExp_apply_of_apply_eq_zero` (`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`);
`seriesExp` and `seriesLog` (`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`);
`ValuedGroupoid.constantCoeff_series` and the field `ValuedGroupoid.weight`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); the fields `GroupoidOver.weight` and
`degree` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `ValuedGroupoid.algebraSeries`
(`TranscendentalSyntaxMathlib/Algebra/FibredSeries.lean`); `IndexedFamily` with the field `member`
(`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`); `IndexedFamily.PairProperty.connected`
and the field `IndexedFamily.MarkedPairs.pairs`
(`TranscendentalSyntaxMathlib/Algebra/FamilyComponents.lean`); `LinearContractionSystem` with
the fields `contract`, `one` and `positions_one`, and `TypesKept`, `Natural`, `Local` and `Staged`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `edgeSymbol`, `edge`,
`EdgeOn`, `typesOn`, `weighted`, `weighted_add`, `weighted_pow_single_eq_zero`,
`locallyNilpotent_weighted`, `forced`, `free`, `forcedWeight`, `freeWeight`,
`contraction_eq_forced_add_free` and `expectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `ClassAlgebra`,
`toClassAlgebra`, `toClassAlgebra_single` and `classOf_one`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `Orbits`, `descend`,
`descend_add`, `classOperators`, `classExpectation` and `classExpectation_eq`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `classContraction`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`);
`classMultiplicityExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `MultiplicityOperators`
with its fields, `expectation`, `operator`, `multiplicityExpectation`, `execution`,
`execution_zero`, `execution_execution`, `foldl_execution`, `execution_stages`, `execution_comm` and
`execution_execution_indicator`, and `MultiplicityOperators.indicator`, `support_indicator`,
`support_add_nat` and `coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`);
`linearEquiv_conj_mul`, `commute_conj`, `LocallyNilpotent.conj` and `locExp_conj`
(`TranscendentalSyntaxMathlib/ContractionSystems/FlowOperators.lean`); `algebraExpectationAt`,
`toAlgebraEnd`, `algebraMultiplicityExpectation`, `algebraMultiplicityExpectation_eq` and
`algebraMultiplicityExpectation_indicator`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`); `algebraExecution`
(`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`); `classWeighted`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`);
`projectTypes_single_of_outside`, `project_eq_projectTypes`, `selectionExpectation` and
`algebraSelectionExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectionLaw.lean`); `matchings`, `mem_matchings`,
`markProd`, `CompleteFor`, `locExp_classWeighted_single`, `averagedValue_of_staged`,
`averagedContraction_single_of_staged` and `selectionExpectation_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/AveragedValues.lean`); `GroupoidOver` with
`toValued`, `series` and `FiniteInEachDegree`
(`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`);
`GroupoidOver.FamPos`, `famTyp`, `IsFamMatching`, `famMarks` and `FamComplete`
(`TranscendentalSyntaxMathlib/ContractionSystems/PlacedFamilies.lean`);
`GroupoidOver.IsInteraction`, `interactionProperty`, `ConnectedInteractions`, `pairsValued_weight`
and `connectedValued` (`TranscendentalSyntaxMathlib/ContractionSystems/Interactions.lean`); and
`algebraSelectionExpectation_toClassAlgebra` and `GroupoidOver.seriesLog_coefficientwise_seriesExp`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionCorrespondence.lean`). No core
declaration is used.
-/

namespace Contraction

open Finset CategoryTheory PowerSeries MultiplicityOperators

universe u v

/-! ## Operators of multiplicities along a linear equivalence -/

namespace MultiplicityOperators

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {Sym M : Type*} [AddMonoid M]

/-- Operators of multiplicities carried along a linear equivalence `e`: each operator `T` becomes
`e T e⁻¹`. -/
noncomputable def conj (O : MultiplicityOperators k V Sym M) (e : V ≃ₗ[k] W) :
    MultiplicityOperators k W Sym M where
  forced B := e.conj (O.forced B)
  free := e.conj.toLinearMap.toAddMonoidHom.comp O.free
  project B := e.conj (O.project B)
  forced_union h := by rw [O.forced_union h, map_add]
  forced_mul_project h := by rw [← linearEquiv_conj_mul, O.forced_mul_project h, map_zero]
  project_mul_project B B' := by rw [← linearEquiv_conj_mul, O.project_mul_project]
  project_empty := by
    rw [O.project_empty]
    exact e.conj_id
  commute_forced B B' := commute_conj (O.commute_forced B B') e
  commute_forced_free B τ := commute_conj (O.commute_forced_free B τ) e
  commute_free τ τ' := commute_conj (O.commute_free τ τ') e
  commute_project_forced h := commute_conj (O.commute_project_forced h) e
  commute_project_free B τ := commute_conj (O.commute_project_free B τ) e
  locallyNilpotent B τ := by
    have h := (O.locallyNilpotent B τ).conj e
    rwa [map_add] at h

theorem conj_forced (O : MultiplicityOperators k V Sym M) (e : V ≃ₗ[k] W) (B : Set Sym) :
    (O.conj e).forced B = e.conj (O.forced B) :=
  rfl

theorem conj_free (O : MultiplicityOperators k V Sym M) (e : V ≃ₗ[k] W) (τ : M) :
    (O.conj e).free τ = e.conj (O.free τ) :=
  rfl

theorem conj_project (O : MultiplicityOperators k V Sym M) (e : V ≃ₗ[k] W) (B : Set Sym) :
    (O.conj e).project B = e.conj (O.project B) :=
  rfl

/-- The expectations of the carried operators are the carried expectations. -/
theorem conj_expectation (O : MultiplicityOperators k V Sym M) (e : V ≃ₗ[k] W) (τ : M)
    (B : Set Sym) : (O.conj e).expectation τ B = e.conj (O.expectation τ B) := by
  simp only [expectation, operator, conj_forced, conj_free, conj_project]
  rw [linearEquiv_conj_mul, ← locExp_conj (O.locallyNilpotent B τ) e, map_add]

/-- The expectations of multiplicities of the carried operators are the carried ones. -/
theorem conj_multiplicityExpectation (O : MultiplicityOperators k V Sym (Sym → k))
    (e : V ≃ₗ[k] W) (m : Sym → ℕ) :
    (O.conj e).multiplicityExpectation m = e.conj (O.multiplicityExpectation m) :=
  O.conj_expectation e _ _

end MultiplicityOperators

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## The selections of the stages -/

/-- The selection `σ_R(τ, B)` (Definition 5.4(4), ALG-045): it marks a forced complementary pair on
`f` with `[f ∈ B]` and a free one with `τ_f`, and requires the types `R ∩ 𝕋_B`. -/
noncomputable def selectionAt (R : Set Ty) (τ : Sym → k) (B : Set Sym) : Selection k Ty :=
  ⟨K.forcedWeight R B + K.freeWeight R τ, R ∩ K.typesOn B⟩

/-- The selection `σ_R(m, |m|)` of a multiplicity `m` (Definition 5.4(4), ALG-045). -/
noncomputable def multiplicitySelection (R : Set Ty) (m : Sym → ℕ) : Selection k Ty :=
  K.selectionAt R (fun f => (m f : k)) (Function.support m)

theorem multiplicitySelection_required (R : Set Ty) (m : Sym → ℕ) :
    (K.multiplicitySelection R m).required = R ∩ K.typesOn (Function.support m) :=
  rfl

/-- `E_{(τ,B),R} = E_{σ_R(τ,B)}` on formal combinations of configurations. -/
theorem expectation_eq_selectionExpectation (R : Set Ty) (τ : Sym → k) (B : Set Sym) :
    K.expectation R τ B = K.selectionExpectation (K.selectionAt R τ B) := by
  rw [expectation, project_eq_projectTypes, forced, free, ← weighted_add]
  rfl

/-- `E_{(τ,B),R} = E_{σ_R(τ,B)}` on `Λ(𝕂)` (Definition 5.4(4), ALG-045). -/
theorem algebraExpectationAt_eq_algebraSelectionExpectation (R : Set Ty) (τ : Sym → k)
    (B : Set Sym) :
    K.algebraExpectationAt R τ B = K.algebraSelectionExpectation (K.selectionAt R τ B) := by
  rw [algebraExpectationAt, classExpectation, expectation_eq_selectionExpectation]
  rfl

/-- `E_{m,R} = E_{σ_R(m,|m|)}` on `Λ(𝕂)` (Definition 5.4(4), ALG-045). -/
theorem algebraMultiplicityExpectation_eq_algebraSelectionExpectation (R : Set Ty)
    (m : Sym → ℕ) :
    K.algebraMultiplicityExpectation R m =
      K.algebraSelectionExpectation (K.multiplicitySelection R m) :=
  (K.algebraMultiplicityExpectation_eq R m).trans
    (K.algebraExpectationAt_eq_algebraSelectionExpectation R _ _)

/-! ## The factor of a matching -/

open Classical in
/-- The factor of a pair in `c_m`: `m_f` on a free pair on `f`, and `1` on a forced pair
(Proposition 5.11, ALG-050). -/
noncomputable def linkFactor (R : Set Ty) (m : Sym → ℕ) (e : Sym2 Ty) : ℕ :=
  if IsFree R e then (K.edgeSymbol e).elim 1 m else 1

/-- `c_m(M)`: the product of `m_f` over the free pairs of a set of pairs `M` of `C`, with `f` the
symbol of the pair (Proposition 5.11, ALG-050). -/
noncomputable def matchingFactor (R : Set Ty) (m : Sym → ℕ) (C : Conf)
    (M : Finset (Sym2 Pos)) : ℕ :=
  ∏ P ∈ M, K.linkFactor R m (K.edge C P)

open Classical in
/-- The mark of `σ_R(m, |m|)` on a pair on `|m|` is its factor, and on the other pairs `0`. -/
theorem multiplicitySelection_marks (R : Set Ty) (m : Sym → ℕ) (e : Sym2 Ty) :
    (K.multiplicitySelection R m).marks e =
      if K.EdgeOn (Function.support m) e then (K.linkFactor R m e : k) else 0 := by
  simp only [multiplicitySelection, selectionAt, Pi.add_apply, forcedWeight, freeWeight,
    linkFactor, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, EdgeOn,
    Function.mem_support]
  rcases hsym : K.edgeSymbol e with _ | f
  · simp
  · by_cases hfree : IsFree R e
    · by_cases hf : m f = 0 <;> simp [hfree, hf]
    · by_cases hf : m f = 0 <;> simp [hfree, hf]

/-- A pair on `|m|` has a nonzero factor. -/
theorem linkFactor_ne_zero {R : Set Ty} {m : Sym → ℕ} {e : Sym2 Ty}
    (h : K.EdgeOn (Function.support m) e) : K.linkFactor R m e ≠ 0 := by
  classical
  obtain ⟨f, hf, hsym⟩ := h
  unfold linkFactor
  split_ifs
  · rw [hsym]
    exact hf
  · exact one_ne_zero

/-- The product of the marks of `σ_R(m, |m|)` over a set of pairs is the product of their factors
when they lie on `|m|`, and `0` otherwise. -/
theorem prod_multiplicitySelection_marks {ι : Type*} (R : Set Ty) (m : Sym → ℕ) (s : Finset ι)
    (e : ι → Sym2 Ty) [Decidable (∀ i ∈ s, K.EdgeOn (Function.support m) (e i))] :
    ∏ i ∈ s, (K.multiplicitySelection R m).marks (e i) =
      if ∀ i ∈ s, K.EdgeOn (Function.support m) (e i) then
        ((∏ i ∈ s, K.linkFactor R m (e i) : ℕ) : k) else 0 := by
  split_ifs with h
  · rw [Nat.cast_prod]
    exact prod_congr rfl fun i hi => by rw [K.multiplicitySelection_marks, ite_eq_left (h i hi)]
  · simp only [not_forall] at h
    obtain ⟨i, hi, hni⟩ := h
    exact prod_eq_zero hi (by rw [K.multiplicitySelection_marks, ite_eq_right hni])

/-- `m(M) = c_m(M)` for the marks of `σ_R(m, |m|)` when the pairs of `M` lie on `|m|`, and `0`
otherwise. -/
theorem markProd_multiplicitySelection (R : Set Ty) (m : Sym → ℕ) (C : Conf)
    (M : Finset (Sym2 Pos)) [Decidable (∀ P ∈ M, K.EdgeOn (Function.support m) (K.edge C P))] :
    K.markProd (K.multiplicitySelection R m).marks C M =
      if ∀ P ∈ M, K.EdgeOn (Function.support m) (K.edge C P) then
        (K.matchingFactor R m C M : k) else 0 :=
  K.prod_multiplicitySelection_marks R m M (K.edge C)

/-! ## Proposition 5.11 -/

open Classical in
/-- **Proposition 5.11** (ALG-050), *Matching identity with multiplicities*, for the exponential,
in `Λ(𝕂)`: under (C1), (C2) and (C4), over a field of characteristic `0`,
`e^{D_{m,R}} [C] = ∑_M c_m(M) [C/M]` over the matchings `M` of `C` whose pairs lie on `|m|`; here
`D_{m,R} = D^forced_{|m|} + D^free_m` is the operator `D_c` of the marks `c` of `σ_R(m, |m|)`. -/
theorem locExp_classWeighted_multiplicitySelection_single [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (R : Set Ty) (m : Sym → ℕ) (C : Conf) :
    locExp (K.classWeighted (K.multiplicitySelection R m).marks)
        (K.toClassAlgebra (Finsupp.single C 1)) =
      ∑ M ∈ K.matchings C with ∀ P ∈ M, K.EdgeOn (Function.support m) (K.edge C P),
        (K.matchingFactor R m C M : k) • K.toClassAlgebra (K.contract C M) := by
  rw [K.locExp_classWeighted_single h1 h2, sum_filter]
  refine sum_congr rfl fun M hM => ?_
  rw [K.markProd_multiplicitySelection, K.averagedValue_of_staged h1 h4 ((K.mem_matchings).1 hM)]
  split_ifs <;> simp

open Classical in
/-- **Proposition 5.11** (ALG-050), *Matching identity with multiplicities*, for the expectation,
in `Λ(𝕂)`: under (C1), (C2) and (C4), over a field of characteristic `0`,
`E_{m,R}[C] = ∑_{M'} c_m(M') [C/M']` over the matchings `M'` of `C` whose pairs lie on `|m|` and
that contain every position of `C` required on `|m|`, those with their types in `R ∩ 𝕋_{|m|}`. -/
theorem algebraMultiplicityExpectation_single [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (R : Set Ty) (m : Sym → ℕ) (C : Conf) :
    K.algebraMultiplicityExpectation R m (K.toClassAlgebra (Finsupp.single C 1)) =
      ∑ M ∈ K.matchings C with (∀ P ∈ M, K.EdgeOn (Function.support m) (K.edge C P)) ∧
          K.CompleteFor (R ∩ K.typesOn (Function.support m)) C M,
        (K.matchingFactor R m C M : k) • K.toClassAlgebra (K.contract C M) := by
  rw [K.algebraMultiplicityExpectation_eq_algebraSelectionExpectation,
    K.algebraSelectionExpectation_toClassAlgebra h2, K.selectionExpectation_single h1, map_sum,
    sum_filter, sum_filter]
  refine sum_congr rfl fun M hM => ?_
  rw [map_smul, K.averagedContraction_single_of_staged h1 h4 ((K.mem_matchings).1 hM),
    K.markProd_multiplicitySelection, multiplicitySelection_required]
  split_ifs <;> simp_all

/-! ## Executions with multiplicities -/

/-- `E_σ` fixes the configuration on no position. -/
theorem selectionExpectation_single_one (σ : Selection k Ty) :
    K.selectionExpectation σ (Finsupp.single K.one 1) = Finsupp.single K.one 1 := by
  have hD : K.weighted σ.marks (Finsupp.single K.one 1) = 0 := by
    have h := K.weighted_pow_single_eq_zero σ.marks 1 K.one (by rw [K.positions_one]; simp)
    rwa [pow_one] at h
  rw [selectionExpectation, mul_apply_eq_comp,
    locExp_apply_of_apply_eq_zero (K.locallyNilpotent_weighted _) hD]
  exact K.projectTypes_single_of_outside fun p hp => by
    rw [K.positions_one] at hp
    exact absurd hp (Finset.notMem_empty p)

/-- `Λ(𝕂)` as the formal combinations of the classes of configurations, through its
coefficients. -/
noncomputable def ofCoeffEquiv : (Orbits (Equiv.Perm Pos) Conf →₀ k) ≃ₗ[k] K.ClassAlgebra :=
  (MonoidAlgebra.coeffLinearEquiv k).symm

theorem toAlgebraEnd_eq_conj (T : Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k)) :
    K.toAlgebraEnd T = K.ofCoeffEquiv.conj T :=
  rfl

/-- **The operators of multiplicities on `Λ(𝕂)`** (Definition 5.4, ALG-045): `D^forced_B`,
`D^free_τ` and `cp_{B,R}` on the classes of configurations (`classOperators`), read on `Λ(𝕂)`
through its coefficients, in a linear contraction system that satisfies (C1), (C2) and (C4). -/
noncomputable def algebraOperators (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (R : Set Ty) : MultiplicityOperators k K.ClassAlgebra Sym (Sym → k) :=
  (K.classOperators h1 h2 h4 R).conj K.ofCoeffEquiv

/-- The expectations of multiplicities of `algebraOperators` are the `E_{m,R}` of `Λ(𝕂)`. -/
theorem algebraOperators_multiplicityExpectation (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (R : Set Ty) (m : Sym → ℕ) :
    (K.algebraOperators h1 h2 h4 R).multiplicityExpectation m =
      K.algebraMultiplicityExpectation R m := by
  rw [algebraOperators, MultiplicityOperators.conj_multiplicityExpectation,
    algebraMultiplicityExpectation, toAlgebraEnd_eq_conj, classMultiplicityExpectation,
    K.classExpectation_eq h1 h2 h4]
  rfl

/-- `D_B = D^forced_B + D^free_{1_B}` on `Λ(𝕂)` (Definition 5.4(2), ALG-045): the operator of
`algebraOperators` at `(1_B, B)` is the contraction operator `D_B` of `Λ(𝕂)`
(`classContraction`). -/
theorem algebraOperators_operator_indicator (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (R : Set Ty) (B : Set Sym) :
    (K.algebraOperators h1 h2 h4 R).operator (B.indicator 1) B = K.classContraction B := by
  have h : K.classContraction B = K.ofCoeffEquiv.conj (descend (Equiv.Perm Pos) (K.forced R B) +
      descend (Equiv.Perm Pos) (K.free R (B.indicator 1))) := by
    rw [← descend_add, ← K.contraction_eq_forced_add_free R B]
    rfl
  rw [h, map_add]
  rfl

variable [Infinite Pos]

/-- Under (C2), `E_σ` fixes `1` on `Λ(𝕂)`. -/
theorem algebraSelectionExpectation_apply_one (h2 : K.Natural) (σ : Selection k Ty) :
    K.algebraSelectionExpectation σ 1 = 1 := by
  have h : (1 : K.ClassAlgebra) = K.toClassAlgebra (Finsupp.single K.one 1) := by
    rw [toClassAlgebra_single, classOf_one, MonoidAlgebra.one_def]
  rw [h, K.algebraSelectionExpectation_toClassAlgebra h2, K.selectionExpectation_single_one]

/-- Under (C2), `E_{m,R}` fixes `1` on `Λ(𝕂)`. -/
theorem algebraMultiplicityExpectation_apply_one (h2 : K.Natural) (R : Set Ty) (m : Sym → ℕ) :
    K.algebraMultiplicityExpectation R m 1 = 1 := by
  rw [algebraMultiplicityExpectation_eq_algebraSelectionExpectation,
    K.algebraSelectionExpectation_apply_one h2]

/-- Under (C2), the expectations of multiplicities of `algebraOperators` fix `1`. -/
theorem algebraOperators_multiplicityExpectation_apply_one (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (R : Set Ty) (m : Sym → ℕ) :
    (K.algebraOperators h1 h2 h4 R).multiplicityExpectation m 1 = 1 := by
  rw [algebraOperators_multiplicityExpectation]
  exact K.algebraMultiplicityExpectation_apply_one h2 R m

variable [CharZero k]

/-- The execution `S_m := log E_{m,R}[e^S]` with a multiplicity `m`, on the series of `Λ(𝕂)`
(Definition 5.4(4), ALG-045). -/
noncomputable def algebraMultiplicityExecution (R : Set Ty) (m : Sym → ℕ)
    (S : PowerSeries K.ClassAlgebra) : PowerSeries K.ClassAlgebra :=
  seriesLog (coefficientwise (K.algebraMultiplicityExpectation R m) (seriesExp S))

/-- `S_{1_B} = S_B` (the paragraph after Definition 5.4, ALG-045). -/
theorem algebraMultiplicityExecution_indicator (R : Set Ty) (B : Set Sym)
    (S : PowerSeries K.ClassAlgebra) :
    K.algebraMultiplicityExecution R (indicator B) S = K.algebraExecution R B S := by
  rw [algebraMultiplicityExecution, algebraMultiplicityExpectation_indicator]
  rfl

/-- The executions of `algebraOperators` are the executions `S_m` of `Λ(𝕂)`. -/
theorem algebraOperators_execution (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (R : Set Ty) (m : Sym → ℕ) (S : PowerSeries K.ClassAlgebra) :
    (K.algebraOperators h1 h2 h4 R).execution m S = K.algebraMultiplicityExecution R m S := by
  rw [MultiplicityOperators.execution, algebraOperators_multiplicityExpectation]
  rfl

/-- The executions of `algebraOperators` on a set of symbols are the executions `S_B`. -/
theorem algebraOperators_execution_indicator (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (R : Set Ty) (B : Set Sym) (S : PowerSeries K.ClassAlgebra) :
    (K.algebraOperators h1 h2 h4 R).execution (indicator B) S = K.algebraExecution R B S := by
  rw [algebraOperators_execution, algebraMultiplicityExecution_indicator]

/-- The executions in stages of `algebraOperators` are the executions in stages of `Λ(𝕂)`. -/
theorem algebraOperators_foldl (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged) (R : Set Ty)
    (As : List (Set Sym)) (S : PowerSeries K.ClassAlgebra) :
    As.foldl (fun T B => (K.algebraOperators h1 h2 h4 R).execution (indicator B) T) S =
      As.foldl (fun T B => K.algebraExecution R B T) S := by
  simp only [K.algebraOperators_execution_indicator h1 h2 h4]

/-- **Corollary 5.8(1)** (ALG-048) on the series of `Λ(𝕂)`: `S_0 = S`, by
`MultiplicityOperators.execution_zero` for `algebraOperators`. -/
theorem algebraMultiplicityExecution_zero (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (R : Set Ty) {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    K.algebraMultiplicityExecution R 0 S = S := by
  rw [← K.algebraOperators_execution h1 h2 h4]
  exact (K.algebraOperators h1 h2 h4 R).execution_zero hS

/-- **Corollary 5.8(1)** (ALG-048) on the series of `Λ(𝕂)`: under (C1), (C2) and (C4),
`(S_m)_{m'} = S_{m + m'}`, by `MultiplicityOperators.execution_execution` for
`algebraOperators`. -/
theorem algebraMultiplicityExecution_comp (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (R : Set Ty) (m m' : Sym → ℕ) {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    K.algebraMultiplicityExecution R m' (K.algebraMultiplicityExecution R m S) =
      K.algebraMultiplicityExecution R (m + m') S := by
  rw [← K.algebraOperators_execution h1 h2 h4 R m, ← K.algebraOperators_execution h1 h2 h4 R m',
    ← K.algebraOperators_execution h1 h2 h4 R (m + m')]
  exact (K.algebraOperators h1 h2 h4 R).execution_execution
    (K.algebraOperators_multiplicityExpectation_apply_one h1 h2 h4 R) m m' hS

/-- Executing in stages on `A₁, …, Aₙ` after an execution with `m` is executing with
`m + 1_{A₁} + ⋯ + 1_{Aₙ}`, by `MultiplicityOperators.foldl_execution` for `algebraOperators`. -/
theorem foldl_algebraExecution_algebraMultiplicityExecution (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (R : Set Ty) (As : List (Set Sym)) (m : Sym → ℕ)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    As.foldl (fun T B => K.algebraExecution R B T) (K.algebraMultiplicityExecution R m S) =
      K.algebraMultiplicityExecution R (m + (As.map indicator).sum) S := by
  rw [← K.algebraOperators_foldl h1 h2 h4, ← K.algebraOperators_execution h1 h2 h4,
    ← K.algebraOperators_execution h1 h2 h4]
  exact (K.algebraOperators h1 h2 h4 R).foldl_execution
    (K.algebraOperators_multiplicityExpectation_apply_one h1 h2 h4 R) As m hS

/-- **Corollary 5.8(2)** (ALG-048) on the series of `Λ(𝕂)`: under (C1), (C2) and (C4), executing
in stages on `A₁, …, Aₙ` is executing with the number of stages on each symbol,
`m = 1_{A₁} + ⋯ + 1_{Aₙ}`, by `MultiplicityOperators.execution_stages` for `algebraOperators`. -/
theorem foldl_algebraExecution (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged) (R : Set Ty)
    (As : List (Set Sym)) {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    As.foldl (fun T B => K.algebraExecution R B T) S =
      K.algebraMultiplicityExecution R (As.map indicator).sum S := by
  rw [← K.algebraOperators_foldl h1 h2 h4, ← K.algebraOperators_execution h1 h2 h4]
  exact (K.algebraOperators h1 h2 h4 R).execution_stages
    (K.algebraOperators_multiplicityExpectation_apply_one h1 h2 h4 R) As hS

/-- **Corollary 5.8(2), in particular** (ALG-048) on the series of `Λ(𝕂)`: under (C1), (C2) and
(C4), staging commutes, `(S_A)_B = (S_B)_A`, by `MultiplicityOperators.execution_comm` for
`algebraOperators`. -/
theorem algebraExecution_comm (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged) (R : Set Ty)
    (A B : Set Sym) {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    K.algebraExecution R B (K.algebraExecution R A S) =
      K.algebraExecution R A (K.algebraExecution R B S) := by
  simp only [← K.algebraOperators_execution_indicator h1 h2 h4]
  exact (K.algebraOperators h1 h2 h4 R).execution_comm
    (K.algebraOperators_multiplicityExpectation_apply_one h1 h2 h4 R) A B hS

/-- **Corollary 5.8(3)** (ALG-048) on the series of `Λ(𝕂)`: under (C1), (C2) and (C4),
`(S_A)_B = log cp_{A ∪ B,R} e^{D_{A ∪ B} + D^free_{A ∩ B}} e^S`, with the operators
`cp_{A ∪ B,R}`, `D_{A ∪ B} = D^forced_{A ∪ B} + D^free_{1_{A ∪ B}}` and `D^free_{A ∩ B}` of
`algebraOperators`, by `MultiplicityOperators.execution_execution_indicator`. -/
theorem algebraExecution_algebraExecution_eq (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (R : Set Ty) (A B : Set Sym) {S : PowerSeries K.ClassAlgebra}
    (hS : constantCoeff S = 0) :
    K.algebraExecution R B (K.algebraExecution R A S) =
      seriesLog (coefficientwise ((K.algebraOperators h1 h2 h4 R).project (A ∪ B) *
        locExp ((K.algebraOperators h1 h2 h4 R).operator ((A ∪ B).indicator 1) (A ∪ B) +
          (K.algebraOperators h1 h2 h4 R).free ((A ∩ B).indicator 1))) (seriesExp S)) := by
  simp only [← K.algebraOperators_execution_indicator h1 h2 h4]
  exact (K.algebraOperators h1 h2 h4 R).execution_execution_indicator
    (K.algebraOperators_multiplicityExpectation_apply_one h1 h2 h4 R) A B hS

/-- **Corollary 5.8(3)** (ALG-048) on the series of `Λ(𝕂)`, with the contraction operator
`D_{A ∪ B}` of `Λ(𝕂)` (`classContraction`): under (C1), (C2) and (C4),
`(S_A)_B = log cp_{A ∪ B,R} e^{D_{A ∪ B} + D^free_{A ∩ B}} e^S`, with `cp_{A ∪ B,R}` and
`D^free_{A ∩ B}` of `algebraOperators`, by `algebraOperators_operator_indicator`. -/
theorem algebraExecution_algebraExecution_eq_classContraction (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (R : Set Ty) (A B : Set Sym)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    K.algebraExecution R B (K.algebraExecution R A S) =
      seriesLog (coefficientwise ((K.algebraOperators h1 h2 h4 R).project (A ∪ B) *
        locExp (K.classContraction (A ∪ B) +
          (K.algebraOperators h1 h2 h4 R).free ((A ∩ B).indicator 1))) (seriesExp S)) := by
  rw [← K.algebraOperators_operator_indicator h1 h2 h4 R]
  exact K.algebraExecution_algebraExecution_eq h1 h2 h4 R A B hS

/-! ## Two stages -/

omit [Infinite Pos] [CharZero k] in
open Classical in
/-- With two stages, on `A` and on `B`, a pair on `A ∪ B` has the factor `2` when it is free and
on `A ∩ B`, and `1` otherwise. -/
theorem linkFactor_indicator_add {R : Set Ty} {A B : Set Sym} {e : Sym2 Ty}
    (he : K.EdgeOn (A ∪ B) e) :
    K.linkFactor R (indicator A + indicator B) e =
      if IsFree R e ∧ K.EdgeOn (A ∩ B) e then 2 else 1 := by
  obtain ⟨f, hf, hsym⟩ := he
  have hon : K.EdgeOn (A ∩ B) e ↔ f ∈ A ∩ B :=
    ⟨fun ⟨f', hf', h'⟩ => by rw [hsym, Option.some_inj] at h'; exact h' ▸ hf',
      fun h => ⟨f, h, hsym⟩⟩
  by_cases hfree : IsFree R e
  · have h2 : (indicator A + indicator B) f = if f ∈ A ∩ B then 2 else 1 := by
      simp only [Pi.add_apply, indicator]
      rcases hf with hA | hB
      · by_cases hB : f ∈ B <;> simp [hA, hB]
      · by_cases hA : f ∈ A <;> simp [hA, hB]
    rw [linkFactor, ite_eq_left hfree, hsym, Option.elim_some, h2]
    simp only [hfree, true_and, hon]
  · rw [linkFactor, ite_eq_right hfree, ite_eq_right fun h => hfree h.1]

omit [Infinite Pos] [CharZero k] in
open Classical in
/-- With two stages, on `A` and then on `B`, the product of the factors of pairs on `A ∪ B` is
`2^k`, where `k` is the number of the free pairs on `A ∩ B`. -/
theorem prod_linkFactor_indicator_add {ι : Type*} (R : Set Ty) (A B : Set Sym) (s : Finset ι)
    (e : ι → Sym2 Ty) (hs : ∀ i ∈ s, K.EdgeOn (A ∪ B) (e i)) :
    ∏ i ∈ s, K.linkFactor R (indicator A + indicator B) (e i) =
      2 ^ (s.filter fun i => IsFree R (e i) ∧ K.EdgeOn (A ∩ B) (e i)).card := by
  rw [prod_congr rfl fun i hi => K.linkFactor_indicator_add (hs i hi), prod_ite, prod_const,
    prod_const_one, mul_one]

namespace GroupoidOver

variable {K} {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y)

/-! ## The interactions of a multiplicity -/

/-- `c_m(Γ)` for an interaction `Γ = (F, N)`: the product of `m_f` over the free links of `Γ`,
with `f` the symbol of the link (Corollary 5.12, ALG-051). -/
noncomputable def famLinkFactor (R : Set Ty) (m : Sym → ℕ) (F : IndexedFamily Y)
    (N : Finset (Sym2 (X.FamPos F))) : ℕ :=
  ∏ P ∈ N, K.linkFactor R m (P.map (X.famTyp F))

omit [Infinite Pos] [CharZero k] in
/-- The marks `m(N)` of `σ_R(m, |m|)` are `c_m(Γ)` when the pairs of `N` lie on `|m|`, and `0`
otherwise. -/
theorem famMarks_multiplicitySelection (R : Set Ty) (m : Sym → ℕ) (F : IndexedFamily Y)
    (N : Finset (Sym2 (X.FamPos F)))
    [Decidable (∀ P ∈ N, K.EdgeOn (Function.support m) (P.map (X.famTyp F)))] :
    X.famMarks (K.multiplicitySelection R m).marks F N =
      if ∀ P ∈ N, K.EdgeOn (Function.support m) (P.map (X.famTyp F)) then
        (X.famLinkFactor R m F N : k) else 0 :=
  K.prod_multiplicitySelection_marks R m N fun P => P.map (X.famTyp F)

omit [Infinite Pos] in
/-- The interactions of `σ_R(m, |m|)` are the matchings on `|m|` complete for `R ∩ 𝕋_{|m|}`: the
interactions on `|m|` complete for `R`. -/
theorem isInteraction_multiplicitySelection_iff (R : Set Ty) (m : Sym → ℕ) (F : IndexedFamily Y)
    (N : Finset (Sym2 (X.FamPos F))) :
    X.IsInteraction (K.multiplicitySelection R m) F N ↔
      X.IsFamMatching F N ∧ X.FamComplete (R ∩ K.typesOn (Function.support m)) F N ∧
        ∀ P ∈ N, K.EdgeOn (Function.support m) (P.map (X.famTyp F)) := by
  classical
  rw [IsInteraction, famMarks_multiplicitySelection, multiplicitySelection_required]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  split_ifs with h
  · refine ⟨fun _ => h, fun _ => Nat.cast_ne_zero.2 ?_⟩
    exact prod_ne_zero_iff.2 fun P hP => K.linkFactor_ne_zero (h P hP)
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

omit [Infinite Pos] [CharZero k] in
open Classical in
/-- With two stages, on `A` and then on `B`, `c_m(Γ) = 2^{k(Γ)}` for an interaction on `A ∪ B`,
where `k(Γ)` is the number of its free links on `A ∩ B` (Corollary 5.12, ALG-051). -/
theorem famLinkFactor_indicator_add (R : Set Ty) (A B : Set Sym) {F : IndexedFamily Y}
    {N : Finset (Sym2 (X.FamPos F))} (hN : ∀ P ∈ N, K.EdgeOn (A ∪ B) (P.map (X.famTyp F))) :
    X.famLinkFactor R (indicator A + indicator B) F N =
      2 ^ (N.filter fun P => IsFree R (P.map (X.famTyp F)) ∧
        K.EdgeOn (A ∩ B) (P.map (X.famTyp F))).card :=
  K.prod_linkFactor_indicator_add R A B N (fun P => P.map (X.famTyp F)) hN

/-! ## Corollary 5.12 -/

omit [CharZero k] in
/-- With degrees at least `1`, the series `μ(X)` has no constant term: that of its valued
groupoid (`ValuedGroupoid.constantCoeff_series`). -/
theorem constantCoeff_series (hn : ∀ y, 1 ≤ X.degree y) : constantCoeff X.series = 0 :=
  X.toValued.constantCoeff_series hn

section Correspondence

variable (h1 : K.TypesKept) (h2 : K.Natural)

/-- The connected interactions of `σ_R(m, |m|)` have the weight `c_m(Γ) w(F)`. -/
theorem connectedValued_multiplicitySelection_weight (R : Set Ty) (m : Sym → ℕ)
    (e : X.ConnectedInteractions (K.multiplicitySelection R m)) :
    (X.connectedValued h1 h2 (K.multiplicitySelection R m)).weight e =
      (X.famLinkFactor R m e.obj e.val.1.pairs : k) * ∏ v, X.weight (e.obj.member v) := by
  classical
  have hN := ((X.isInteraction_multiplicitySelection_iff R m e.obj e.val.1.pairs).1 e.val.2.1).2.2
  rw [pairsValued_weight h1 h2 _ (X.interactionProperty (K.multiplicitySelection R m)).connected
    fun h => h.1.1, X.famMarks_multiplicitySelection, ite_eq_left hN]

/-- **Corollary 5.12** (ALG-051), *Staging counts free links*, for a linear contraction system:
under (C1)–(C3), over a field of characteristic `0` and with infinitely many positions, for a
groupoid `X` over `R_k` with finite hom-sets, degrees at least `1` and finitely many classes in each
degree,
`log E_{m,R}[e^{μ(X)}] = ∑_{[Γ]} c_m(Γ) w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ)`, summed over the classes of
the connected interactions of `σ_R(m, |m|)`: those on `|m|` complete for `R ∩ 𝕋_{|m|}`
(`isInteraction_multiplicitySelection_iff`), with the weight `c_m(Γ) w(Γ)`
(`connectedValued_multiplicitySelection_weight`). -/
theorem seriesLog_coefficientwise_algebraMultiplicityExpectation (h3 : K.Local) (R : Set Ty)
    (m : Sym → ℕ) [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) :
    seriesLog (coefficientwise (K.algebraMultiplicityExpectation R m) (seriesExp X.series)) =
      (X.connectedValued h1 h2 (K.multiplicitySelection R m)).algebraSeries := by
  rw [K.algebraMultiplicityExpectation_eq_algebraSelectionExpectation R m]
  exact X.seriesLog_coefficientwise_seriesExp h1 h2 h3 _ hn hX

/-- **Corollary 5.12, in particular** (ALG-051): under (C1)–(C4), executing `μ(X)` relative to `R`
in stages on `A₁, …, Aₙ` is the case `m = 1_{A₁} + ⋯ + 1_{Aₙ}`, where `m_f` counts the stages
whose set of symbols contains `f`. -/
theorem foldl_algebraExecution_series (h3 : K.Local) (h4 : K.Staged) (R : Set Ty)
    (As : List (Set Sym)) [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) :
    As.foldl (fun T B => K.algebraExecution R B T) X.series =
      (X.connectedValued h1 h2
        (K.multiplicitySelection R (As.map indicator).sum)).algebraSeries := by
  rw [K.foldl_algebraExecution h1 h2 h4 R As (X.constantCoeff_series hn)]
  exact X.seriesLog_coefficientwise_algebraMultiplicityExpectation h1 h2 h3 R _ hn hX

/-- **Corollary 5.12, two stages** (ALG-051): under (C1)–(C4), executing `μ(X)` relative to `R` on
`A` and then on `B` is the case `m = 1_A + 1_B`. -/
theorem algebraExecution_algebraExecution_series (h3 : K.Local) (h4 : K.Staged) (R : Set Ty)
    (A B : Set Sym) [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) :
    K.algebraExecution R B (K.algebraExecution R A X.series) =
      (X.connectedValued h1 h2
        (K.multiplicitySelection R (indicator A + indicator B))).algebraSeries := by
  have h := X.foldl_algebraExecution_series h1 h2 h3 h4 R [A, B] hn hX
  simp only [List.foldl_cons, List.foldl_nil] at h
  exact h

open Classical in
/-- **Corollary 5.12, two stages** (ALG-051): with two stages, on `A` and then on `B`, the
connected interactions have the weight `2^{k(Γ)} w(Γ)`, where `k(Γ)` is the number of their free
links on `A ∩ B`. -/
theorem connectedValued_indicator_add_weight (R : Set Ty) (A B : Set Sym)
    (e : X.ConnectedInteractions (K.multiplicitySelection R (indicator A + indicator B))) :
    (X.connectedValued h1 h2 (K.multiplicitySelection R (indicator A + indicator B))).weight e =
      ((2 ^ (e.val.1.pairs.filter fun P => IsFree R (P.map (X.famTyp e.obj)) ∧
          K.EdgeOn (A ∩ B) (P.map (X.famTyp e.obj))).card : ℕ) : k) *
        ∏ v, X.weight (e.obj.member v) := by
  have hN := ((X.isInteraction_multiplicitySelection_iff R _ e.obj e.val.1.pairs).1 e.val.2.1).2.2
  rw [support_add_nat, support_indicator, support_indicator] at hN
  rw [X.connectedValued_multiplicitySelection_weight h1 h2, X.famLinkFactor_indicator_add R A B hN]

end Correspondence

end GroupoidOver

end LinearContractionSystem

end Contraction
