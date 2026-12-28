import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Expectation
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.OrderTwo

/-!
# The contraction flow on the list model

Paper II (Algebra) at main c21fa109, Theorem 4.18 (ALG-038), parts (1) and (3), and Corollary 4.19
(ALG-039), for the list model on its own configuration algebra, under completeness. The results on
the configuration algebra `Λ(𝕂)` of a linear contraction system
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`) are carried over by the
isomorphism `classAlgEquiv` between `Λ(𝕂)` of `listSystem`, with the positions in `ℕ`, and the
configuration algebra of the list model, which carries `D_B` to the list model's contraction
operator (`classAlgEquiv_classContraction`).

* `paramContraction k τ`: the operator `D_τ = ∑_f τ_f D_{{f}}` of a parameter vector `τ` with
  values in the field (the paragraph before Theorem 4.18), with `D_{1_B} = D_B`
  (`paramContraction_indicator`). It is linear in `τ`, locally nilpotent, sends `1` to `0`, and any
  two commute (`commute_paramContraction`, Proposition 3.13(1), ALG-020), since `listSystem`
  satisfies (C1), (C2) and (C4).
* `paramFlow k τ S`: the flow `Φ_τ(S) = log(e^{D_τ} e^S)`. **Theorem 4.18(1)**: `paramFlow_zero`,
  `Φ_0(S) = S`, and `paramFlow_paramFlow`, `Φ_τ(Φ_{τ'}(S)) = Φ_{τ+τ'}(S)` for all parameter vectors.
  **Theorem 4.18(3)** under completeness: `seriesLog_expectation_seriesExp`,
  `log E_B[e^S] = cp_B Φ_{1_B}(S)`, whose left side is the execution `S_B` of Definition 4.1
  (ALG-027), `hide k B S`.
* **Corollary 4.19**, with `Φ^(j)` the coefficient of `τʲ` (`paramCoeff`) of the flow
  `Φ_τ(S) = log(e^{τ D_B} e^S)` with a formal parameter `τ` (`flow`):
  `paramCoeff_zero_flow_contraction`, `Φ^(0) = S`; `paramCoeff_succ_flow_contraction`, the
  recursion `(j + 1) Φ^(j+1) = D_B Φ^(j) + ½ ∑_{i + i' = j} {Φ^(i), Φ^(i')}_B`;
  `finite_support_coeff_paramCoeff_flow_contraction`, only finitely many `Φ^(j)` nonzero in each
  degree in `z`; `paramFlow_indicator_eq_finsum`, `Φ_{1_B}(S) = ∑_j Φ^(j)`; and
  `seriesLog_expectation_eq_finsum`, `log E_B[e^S] = cp_B ∑_j Φ^(j)`.

The package declarations used are `LocallyNilpotent` and `locExp`
(`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`); `seriesExp` and `seriesLog`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`); `coefficientwise` and
`coefficientwise_mul` (`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`);
`fusionBracket` (`TranscendentalSyntaxMathlib/ContractionSystems/OrderTwoOperators.lean`);
`flowAt`, `flowAt_zero`, `flowAt_flowAt`, `seriesLog_map_coefficientwise_locExp`,
`coefficientwise_toLinearMap`, `commute_conj`, `LocallyNilpotent.conj`, `paramCoeff`,
`paramCoeff_zero_flow`, `OrderAtMostTwo.paramCoeff_succ_flow`,
`finite_support_coeff_paramCoeff_flow` and `flowAt_eq_finsum`
(`TranscendentalSyntaxMathlib/ContractionSystems/FlowOperators.lean`); `paramContraction` with
`paramContraction_indicator`, `paramContraction_add`, `paramContraction_smul`,
`paramContraction_zero` and `paramContraction_one`, `locallyNilpotent_paramContraction` and
`commute_paramContraction` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`);
`listSystem`, `listSystem_typesKept`, `listSystem_natural` and `listSystem_staged`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ListContractionSystem.lean`);
`classAlgEquiv`, `classAlgEquiv_classContraction`, `orderAtMostTwo_contraction_of_listSystem` and
`contraction_one_of_listSystem`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/OrderTwo.lean`); `contraction`,
`locallyNilpotent_contraction` and `closureMap`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Operator.lean`); `expectation`,
`expectationMap` and `hide` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Expectation.lean`);
and `ConfigurationAlgebra` and `closure`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Algebra.lean`). No core declaration is
used.
-/

namespace Contraction

open PowerSeries MultiplicityOperators Finset

universe u

section ListFlow

variable (k : Type*) [Field k] {Symbol : Type u}

/-- The operator `D_τ = ∑_f τ_f D_{{f}}` of a parameter vector `τ` (the paragraph before
Theorem 4.18, Paper II (Algebra) at main c21fa109, ALG-038) on the configuration algebra of the list
model: the operator `D_τ` of `listSystem`, with the positions in `ℕ`, carried by `classAlgEquiv`. -/
noncomputable def paramContraction (τ : Symbol → k) :
    Module.End k (ConfigurationAlgebra k Symbol) :=
  (classAlgEquiv k Symbol ℕ).toLinearEquiv.conj ((listSystem k Symbol ℕ).paramContraction τ)

variable {k}

theorem paramContraction_apply (τ : Symbol → k) (x : ConfigurationAlgebra k Symbol) :
    paramContraction k τ x = classAlgEquiv k Symbol ℕ
      ((listSystem k Symbol ℕ).paramContraction τ ((classAlgEquiv k Symbol ℕ).symm x)) :=
  rfl

/-- `D_{1_B}` is the contraction operator `D_B` of the list model. -/
theorem paramContraction_indicator (B : Set Symbol) :
    paramContraction k (B.indicator 1) = contraction k B := by
  refine LinearMap.ext fun x => ?_
  rw [paramContraction_apply, LinearContractionSystem.paramContraction_indicator,
    classAlgEquiv_classContraction, AlgEquiv.apply_symm_apply]

theorem paramContraction_add (τ τ' : Symbol → k) :
    paramContraction k (τ + τ') = paramContraction k τ + paramContraction k τ' := by
  rw [paramContraction, paramContraction, paramContraction,
    LinearContractionSystem.paramContraction_add, map_add]

theorem paramContraction_smul (a : k) (τ : Symbol → k) :
    paramContraction k (a • τ) = a • paramContraction k τ := by
  rw [paramContraction, paramContraction, LinearContractionSystem.paramContraction_smul, map_smul]

theorem paramContraction_zero : paramContraction k (0 : Symbol → k) = 0 := by
  rw [paramContraction, LinearContractionSystem.paramContraction_zero, map_zero]

/-- `D_τ(1) = 0`. -/
theorem paramContraction_one (τ : Symbol → k) : paramContraction k τ 1 = 0 := by
  rw [paramContraction_apply, map_one, LinearContractionSystem.paramContraction_one, map_zero]

/-- `D_τ` is locally nilpotent. -/
theorem locallyNilpotent_paramContraction (τ : Symbol → k) :
    LocallyNilpotent (paramContraction k τ) :=
  ((listSystem k Symbol ℕ).locallyNilpotent_paramContraction listSystem_natural τ).conj _

/-- **Proposition 3.13(1) for the list model, with parameter vectors** (Paper II (Algebra) at main
c21fa109, ALG-020): the operators `D_τ` commute, from (C1), (C2) and (C4) of `listSystem`. -/
theorem commute_paramContraction (τ τ' : Symbol → k) :
    Commute (paramContraction k τ) (paramContraction k τ') :=
  commute_conj ((listSystem k Symbol ℕ).commute_paramContraction listSystem_typesKept
    listSystem_natural listSystem_staged τ τ') _

variable [CharZero k]

variable (k) in
/-- The flow `Φ_τ(S) = log(e^{D_τ} e^S)` of Theorem 4.18 (Paper II (Algebra) at main c21fa109,
ALG-038) on the configuration algebra of the list model, for a parameter vector `τ` with values in
the field. -/
noncomputable def paramFlow (τ : Symbol → k) (S : PowerSeries (ConfigurationAlgebra k Symbol)) :
    PowerSeries (ConfigurationAlgebra k Symbol) :=
  flowAt (paramContraction k τ) S

/-- **Theorem 4.18(1) for the list model** (Paper II (Algebra) at main c21fa109, ALG-038), the
first identity: `Φ_0(S) = S`. -/
theorem paramFlow_zero {S : PowerSeries (ConfigurationAlgebra k Symbol)}
    (hS : constantCoeff S = 0) : paramFlow k 0 S = S := by
  rw [paramFlow, paramContraction_zero, flowAt_zero hS]

/-- **Theorem 4.18(1) for the list model** (Paper II (Algebra) at main c21fa109, ALG-038), the
composition: `Φ_τ(Φ_{τ'}(S)) = Φ_{τ+τ'}(S)` for all parameter vectors `τ` and `τ'` with values in
the field. -/
theorem paramFlow_paramFlow (τ τ' : Symbol → k) {S : PowerSeries (ConfigurationAlgebra k Symbol)}
    (hS : constantCoeff S = 0) : paramFlow k τ (paramFlow k τ' S) = paramFlow k (τ + τ') S := by
  rw [paramFlow, paramFlow, flowAt_flowAt (locallyNilpotent_paramContraction τ)
    (locallyNilpotent_paramContraction τ') (paramContraction_one τ')
    (commute_paramContraction τ τ') hS, paramFlow, paramContraction_add]

/-- **Theorem 4.18(3) for the list model** (Paper II (Algebra) at main c21fa109, ALG-038), under
completeness: `log E_B[e^S] = cp_B Φ_{1_B}(S)`, with the completeness projection `cp_B`
(`closure`), an algebra homomorphism, so that it commutes with the logarithm. The left side is the
execution `S_B` of Definition 4.1 (ALG-027), `hide k B S`. -/
theorem seriesLog_expectation_seriesExp (B : Set Symbol)
    {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : constantCoeff S = 0) :
    seriesLog (expectation k B (seriesExp S)) =
      map (closure k B).toRingHom (paramFlow k (B.indicator 1) S) := by
  change seriesLog (coefficientwise (closureMap k B * locExp (contraction k B)) (seriesExp S)) = _
  rw [coefficientwise_mul, coefficientwise_toLinearMap,
    seriesLog_map_coefficientwise_locExp _ (locallyNilpotent_contraction k B)
      (contraction_one_of_listSystem B) hS, paramFlow, paramContraction_indicator]

/-! ## Corollary 4.19 for the list model -/

/-- **Corollary 4.19 for the list model** (Paper II (Algebra) at main c21fa109, ALG-039), the
start: `Φ^(0) = S`, for the flow `Φ_τ(S) = log(e^{τ D_B} e^S)` with a formal parameter `τ`. -/
theorem paramCoeff_zero_flow_contraction (B : Set Symbol)
    {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : constantCoeff S = 0) :
    paramCoeff 0 (flow (contraction k B) S) = S :=
  paramCoeff_zero_flow (contraction_one_of_listSystem B) hS

/-- **Corollary 4.19 for the list model** (Paper II (Algebra) at main c21fa109, ALG-039), the
recursion: `(j + 1) Φ^(j+1) = D_B Φ^(j) + ½ ∑_{i + i' = j} {Φ^(i), Φ^(i')}_B`. -/
theorem paramCoeff_succ_flow_contraction (B : Set Symbol)
    {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : constantCoeff S = 0) (j : ℕ) :
    (j + 1) • paramCoeff (j + 1) (flow (contraction k B) S) =
      coefficientwise (contraction k B) (paramCoeff j (flow (contraction k B) S)) +
        (1 / 2 : ℚ) • ∑ p ∈ antidiagonal j,
          fusionBracket (coefficientwise (contraction k B))
            (paramCoeff p.1 (flow (contraction k B) S))
            (paramCoeff p.2 (flow (contraction k B) S)) :=
  (orderAtMostTwo_contraction_of_listSystem B).paramCoeff_succ_flow hS j

/-- **Corollary 4.19 for the list model** (Paper II (Algebra) at main c21fa109, ALG-039),
finiteness: in each degree in `z` only finitely many `Φ^(j)` are nonzero. -/
theorem finite_support_coeff_paramCoeff_flow_contraction (B : Set Symbol)
    {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : constantCoeff S = 0) (n : ℕ) :
    (Function.support fun j => coeff n (paramCoeff j (flow (contraction k B) S))).Finite :=
  finite_support_coeff_paramCoeff_flow (locallyNilpotent_contraction k B)
    (contraction_one_of_listSystem B) hS n

/-- `Φ_{1_B}(S) = ∑_j Φ^(j)` on the configuration algebra of the list model, a finite sum in each
degree in `z` (the proof of Corollary 4.19, Paper II (Algebra) at main c21fa109, ALG-039). -/
theorem paramFlow_indicator_eq_finsum (B : Set Symbol)
    {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : constantCoeff S = 0) :
    paramFlow k (B.indicator 1) S =
      PowerSeries.mk fun n => ∑ᶠ j, coeff n (paramCoeff j (flow (contraction k B) S)) := by
  rw [paramFlow, paramContraction_indicator]
  exact flowAt_eq_finsum (locallyNilpotent_contraction k B) (contraction_one_of_listSystem B) hS

/-- **Corollary 4.19 for the list model** (Paper II (Algebra) at main c21fa109, ALG-039), the
identity, under completeness: `log E_B[e^S] = cp_B ∑_j Φ^(j)`, a finite sum in each degree in
`z`. -/
theorem seriesLog_expectation_eq_finsum (B : Set Symbol)
    {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : constantCoeff S = 0) :
    seriesLog (expectation k B (seriesExp S)) = map (closure k B).toRingHom
      (PowerSeries.mk fun n => ∑ᶠ j, coeff n (paramCoeff j (flow (contraction k B) S))) := by
  rw [seriesLog_expectation_seriesExp B hS, paramFlow_indicator_eq_finsum B hS]

end ListFlow

end Contraction
