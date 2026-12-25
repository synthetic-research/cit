import TranscendentalSyntaxMathlib.ContractionSystems.SelectionLaw
import TranscendentalSyntaxMathlib.ContractionSystems.SeriesLaws

/-!
# Weighted staging on the series

Paper II (Algebra) at main 83b00627, Theorem 5.24, *Weighted staging* (ALG-063), on the series of
the class algebra `Λ(𝕂)`: the identity that its proof reads through Theorem 4.9 (ALG-033), for a
linear contraction system that satisfies (C1)–(C4), with infinitely many positions, over a field of
characteristic `0`.

* `algebraExecution_algebraExecution_add_of_twoRequirements`: for series `S` and `T` in
  `zΛ_L[[z]]`, with `T` on no position on `A`, and requirement sets `R₁` and `R₂` with
  (a) `R₁ ∩ 𝕋_A ∩ L ⊆ R₂` and `R₂ ∩ 𝕋_{A∖B} ∩ L ⊆ R₁`, and (b) `L` in the covering regime for
  `A ∩ B` and `R₁`, `log E_{B,R₂}[e^{log E_{A,R₁}[e^S] + T}] = log E_{A ∪ B,R₂}[e^{S + T}]`. By the
  module law, Theorem 5.14(2) (ALG-053), `E_{A,R₁}[e^S] e^T = E_{A,R₁}[e^{S + T}]`, and
  Corollary 5.10 (ALG-341) turns `E_{B,R₂} E_{A,R₁}` into `E_{A ∪ B,R₂}` on `Λ_L[[z]]`.
* `algebraExecution_algebraExecution_of_twoRequirements`: the case `T = 0`, without (C3).

With `S = μ(X)`, `T = μ(Y)`, `R₁ = Req(X)`, `R₂ = Req(X) ∪ Req(Y)` and `L` the labels of `X + Y`,
the first is the identity `e^{μ((X_A + Y)_B)} = e^{μ((X + Y)_{A ∪ B})}` of the proof of
Theorem 5.24, where (P1) gives that `μ(Y)` has no position on `A`, and (P1), (P2) and the
representation invariant give (a) and (b).

The package declarations used are `seriesExp`, `seriesExp_add`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`); `TypesKept`, `Natural`, `Local` and
`Staged` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `typesOn`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `ClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `Covering`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `seriesIn` and
`typedAlgebra` (`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`);
`noPositionAlgebra` and `coefficientwise_algebraExpectation_mul_of_noPositionOn`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLawSeries.lean`); `eq_of_seriesExp_eq`,
`noPositionAlgebra_eq_typedAlgebra`, `one_mem_typedAlgebra`, `mul_mem_typedAlgebra`,
`seriesExp_mem_seriesIn`, `algebraExecution`, `seriesExp_algebraExecution` and
`constantCoeff_algebraExecution` (`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`);
and `coefficientwise_algebraExpectation_comp_eq_of`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectionLaw.lean`). No core declaration is used.
-/

namespace Contraction

namespace LinearContractionSystem

open PowerSeries

variable {k : Type*} [Field k] [CharZero k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [Infinite Pos] [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- **Theorem 5.24 on the series, with two requirement sets** (Paper II at main 83b00627,
ALG-063): under (C1)–(C4), for series `S` and `T` of `zΛ_L[[z]]`, `T` with no position on `A`, and
requirement sets `R₁` and `R₂` with (a) `R₁ ∩ 𝕋_A ∩ L ⊆ R₂` and `R₂ ∩ 𝕋_{A∖B} ∩ L ⊆ R₁` and (b) `L`
in the covering regime for `A ∩ B` and `R₁`,
`log E_{B,R₂}[e^{log E_{A,R₁}[e^S] + T}] = log E_{A ∪ B,R₂}[e^{S + T}]`. -/
theorem algebraExecution_algebraExecution_add_of_twoRequirements (h1 : K.TypesKept)
    (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) {L R₁ R₂ : Set Ty} {A B : Set Sym}
    (ha : R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁)
    (hb : K.Covering L (A ∩ B) R₁) {S T : PowerSeries K.ClassAlgebra}
    (hS0 : constantCoeff S = 0) (hS : S ∈ seriesIn (K.typedAlgebra L))
    (hT0 : constantCoeff T = 0) (hTL : T ∈ seriesIn (K.typedAlgebra L))
    (hT : T ∈ seriesIn (K.noPositionAlgebra A)) :
    K.algebraExecution R₂ B (K.algebraExecution R₁ A S + T) =
      K.algebraExecution R₂ (A ∪ B) (S + T) := by
  have hST0 : constantCoeff (S + T) = 0 := by rw [map_add, hS0, hT0, add_zero]
  have hA0 := K.constantCoeff_algebraExecution h2 R₁ A hS0
  have hU0 : constantCoeff (K.algebraExecution R₁ A S + T) = 0 := by
    rw [map_add, hA0, hT0, add_zero]
  have hexpT : seriesExp T ∈ seriesIn (K.noPositionAlgebra A) := by
    rw [noPositionAlgebra_eq_typedAlgebra] at hT ⊢
    exact K.seriesExp_mem_seriesIn (K.one_mem_typedAlgebra _)
      (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy) hT0 hT
  have hexp : seriesExp (S + T) ∈ seriesIn (K.typedAlgebra L) :=
    K.seriesExp_mem_seriesIn (K.one_mem_typedAlgebra L)
      (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy) hST0 (Submodule.add_mem _ hS hTL)
  refine eq_of_seriesExp_eq (K.constantCoeff_algebraExecution h2 R₂ B hU0)
    (K.constantCoeff_algebraExecution h2 R₂ (A ∪ B) hST0) ?_
  rw [K.seriesExp_algebraExecution h2 R₂ B hU0, seriesExp_add hA0 hT0,
    K.seriesExp_algebraExecution h2 R₁ A hS0,
    ← K.coefficientwise_algebraExpectation_mul_of_noPositionOn h2 h3 _ hexpT,
    ← seriesExp_add hS0 hT0, K.coefficientwise_algebraExpectation_comp_eq_of h1 h2 h4 ha hb hexp,
    K.seriesExp_algebraExecution h2 R₂ (A ∪ B) hST0]

/-- **Staging with two requirement sets** (the case `T = 0`, Paper II at main 83b00627, ALG-063,
from Corollary 5.10, ALG-341): under (C1), (C2) and (C4), for `S ∈ zΛ_L[[z]]` and requirement sets
`R₁` and `R₂` with (a) and (b), `log E_{B,R₂}[e^{log E_{A,R₁}[e^S]}] = log E_{A ∪ B,R₂}[e^S]`. -/
theorem algebraExecution_algebraExecution_of_twoRequirements (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) {L R₁ R₂ : Set Ty} {A B : Set Sym}
    (ha : R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁)
    (hb : K.Covering L (A ∩ B) R₁) {S : PowerSeries K.ClassAlgebra}
    (hS0 : constantCoeff S = 0) (hS : S ∈ seriesIn (K.typedAlgebra L)) :
    K.algebraExecution R₂ B (K.algebraExecution R₁ A S) = K.algebraExecution R₂ (A ∪ B) S := by
  have hA0 := K.constantCoeff_algebraExecution h2 R₁ A hS0
  have hexp : seriesExp S ∈ seriesIn (K.typedAlgebra L) :=
    K.seriesExp_mem_seriesIn (K.one_mem_typedAlgebra L)
      (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy) hS0 hS
  refine eq_of_seriesExp_eq (K.constantCoeff_algebraExecution h2 R₂ B hA0)
    (K.constantCoeff_algebraExecution h2 R₂ (A ∪ B) hS0) ?_
  rw [K.seriesExp_algebraExecution h2 R₂ B hA0, K.seriesExp_algebraExecution h2 R₁ A hS0,
    K.coefficientwise_algebraExpectation_comp_eq_of h1 h2 h4 ha hb hexp,
    K.seriesExp_algebraExecution h2 R₂ (A ∪ B) hS0]

end LinearContractionSystem

end Contraction
