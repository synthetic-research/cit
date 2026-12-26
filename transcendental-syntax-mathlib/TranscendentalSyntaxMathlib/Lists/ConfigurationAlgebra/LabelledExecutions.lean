import TranscendentalSyntaxMathlib.ContractionSystems.Executions
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledContractionSystem

/-!
# Executions of programmes in stellar resolution

Paper II (Algebra) at main 556a49f3, Theorem 4.9 (ALG-033), *Correspondence*, Corollary 4.10
(ALG-034), *Presentation invariance*, and Theorem 5.24 (ALG-063), *Weighted staging*, with its two
cases after its proof, for programmes over `R_k` of stellar resolution, the linear contraction
system `labelledSystem k Symbol Pos` of labelled configurations of Proposition 3.17(1) (ALG-023).
Stellar resolution satisfies (C1)–(C4) and (U), so the theorems of
`TranscendentalSyntaxMathlib/ContractionSystems/Executions.lean` hold there; this is the first
step of Paper II's proof of Theorem 4.9. The interactions are those of the full subgroupoid
`GroupoidOver.Accepted` of the connected interactions on `B`, complete for `R ∩ 𝕋_B`, whose
contraction is not `0`; in stellar resolution a contraction is `0` when the equations of its pairs
have no solution (`labelledSystem_contract_eq_zero`).

The theorems are for groupoids over `R_k` of `labelledSystem`, whose positions lie in `Pos` and
whose series lie in `Λ(𝕂)[[z]]`. The paper's programmes lie over `Rcat`, with their series in
`zΛ[[z]]`; reading one as a groupoid over `R_k` of stellar resolution is Paper I's Lemma "Stellar
resolution is a contraction system", and reading the interactions of `GroupoidOver.Accepted` as
those of Definition 4.7 is Paper I's Lemma "The stellar reading". Neither is proved here: both
are proved in `LabelledProgrammes.lean` (`LabelledProgramme.toProgramme`,
`LabelledProgramme.series_eq_map`), `ProgrammeInteractions.lean`
(`LabelledProgramme.acceptedOn_iff`, `LabelledProgramme.famResidual_eq`) and
`ProgrammeExecutions.lean` (`LabelledProgramme.toAccepted`), which proves Theorem 4.9 for the
paper's programmes over `Rcat` (`LabelledProgramme.series_interactions`) from the theorems here.

* `labelledSystem_series_interactions`: **Theorem 4.9**, `μ(Int_{B,R}(X)) = log E_{B,R}[e^{μ(X)}]`
  for every requirement set `R`, and `labelledSystem_series_execution`, its square,
  `μ(X_B) = log E_{B,Req(X)}[e^{μ(X)}]`.
* `labelledSystem_series_execution_eq_of_series_eq`: **Corollary 4.10**, the first statement.
* `labelledSystem_execution_sum_execution`: **Theorem 5.24**, `μ((X_A + Y)_B) = μ((X + Y)_{A ∪ B})`
  under (P1) and (P2), and both sides have the requirement `Req(X) ∪ Req(Y)`.
* `labelledSystem_series_execution_execution`: staging, `μ((X_A)_B) = μ(X_{A ∪ B})`, with
  `μ(X_∅) = μ(X)`; `labelledSystem_series_execution_sum`: the module law,
  `μ((X + Y)_A) = μ(X_A + Y)` under (P1) and (P2).

The package declarations used are `labelledSystem`, `labelledSystem_typesKept`,
`labelledSystem_natural`, `labelledSystem_local`, `labelledSystem_staged` and
`labelledSystem_unitary`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledContractionSystem.lean`); `Label`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`);
`LinearContractionSystem`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `GroupoidOver.series`
and `GroupoidOver.FiniteInEachDegree`
(`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`); `algebraExecution`
(`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`);
`Programme` with `sum`, `requirement` and `Private`
(`TranscendentalSyntaxMathlib/ContractionSystems/WeightedStaging.lean`); and
`Programme.interactions`, `Programme.execution`, `Programme.series_interactions`,
`Programme.series_execution_eq_of_series_eq`,
`Programme.series_execution_sum_execution`, `Programme.requirement_execution_sum_execution`,
`Programme.series_execution_execution`, `Programme.series_execution_empty` and
`Programme.series_execution_sum`
(`TranscendentalSyntaxMathlib/ContractionSystems/Executions.lean`). No core declaration is used.
-/

namespace Contraction

open TranscendentalSyntax CategoryTheory

universe u v u' v' u'' v''

variable {k : Type*} [Field k] [CharZero k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  [Infinite Pos] {I : Type u'} [Groupoid.{v'} I] {J : Type u''} [Groupoid.{v''} J]

/-- **Theorem 4.9** (Paper II at main 556a49f3, ALG-033), *Correspondence*, in stellar resolution:
for a programme `X` over `R_k` with finite hom-sets, finite in each degree, a set of symbols `B`
and every requirement set `R`, `μ(Int_{B,R}(X)) = log E_{B,R}[e^{μ(X)}]`. -/
theorem labelledSystem_series_interactions (X : (labelledSystem k Symbol Pos).Programme I)
    [∀ x x' : I, Finite (x ⟶ x')] (hX : X.toGroupoidOver.FiniteInEachDegree) (B : Set Symbol)
    (R : Set (Label Symbol)) :
    (X.interactions labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary B
        R).toGroupoidOver.series =
      (labelledSystem k Symbol Pos).algebraExecution R B X.toGroupoidOver.series :=
  LinearContractionSystem.Programme.series_interactions labelledSystem_typesKept
    labelledSystem_natural labelledSystem_local labelledSystem_staged labelledSystem_unitary hX B R

/-- **The square of Theorem 4.9** (Paper II at main 556a49f3, ALG-033) in stellar resolution: the
series of the execution is the execution of the series, `μ(X_B) = log E_{B,Req(X)}[e^{μ(X)}]`. -/
theorem labelledSystem_series_execution (X : (labelledSystem k Symbol Pos).Programme I)
    [∀ x x' : I, Finite (x ⟶ x')] (hX : X.toGroupoidOver.FiniteInEachDegree) (B : Set Symbol) :
    (X.execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
        B).toGroupoidOver.series =
      (labelledSystem k Symbol Pos).algebraExecution X.requirement B X.toGroupoidOver.series :=
  labelledSystem_series_interactions X hX B X.requirement

/-- **Corollary 4.10** (Paper II at main 556a49f3, ALG-034), *Presentation invariance*, in stellar
resolution: two programmes with finite hom-sets, finite in each degree, with the same series and
the same requirement, have executions with the same series on every set of symbols. -/
theorem labelledSystem_series_execution_eq_of_series_eq
    {X : (labelledSystem k Symbol Pos).Programme I} {Y : (labelledSystem k Symbol Pos).Programme J}
    [∀ x x' : I, Finite (x ⟶ x')] [∀ y y' : J, Finite (y ⟶ y')]
    (hX : X.toGroupoidOver.FiniteInEachDegree) (hY : Y.toGroupoidOver.FiniteInEachDegree)
    (hs : X.toGroupoidOver.series = Y.toGroupoidOver.series)
    (hr : X.requirement = Y.requirement) (B : Set Symbol) :
    (X.execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
        B).toGroupoidOver.series =
      (Y.execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
        B).toGroupoidOver.series :=
  LinearContractionSystem.Programme.series_execution_eq_of_series_eq labelledSystem_typesKept
    labelledSystem_natural labelledSystem_local labelledSystem_staged labelledSystem_unitary hX hY
    hs hr B

/-- **Theorem 5.24** (Paper II at main 556a49f3, ALG-063), *Weighted staging*, in stellar
resolution: for programmes `X` and `Y` with finite hom-sets, finite in each degree, and `Y` with
(P1) and (P2) relative to `X` and `A`, `μ((X_A + Y)_B) = μ((X + Y)_{A ∪ B})`, and both sides have
the requirement `Req(X) ∪ Req(Y)`. -/
theorem labelledSystem_execution_sum_execution
    {X : (labelledSystem k Symbol Pos).Programme I} {Y : (labelledSystem k Symbol Pos).Programme J}
    [∀ x x' : I, Finite (x ⟶ x')] [∀ y y' : J, Finite (y ⟶ y')]
    (hX : X.toGroupoidOver.FiniteInEachDegree) (hY : Y.toGroupoidOver.FiniteInEachDegree)
    {A B : Set Symbol} (hP : Y.Private X A) :
    (((X.execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary A).sum
          Y).execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
          B).toGroupoidOver.series =
        ((X.sum Y).execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
          (A ∪ B)).toGroupoidOver.series ∧
      (((X.execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary A).sum
          Y).execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
          B).requirement = X.requirement ∪ Y.requirement ∧
      ((X.sum Y).execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
          (A ∪ B)).requirement = X.requirement ∪ Y.requirement :=
  ⟨LinearContractionSystem.Programme.series_execution_sum_execution labelledSystem_typesKept
      labelledSystem_natural labelledSystem_local labelledSystem_staged labelledSystem_unitary hX
      hY hP,
    LinearContractionSystem.Programme.requirement_execution_sum_execution labelledSystem_typesKept
      labelledSystem_natural labelledSystem_unitary X Y A B⟩

/-- **Staging for programmes** (Paper II at main 556a49f3, the case of Theorem 5.24, ALG-063, where
`Y` is the empty programme, after its proof) in stellar resolution: `μ((X_A)_B) = μ(X_{A ∪ B})`,
and `μ(X_∅) = μ(X)` (Corollary 5.17(1), ALG-056). -/
theorem labelledSystem_series_execution_execution (X : (labelledSystem k Symbol Pos).Programme I)
    [∀ x x' : I, Finite (x ⟶ x')] (hX : X.toGroupoidOver.FiniteInEachDegree) (A B : Set Symbol) :
    ((X.execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
        A).execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
        B).toGroupoidOver.series =
      (X.execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
        (A ∪ B)).toGroupoidOver.series ∧
    (X.execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
        ∅).toGroupoidOver.series = X.toGroupoidOver.series :=
  ⟨LinearContractionSystem.Programme.series_execution_execution labelledSystem_typesKept
      labelledSystem_natural labelledSystem_local labelledSystem_staged labelledSystem_unitary hX A
      B,
    LinearContractionSystem.Programme.series_execution_empty labelledSystem_typesKept
      labelledSystem_natural labelledSystem_local labelledSystem_staged labelledSystem_unitary hX⟩

/-- **The module law for programmes** (Paper II at main 556a49f3, the case of Theorem 5.24,
ALG-063, where `B = ∅`, after its proof) in stellar resolution: for `Y` with (P1) and (P2)
relative to `X` and `A`, `μ((X + Y)_A) = μ(X_A + Y)`. -/
theorem labelledSystem_series_execution_sum
    {X : (labelledSystem k Symbol Pos).Programme I} {Y : (labelledSystem k Symbol Pos).Programme J}
    [∀ x x' : I, Finite (x ⟶ x')] [∀ y y' : J, Finite (y ⟶ y')]
    (hX : X.toGroupoidOver.FiniteInEachDegree) (hY : Y.toGroupoidOver.FiniteInEachDegree)
    {A : Set Symbol} (hP : Y.Private X A) :
    ((X.sum Y).execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary
        A).toGroupoidOver.series =
      ((X.execution labelledSystem_typesKept labelledSystem_natural labelledSystem_unitary A).sum
        Y).toGroupoidOver.series :=
  LinearContractionSystem.Programme.series_execution_sum labelledSystem_typesKept
    labelledSystem_natural labelledSystem_local labelledSystem_staged labelledSystem_unitary hX hY
    hP

end Contraction
