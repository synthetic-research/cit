import TranscendentalSyntaxMathlib.ContractionSystems.StagingCounts
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledContractionSystem

/-!
# Staging counts free links in stellar resolution

Paper II (Algebra) at main 83b00627, the closing sentence of Proposition 5.11, *Matching identity
with multiplicities* (ALG-050), and Corollary 5.12, *Staging counts free links* (ALG-051), for
stellar resolution, the linear contraction system `labelledSystem k Symbol Pos` of labelled
configurations of Proposition 3.17(1) (ALG-023).

* `labelledSystem_contract_eq_zero`: the closing sentence of Proposition 5.11, `C/M` is `0` unless
  `M` is solvable: when the equations of the pairs of `M` on a labelled list representing the
  values of `C` have no solution, the contraction of `C` along `M` is `0`.
* `labelledSystem_seriesLog_coefficientwise_algebraMultiplicityExpectation`: Corollary 5.12 for a
  groupoid over `R_k` of stellar resolution, over a field of characteristic `0`, with infinitely
  many positions: `log E_{m,R}[e^{μ(X)}]` is the series of the connected interactions on `|m|`
  complete for `R`, each with the weight `c_m(Γ) w(Γ)`; the stages,
  `labelledSystem_foldl_algebraExecution_series`.
* `labelledSystem_algebraMultiplicityExecution_comp`: Corollary 5.8(1) in stellar resolution,
  `((S, R)_m)_{m'} = (S, R)_{m + m'}` for an algebraic programme `(S, R)`, whose executions keep
  `R`.

The package declarations used are `labelledSystem`, `labelledSystem_contract`,
`labelledSystem_typesKept`, `labelledSystem_natural`, `labelledSystem_local` and
`labelledSystem_staged`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledContractionSystem.lean`);
`optionSingle`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ListContractionSystem.lean`);
`PlacedLabelledConfiguration`, its `values` and `contract`, and
`PlacedLabelledConfiguration.contract_of_values_eq_none`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`);
`PlacedList` and `PlacedConfiguration.mk`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`);
`PlacedList.equations`, `PlacedConfiguration.contract_mk` and
`PlacedList.contractRep_of_not_solvable`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedContraction.lean`); `GroupoidOver`
with `series` and `FiniteInEachDegree`
(`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`); `connectedValued`
(`TranscendentalSyntaxMathlib/ContractionSystems/Interactions.lean`);
`algebraMultiplicityExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`); `algebraExecution`
(`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`); and `multiplicitySelection`,
`algebraMultiplicityExecution`, `algebraMultiplicityExecution_comp`,
`GroupoidOver.seriesLog_coefficientwise_algebraMultiplicityExpectation` and
`GroupoidOver.foldl_algebraExecution_series`
(`TranscendentalSyntaxMathlib/ContractionSystems/StagingCounts.lean`). The core declaration used is
`FiniteUnification.Solves`.
-/

namespace Contraction

open TranscendentalSyntax CategoryTheory PowerSeries MultiplicityOperators

universe u v u' v'

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]

/-- **Proposition 5.11, the closing sentence** (Paper II at main 83b00627, ALG-050): in stellar
resolution `C/M` is `0` unless `M` is solvable, that is, when the equations of the pairs of `M`
on a labelled list representing the values of `C` have no solution. -/
theorem labelledSystem_contract_eq_zero {C : PlacedLabelledConfiguration Symbol Pos}
    {M : Finset (Sym2 Pos)} {L : PlacedList Symbol Pos} (hL : C.values = PlacedConfiguration.mk L)
    (hM : ¬ ∃ ρ, FiniteUnification.Solves (L.equations M) ρ) :
    (labelledSystem k Symbol Pos).contract C M = 0 := by
  rw [labelledSystem_contract, PlacedLabelledConfiguration.contract_of_values_eq_none
    (by rw [hL, PlacedConfiguration.contract_mk, PlacedList.contractRep_of_not_solvable hM])]
  rfl

variable [CharZero k] [Infinite Pos] {Y : Type u'} [Groupoid.{v'} Y]
  (X : (labelledSystem k Symbol Pos).GroupoidOver Y)

/-- **Corollary 5.12** (Paper II at main 83b00627, ALG-051), *Staging counts free links*, in stellar
resolution, for a groupoid `X` over `R_k` with finite hom-sets, degrees at least `1` and finitely
many classes in each degree: `log E_{m,R}[e^{μ(X)}] = ∑_{[Γ]} c_m(Γ) w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ)`,
summed over the classes of the connected interactions on `|m|` complete for `R`. -/
theorem labelledSystem_seriesLog_coefficientwise_algebraMultiplicityExpectation
    (R : Set (Label Symbol)) (m : Symbol → ℕ) [∀ y y' : Y, Finite (y ⟶ y')]
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    seriesLog (coefficientwise ((labelledSystem k Symbol Pos).algebraMultiplicityExpectation R m)
        (seriesExp X.series)) =
      (X.connectedValued labelledSystem_typesKept labelledSystem_natural
        ((labelledSystem k Symbol Pos).multiplicitySelection R m)).algebraSeries :=
  X.seriesLog_coefficientwise_algebraMultiplicityExpectation labelledSystem_typesKept
    labelledSystem_natural labelledSystem_local R m hn hX

/-- **Corollary 5.12, in particular** (Paper II at main 83b00627, ALG-051), in stellar resolution:
executing `μ(X)` relative to `R` in stages on `A₁, …, Aₙ` is the case `m = 1_{A₁} + ⋯ + 1_{Aₙ}`. -/
theorem labelledSystem_foldl_algebraExecution_series (R : Set (Label Symbol))
    (As : List (Set Symbol)) [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) :
    As.foldl (fun T B => (labelledSystem k Symbol Pos).algebraExecution R B T) X.series =
      (X.connectedValued labelledSystem_typesKept labelledSystem_natural
        ((labelledSystem k Symbol Pos).multiplicitySelection R
          (As.map indicator).sum)).algebraSeries :=
  X.foldl_algebraExecution_series labelledSystem_typesKept labelledSystem_natural
    labelledSystem_local labelledSystem_staged R As hn hX

/-- **Corollary 5.8(1)** (Paper II at main 83b00627, ALG-048), *Execution is an action of
multiplicities*, in stellar resolution: for the algebraic programme `(S, R)`,
`((S, R)_m)_{m'} = (S, R)_{m + m'}`. The execution `(S, R)_m = (S_m, R)` keeps the requirement
set, so this is `(S_m)_{m'} = S_{m + m'}` relative to `R`. -/
theorem labelledSystem_algebraMultiplicityExecution_comp (R : Set (Label Symbol))
    (m m' : Symbol → ℕ) {S : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra}
    (hS : constantCoeff S = 0) :
    (labelledSystem k Symbol Pos).algebraMultiplicityExecution R m'
        ((labelledSystem k Symbol Pos).algebraMultiplicityExecution R m S) =
      (labelledSystem k Symbol Pos).algebraMultiplicityExecution R (m + m') S :=
  (labelledSystem k Symbol Pos).algebraMultiplicityExecution_comp labelledSystem_typesKept
    labelledSystem_natural labelledSystem_staged R m m' hS

end Contraction
