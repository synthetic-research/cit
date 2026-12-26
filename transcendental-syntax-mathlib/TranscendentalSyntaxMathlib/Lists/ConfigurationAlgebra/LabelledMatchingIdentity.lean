import TranscendentalSyntaxMathlib.ContractionSystems.ContractionLaws
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ForgetLabelledPositions

/-!
# The matching identity in stellar resolution

Paper II (Algebra) at main 67ceca11, the stellar sentence of Proposition 3.14, *Matching identity*
(ALG-021): in stellar resolution, for every labelled configuration `K`,
`e^{D_B} K = ∑_M K/M` over the solvable matchings `M` of `K` on `B`, in the labelled configuration
algebra `Λ` of Definition 2.7 (ALG-008). The same identity in `Alg` is
`locExp_contraction_ofFamily` (`Lists/ConfigurationAlgebra/Operator.lean`).

* `labelledAlgEquiv_toClassAlgebra_contract`: in `Λ`, the contraction of a labelled configuration
  on positions along a set of pairs is the labelled configuration that it leaves when it is
  solvable, and `0` otherwise.
* `locExp_labelledContraction_single`: **the identity**, with `D_B` on `Λ` the operator of
  Definition 3.7 (ALG-015) of stellar resolution carried by `labelledAlgEquiv`
  (`labelledContraction`). A labelled configuration `K` is `C.forget` for a labelled configuration
  on positions `C` (`PlacedLabelledConfiguration.exists_forget_eq`), and the matchings, their
  pairs on `B` and their solvability are those of `C`, as in Definition 2.3 (ALG-004). The proof
  is the matching identity for `D_B` in every linear contraction system under (C1)
  (`locExp_classContraction_single`), with `val(C, N) = [C/N]` under (C4)
  (`averagedValue_of_staged`), for stellar resolution, which satisfies (C1)–(C4)
  (`labelledSystem_typesKept`, `labelledSystem_natural`, `labelledSystem_staged`); the
  exponential passes through `labelledAlgEquiv` (`locExp_conj`).

The package declarations used are `locallyNilpotent_classContraction` and `locExp_conj`
(`ContractionSystems/ContractionFlow.lean`, `ContractionSystems/FlowOperators.lean`);
`toClassAlgebra` and `toClassAlgebra_single` (`ContractionSystems/ClassAlgebra.lean`);
`matchings`, `mem_matchings` and `averagedValue_of_staged`
(`ContractionSystems/AveragedValues.lean`); `locExp_classContraction_single`
(`ContractionSystems/ContractionLaws.lean`); `optionSingle_none` and `optionSingle_some`
(`Lists/ConfigurationAlgebra/ListContractionSystem.lean`); `labelledSystem`,
`labelledSystem_contract`, `labelledSystem_typesKept`, `labelledSystem_natural` and
`labelledSystem_staged` (`Lists/ConfigurationAlgebra/LabelledContractionSystem.lean`); and
`labelledAlgEquiv`, `labelledAlgEquiv_single` and `labelledContraction`
(`Lists/ConfigurationAlgebra/ForgetLabelledPositions.lean`). No core declaration is used.
-/

namespace Contraction

open TranscendentalSyntax Finset

universe u v

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos] [Infinite Pos]

/-- In `Λ`, the contraction of a labelled configuration on positions along a set of pairs is the
labelled configuration that it leaves, when it is solvable, and `0` otherwise. -/
theorem labelledAlgEquiv_toClassAlgebra_contract (C : PlacedLabelledConfiguration Symbol Pos)
    (N : Finset (Sym2 Pos)) :
    labelledAlgEquiv k Symbol Pos ((labelledSystem k Symbol Pos).toClassAlgebra
        ((labelledSystem k Symbol Pos).contract C N)) =
      (C.contract N).elim 0 fun D => MonoidAlgebra.single D.forget 1 := by
  rw [labelledSystem_contract]
  cases C.contract N with
  | none => rw [optionSingle_none, map_zero, map_zero, Option.elim_none]
  | some D =>
    rw [optionSingle_some, LinearContractionSystem.toClassAlgebra_single, labelledAlgEquiv_single,
      Option.elim_some]

open Classical in
/-- **Proposition 3.14 in stellar resolution** (Paper II (Algebra) at main 67ceca11, ALG-021): for
every labelled configuration `K = C.forget`, `e^{D_B} K = ∑_M K/M` in `Λ`, over the solvable
matchings `M` of `K` on `B`, each leaving the labelled configuration `K/M`. -/
theorem locExp_labelledContraction_single [CharZero k] (B : Set Symbol)
    (C : PlacedLabelledConfiguration Symbol Pos) :
    locExp (labelledContraction k Symbol Pos B) (MonoidAlgebra.single C.forget 1) =
      ∑ M ∈ (labelledSystem k Symbol Pos).matchings C with
        (∀ P ∈ M, (labelledSystem k Symbol Pos).EdgeOn B ((labelledSystem k Symbol Pos).edge C P))
          ∧ (C.contract M).isSome,
        (C.contract M).elim 0 fun D => MonoidAlgebra.single D.forget 1 := by
  have hsymm : (labelledAlgEquiv k Symbol Pos).toLinearEquiv.symm
      (MonoidAlgebra.single C.forget 1) =
        (labelledSystem k Symbol Pos).toClassAlgebra (Finsupp.single C 1) := by
    rw [LinearEquiv.symm_apply_eq, AlgEquiv.toLinearEquiv_apply,
      LinearContractionSystem.toClassAlgebra_single, labelledAlgEquiv_single]
  rw [labelledContraction,
    locExp_conj ((labelledSystem k Symbol Pos).locallyNilpotent_classContraction
      labelledSystem_natural B)]
  simp only [LinearEquiv.conj_apply_apply, AlgEquiv.toLinearEquiv_apply]
  rw [hsymm, (labelledSystem k Symbol Pos).locExp_classContraction_single labelledSystem_typesKept
      labelledSystem_natural B C, map_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun M hM => ?_
  by_cases hp : ∀ P ∈ M,
      (labelledSystem k Symbol Pos).EdgeOn B ((labelledSystem k Symbol Pos).edge C P)
  · rw [ite_eq_left hp, (labelledSystem k Symbol Pos).averagedValue_of_staged
      labelledSystem_typesKept labelledSystem_staged
      ((labelledSystem k Symbol Pos).mem_matchings.1 hM), labelledAlgEquiv_toClassAlgebra_contract]
    cases C.contract M with
    | none => simp
    | some D => exact (ite_eq_left ⟨hp, rfl⟩).symm
  · rw [ite_eq_right hp, ite_eq_right fun h => hp h.1]

end Contraction
