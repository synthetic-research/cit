import TranscendentalSyntaxMathlib.ContractionSystems.MultiplicityInteractions
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ProgrammeExecutions

/-!
# Staging counts free links, for programmes over the groupoid of labelled lists

Paper II (Algebra) at main 67ceca11, Corollary 5.12 (ALG-051), *Staging counts free links*, in
stellar resolution, for the paper's programmes: groupoids over `Rcat` with weights in `k`, any
groups and a requirement (`LabelledProgramme`, Definition 4.6, `LabelledProgrammes.lean`), with
finite hom-sets, positions in an infinite type `Pos`, and `k` of characteristic `0`.

* `labelledMultiplicityExpectation`: `E_{m,R}` on `Λ` (Definition 5.4(4), ALG-045), the expectation
  of stellar resolution carried to `Λ` by `labelledAlgEquiv`, as `D_B` and `cp_{B,R}` are;
  `labelledMultiplicityExpectation_labelledAlgEquiv` and
  `map_coefficientwise_algebraMultiplicityExpectation`: read over `R_k`, it is that of stellar
  resolution, and so applied coefficientwise; `labelledMultiplicityExecution`: `log E_{m,R}[e^S]`
  for a series `S` over `Λ`; `map_algebraMultiplicityExecution` and `map_foldl_algebraExecution`:
  read over `R_k`, it and the executions in stages are those of stellar resolution, carried to `Λ`.
* `multiplicityInteractionGroupoidOver`: `Int_{|m|,R}(X)` over `Rcat` by the residual functor,
  with the weights `c_m(Γ) w(Γ)`, where `c_m(Γ)` is the product of `m_f` over the free links of
  `Γ`, and the degrees `n(Γ)`; `finiteInEachDegree_multiplicityInteractionGroupoidOver`: it has
  finitely many classes in each degree when `X` has.
* `labelledSeries_multiplicityInteractionGroupoidOver`: **Corollary 5.12**,
  `log E_{m,R}[e^{μ(X)}] = ∑_{[Γ]} c_m(Γ) w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)`, summed over the classes of
  `Int_{|m|,R}(X)`; `foldl_labelledExecution_series`: the stages on `A₁, …, Aₙ` are the case
  `m = 1_{A₁} + ⋯ + 1_{Aₙ}`; `famLinkFactor_interactionGroupoid_indicator_add`: with two stages,
  on `A` and then on `B`, `c_m(Γ) = 2^{k(Γ)}`, where `k(Γ)` is the number of free links of `Γ` on
  `A ∩ B`.

The proof reads the programme over `R_k` of stellar resolution (`LabelledProgramme.toProgramme`),
where `Int_{|m|,R}(X)` is `GroupoidOver.Accepted (Function.support m) R` by Paper I's Lemma 4.12,
*The stellar reading* (`LabelledProgramme.toAccepted`), and applies Corollary 5.12 over the
execution (`GroupoidOver.series_multiplicityInteractionGroupoid`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`Label` (`PlacedLabelledConfiguration.lean`); `LabelledConfigurationAlgebra`
(`LabelledConfiguration.lean`); `labelledSystem` with `labelledSystem_typesKept`,
`labelledSystem_natural`, `labelledSystem_local`, `labelledSystem_staged` and
`labelledSystem_unitary` (`LabelledContractionSystem.lean`); `labelledAlgEquiv`
(`ForgetLabelledPositions.lean`); `LabelledLists` (`LabelledLists.lean`); `labelledExecution`,
`map_algebraExecution`, `GroupoidOver.labelledValued`, `GroupoidOver.labelledSeries`,
`GroupoidOver.labelledSeries_eq_map`, `GroupoidOver.overConfigurations`, and `LabelledProgramme`
with `toGroupoidOver`, `toProgramme`, `series`, `series_eq_map` and `FiniteInEachDegree`
(`LabelledProgrammes.lean`); `famResidual_eq` (`ProgrammeInteractions.lean`); and
`LabelledProgramme.InteractionGroupoid`, `toAccepted`, `toAcceptedFullyFaithful`,
`essSurj_toAccepted`, `residualFunctor`, `solvable_of_mem` and `finiteInEachDegree_interactions`
(`ProgrammeExecutions.lean`). From `TranscendentalSyntaxMathlib/ContractionSystems/`:
`ClassAlgebra` (`ClassAlgebra.lean`); `Configurations`, `GroupoidOver.toValued` and
`GroupoidOver.series_eq_of_fullyFaithful` (`ConfigurationGroupoid.lean`); `Programme` with
`one_le_degree` (`WeightedStaging.lean`); `EdgeOn` (`SelectedContractions.lean`);
`GroupoidOver.posMap` and `famTyp`
(`PlacedFamilies.lean`); `algebraMultiplicityExpectation` (`ClassSeries.lean`); `algebraExecution`
and `constantCoeff_algebraExecution` (`SeriesLaws.lean`); `coefficientwise`,
`coeff_coefficientwise`, `constantCoeff_coefficientwise` and `MultiplicityOperators.indicator`
(`MultiplicityOperators.lean`); `algebraMultiplicityExpectation_apply_one`,
`algebraMultiplicityExecution`, `foldl_algebraExecution`, `GroupoidOver.famLinkFactor` and
`GroupoidOver.constantCoeff_series` (`StagingCounts.lean`); and
`GroupoidOver.famLinkFactor_image`, `multiplicityInteractionGroupoid`,
`series_multiplicityInteractionGroupoid` and `famLinkFactor_accepted_indicator_add`
(`MultiplicityInteractions.lean`). From `TranscendentalSyntaxMathlib/Algebra/`: `seriesExp`,
`seriesLog`, `constantCoeff_seriesExp`, `map_seriesExp` and `map_seriesLog` (`PowerSeries.lean`);
`GroupoidOver` (`GroupoidsOver.lean`); `ValuedGroupoid.FiniteInEachDegree` (`GroupoidSeries.lean`);
`ValuedGroupoid.indexedFamilies` (`IndexedFamilies.lean`);
`IndexedFamily.MarkedPairs` and `IndexedFamily.PairProperty.val_eq_map_of_hom`
(`FamilyComponents.lean`); and `IsFree` (`Selections.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory PowerSeries MultiplicityOperators

universe u v u' v'

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos] [Infinite Pos]

/-! ## Multiplicities over `Λ` -/

section Execution

variable (k Symbol Pos) in
/-- **`E_{m,R}` on `Λ`** (Paper II at main 67ceca11, Definition 5.4(4), ALG-045): the expectation
`E_{m,R} = E_{(m,|m|),R}` of stellar resolution, carried to `Λ` by `labelledAlgEquiv`. -/
noncomputable def labelledMultiplicityExpectation (R : Set (Label Symbol)) (m : Symbol → ℕ) :
    Module.End k (LabelledConfigurationAlgebra k Symbol) :=
  (labelledAlgEquiv k Symbol Pos).toLinearEquiv.conj
    ((labelledSystem k Symbol Pos).algebraMultiplicityExpectation R m)

/-- `E_{m,R}` on `Λ` is the expectation of stellar resolution, carried to `Λ`. -/
theorem labelledMultiplicityExpectation_labelledAlgEquiv (R : Set (Label Symbol))
    (m : Symbol → ℕ) (y : (labelledSystem k Symbol Pos).ClassAlgebra) :
    labelledMultiplicityExpectation k Symbol Pos R m (labelledAlgEquiv k Symbol Pos y) =
      labelledAlgEquiv k Symbol Pos
        ((labelledSystem k Symbol Pos).algebraMultiplicityExpectation R m y) := by
  simp [labelledMultiplicityExpectation, LinearEquiv.conj_apply]

/-- Applied coefficientwise, `E_{m,R}` on `Λ` is the expectation of stellar resolution, carried
to `Λ`. -/
theorem map_coefficientwise_algebraMultiplicityExpectation (R : Set (Label Symbol))
    (m : Symbol → ℕ) (F : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra) :
    PowerSeries.map (labelledAlgEquiv k Symbol Pos : _ →+* LabelledConfigurationAlgebra k Symbol)
        (coefficientwise ((labelledSystem k Symbol Pos).algebraMultiplicityExpectation R m) F) =
      coefficientwise (labelledMultiplicityExpectation k Symbol Pos R m)
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
          _ →+* LabelledConfigurationAlgebra k Symbol) F) := by
  refine PowerSeries.ext fun n => ?_
  simp only [PowerSeries.coeff_map, coeff_coefficientwise, RingHom.coe_coe]
  exact (labelledMultiplicityExpectation_labelledAlgEquiv R m _).symm

variable [CharZero k]

variable (k Symbol Pos) in
/-- **The execution** `S_m = log E_{m,R}[e^S]` of a series over `Λ` relative to `R` (Paper II at
main 67ceca11, Definition 5.4(4), ALG-045), with `E_{m,R}` applied coefficientwise. -/
noncomputable def labelledMultiplicityExecution (R : Set (Label Symbol)) (m : Symbol → ℕ)
    (S : PowerSeries (LabelledConfigurationAlgebra k Symbol)) :
    PowerSeries (LabelledConfigurationAlgebra k Symbol) :=
  seriesLog (coefficientwise (labelledMultiplicityExpectation k Symbol Pos R m) (seriesExp S))

/-- The execution over `Λ` with a multiplicity is that of stellar resolution, carried to `Λ`, for
series without constant term. -/
theorem map_algebraMultiplicityExecution (R : Set (Label Symbol)) (m : Symbol → ℕ)
    {S : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra} (hS : constantCoeff S = 0) :
    PowerSeries.map (labelledAlgEquiv k Symbol Pos : _ →+* LabelledConfigurationAlgebra k Symbol)
        ((labelledSystem k Symbol Pos).algebraMultiplicityExecution R m S) =
      labelledMultiplicityExecution k Symbol Pos R m
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
          _ →+* LabelledConfigurationAlgebra k Symbol) S) := by
  have h1 : constantCoeff (coefficientwise
      ((labelledSystem k Symbol Pos).algebraMultiplicityExpectation R m) (seriesExp S)) = 1 := by
    rw [constantCoeff_coefficientwise, constantCoeff_seriesExp hS,
      (labelledSystem k Symbol Pos).algebraMultiplicityExpectation_apply_one
        labelledSystem_natural R m]
  rw [LinearContractionSystem.algebraMultiplicityExecution, map_seriesLog _ h1,
    map_coefficientwise_algebraMultiplicityExpectation, map_seriesExp _ hS]
  rfl

/-- Executing in stages over `Λ` is executing in stages in stellar resolution, carried to `Λ`, for
series without constant term. -/
theorem map_foldl_algebraExecution (R : Set (Label Symbol)) (As : List (Set Symbol))
    {S : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra} (hS : constantCoeff S = 0) :
    PowerSeries.map (labelledAlgEquiv k Symbol Pos : _ →+* LabelledConfigurationAlgebra k Symbol)
        (As.foldl (fun T B => (labelledSystem k Symbol Pos).algebraExecution R B T) S) =
      As.foldl (fun T B => labelledExecution k Symbol Pos R B T)
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
          _ →+* LabelledConfigurationAlgebra k Symbol) S) := by
  induction As generalizing S with
  | nil => rfl
  | cons B As ih =>
    simp only [List.foldl_cons]
    rw [← map_algebraExecution R B hS]
    exact ih ((labelledSystem k Symbol Pos).constantCoeff_algebraExecution labelledSystem_natural
      R B hS)

end Execution

/-! ## Corollary 5.12 -/

namespace LabelledProgramme

variable {I : Type u'} [Groupoid.{v'} I] (X : LabelledProgramme k Symbol Pos I)
  (R : Set (Label Symbol)) (m : Symbol → ℕ)

/-- **`Int_{|m|,R}(X)` with the weights of the stages**: the interaction groupoid `Int_{|m|,R}(X)`
(Definition 4.7(5)), over `Rcat` by the residual functor, with the weight `c_m(Γ) w(Γ)`, where
`c_m(Γ)` is the product of `m_f` over the free links of `Γ`, and the degree `n(Γ)`. -/
noncomputable def multiplicityInteractionGroupoidOver :
    GroupoidOver (LabelledLists Symbol Pos) k (X.InteractionGroupoid (Function.support m) R) where
  proj := X.residualFunctor (Function.support m) R
  weight e := (X.toProgramme.toGroupoidOver.famLinkFactor R m e.obj e.val.1.pairs : k) *
    ∏ v, X.toGroupoidOver.weight (e.obj.member v)
  degree e := ∑ v, X.toGroupoidOver.degree (e.obj.member v)
  weight_eq_of_hom {e e'} g := by
    have hN : e'.val.1.pairs =
        e.val.1.pairs.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap g.hom)) :=
      congrArg IndexedFamily.MarkedPairs.pairs (IndexedFamily.PairProperty.val_eq_map_of_hom g)
    have h : X.toProgramme.toGroupoidOver.famLinkFactor R m e'.obj e'.val.1.pairs =
        X.toProgramme.toGroupoidOver.famLinkFactor R m e.obj e.val.1.pairs := by
      rw [hN, LinearContractionSystem.GroupoidOver.famLinkFactor_image]
    exact congrArg₂ (fun (c : ℕ) (w : k) => (c : k) * w) h
      (X.toProgramme.toGroupoidOver.toValued.indexedFamilies.weight_eq_of_hom g.hom)
  degree_eq_of_hom g :=
    X.toProgramme.toGroupoidOver.toValued.indexedFamilies.degree_eq_of_hom g.hom

/-- `Int_{|m|,R}(X)` with the weights of the stages has finitely many classes in each degree when
`X` has: its classes and degrees are those of the programme `Int_{|m|,R}(X)`
(`finiteInEachDegree_interactions`). -/
theorem finiteInEachDegree_multiplicityInteractionGroupoidOver (hX : X.FiniteInEachDegree) :
    (X.multiplicityInteractionGroupoidOver R m).labelledValued.FiniteInEachDegree :=
  X.finiteInEachDegree_interactions (Function.support m) R hX

variable [CharZero k]

/-- **Corollary 5.12** (ALG-051), *Staging counts free links*, in stellar resolution: for a
programme `X` with finite hom-sets, finite in each degree, a requirement set `R` and a multiplicity
`m`, `log E_{m,R}[e^{μ(X)}] = ∑_{[Γ]} c_m(Γ) w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)`, summed over the classes
of `Int_{|m|,R}(X)`. -/
theorem labelledSeries_multiplicityInteractionGroupoidOver [∀ x x' : I, Finite (x ⟶ x')]
    (hX : X.FiniteInEachDegree) :
    (X.multiplicityInteractionGroupoidOver R m).labelledSeries =
      labelledMultiplicityExecution k Symbol Pos R m X.series := by
  rw [(X.multiplicityInteractionGroupoidOver R m).labelledSeries_eq_map, X.series_eq_map,
    ← map_algebraMultiplicityExecution R m
      (LinearContractionSystem.GroupoidOver.constantCoeff_series _ X.toProgramme.one_le_degree)]
  congr 1
  rw [← X.toProgramme.toGroupoidOver.series_multiplicityInteractionGroupoid R m
    labelledSystem_typesKept labelledSystem_natural labelledSystem_local labelledSystem_staged
    labelledSystem_unitary X.toProgramme.one_le_degree hX]
  exact (LinearContractionSystem.GroupoidOver.series_eq_of_fullyFaithful
    (X := (X.multiplicityInteractionGroupoidOver R m).overConfigurations)
    (X' := X.toProgramme.toGroupoidOver.multiplicityInteractionGroupoid R m labelledSystem_natural
      labelledSystem_unitary)
    (X.toAccepted (Function.support m) R) (X.toAcceptedFullyFaithful (Function.support m) R)
    (fun _ => rfl) (fun _ => rfl)
    fun e => ⟨eqToHom (congrArg (fun C => (⟨C⟩ : (labelledSystem k Symbol Pos).Configurations))
      (famResidual_eq (X.solvable_of_mem e)).symm)⟩).symm

/-- **Corollary 5.12, in particular** (ALG-051), in stellar resolution: executing `μ(X)` relative to
`R` in stages on `A₁, …, Aₙ` is the case `m = 1_{A₁} + ⋯ + 1_{Aₙ}`, summed over the classes of
`Int_{|m|,R}(X)`. -/
theorem foldl_labelledExecution_series [∀ x x' : I, Finite (x ⟶ x')]
    (hX : X.FiniteInEachDegree) (As : List (Set Symbol)) :
    As.foldl (fun T B => labelledExecution k Symbol Pos R B T) X.series =
      (X.multiplicityInteractionGroupoidOver R (As.map indicator).sum).labelledSeries := by
  have hS := LinearContractionSystem.GroupoidOver.constantCoeff_series _ X.toProgramme.one_le_degree
  rw [X.labelledSeries_multiplicityInteractionGroupoidOver R _ hX, X.series_eq_map,
    ← map_foldl_algebraExecution R As hS, ← map_algebraMultiplicityExecution R _ hS,
    (labelledSystem k Symbol Pos).foldl_algebraExecution labelledSystem_typesKept
      labelledSystem_natural labelledSystem_staged R As hS]

omit [CharZero k] in
open Classical in
/-- **Corollary 5.12, two stages** (ALG-051), in stellar resolution: with two stages, on `A` and
then on `B`, an interaction `Γ` of `Int_{A ∪ B,R}(X)` has `c_m(Γ) = 2^{k(Γ)}`, where `k(Γ)` is the
number of its free links on `A ∩ B`. -/
theorem famLinkFactor_interactionGroupoid_indicator_add (A B : Set Symbol)
    (e : X.InteractionGroupoid (Function.support (indicator A + indicator B)) R) :
    X.toProgramme.toGroupoidOver.famLinkFactor R (indicator A + indicator B) e.obj e.val.1.pairs =
      2 ^ (e.val.1.pairs.filter fun P =>
        IsFree R (P.map (X.toProgramme.toGroupoidOver.famTyp e.obj)) ∧
          (labelledSystem k Symbol Pos).EdgeOn (A ∩ B)
            (P.map (X.toProgramme.toGroupoidOver.famTyp e.obj))).card :=
  X.toProgramme.toGroupoidOver.famLinkFactor_accepted_indicator_add R A B
    ((X.toAccepted _ R).obj e)

end LabelledProgramme

end Contraction
