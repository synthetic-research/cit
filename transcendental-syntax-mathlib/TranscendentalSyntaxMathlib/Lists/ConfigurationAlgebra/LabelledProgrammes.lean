import TranscendentalSyntaxMathlib.ContractionSystems.WeightedStaging
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ForgetLabelledPositions
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledLists

/-!
# Programmes over the groupoid of labelled lists

Paper II (Algebra) at main 67ceca11, Definition 4.6, *Programmes* (ALG-030), over the groupoid
`Rcat` of labelled lists (`LabelledLists.lean`), with their series in `Λ[[z]]`; and the execution
`log E_{B,R}[e^S]` of a series over `Λ` (Definition 4.1, ALG-027), with `E_{B,R} = cp_{B,R} e^{D_B}`
on `Λ`.

* `labelledExpectation`: `E_{B,R} = cp_{B,R} e^{D_B}` on `Λ`, with the operators `D_B` and
  `cp_{B,R}` of Proposition 3.17(1) (ALG-023) on `Λ`; it is the expectation of stellar resolution
  as a linear contraction system, carried to `Λ` by `labelledAlgEquiv`
  (`labelledExpectation_labelledAlgEquiv`).
* `labelledExecution`: `log E_{B,R}[e^S]` for a series `S` over `Λ`, the execution of stellar
  resolution carried to `Λ` (`map_algebraExecution`).
* `GroupoidOver.listLabels`: the labels `labels(X)` of a groupoid over `Rcat`, those of its lists,
  each up to renaming; `GroupoidOver.labelledValued` and `GroupoidOver.labelledSeries`: its
  series `μ(X) = ∑_{[x]} w(x)/|Aut x| z^{n(x)} p(x)` in `Λ[[z]]`, with `p(x)` read as its labelled
  configuration.
* `GroupoidOver.overConfigurations`: the same groupoid over `R_k` of stellar resolution, along the
  functor `E : Rcat → R_k`, with the same labels (`labels_overConfigurations`) and the same series,
  carried to `Λ` (`labelledSeries_eq_map`).
* `LabelledProgramme`: **Definition 4.6**, a groupoid over `Rcat` with weights in `k`, degrees at
  least `1` and a requirement `Req(X)` that contains every literal with a partner among its labels;
  `LabelledProgramme.toProgramme`: the same programme over `R_k`.
* `LabelledProgramme.sum`: the sum `X + Y` of Definition 4.6, the disjoint union, with
  `Req(X + Y) = Req(X) ∪ Req(Y)` (`requirement_sum`) and the labels of its two parts
  (`GroupoidOver.listLabels_sum`); `series_sum`: `μ(X + Y) = μ(X) + μ(Y)` (the paragraph after the
  definition), for `X` and `Y` finite in each degree, and then `X + Y` is finite in each degree
  (`FiniteInEachDegree.sum`).

The paper's programmes also have finite hom-sets; the results that need them ask
`[∀ x x', Finite (x ⟶ x')]`, which sums keep (`finite_hom_sum`). The empty programme of
Definition 4.6 is not defined over `Rcat`.

The package declarations used are `seriesExp`, `seriesLog`, `map_seriesExp` and `map_seriesLog`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`); the structure `GroupoidOver` with its
fields `proj`, `weight`, `degree`, `weight_eq_of_hom` and `degree_eq_of_hom`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `IsoClasses`, `ValuedGroupoid` with
`FiniteInEachDegree`, `series`, `coeff_series` and `Keeps`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); `sumGroupoid`, `GroupoidOver.sum`,
`ValuedGroupoid.finiteInEachDegree_of_keeps` and `ValuedGroupoid.series_eq_add_of_keeps`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSums.lean`); `coefficientwise` and
`coeff_coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`);
`locExp_conj` (`TranscendentalSyntaxMathlib/ContractionSystems/FlowOperators.lean`);
`locallyNilpotent_classContraction` and `algebraExpectation_eq`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`); `algebraExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`);
`algebraExecution` and `constantCoeff_coefficientwise_seriesExp`
(`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`); `presented`, `presented_union`,
`Programme` and `GroupoidOver.labels`
(`TranscendentalSyntaxMathlib/ContractionSystems/WeightedStaging.lean`);
`GroupoidOver.config`, `GroupoidOver.series` and `GroupoidOver.coeff_series`
(`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`);
`PlacedLabelledConfiguration.forget` and `forget_smul`, `labelledAlgEquiv`,
`labelledAlgEquiv_single`, `labelledContraction`, `labelledProjection` and
`labelledProjection_labelledAlgEquiv`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ForgetLabelledPositions.lean`);
`LabelledConfiguration` and `LabelledConfigurationAlgebra`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledConfiguration.lean`);
`labelledSystem` and `labelledSystem_natural`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledContractionSystem.lean`);
`PlacedLabelledList` with `toConfiguration` and `Label.mk`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`); and
`LabelledLists`, `exists_perm_extends_equiv`, `PlacedLabelledList.smul_toConfiguration_of_hom` and
`toConfigurations` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledLists.lean`).
No core declaration is used.
-/

namespace Contraction

open CategoryTheory PowerSeries MultiplicityOperators

universe u v u' v' u'' v''

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]

/-! ## The execution of a series over `Λ` -/

section Execution

variable [Infinite Pos]

variable (k Symbol Pos) in
/-- **`E_{B,R} = cp_{B,R} e^{D_B}` on `Λ`** (Paper II at main 67ceca11, Definition 4.1, ALG-027),
with `D_B` and `cp_{B,R}` the operators on `Λ` of Proposition 3.17(1) (ALG-023). -/
noncomputable def labelledExpectation (R : Set (Label Symbol)) (B : Set Symbol) :
    Module.End k (LabelledConfigurationAlgebra k Symbol) :=
  labelledProjection k Symbol Pos R B * locExp (labelledContraction k Symbol Pos B)

/-- `E_{B,R}` on `Λ` is the expectation of stellar resolution as a linear contraction system,
carried to `Λ`. -/
theorem labelledExpectation_labelledAlgEquiv (R : Set (Label Symbol)) (B : Set Symbol)
    (y : (labelledSystem k Symbol Pos).ClassAlgebra) :
    labelledExpectation k Symbol Pos R B (labelledAlgEquiv k Symbol Pos y) =
      labelledAlgEquiv k Symbol Pos ((labelledSystem k Symbol Pos).algebraExpectation R B y) := by
  rw [(labelledSystem k Symbol Pos).algebraExpectation_eq labelledSystem_natural,
    labelledExpectation, labelledContraction,
    locExp_conj ((labelledSystem k Symbol Pos).locallyNilpotent_classContraction
      labelledSystem_natural B)]
  have hy : (labelledAlgEquiv k Symbol Pos).toLinearEquiv.symm (labelledAlgEquiv k Symbol Pos y) =
      y := (labelledAlgEquiv k Symbol Pos).toLinearEquiv.symm_apply_apply y
  simp only [mul_apply_eq_comp, LinearEquiv.conj_apply_apply, hy, AlgEquiv.toLinearEquiv_apply,
    labelledProjection_labelledAlgEquiv, AlgHom.toLinearMap_apply]

/-- Applied coefficientwise, `E_{B,R}` on `Λ` is the expectation of stellar resolution, carried
to `Λ`. -/
theorem map_coefficientwise_algebraExpectation (R : Set (Label Symbol)) (B : Set Symbol)
    (F : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra) :
    PowerSeries.map (labelledAlgEquiv k Symbol Pos : _ →+* LabelledConfigurationAlgebra k Symbol)
        (coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R B) F) =
      coefficientwise (labelledExpectation k Symbol Pos R B)
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
          _ →+* LabelledConfigurationAlgebra k Symbol) F) := by
  refine PowerSeries.ext fun n => ?_
  simp only [PowerSeries.coeff_map, coeff_coefficientwise, RingHom.coe_coe]
  exact (labelledExpectation_labelledAlgEquiv (Pos := Pos) R B _).symm

variable [CharZero k]

variable (k Symbol Pos) in
/-- **The execution** `S_B := log E_{B,R}[e^S]` of a series over `Λ` (Paper II at main 67ceca11,
Definition 4.1, ALG-027), with `E_{B,R}` applied coefficientwise. -/
noncomputable def labelledExecution (R : Set (Label Symbol)) (B : Set Symbol)
    (S : PowerSeries (LabelledConfigurationAlgebra k Symbol)) :
    PowerSeries (LabelledConfigurationAlgebra k Symbol) :=
  seriesLog (coefficientwise (labelledExpectation k Symbol Pos R B) (seriesExp S))

/-- The execution over `Λ` is the execution of stellar resolution as a linear contraction system,
carried to `Λ`, for series without constant term. -/
theorem map_algebraExecution (R : Set (Label Symbol)) (B : Set Symbol)
    {S : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra} (hS : constantCoeff S = 0) :
    PowerSeries.map (labelledAlgEquiv k Symbol Pos : _ →+* LabelledConfigurationAlgebra k Symbol)
        ((labelledSystem k Symbol Pos).algebraExecution R B S) =
      labelledExecution k Symbol Pos R B
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
          _ →+* LabelledConfigurationAlgebra k Symbol) S) := by
  rw [LinearContractionSystem.algebraExecution, map_seriesLog _
      ((labelledSystem k Symbol Pos).constantCoeff_coefficientwise_seriesExp
        labelledSystem_natural R B hS),
    map_coefficientwise_algebraExpectation, map_seriesExp _ hS]
  rfl

end Execution

/-! ## Groupoids over `Rcat` -/

namespace GroupoidOver

variable {I : Type u'} [Groupoid.{v'} I] (Y : GroupoidOver (LabelledLists Symbol Pos) k I)

/-- **The labels** `labels(X)` of a groupoid over `Rcat` (Paper II at main 67ceca11,
Definition 4.6, ALG-030): the labels of its lists `p(x)`, each up to renaming. -/
def listLabels : Set (Label Symbol) :=
  {a | ∃ x, ∃ r ∈ (PlacedLabelledList.values (Y.proj.obj x)).positions,
    Label.mk (PlacedLabelledList.label (Y.proj.obj x) r) = a}

/-- A groupoid over `Rcat` read over `R_k` of stellar resolution, along the functor
`E : Rcat → R_k`: the same groupoid, weights and degrees, over the labelled configurations of its
lists. -/
noncomputable def overConfigurations : (labelledSystem k Symbol Pos).GroupoidOver I where
  proj := Y.proj ⋙ toConfigurations k
  weight := Y.weight
  degree := Y.degree
  weight_eq_of_hom := Y.weight_eq_of_hom
  degree_eq_of_hom := Y.degree_eq_of_hom

/-- Read over `R_k`, the configuration of an object is the labelled configuration of its list. -/
theorem config_overConfigurations (x : I) :
    Y.overConfigurations.config x = PlacedLabelledList.toConfiguration (Y.proj.obj x) :=
  rfl

/-- Read over `R_k`, a groupoid over `Rcat` keeps its labels. -/
theorem labels_overConfigurations : Y.overConfigurations.labels = Y.listLabels := by
  ext a
  constructor
  · rintro ⟨x, r, hr, rfl⟩
    exact ⟨x, r, hr, (PlacedLabelledList.label_toConfiguration_of_mem (Y.proj.obj x) hr).symm⟩
  · rintro ⟨x, r, hr, rfl⟩
    exact ⟨x, r, hr, PlacedLabelledList.label_toConfiguration_of_mem (Y.proj.obj x) hr⟩

omit [Field k] [DecidableEq Pos] in
/-- The labelled configurations of the lists of isomorphic objects are equal, after the positions
are forgotten. -/
theorem forget_toConfiguration_eq_of_hom {x x' : I} (f : x ⟶ x') :
    (PlacedLabelledList.toConfiguration (Y.proj.obj x')).forget =
      (PlacedLabelledList.toConfiguration (Y.proj.obj x)).forget := by
  obtain ⟨π, hπ⟩ := exists_perm_extends_equiv (PlacedLabelledList.Hom.toEquiv (Y.proj.map f))
  rw [← PlacedLabelledList.smul_toConfiguration_of_hom (Y.proj.map f) hπ,
    PlacedLabelledConfiguration.forget_smul]

/-- The valued groupoid of a groupoid over `Rcat`: its weights and degrees, and as values the
labelled configurations of its lists, with the positions forgotten. -/
noncomputable def labelledValued : ValuedGroupoid k (LabelledConfiguration Symbol) I where
  weight := Y.weight
  degree := Y.degree
  value x := (PlacedLabelledList.toConfiguration (Y.proj.obj x)).forget
  weight_eq_of_hom := Y.weight_eq_of_hom
  degree_eq_of_hom := Y.degree_eq_of_hom
  value_eq_of_hom := Y.forget_toConfiguration_eq_of_hom

/-- **The series** `μ(X) = ∑_{[x]} w(x)/|Aut x| z^{n(x)} p(x)` of a groupoid over `Rcat` in
`Λ[[z]]` (Paper II at main 67ceca11, Definition 4.6, ALG-030), with `p(x)` read as its labelled
configuration. -/
noncomputable def labelledSeries : PowerSeries (LabelledConfigurationAlgebra k Symbol) :=
  Y.labelledValued.series

/-- Read over `R_k`, a groupoid over `Rcat` has the same finiteness in each degree. -/
theorem finiteInEachDegree_overConfigurations :
    Y.overConfigurations.FiniteInEachDegree ↔ Y.labelledValued.FiniteInEachDegree :=
  Iff.rfl

/-- **The series** of a groupoid over `Rcat` is that of the same groupoid over `R_k`, carried to
`Λ` by `labelledAlgEquiv`. -/
theorem labelledSeries_eq_map [Infinite Pos] :
    Y.labelledSeries =
      PowerSeries.map (labelledAlgEquiv k Symbol Pos : _ →+* LabelledConfigurationAlgebra k Symbol)
        Y.overConfigurations.series := by
  refine PowerSeries.ext fun d => ?_
  rw [PowerSeries.coeff_map, labelledSeries, ValuedGroupoid.coeff_series,
    LinearContractionSystem.GroupoidOver.coeff_series, RingHom.coe_coe,
    AddEquivClass.map_finsum]
  refine finsum_congr fun κ => ?_
  rw [AddEquivClass.map_finsum]
  refine finsum_congr fun _ => ?_
  rw [ValuedGroupoid.term, labelledAlgEquiv_single]
  rfl

omit [Field k] [DecidableEq Pos] in
/-- The labels of a sum of two groupoids over `Rcat` are those of its two parts. -/
theorem listLabels_sum {J : Type u''} [Groupoid.{v''} J]
    (Y' : GroupoidOver (LabelledLists Symbol Pos) k J) :
    (Y.sum Y').listLabels = Y.listLabels ∪ Y'.listLabels := by
  ext a
  constructor
  · rintro ⟨x | x, r, hr, rfl⟩
    exacts [Or.inl ⟨x, r, hr, rfl⟩, Or.inr ⟨x, r, hr, rfl⟩]
  · rintro (⟨x, r, hr, rfl⟩ | ⟨x, r, hr, rfl⟩)
    exacts [⟨Sum.inl x, r, hr, rfl⟩, ⟨Sum.inr x, r, hr, rfl⟩]

end GroupoidOver

/-! ## Programmes -/

variable (k Symbol Pos) in
/-- **A programme** (Paper II at main 67ceca11, Definition 4.6, ALG-030): a groupoid `X` with a
functor `p : X → Rcat`, a weight `w(x) ∈ k` and a degree `n(x) ≥ 1` for each object, equal on
isomorphic objects, and a requirement `Req(X)` that contains every literal with a partner among
its labels, the *representation invariant* `Req(labels(X)) ⊆ Req(X)`. The paper's programmes also
have finite hom-sets; the results that need them ask `[∀ x x', Finite (x ⟶ x')]`. -/
structure LabelledProgramme (I : Type u') [Groupoid.{v'} I] where
  /-- The groupoid over `Rcat`: the functor `p`, the weights and the degrees. -/
  toGroupoidOver : GroupoidOver (LabelledLists Symbol Pos) k I
  /-- The requirement `Req(X)`. -/
  requirement : Set (Label Symbol)
  /-- The degrees are at least `1`. -/
  one_le_degree (x : I) : 1 ≤ toGroupoidOver.degree x
  /-- The representation invariant `Req(labels(X)) ⊆ Req(X)`. -/
  presented_labels_subset :
    (labelledSystem k Symbol Pos).presented toGroupoidOver.listLabels ⊆ requirement

namespace LabelledProgramme

variable {I : Type u'} [Groupoid.{v'} I] (X : LabelledProgramme k Symbol Pos I)

/-- A programme over `Rcat` is *finite in each degree* when it has finitely many classes of
objects of each degree. -/
def FiniteInEachDegree : Prop := X.toGroupoidOver.labelledValued.FiniteInEachDegree

/-- **The series** `μ(X) ∈ zΛ[[z]]` of a programme (Paper II at main 67ceca11, Definition 4.6,
ALG-030). -/
noncomputable def series : PowerSeries (LabelledConfigurationAlgebra k Symbol) :=
  X.toGroupoidOver.labelledSeries

/-- **A programme over `Rcat` is a programme over `R_k`** of stellar resolution, along the functor
`E : Rcat → R_k`, with the same requirement. -/
noncomputable def toProgramme : (labelledSystem k Symbol Pos).Programme I where
  toGroupoidOver := X.toGroupoidOver.overConfigurations
  requirement := X.requirement
  one_le_degree := X.one_le_degree
  presented_labels_subset := by
    rw [GroupoidOver.labels_overConfigurations]
    exact X.presented_labels_subset

/-- Read over `R_k`, a programme keeps its requirement. -/
theorem requirement_toProgramme : X.toProgramme.requirement = X.requirement :=
  rfl

/-- Read over `R_k`, a programme is finite in each degree exactly when it is over `Rcat`. -/
theorem finiteInEachDegree_toProgramme :
    X.toProgramme.toGroupoidOver.FiniteInEachDegree ↔ X.FiniteInEachDegree :=
  Iff.rfl

/-- The series of a programme over `Rcat` is that of the programme over `R_k`, carried to `Λ`. -/
theorem series_eq_map [Infinite Pos] :
    X.series =
      PowerSeries.map (labelledAlgEquiv k Symbol Pos : _ →+* LabelledConfigurationAlgebra k Symbol)
        X.toProgramme.toGroupoidOver.series :=
  X.toGroupoidOver.labelledSeries_eq_map

/-! ## Sums -/

variable {J : Type u''} [Groupoid.{v''} J]

/-- **The sum** `X + Y` of two programmes (Definition 4.6, ALG-030): the disjoint union, over
`Rcat` by the functors of `X` and of `Y`, with the weights and the degrees of the two parts and
the requirement `Req(X + Y) := Req(X) ∪ Req(Y)`. It keeps the representation invariant, since
`Req(labels(X + Y)) = Req(labels(X)) ∪ Req(labels(Y))`. -/
def sum (Y : LabelledProgramme k Symbol Pos J) : LabelledProgramme k Symbol Pos (I ⊕ J) where
  toGroupoidOver := X.toGroupoidOver.sum Y.toGroupoidOver
  requirement := X.requirement ∪ Y.requirement
  one_le_degree
    | .inl x => X.one_le_degree x
    | .inr y => Y.one_le_degree y
  presented_labels_subset := by
    rw [GroupoidOver.listLabels_sum, LinearContractionSystem.presented_union]
    exact Set.union_subset_union X.presented_labels_subset Y.presented_labels_subset

/-- The requirement of a sum (Definition 4.6): `Req(X + Y) = Req(X) ∪ Req(Y)`. -/
theorem requirement_sum (Y : LabelledProgramme k Symbol Pos J) :
    (X.sum Y).requirement = X.requirement ∪ Y.requirement :=
  rfl

/-- A sum of two programmes finite in each degree is finite in each degree. -/
theorem FiniteInEachDegree.sum {X : LabelledProgramme k Symbol Pos I}
    {Y : LabelledProgramme k Symbol Pos J} (hX : X.FiniteInEachDegree)
    (hY : Y.FiniteInEachDegree) : (X.sum Y).FiniteInEachDegree :=
  ValuedGroupoid.finiteInEachDegree_of_keeps (X := X.toGroupoidOver.labelledValued)
    (X' := Y.toGroupoidOver.labelledValued) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ hX hY

/-- **The series of a sum** (after Definition 4.6, ALG-030): `μ(X + Y) = μ(X) + μ(Y)`, for `X`
and `Y` finite in each degree. -/
theorem series_sum {Y : LabelledProgramme k Symbol Pos J} (hX : X.FiniteInEachDegree)
    (hY : Y.FiniteInEachDegree) : (X.sum Y).series = X.series + Y.series :=
  ValuedGroupoid.series_eq_add_of_keeps (X := X.toGroupoidOver.labelledValued)
    (X' := Y.toGroupoidOver.labelledValued) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ hX hY

end LabelledProgramme

end Contraction
