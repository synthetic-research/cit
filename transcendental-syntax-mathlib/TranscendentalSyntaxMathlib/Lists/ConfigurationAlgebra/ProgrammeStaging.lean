import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ProgrammeExecutions

/-!
# Weighted staging of programmes over the groupoid of labelled lists

Paper II (Algebra) at main 67ceca11, Definition 5.23 (ALG-062), *Privacy*, Theorem 5.24 (ALG-063),
*Weighted staging*, and the two laws of composition for programmes after its proof, *staging* and
*the module law*, for the paper's programmes: groupoids over `Rcat` with weights in `k`, any groups
and a requirement (`LabelledProgramme`, Definition 4.6, `LabelledProgrammes.lean`), with finite
hom-sets, positions in an infinite type `Pos`, and `k` of characteristic `0`. The sum `X + Y` is
`LabelledProgramme.sum` (`LabelledProgrammes.lean`) and the execution `X_B` is
`LabelledProgramme.execution` (`ProgrammeExecutions.lean`).

* `Private`: **Definition 5.23**, the privacy conditions (P1) and (P2) on `Y` relative to `X` and
  `A`, with the literals on `A` read as the types on `A` of stellar resolution; `FreeOf`: `Y` is
  free of `A`; `FreeOf.toPrivate`: a programme free of `A` satisfies (P1) and (P2) (the paragraph
  after the definition), since a literal on `A` has a partner on `A`
  (`labelledSystem_exists_compl_mem_typesOn`), which the representation invariant puts in the
  requirement.
* `Private.toProgramme` and its converse `Private.of_toProgramme`: read over `R_k` of stellar
  resolution, (P1) and (P2) are those of `LinearContractionSystem.Programme.Private`.
* `series_execution_sum_execution` and `requirement_execution_sum_execution`: **Theorem 5.24**,
  `μ((X_A + Y)_B) = μ((X + Y)_{A ∪ B})`, and both sides have the requirement `Req(X) ∪ Req(Y)`.
  There is no hypothesis `A ⊆ B`, and the theorem over `R_k` that gives it uses no regime on `A ∩ B`
  beyond the covering regime, which (P1) and the representation invariant give
  (`LinearContractionSystem.covering_union_of_disjoint`).
* The two laws of composition for programmes, named after the proof of Theorem 5.24:
  `series_execution_execution`, **staging**, `μ((X_A)_B) = μ(X_{A ∪ B})`, with
  `series_execution_empty`, `μ(X_∅) = μ(X)` (Corollary 5.17(1), ALG-056); and
  `series_execution_sum`, **the module law**, `μ((X + Y)_A) = μ(X_A + Y)` under (P1) and (P2),
  the case `B = ∅` of Theorem 5.24, with `series_execution_sum_of_freeOf` for `Y` free of `A`.
  The paper obtains staging as the case of Theorem 5.24 where `Y` is the empty programme; that
  programme is not defined over `Rcat`, so staging is proved here on the series instead, from
  staging on the series of the class algebra in the covering regime.

The proofs are on the series. By Theorem 4.9 for these programmes (`series_execution`), each side
is the execution of a series over `Λ`. Read over `R_k` of stellar resolution (`series_eq_map`,
`map_algebraExecution`), the identities are those proved on the series of the class algebra:
Theorem 5.24 for the programmes over `R_k`
(`LinearContractionSystem.Programme.algebraExecution_algebraExecution_sum`), staging on series
(`algebraExecution_algebraExecution`) and the execution on no symbol (`algebraExecution_empty`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`LabelledProgramme` with `toProgramme`, `series`, `series_eq_map`, `FiniteInEachDegree`, `sum`,
`FiniteInEachDegree.sum` and `series_sum`, `GroupoidOver.listLabels`,
`GroupoidOver.labels_overConfigurations`, `labelledExecution` and `map_algebraExecution`
(`LabelledProgrammes.lean`); `LabelledProgramme.execution`, `finiteInEachDegree_interactions` and
`series_execution` (`ProgrammeExecutions.lean`); `LabelledLists` and
`PlacedLabelledList.label_toConfiguration_of_mem` (`LabelledLists.lean`); `labelledSystem` with
`labelledSystem_mem_typesOn`, `labelledSystem_compl_mk`, `labelledSystem_typesKept`,
`labelledSystem_natural`, `labelledSystem_local` and `labelledSystem_staged`
(`LabelledContractionSystem.lean`); `Label` with `Label.ind`, `Label.mk` and `Label.sym`,
`Item.Complementary` and `PlacedLabelledList` (`PlacedLabelledConfiguration.lean`); and `Item.head`
(`Matching.lean`). From `TranscendentalSyntaxMathlib/ContractionSystems/`:
`LinearContractionSystem` (`ContractionSystem.lean`); `typesOn` (`SelectedContractions.lean`);
`Full.covering` (`ExactConditions.lean`); `NoPositionOn` (`ModuleLaw.lean`); `algebraExecution`,
`constantCoeff_algebraExecution`, `algebraExecution_algebraExecution` and `algebraExecution_empty`
(`SeriesLaws.lean`); `GroupoidOver.constantCoeff_series` (`StagingCounts.lean`);
`GroupoidOver.series` (`ConfigurationGroupoid.lean`); and `Programme`, `Programme.Private`,
`Programme.sum`, `Programme.algebraExecution_algebraExecution_sum`, `GroupoidOver.labels`,
`GroupoidOver.series_sum`, `GroupoidOver.series_mem_seriesIn_typedAlgebra`,
`GroupoidOver.typesIn_labels` and `full_of_presented_subset` (`WeightedStaging.lean`). From
`TranscendentalSyntaxMathlib/Algebra/`: `GroupoidOver` (`GroupoidsOver.lean`), and `sumGroupoid`
and `finite_hom_sum` (`GroupoidSums.lean`). The core declarations used are `Item`, `Literal`,
`Literal.Complementary`, `Sign.flip`, `Sign.flip_ne`, `Term.var` and `Term.subst`.
-/

namespace Contraction

open CategoryTheory PowerSeries TranscendentalSyntax

universe u v u' v' u'' v''

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]

/-- **A literal on `A` has a partner on `A`** in stellar resolution: `f^s(t)` is complementary to
`f^{s̄}(x)`. -/
theorem labelledSystem_exists_compl_mem_typesOn {A : Set Symbol} {a : Label Symbol}
    (ha : a ∈ (labelledSystem k Symbol Pos).typesOn A) :
    ∃ b ∈ (labelledSystem k Symbol Pos).typesOn A, (labelledSystem k Symbol Pos).Compl b a := by
  induction a using Label.ind with
  | h e =>
    obtain ⟨f, hf, he⟩ := labelledSystem_mem_typesOn.1 ha
    cases e with
    | term t => simp [Label.sym, Item.head] at he
    | literal l =>
      refine ⟨Label.mk (.literal ⟨l.sign.flip, l.symbol, .var 0⟩),
        labelledSystem_mem_typesOn.2 ⟨f, hf, he⟩, ?_⟩
      exact labelledSystem_compl_mk.2
        ⟨_, _, rfl, rfl, Sign.flip_ne l.sign, rfl, fun _ => l.arg.subst Term.var, Term.var, rfl⟩

namespace LabelledProgramme

variable {I : Type u'} [Groupoid.{v'} I] {J : Type u''} [Groupoid.{v''} J]

/-! ## Privacy (Definition 5.23) -/

/-- **The privacy conditions** on `Y` relative to `X` and `A` (Definition 5.23, ALG-062), with
`Req_A(Y)` the set of the literals on `A` in `Req(Y)`. A label is a literal on `A` exactly when it
is a type on `A` of stellar resolution (`labelledSystem_mem_typesOn`). -/
structure Private (Y : LabelledProgramme k Symbol Pos J) (X : LabelledProgramme k Symbol Pos I)
    (A : Set Symbol) : Prop where
  /-- (P1): `Y` has no occurrence on `A`: no position of a list `p(y)` has a literal on `A` as its
  label. -/
  noOccurrence (y : J) :
    ∀ r ∈ (PlacedLabelledList.values (Y.toGroupoidOver.proj.obj y)).positions,
      Label.mk (PlacedLabelledList.label (Y.toGroupoidOver.proj.obj y) r) ∉
        (labelledSystem k Symbol Pos).typesOn A
  /-- (P2): the requirement of `Y` adds no requirement on `A` to the labels of `X`,
  `Req_A(Y) ∩ labels(X) ⊆ Req(X)`. -/
  requirement_inter_subset :
    Y.requirement ∩ (labelledSystem k Symbol Pos).typesOn A ∩ X.toGroupoidOver.listLabels ⊆
      X.requirement

/-- `Y` is *free of `A`* (Definition 5.23, ALG-062) when `Req_A(Y)`, the set of the literals on
`A` in `Req(Y)`, is empty. -/
def FreeOf (Y : LabelledProgramme k Symbol Pos J) (A : Set Symbol) : Prop :=
  Y.requirement ∩ (labelledSystem k Symbol Pos).typesOn A = ∅

/-- **Being free of `A` implies (P1) and (P2)** (after Definition 5.23): a label `f^s(t)` of `Y`
with `f ∈ A` has the partner `f^{s̄}(x)`, a literal on `A`, which the representation invariant
puts in `Req(Y)`; so `Y` has no occurrence on `A`, and (P2) holds since `Req_A(Y)` is empty. -/
theorem FreeOf.toPrivate {Y : LabelledProgramme k Symbol Pos J} {A : Set Symbol}
    (h : Y.FreeOf A) (X : LabelledProgramme k Symbol Pos I) : Y.Private X A where
  noOccurrence y r hr ha := by
    obtain ⟨b, hb, hba⟩ := labelledSystem_exists_compl_mem_typesOn ha
    have hb' : b ∈ Y.requirement ∩ (labelledSystem k Symbol Pos).typesOn A :=
      ⟨Y.presented_labels_subset ⟨_, ⟨y, r, hr, rfl⟩, hba⟩, hb⟩
    rw [show Y.requirement ∩ (labelledSystem k Symbol Pos).typesOn A = ∅ from h] at hb'
    exact hb'
  requirement_inter_subset := by
    rw [show Y.requirement ∩ (labelledSystem k Symbol Pos).typesOn A = ∅ from h, Set.empty_inter]
    exact Set.empty_subset _

/-- Read over `R_k` of stellar resolution, (P1) and (P2) are those of
`LinearContractionSystem.Programme.Private`. -/
theorem Private.toProgramme {Y : LabelledProgramme k Symbol Pos J}
    {X : LabelledProgramme k Symbol Pos I} {A : Set Symbol} (h : Y.Private X A) :
    Y.toProgramme.Private X.toProgramme A where
  noOccurrence y r hr hmem := h.noOccurrence y r hr (by
    rwa [← PlacedLabelledList.label_toConfiguration_of_mem (Y.toGroupoidOver.proj.obj y) hr])
  requirement_inter_subset := by
    rw [show X.toProgramme.toGroupoidOver.labels = X.toGroupoidOver.listLabels from
      X.toGroupoidOver.labels_overConfigurations]
    exact h.requirement_inter_subset

/-- The converse of `Private.toProgramme`: (P1) and (P2) read over `R_k` of stellar resolution give
(P1) and (P2), so the two readings agree. -/
theorem Private.of_toProgramme {Y : LabelledProgramme k Symbol Pos J}
    {X : LabelledProgramme k Symbol Pos I} {A : Set Symbol}
    (h : Y.toProgramme.Private X.toProgramme A) : Y.Private X A where
  noOccurrence y r hr hmem := h.noOccurrence y r hr (by
    rw [← PlacedLabelledList.label_toConfiguration_of_mem (Y.toGroupoidOver.proj.obj y) hr] at hmem
    exact hmem)
  requirement_inter_subset := by
    have h' := h.requirement_inter_subset
    rw [show X.toProgramme.toGroupoidOver.labels = X.toGroupoidOver.listLabels from
      X.toGroupoidOver.labels_overConfigurations] at h'
    exact h'

/-! ## Theorem 5.24 and the two laws -/

variable [Infinite Pos]

/-- Both sides of Theorem 5.24 have the requirement `Req(X) ∪ Req(Y)`. -/
theorem requirement_execution_sum_execution (X : LabelledProgramme k Symbol Pos I)
    (Y : LabelledProgramme k Symbol Pos J) (A B : Set Symbol) :
    (((X.execution A).sum Y).execution B).requirement = X.requirement ∪ Y.requirement ∧
      ((X.sum Y).execution (A ∪ B)).requirement = X.requirement ∪ Y.requirement :=
  ⟨rfl, rfl⟩

variable [CharZero k]

/-- **Theorem 5.24** (ALG-063), *Weighted staging*: for programmes `X` and `Y` with finite
hom-sets, finite in each degree, and `Y` with (P1) and (P2) relative to `X` and `A`,
`μ((X_A + Y)_B) = μ((X + Y)_{A ∪ B})`. Both sides have the requirement `Req(X) ∪ Req(Y)`
(`requirement_execution_sum_execution`). By Theorem 4.9 (`series_execution`) and
`μ(X + Y) = μ(X) + μ(Y)` (`series_sum`) the two sides are
`log E_{B,R}[e^{log E_{A,Req(X)}[e^{μ(X)}] + μ(Y)}]` and `log E_{A ∪ B,R}[e^{μ(X + Y)}]`, with
`R = Req(X) ∪ Req(Y)`; read over `R_k` of stellar resolution (`series_eq_map`,
`map_algebraExecution`), they are equal by the theorem for programmes over `R_k`
(`LinearContractionSystem.Programme.algebraExecution_algebraExecution_sum`). -/
theorem series_execution_sum_execution [∀ x x' : I, Finite (x ⟶ x')]
    [∀ y y' : J, Finite (y ⟶ y')] {X : LabelledProgramme k Symbol Pos I}
    {Y : LabelledProgramme k Symbol Pos J} (hX : X.FiniteInEachDegree)
    (hY : Y.FiniteInEachDegree) {A B : Set Symbol} (hP : Y.Private X A) :
    (((X.execution A).sum Y).execution B).series = ((X.sum Y).execution (A ∪ B)).series := by
  have hXA := X.finiteInEachDegree_interactions A X.requirement hX
  have hSX :=
    LinearContractionSystem.GroupoidOver.constantCoeff_series _ X.toProgramme.one_le_degree
  have hSY :=
    LinearContractionSystem.GroupoidOver.constantCoeff_series _ Y.toProgramme.one_le_degree
  have hS0 : constantCoeff ((labelledSystem k Symbol Pos).algebraExecution X.requirement A
      X.toProgramme.toGroupoidOver.series + Y.toProgramme.toGroupoidOver.series) = 0 := by
    rw [map_add, (labelledSystem k Symbol Pos).constantCoeff_algebraExecution
      labelledSystem_natural X.requirement A hSX, hSY, add_zero]
  have hS1 : constantCoeff (X.toProgramme.toGroupoidOver.series +
      Y.toProgramme.toGroupoidOver.series) = 0 := by
    rw [map_add, hSX, hSY, add_zero]
  have hR := LinearContractionSystem.Programme.algebraExecution_algebraExecution_sum
    labelledSystem_typesKept labelledSystem_natural labelledSystem_local labelledSystem_staged
    (X := X.toProgramme) (Y := Y.toProgramme) hX hY (B := B) hP.toProgramme
  rw [show (X.toProgramme.sum Y.toProgramme).toGroupoidOver.series =
      X.toProgramme.toGroupoidOver.series + Y.toProgramme.toGroupoidOver.series from
    LinearContractionSystem.GroupoidOver.series_sum hX hY] at hR
  rw [((X.execution A).sum Y).series_execution (hXA.sum hY) B,
    (X.sum Y).series_execution (hX.sum hY) (A ∪ B), series_sum (X.execution A) hXA hY,
    series_sum X hX hY, X.series_execution hX A]
  show labelledExecution k Symbol Pos (X.requirement ∪ Y.requirement) B
      (labelledExecution k Symbol Pos X.requirement A X.series + Y.series) =
    labelledExecution k Symbol Pos (X.requirement ∪ Y.requirement) (A ∪ B) (X.series + Y.series)
  rw [X.series_eq_map, Y.series_eq_map, ← map_algebraExecution _ _ hSX, ← map_add,
    ← map_algebraExecution _ _ hS0, ← map_add, ← map_algebraExecution _ _ hS1]
  exact congrArg _ hR

/-- The execution on no symbol keeps the series (Corollary 5.17(1), ALG-056, for these
programmes): `μ(X_∅) = μ(X)`. -/
theorem series_execution_empty [∀ x x' : I, Finite (x ⟶ x')]
    {X : LabelledProgramme k Symbol Pos I} (hX : X.FiniteInEachDegree) :
    (X.execution ∅).series = X.series := by
  have hSX :=
    LinearContractionSystem.GroupoidOver.constantCoeff_series _ X.toProgramme.one_le_degree
  rw [X.series_execution hX ∅, X.series_eq_map, ← map_algebraExecution _ _ hSX,
    (labelledSystem k Symbol Pos).algebraExecution_empty labelledSystem_typesKept
      labelledSystem_natural labelledSystem_staged _ hSX]

/-- **Staging for programmes** (after the proof of Theorem 5.24, ALG-063):
`μ((X_A)_B) = μ(X_{A ∪ B})`. The paper obtains it as the case of Theorem 5.24 where `Y` is the
empty programme; that programme is not defined over `Rcat`, so it is proved here on the series,
from staging on the series of the class algebra in the covering regime on `A ∩ B`, which the
representation invariant gives: the labels of `X` are in the full regime for `A ∩ B` and `Req(X)`
(Lemma 5.3(1), ALG-044). -/
theorem series_execution_execution [∀ x x' : I, Finite (x ⟶ x')]
    {X : LabelledProgramme k Symbol Pos I} (hX : X.FiniteInEachDegree) (A B : Set Symbol) :
    ((X.execution A).execution B).series = (X.execution (A ∪ B)).series := by
  have hSX :=
    LinearContractionSystem.GroupoidOver.constantCoeff_series _ X.toProgramme.one_le_degree
  rw [(X.execution A).series_execution (X.finiteInEachDegree_interactions A X.requirement hX) B,
    X.series_execution hX A, X.series_execution hX (A ∪ B)]
  show labelledExecution k Symbol Pos X.requirement B
      (labelledExecution k Symbol Pos X.requirement A X.series) =
    labelledExecution k Symbol Pos X.requirement (A ∪ B) X.series
  rw [X.series_eq_map, ← map_algebraExecution _ _ hSX,
    ← map_algebraExecution _ _ ((labelledSystem k Symbol Pos).constantCoeff_algebraExecution
      labelledSystem_natural X.requirement A hSX), ← map_algebraExecution _ _ hSX]
  exact congrArg _ ((labelledSystem k Symbol Pos).algebraExecution_algebraExecution
    labelledSystem_typesKept labelledSystem_natural labelledSystem_staged
    (LinearContractionSystem.full_of_presented_subset X.toProgramme.presented_labels_subset
      (A ∩ B)).covering hSX
    (X.toProgramme.toGroupoidOver.series_mem_seriesIn_typedAlgebra
      X.toProgramme.toGroupoidOver.typesIn_labels))

/-- **The module law for programmes** (the case of Theorem 5.24, ALG-063, where `B = ∅`, after its
proof): for `Y` with (P1) and (P2) relative to `X` and `A`, `μ((X + Y)_A) = μ(X_A + Y)`; in
particular when `Y` is free of `A` (`FreeOf.toPrivate`). -/
theorem series_execution_sum [∀ x x' : I, Finite (x ⟶ x')] [∀ y y' : J, Finite (y ⟶ y')]
    {X : LabelledProgramme k Symbol Pos I} {Y : LabelledProgramme k Symbol Pos J}
    (hX : X.FiniteInEachDegree) (hY : Y.FiniteInEachDegree) {A : Set Symbol}
    (hP : Y.Private X A) :
    ((X.sum Y).execution A).series = ((X.execution A).sum Y).series := by
  have h := series_execution_sum_execution hX hY (B := ∅) hP
  rw [Set.union_empty] at h
  rw [← h]
  exact series_execution_empty ((X.finiteInEachDegree_interactions A X.requirement hX).sum hY)

/-- **The module law for a programme free of `A`** (after the proof of Theorem 5.24, ALG-063): for
`Y` free of `A`, `μ((X + Y)_A) = μ(X_A + Y)`, since `Y` then satisfies (P1) and (P2)
(`FreeOf.toPrivate`). -/
theorem series_execution_sum_of_freeOf [∀ x x' : I, Finite (x ⟶ x')]
    [∀ y y' : J, Finite (y ⟶ y')] {X : LabelledProgramme k Symbol Pos I}
    {Y : LabelledProgramme k Symbol Pos J} (hX : X.FiniteInEachDegree)
    (hY : Y.FiniteInEachDegree) {A : Set Symbol} (hF : Y.FreeOf A) :
    ((X.sum Y).execution A).series = ((X.execution A).sum Y).series :=
  series_execution_sum hX hY (hF.toPrivate X)

end LabelledProgramme

end Contraction
