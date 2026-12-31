import TranscendentalSyntaxMathlib.ContractionSystems.StagingTheorem
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.StellarExecutionSums

/-!
# The staging theorem over groupoids over `R_c`

The programme form of Paper I (Structure) at main e351704d, Theorem 4.24 (STR-066), *The staging
theorem*, for programmes over `R_c` on finite types of positions, whose clauses may carry groups:
for `W` free of `A`, `Int_B(X_A + W)` and `Int_{A ∪ B}(X + W)` are equivalent over `R_c`, keeping
weights and degrees, so that `(X_A + W)_B ≃ (X + W)_{A ∪ B}`, `(X_A)_B ≃ X_{A ∪ B}` and
`X_∅ ≃ X`. The proof is the paper's. Corollary 4.23 (STR-065) over `R_c` and Lemma 3.20
(STR-037) bring `Int_B(X_A + W)` to the two stages `Int_{(B, R₂)}(Int_{(A, R₁)}(X + W))`, and the
general form (i), proved over `R_k` in `ContractionSystems/StagingTheorem.lean`, carries them to
the direct execution, through the stellar reading of Lemma 4.12 (STR-055).

* `StellarList.Programme.sum` and `StellarList.Programme.FreeOf`: `X + W` and `W` free of `A`
  (Definition 3.6, STR-023). By the representation invariant, no label of a programme free of `A`
  is a literal on `A` (`FreeOf.label_notMem_typesOn`, `FreeOf.typ_notMem_typesOn`), since every
  literal has a complementary one (`Label.exists_complementary`).
* `StellarList.GroupoidOver.thetaOver`: `Θ` of the general form read over `R_c`, a map over `R_c`
  from `Int_{B,R₂}(Int_{A,R₁}(Y))` to `Int_{A ∪ B,R₂}(Y)` for `Y` over a set of labels `L`. It is
  the map over `R_k` between the base changes made of the maps back of two readings
  (`MapOver.quasiInverse`), `ContractionSystem.stagingMap` and a third reading, read back through
  `E`, full and faithful.
  Under (a) and (b) it is an equivalence (`thetaOver_isEquivalence`); it keeps weights and degrees
  (`thetaOver_keeps`); and through the readings its functor is that of `Θ`, as functors
  (`thetaOverIso`); that this isomorphism is one over `R_k` is not stated.
* `StellarList.Programme.stagingOver`: for `W` free of `A`, the equivalence over `R_c` from
  `Int_B(X_A + W)` to `Int_{A ∪ B}(X + W)` (`stagingOver_isEquivalence`) that keeps weights and
  degrees (`stagingOver_keeps`): `G_*` of the inclusion with `ι_W` (`sumExecutionsOver`), followed
  by `thetaOver` with `R₁ = Req(X)`, `R₂ = Req(X) ∪ Req(W)` and `L` the labels of `X` and `W`.
* The consequences: `equivalent_execution_sum`, `equivalent_execution_execution` and
  `equivalent_execution_empty`; and `≃` is an equivalence relation (`Equivalent.refl`,
  `Equivalent.symm` and `Equivalent.trans`).

Readings, besides those of `StellarExecutionMaps.lean` and `StellarExecutionSums.lean` in this
folder: the programmes `X` and `W` of a sum lie in universes that `Int` keeps; `Θ` of the general
form is `ContractionSystem.stagingMap`, `U_σ ∘ Expand` followed by the identification of
Proposition 4.20(1), as in `StagingTheorem.lean`; and "expansion is an equivalence over `R_c`" is
read as: the map `stagingOver`, built from the inclusion with `ι_W` of Corollary 4.23, `G_*` of
Lemma 3.20 and `Θ` through the readings, is an equivalence over `R_c`. By hand remain that this
map is the expansion of the statement itself, that collapse is its quasi-inverse, and that the
composites are isomorphic to the identities by renamings of instances alone.

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`:
`MapOver.ofBaseChange` and `MapOver.ofBaseChange_keeps` (`BaseChangeOfMaps.lean`);
`IndexedFamily.PairProperty.pairSets` (`FamilyComponents.lean`); `GroupoidOver.Bundled.Obj`,
`GroupoidOver.Bundled.groupoid`, `GroupoidOver.Bundled.over`, `GroupoidOver.baseChange`,
`GroupoidOver.degree`, `GroupoidOver.proj`, `MapOver`, `MapOver.Keeps`, `MapOver.Keeps.comp`,
`MapOver.Keeps.id`, `MapOver.comp`, `MapOver.functor`, `MapOver.id`, `MapOver.quasiInverse` and
`MapOver.quasiInverse_keeps` (`GroupoidsOver.lean`); and `IndexedFamily` and
`IndexedFamily.groupoid` (`IndexedFamilies.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`: `ContractionSystem.OverTypes`
(`ComparingSelections.lean`); `ContractionSystem.GroupoidOver.positionsFunctor`,
`ContractionSystem.int`, `ContractionSystem.intMap` and `ContractionSystem.intMap_keeps`
(`Families.lean`); `ContractionSystem.inert_symbolSelection` (`InertSurvivors.lean`);
`ContractionSystem.intMap_isEquivalence` (`MapsAndEquivalences.lean`); `ContractionSystem.lone`,
`ContractionSystem.lone_isEquivalence`, `ContractionSystem.symbolSelection` and
`ContractionSystem.typesOn` (`Multiplicities.lean`); `ContractionSystem.Compl`,
`ContractionSystem.Configurations`, `ContractionSystem.Configurations.C`,
`ContractionSystem.Configurations.S`, `ContractionSystem.MapOver`,
`ContractionSystem.instGroupoidConfigurations`, `ContractionSystem.sym` and `ContractionSystem.typ`
(`PartialSystems.lean`); and `ContractionSystem.CoveringOn`, `ContractionSystem.StagingConditionA`,
`ContractionSystem.stagingMap`, `ContractionSystem.stagingMap_isEquivalence`,
`ContractionSystem.stagingMap_keeps` and `ContractionSystem.typesOn_mono` (`StagingTheorem.lean`).
From `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`PlacedLabelledList.label_toConfiguration_of_mem` (`LabelledLists.lean`); `Item.head`
(`Matching.lean`); `Item.Complementary`, `Label`, `Label.Complementary`,
`Label.Complementary.sym_eq`, `Label.Complementary.symm`, `Label.complementary_mk`, `Label.ind`,
`Label.mk`, `Label.sym`, `PlacedLabelledConfiguration.label`, `PlacedLabelledList.label` and
`PlacedLabelledList.toConfiguration` (`PlacedLabelledConfiguration.lean`);
`StellarList.GroupoidOver.interactions`, `StellarList.GroupoidOver.isEquivalence_reading`,
`StellarList.GroupoidOver.mapInteractions`,
`StellarList.GroupoidOver.mapInteractions_isEquivalence`,
`StellarList.GroupoidOver.mapInteractions_keeps`, `StellarList.GroupoidOver.readingOver`,
`StellarList.GroupoidOver.readingOver_keeps`, `StellarList.Programme.Equivalent` and
`StellarList.Programme.execution` (`StellarExecutionMaps.lean`);
`StellarList.GroupoidOver.loneOver`, `StellarList.GroupoidOver.loneOver_keeps`,
`StellarList.GroupoidOver.sum`, `StellarList.GroupoidOver.sumInteractions`,
`StellarList.GroupoidOver.sumInteractions_isEquivalence` and
`StellarList.GroupoidOver.sumInteractions_keeps` (`StellarExecutionSums.lean`);
`StellarList.GroupoidOver`, `StellarList.GroupoidOver.list`,
`StellarList.GroupoidOver.overConfigurations`, `StellarList.Programme`, `StellarList.Programme.mk`,
`StellarList.Programme.one_le_degree`, `StellarList.Programme.presented_labels_subset`,
`StellarList.Programme.requirement`, `StellarList.Programme.toGroupoidOver`, `StellarList.labels`
and `StellarList.presented` (`StellarGroupoids.lean`);
`StellarList.GroupoidOver.InteractionGroupoid` and `StellarList.GroupoidOver.acceptedProperty`
(`StellarInteractions.lean`); `StellarList.GroupoidOver.executions` and
`StellarList.GroupoidOver.reading` (`StellarReading.lean`); `stellarSystem_contract_empty`
(`StellarSums.lean`); `StellarConfiguration` and `stellarSystem` (`StellarSystem.lean`); and
`StellarList`, `StellarList.S`, `StellarList.instGroupoid`, `StellarList.list`,
`StellarList.mem_positions`, `StellarList.toConfigurations`,
`StellarList.toConfigurationsFullyFaithful`, `stellarSystem_local`, `stellarSystem_natural`,
`stellarSystem_staged` and `stellarSystem_typesKept` (`StellarSystemAxioms.lean`). The core
declarations used are `Item`, `Item.casesOn`, `Item.literal`, `Item.term`, `Literal`,
`Literal.Complementary`, `Literal.arg`, `Literal.mk`, `Literal.sign`, `Literal.symbol`, `Sign`,
`Sign.flip`, `Sign.flip_ne`, `Term`, `Term.subst` and `Term.var`.
-/

open CategoryTheory TranscendentalSyntax

universe u v x x' y y' z z'

namespace Contraction

/-- **Every literal label has a complementary label** (Paper I at main e351704d, the paragraph
after Definition 3.6): `f^s(t)` is complementary to `f^{s̄}(t)`, the literal with the opposite sign,
the same symbol and the same argument. -/
theorem Label.exists_complementary {Symbol : Type u} {a : Label Symbol} {f : Symbol}
    (h : a.sym = some f) : ∃ b : Label Symbol, a.Complementary b := by
  induction a using Label.ind with
  | h e =>
    cases e with
    | term t => simp [Label.sym, Item.head] at h
    | literal l =>
      exact ⟨Label.mk (.literal ⟨l.sign.flip, l.symbol, l.arg⟩), Label.complementary_mk.2
        ⟨l, _, rfl, rfl, fun h => Sign.flip_ne l.sign h.symm, rfl, Term.var, Term.var, rfl⟩⟩

namespace StellarList.Programme

variable {Symbol : Type u}

/-- **The sum `X + W` of two programmes** (Paper I at main e351704d, Definition 3.6, STR-023):
their disjoint union, with `p`, weights and degrees taken from each, and the requirement
`Req(X + W) := Req(X) ∪ Req(W)`. -/
noncomputable def sum (X W : StellarList.Programme.{u, v, x, x'} Symbol) :
    StellarList.Programme.{u, v, x, x'} Symbol where
  toGroupoidOver := X.toGroupoidOver.sum W.toGroupoidOver
  requirement := X.requirement ∪ W.requirement
  one_le_degree := by
    rintro (y | w)
    exacts [X.one_le_degree y, W.one_le_degree w]
  presented_labels_subset := by
    rintro (y | w)
    exacts [(X.presented_labels_subset y).trans Set.subset_union_left,
      (W.presented_labels_subset w).trans Set.subset_union_right]

/-- **A programme free of a set of symbols `A`** (Paper I at main e351704d, Definition 3.6,
STR-023): `Req_A(X)`, the literals of `Req(X)` whose symbol is in `A`, is empty. -/
def FreeOf (X : StellarList.Programme.{u, v, x, x'} Symbol) (A : Set Symbol) : Prop :=
  ∀ a ∈ X.requirement, ∀ f ∈ A, a.sym ≠ some f

/-- **No label of a programme free of `A` is a literal on `A`** (Paper I at main e351704d, the
paragraph after Definition 3.6): the complementary label of such a label would lie in what the
labels require, hence in `Req(X)` by the representation invariant, and it is a literal on `A`. -/
theorem FreeOf.label_notMem_typesOn {X : StellarList.Programme.{u, v, x, x'} Symbol}
    {A : Set Symbol} (hX : X.FreeOf A) (y : X.toGroupoidOver.Obj) {a : Label Symbol}
    (ha : a ∈ (X.toGroupoidOver.list y).labels) :
    a ∉ (stellarSystem.{u, v} Symbol).typesOn A := by
  rintro ⟨f, hf, h⟩
  obtain ⟨b, hab⟩ := Label.exists_complementary h
  exact hX b (X.presented_labels_subset y ⟨a, ha, hab.symm⟩) f hf (hab.sym_eq.symm.trans h)

/-- No type of a programme free of `A`, read over `R_k`, is in `𝕋_A`: the hypothesis of
Corollary 4.23 (STR-065) on `W`, "no label of `W` is a literal on `A`". -/
theorem FreeOf.typ_notMem_typesOn {X : StellarList.Programme.{u, v, x, x'} Symbol}
    {A : Set Symbol} (hX : X.FreeOf A) (w : X.toGroupoidOver.overConfigurations.Obj)
    (r : (X.toGroupoidOver.overConfigurations.over.proj.obj w).S) :
    (stellarSystem.{u, v} Symbol).typ (X.toGroupoidOver.overConfigurations.over.proj.obj w).C r ∉
      (stellarSystem.{u, v} Symbol).typesOn A :=
  hX.label_notMem_typesOn w ⟨r, (PlacedLabelledList.label_toConfiguration_of_mem _
    ((X.toGroupoidOver.list w).mem_positions r)).symm⟩

end StellarList.Programme

namespace StellarList.GroupoidOver

variable {Symbol : Type u}

/-- The labels of a groupoid over `R_c`: those of the labelled lists of its objects. -/
def allLabels (Y : StellarList.GroupoidOver.{u, v, x, x'} Symbol) : Set (Label Symbol) :=
  ⋃ y, (Y.list y).labels

/-- Read over `R_k`, a groupoid over `R_c` lies over `R_k^L` for `L` the set of its labels. -/
theorem overTypes_allLabels (Y : StellarList.GroupoidOver.{u, v, x, x'} Symbol) :
    (stellarSystem.{u, v} Symbol).OverTypes Y.allLabels Y.overConfigurations :=
  fun y r => Set.mem_iUnion.2 ⟨y, r, (PlacedLabelledList.label_toConfiguration_of_mem _
    ((Y.list y).mem_positions r)).symm⟩

/-- `G_*` is an equivalence when `G` is one (Lemma 3.20, STR-037), with the hypothesis given as
an argument, for maps whose groupoids are given by their names. -/
theorem mapInteractions_isEquivalence_of {X X' : StellarList.GroupoidOver.{u, v, x, x'} Symbol}
    (G : Contraction.MapOver X.over X'.over) (hG : G.functor.IsEquivalence) (A : Set Symbol)
    (R : Set (Label Symbol)) : (mapInteractions G A R).functor.IsEquivalence :=
  mapInteractions_isEquivalence G A R

variable (Y : StellarList.GroupoidOver.{u, v, x, x'} Symbol) (A B : Set Symbol)
  (R₁ R₂ : Set (Label Symbol))

/-- The second stage of the reading: `Int_{(B, R₂)}` over `R_k` of the reading of the first stage,
from `Int_{(B, R₂)}(Int_{(A, R₁)}(Y))` to `Int_{(B, R₂)}` of the base change of `Int_{A,R₁}(Y)`. -/
noncomputable abbrev thetaExecutionsMap :=
  ContractionSystem.intMap (Y.readingOver A R₁) stellarSystem_natural
    ((stellarSystem.{u, v} Symbol).symbolSelection R₂ B)

/-- The second stage of the reading is an equivalence, by Lemma 4.11(3) (STR-054), as the reading
is one. -/
theorem thetaExecutionsMap_isEquivalence :
    (Y.thetaExecutionsMap A B R₁ R₂).functor.IsEquivalence := by
  have : (Y.readingOver A R₁).functor.IsEquivalence := Y.isEquivalence_reading A R₁
  exact ContractionSystem.intMap_isEquivalence stellarSystem_natural _ _

variable {L : Set (Label Symbol)}
  (hY : (stellarSystem.{u, v} Symbol).OverTypes L Y.overConfigurations)
  (ha : (stellarSystem.{u, v} Symbol).StagingConditionA L R₁ R₂ A B)

/-- `Θ` of Theorem 4.24(i) in stellar resolution, `ContractionSystem.stagingMap`, for `Y` over
`R_k^L`: from the two stages to `Int_{(A ∪ B, R₂)}(Y)`, under (a). -/
noncomputable abbrev thetaStaging :=
  (stellarSystem.{u, v} Symbol).stagingMap stellarSystem_typesKept stellarSystem_natural
    stellarSystem_local stellarSystem_staged hY ha

/-- `Θ` between the base changes: the inverse of the reading of `Int_{B,R₂}(Int_{A,R₁}(Y))`, the
inverse of the second stage of the reading, `Θ`, and the reading of `Int_{A ∪ B,R₂}(Y)`, a map
over `R_k`. -/
noncomputable def thetaOverConfigurations :
    Contraction.MapOver ((Y.interactions A R₁).interactions B R₂).overConfigurations.over
      (Y.interactions (A ∪ B) R₂).overConfigurations.over :=
  have : ((Y.interactions A R₁).readingOver B R₂).functor.IsEquivalence :=
    (Y.interactions A R₁).isEquivalence_reading B R₂
  have := Y.thetaExecutionsMap_isEquivalence A B R₁ R₂
  (((Y.interactions A R₁).readingOver B R₂).quasiInverse _
      ((Y.interactions A R₁).readingOver B R₂).functor.asEquivalence.counitIso).comp
    (((Y.thetaExecutionsMap A B R₁ R₂).quasiInverse _
        (Y.thetaExecutionsMap A B R₁ R₂).functor.asEquivalence.counitIso).comp
      ((Y.thetaStaging A B R₁ R₂ hY ha).comp (Y.readingOver (A ∪ B) R₂)))

/-- **`Θ` read over `R_c`** (Paper I at main e351704d, Theorem 4.24, STR-066): the map over `R_c`
from `Int_{B,R₂}(Int_{A,R₁}(Y))` to `Int_{A ∪ B,R₂}(Y)` whose base change is
`thetaOverConfigurations`; its components are the morphisms of `R_c` that `E`, full and faithful,
carries to those over `R_k`. -/
noncomputable def thetaOver :
    Contraction.MapOver ((Y.interactions A R₁).interactions B R₂).over
      (Y.interactions (A ∪ B) R₂).over :=
  Contraction.MapOver.ofBaseChange toConfigurationsFullyFaithful
    (Y.thetaOverConfigurations A B R₁ R₂ hY ha)

/-- **Theorem 4.24(i) over `R_c`**: under (a) and (b), `Θ` read over `R_c` is an equivalence, as
the two readings, the second stage of the reading and `Θ` are. -/
theorem thetaOver_isEquivalence (hb : (stellarSystem.{u, v} Symbol).CoveringOn L (A ∩ B) R₁) :
    (Y.thetaOver A B R₁ R₂ hY ha).functor.IsEquivalence := by
  have : ((Y.interactions A R₁).readingOver B R₂).functor.IsEquivalence :=
    (Y.interactions A R₁).isEquivalence_reading B R₂
  have := Y.thetaExecutionsMap_isEquivalence A B R₁ R₂
  have h1 := (stellarSystem.{u, v} Symbol).stagingMap_isEquivalence stellarSystem_typesKept
    stellarSystem_natural stellarSystem_local stellarSystem_staged hY ha hb
  have h2 := Y.isEquivalence_reading (A ∪ B) R₂
  exact (((Y.interactions A R₁).readingOver B R₂).functor.asEquivalence.symm.trans
    ((Y.thetaExecutionsMap A B R₁ R₂).functor.asEquivalence.symm.trans
      ((Y.thetaStaging A B R₁ R₂ hY ha).functor.asEquivalence.trans
        (Y.reading (A ∪ B) R₂).asEquivalence))).isEquivalence_functor

/-- `Θ` read over `R_c` keeps weights and degrees, as the readings, their inverses, the second
stage of the reading and `Θ` do. -/
theorem thetaOver_keeps : (Y.thetaOver A B R₁ R₂ hY ha).Keeps := by
  have : ((Y.interactions A R₁).readingOver B R₂).functor.IsEquivalence :=
    (Y.interactions A R₁).isEquivalence_reading B R₂
  have := Y.thetaExecutionsMap_isEquivalence A B R₁ R₂
  exact Contraction.MapOver.ofBaseChange_keeps _ Function.injective_id
    ((MapOver.quasiInverse_keeps ((Y.interactions A R₁).readingOver_keeps B R₂)).comp
      ((MapOver.quasiInverse_keeps (ContractionSystem.intMap_keeps (Y.readingOver A R₁)
        stellarSystem_natural _ (Y.readingOver_keeps A R₁))).comp
        (((stellarSystem.{u, v} Symbol).stagingMap_keeps stellarSystem_typesKept
          stellarSystem_natural stellarSystem_local stellarSystem_staged hY ha).comp
          (Y.readingOver_keeps (A ∪ B) R₂))))

/-- **Through the readings, the functor of `Θ` read over `R_c` is that of `Θ`**, as functors: the
second stage of the reading, the reading of `Int_{B,R₂}(Int_{A,R₁}(Y))` and `thetaOver` compose
to `Θ` followed by the reading of `Int_{A ∪ B,R₂}(Y)`, up to the units of the two maps back. -/
noncomputable def thetaOverIso :
    (Y.thetaExecutionsMap A B R₁ R₂).functor ⋙ ((Y.interactions A R₁).readingOver B R₂).functor ⋙
        (Y.thetaOver A B R₁ R₂ hY ha).functor ≅
      (Y.thetaStaging A B R₁ R₂ hY ha).functor ⋙ (Y.readingOver (A ∪ B) R₂).functor :=
  have : ((Y.interactions A R₁).readingOver B R₂).functor.IsEquivalence :=
    (Y.interactions A R₁).isEquivalence_reading B R₂
  have := Y.thetaExecutionsMap_isEquivalence A B R₁ R₂
  Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        ((Y.interactions A R₁).readingOver B R₂).functor.asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Y.thetaExecutionsMap A B R₁ R₂).functor.asEquivalence.unitIso.symm _
        ≪≫ Functor.leftUnitor _

end StellarList.GroupoidOver

namespace StellarList.Programme

variable {Symbol : Type u}

/-- `X ≃ X`, by the identity map over `R_c`. -/
theorem Equivalent.refl (X : StellarList.Programme.{u, v, x, x'} Symbol) : X.Equivalent X :=
  ⟨Contraction.MapOver.id _, inferInstanceAs (𝟭 _).IsEquivalence,
    Contraction.MapOver.Keeps.id, rfl⟩

/-- If `X ≃ Y`, then `Y ≃ X`, by the inverse of the map over `R_c`. -/
theorem Equivalent.symm {X : StellarList.Programme.{u, v, x, x'} Symbol}
    {Y : StellarList.Programme.{u, v, y, y'} Symbol} (h : X.Equivalent Y) : Y.Equivalent X := by
  obtain ⟨G, hG, hk, hR⟩ := h
  exact ⟨G.quasiInverse _ G.functor.asEquivalence.counitIso,
    G.functor.asEquivalence.symm.isEquivalence_functor, MapOver.quasiInverse_keeps hk, hR.symm⟩

/-- If `X ≃ Y` and `Y ≃ Z`, then `X ≃ Z`, by the composite of the maps over `R_c`. -/
theorem Equivalent.trans {X : StellarList.Programme.{u, v, x, x'} Symbol}
    {Y : StellarList.Programme.{u, v, y, y'} Symbol}
    {Z : StellarList.Programme.{u, v, z, z'} Symbol} (h : X.Equivalent Y) (h' : Y.Equivalent Z) :
    X.Equivalent Z := by
  obtain ⟨G, hG, hk, hR⟩ := h
  obtain ⟨G', hG', hk', hR'⟩ := h'
  exact ⟨G.comp G', (G.functor.asEquivalence.trans G'.functor.asEquivalence).isEquivalence_functor,
    hk.comp hk', hR.trans hR'⟩

/-- **The labels of a programme are covering on every set of symbols relative to its
requirement** (Theorem 4.24, (b)): a label complementary to a label of `X` lies in `Req(X)`, by
the representation invariant. -/
theorem coveringOn_requirement (X : StellarList.Programme.{u, v, x, x'} Symbol) (H : Set Symbol) :
    (stellarSystem.{u, v} Symbol).CoveringOn X.toGroupoidOver.allLabels H X.requirement := by
  intro a ha b _ hab _
  obtain ⟨y, hy⟩ := Set.mem_iUnion.1 ha
  exact Or.inr (X.presented_labels_subset y ⟨a, hy, hab.symm⟩)

/-- **`(X_A)_B ≃ X_{A ∪ B}`** (Paper I at main e351704d, Theorem 4.24, STR-066), for every
programme: `Θ` read over `R_c` with `R₁ = R₂ = Req(X)` and `L` the labels of `X`, for which (a)
holds trivially and (b) by the representation invariant. -/
theorem equivalent_execution_execution (X : StellarList.Programme.{u, v, x, x'} Symbol)
    (A B : Set Symbol) : ((X.execution A).execution B).Equivalent (X.execution (A ∪ B)) :=
  ⟨X.toGroupoidOver.thetaOver A B X.requirement X.requirement X.toGroupoidOver.overTypes_allLabels
      ⟨fun _ h => h.1.1, fun _ h => h.1.1⟩,
    X.toGroupoidOver.thetaOver_isEquivalence A B _ _ _ _ (X.coveringOn_requirement _),
    X.toGroupoidOver.thetaOver_keeps A B _ _ _ _, rfl⟩

/-- **`X_∅ ≃ X`** (Paper I at main e351704d, Theorem 4.24, STR-066), for every programme: by
Lemma 4.19 (STR-062) for the selection `(∅, Req(X))`, at which no type is on `∅`, `ι_X` over
`R_c` is an equivalence that keeps weights and degrees, and `Req(X_∅) = Req(X)`. -/
theorem equivalent_execution_empty (X : StellarList.Programme.{u, v, x, x'} Symbol) :
    (X.execution ∅).Equivalent X := by
  have h0 : ∀ (w : X.toGroupoidOver.overConfigurations.Obj)
      (r : (X.toGroupoidOver.overConfigurations.over.proj.obj w).S),
      (stellarSystem.{u, v} Symbol).typ (X.toGroupoidOver.overConfigurations.over.proj.obj w).C r ∉
        (stellarSystem.{u, v} Symbol).typesOn ∅ := fun _ _ ⟨_, hf, _⟩ => hf
  have h1 := ContractionSystem.lone_isEquivalence stellarSystem_natural stellarSystem_contract_empty
    (ContractionSystem.inert_symbolSelection (W := X.toGroupoidOver.overConfigurations)
      X.requirement h0)
  have h2 := X.toGroupoidOver.isEquivalence_reading ∅ X.requirement
  refine Equivalent.symm ⟨X.toGroupoidOver.loneOver ∅ X.requirement h0, ?_,
    X.toGroupoidOver.loneOver_keeps ∅ X.requirement h0, rfl⟩
  exact ((ContractionSystem.lone stellarSystem_natural stellarSystem_contract_empty
    (ContractionSystem.inert_symbolSelection X.requirement h0)).functor.asEquivalence.trans
      (X.toGroupoidOver.reading ∅ X.requirement).asEquivalence).isEquivalence_functor

/-- **Condition (a) for `X + W`** (Theorem 4.24, the proof of the programme form), with
`R₁ = Req(X)` and `R₂ = Req(X) ∪ Req(W)`, for `W` free of `A` and every `L`: `R₁ ⊆ R₂`, and a
type on `A \ B` in `R₂` is not in `Req(W)`, hence lies in `Req(X)`. -/
theorem stagingConditionA_sum {X W : StellarList.Programme.{u, v, x, x'} Symbol} {A : Set Symbol}
    (hW : W.FreeOf A) (B : Set Symbol) (L : Set (Label Symbol)) :
    (stellarSystem.{u, v} Symbol).StagingConditionA L X.requirement
      (X.requirement ∪ W.requirement) A B :=
  ⟨fun _ h => Or.inl h.1.1, fun a h => h.1.1.elim id fun hw => by
    obtain ⟨f, hf, hs⟩ := h.1.2
    exact absurd hs (hW a hw f hf.1)⟩

/-- **Condition (b) for `X + W`** (Theorem 4.24, the proof of the programme form), for `W` free of
`A`: a label of `X + W` on `A ∩ B` is a label of `X`, as no label of `W` is a literal on `A`, so a
label complementary to it lies in `Req(X)` by the representation invariant. -/
theorem coveringOn_sum {X W : StellarList.Programme.{u, v, x, x'} Symbol} {A : Set Symbol}
    (hW : W.FreeOf A) (B : Set Symbol) :
    (stellarSystem.{u, v} Symbol).CoveringOn (X.sum W).toGroupoidOver.allLabels (A ∩ B)
      X.requirement := by
  intro a ha b _ hab haT
  obtain ⟨y, hy⟩ := Set.mem_iUnion.1 ha
  rcases y with y | w
  · exact Or.inr (X.presented_labels_subset y ⟨a, hy, hab.symm⟩)
  · exact absurd ((stellarSystem.{u, v} Symbol).typesOn_mono Set.inter_subset_left haT)
      (hW.label_notMem_typesOn w hy)

variable (X W : StellarList.Programme.{u, v, max (v + 1) (max u v) x, max v x'} Symbol)
  {A : Set Symbol} (hW : W.FreeOf A) (B : Set Symbol)

/-- **From `Int_B(X_A + W)` to the two stages**: `G_*` at `(B, Req(X) ∪ Req(W))` (Lemma 3.20,
STR-037) of the inclusion with `ι_W` over `R_c` (Corollary 4.23, STR-065), from
`Int_B(X_A + W)` to `Int_{B,R₂}(Int_{A,Req(X)}(X + W))`. -/
noncomputable def sumExecutionsOver :
    Contraction.MapOver (((X.execution A).sum W).execution B).toGroupoidOver.over
      (((X.sum W).toGroupoidOver.interactions A X.requirement).interactions B
        (X.requirement ∪ W.requirement)).over :=
  GroupoidOver.mapInteractions (X := (X.toGroupoidOver.interactions A X.requirement).sum
      W.toGroupoidOver) (X' := (X.toGroupoidOver.sum W.toGroupoidOver).interactions A X.requirement)
    (GroupoidOver.sumInteractions X.toGroupoidOver W.toGroupoidOver A X.requirement
      hW.typ_notMem_typesOn) B (X.requirement ∪ W.requirement)

/-- The map from `Int_B(X_A + W)` to the two stages is an equivalence, as the inclusion with `ι_W`
is one. -/
theorem sumExecutionsOver_isEquivalence : (sumExecutionsOver X W hW B).functor.IsEquivalence :=
  GroupoidOver.mapInteractions_isEquivalence_of
    (X := (X.toGroupoidOver.interactions A X.requirement).sum W.toGroupoidOver)
    (X' := (X.toGroupoidOver.sum W.toGroupoidOver).interactions A X.requirement) _
    (GroupoidOver.sumInteractions_isEquivalence X.toGroupoidOver W.toGroupoidOver A X.requirement
      hW.typ_notMem_typesOn) B _

/-- The map from `Int_B(X_A + W)` to the two stages keeps weights and degrees, as the inclusion
with `ι_W` does. -/
theorem sumExecutionsOver_keeps : (sumExecutionsOver X W hW B).Keeps :=
  GroupoidOver.mapInteractions_keeps (X := (X.toGroupoidOver.interactions A X.requirement).sum
      W.toGroupoidOver) (X' := (X.toGroupoidOver.sum W.toGroupoidOver).interactions A X.requirement)
    B _ (GroupoidOver.sumInteractions_keeps X.toGroupoidOver W.toGroupoidOver A X.requirement
      hW.typ_notMem_typesOn)

/-- **The staging map over `R_c`** (Paper I at main e351704d, Theorem 4.24, STR-066), for `W` free
of `A`: from `Int_B(X_A + W)` to `Int_{A ∪ B}(X + W)`, the map to the two stages followed by `Θ`
read over `R_c`, with `R₁ = Req(X)`, `R₂ = Req(X) ∪ Req(W)` and `L` the labels of `X` and `W`. -/
noncomputable def stagingOver :
    Contraction.MapOver (((X.execution A).sum W).execution B).toGroupoidOver.over
      ((X.sum W).execution (A ∪ B)).toGroupoidOver.over :=
  (sumExecutionsOver X W hW B).comp
    ((X.sum W).toGroupoidOver.thetaOver A B X.requirement (X.requirement ∪ W.requirement)
      (X.sum W).toGroupoidOver.overTypes_allLabels (stagingConditionA_sum hW B _))

/-- **The staging map over `R_c` is an equivalence** (Theorem 4.24, STR-066), for `W` free of `A`:
conditions (a) and (b) hold for `X + W`. -/
theorem stagingOver_isEquivalence : (stagingOver X W hW B).functor.IsEquivalence := by
  have h1 := sumExecutionsOver_isEquivalence X W hW B
  have h2 := (X.sum W).toGroupoidOver.thetaOver_isEquivalence A B X.requirement
    (X.requirement ∪ W.requirement) (X.sum W).toGroupoidOver.overTypes_allLabels
    (stagingConditionA_sum hW B _) (coveringOn_sum hW B)
  exact ((sumExecutionsOver X W hW B).functor.asEquivalence.trans
    ((X.sum W).toGroupoidOver.thetaOver A B X.requirement (X.requirement ∪ W.requirement)
      (X.sum W).toGroupoidOver.overTypes_allLabels
      (stagingConditionA_sum hW B _)).functor.asEquivalence).isEquivalence_functor

/-- **The staging map over `R_c` keeps weights and degrees** (Theorem 4.24, STR-066). -/
theorem stagingOver_keeps : (stagingOver X W hW B).Keeps :=
  (sumExecutionsOver_keeps X W hW B).comp ((X.sum W).toGroupoidOver.thetaOver_keeps A B _ _ _ _)

/-- **`(X_A + W)_B ≃ (X + W)_{A ∪ B}`** (Paper I at main e351704d, Theorem 4.24, STR-066), for `W`
free of `A`: by the staging map over `R_c`, as both requirements are `Req(X) ∪ Req(W)`. -/
theorem equivalent_execution_sum {A : Set Symbol} (hW : W.FreeOf A) (B : Set Symbol) :
    (((X.execution A).sum W).execution B).Equivalent ((X.sum W).execution (A ∪ B)) :=
  ⟨stagingOver X W hW B, stagingOver_isEquivalence X W hW B, stagingOver_keeps X W hW B, rfl⟩

end StellarList.Programme

end Contraction
