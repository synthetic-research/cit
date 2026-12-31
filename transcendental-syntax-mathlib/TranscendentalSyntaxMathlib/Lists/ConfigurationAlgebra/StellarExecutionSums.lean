import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.StellarExecutionMaps
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.StellarSums

/-!
# Sums over `R_c` in stellar resolution

Paper I (Structure) at main e351704d, Corollary 4.23 (STR-065), *Sums*, read over Paper I's `R_c`
on finite types of positions: when no label of `W` is a literal on `A`, the inclusion with `ι_W` is
an equivalence over `R_c`, `Int_{A,R}(X) + W ≃ Int_{A,R}(X + W)`, that keeps weights and degrees,
for every requirement `R`. As in `StellarSums.lean`, `X` and `W` are in universes that execution
keeps, so that `Int_{A,R}(X) + W` is a sum of groupoids in one universe; and that no label of `W` is
a literal on `A` reads: no type of `W` is in `ContractionSystem.typesOn A`.

* `GroupoidOver.loneOver`: the lone instances `ι_W` over `R_c`, whose base change to `R_k` is
  `ι_W` over `R_k` followed by the reading (`GroupoidOver.loneOver_baseChange`); it keeps weights
  and degrees (`GroupoidOver.loneOver_keeps`).
* `GroupoidOver.sumOverConfigurations`: the identity functor, from the sum of the base changes of
  `X` and `W` to the base change of `X + W`, a map over `R_k` that carries the inclusions over `R_k`
  to the base changes of the inclusions over `R_c` (`GroupoidOver.inl_comp_sumOverConfigurations`
  and `GroupoidOver.inr_comp_sumOverConfigurations`).
* `GroupoidOver.sumInteractions`: the inclusion with `ι_W` over `R_c`, `G_*` of the inclusion of
  `X` on `Int_{A,R}(X)` and `ι_W` followed by `G_*` of the inclusion of `W` on `W`. Through the
  readings its functor is that of the inclusion with `ι_W` over `R_k` followed by `Int_{(A,R)}` of
  `sumOverConfigurations`, as functors: the two composites are isomorphic, equal on the two parts
  (`GroupoidOver.sumInteractionsIso`); that this isomorphism is one over `R_k` is not stated. So
  the inclusion is an equivalence (`GroupoidOver.sumInteractions_isEquivalence`), and it keeps
  weights and degrees (`GroupoidOver.sumInteractions_keeps`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`:
`MapOver.baseChange`, `MapOver.baseChange_ofBaseChange` and `MapOver.ofBaseChange`
(`BaseChangeOfMaps.lean`); `GroupoidOver.inlOver` and `GroupoidOver.inrOver`
(`CharacterInvariance.lean`); `IndexedFamily.PairProperty.pairSets` (`FamilyComponents.lean`);
`GroupoidOver.Bundled.sum`, `GroupoidOver.sum` and `sumGroupoid` (`GroupoidSums.lean`);
`GroupoidOver.Bundled.Obj`, `GroupoidOver.Bundled.groupoid`, `GroupoidOver.Bundled.over`,
`GroupoidOver.baseChange`, `GroupoidOver.degree`, `GroupoidOver.proj`, `GroupoidOver.weight`,
`MapOver`, `MapOver.Keeps`, `MapOver.Keeps.comp`, `MapOver.Keeps.degree`, `MapOver.Keeps.mk`,
`MapOver.Keeps.weight`, `MapOver.comp`, `MapOver.ext`, `MapOver.functor`, `MapOver.id`,
`MapOver.iso` and `MapOver.mk` (`GroupoidsOver.lean`); `IndexedFamily` and `IndexedFamily.groupoid`
(`IndexedFamilies.lean`); and `MapOver.copair`, `MapOver.copair_keeps`, `MapOver.isEquivalence_id`
and `MapOver.isEquivalence_sum` (`MapsOfSums.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`:
`ContractionSystem.GroupoidOver.positionsFunctor`, `ContractionSystem.int` and
`ContractionSystem.intMap` (`Families.lean`); `ContractionSystem.inert_symbolSelection` and
`ContractionSystem.sumLone` (`InertSurvivors.lean`); `ContractionSystem.intMap_comp` and
`ContractionSystem.intMap_isEquivalence` (`MapsAndEquivalences.lean`); `ContractionSystem.Inert`,
`ContractionSystem.lone`, `ContractionSystem.lone_keeps`, `ContractionSystem.symbolSelection` and
`ContractionSystem.typesOn` (`Multiplicities.lean`); and
`ContractionSystem.ConfigurationHom.toEquiv`, `ContractionSystem.Configurations`,
`ContractionSystem.Configurations.C`, `ContractionSystem.Configurations.S`,
`ContractionSystem.MapOver`, `ContractionSystem.hom_ext`,
`ContractionSystem.instGroupoidConfigurations` and `ContractionSystem.typ` (`PartialSystems.lean`).
From `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`: `Label`
(`PlacedLabelledConfiguration.lean`); `StellarList.GroupoidOver.interactions`,
`StellarList.GroupoidOver.isEquivalence_reading`, `StellarList.GroupoidOver.mapInteractions`,
`StellarList.GroupoidOver.mapInteractions_keeps`, `StellarList.GroupoidOver.overConfigurationsMap`,
`StellarList.GroupoidOver.readingOver`, `StellarList.GroupoidOver.readingOver_keeps` and
`StellarList.GroupoidOver.reading_comp_mapInteractions` (`StellarExecutionMaps.lean`);
`StellarList.GroupoidOver` and `StellarList.GroupoidOver.overConfigurations`
(`StellarGroupoids.lean`); `StellarList.GroupoidOver.InteractionGroupoid` and
`StellarList.GroupoidOver.acceptedProperty` (`StellarInteractions.lean`);
`StellarList.GroupoidOver.executions` and `StellarList.GroupoidOver.reading`
(`StellarReading.lean`); `stellarSystem_contract_empty` and `stellarSystem_sumLone_isEquivalence`
(`StellarSums.lean`); `StellarConfiguration` and `stellarSystem` (`StellarSystem.lean`); and
`StellarList`, `StellarList.instGroupoid`, `StellarList.toConfigurations`,
`StellarList.toConfigurationsFullyFaithful` and `stellarSystem_natural`
(`StellarSystemAxioms.lean`). No core declaration is used.
-/

open CategoryTheory
open scoped Classical

universe u v x x'

namespace Contraction

namespace StellarList.GroupoidOver
variable {Symbol : Type u}

/-- The sum `X + W` of two groupoids over `R_c` (`GroupoidOver.Bundled.sum`), as a groupoid
over `R_c`. -/
noncomputable abbrev sum (X W : StellarList.GroupoidOver.{u, v, x, x'} Symbol) :
    StellarList.GroupoidOver.{u, v, x, x'} Symbol :=
  Contraction.GroupoidOver.Bundled.sum X W

end StellarList.GroupoidOver

namespace StellarList.GroupoidOver
variable {Symbol : Type u}
  (X W : StellarList.GroupoidOver.{u, v, max (v + 1) (max u v) x, max v x'} Symbol)
  (A : Set Symbol) (R : Set (Label Symbol))

/-- The inclusion `(inl, id)` of `X` in `X + W`, a map over `R_c`. -/
noncomputable abbrev inlMap :
    Contraction.MapOver X.over (X.sum W).over :=
  Contraction.GroupoidOver.inlOver X.over W.over

/-- The inclusion `(inr, id)` of `W` in `X + W`, a map over `R_c`. -/
noncomputable abbrev inrMap :
    Contraction.MapOver W.over (X.sum W).over :=
  Contraction.GroupoidOver.inrOver X.over W.over

/-- **The base change of a sum is the sum of the base changes**: the
identity functor of `X ⊕ W` is a map over `R_k` from the sum of the base changes of `X` and `W` to
the base change of `X + W`, with identity components. -/
noncomputable def sumOverConfigurations :
    ContractionSystem.MapOver (X.overConfigurations.sum W.overConfigurations)
      (X.sum W).overConfigurations where
  functor := 𝟭 _
  iso := Functor.sumIsoExt
      (F := (X.overConfigurations.sum W.overConfigurations).over.proj)
      (G := (X.sum W).overConfigurations.over.proj)
      (Functor.inlCompSum' _ _ ≪≫
        (Functor.isoWhiskerRight (Functor.inlCompSum' X.over.proj W.over.proj)
          toConfigurations).symm ≪≫ Functor.associator _ _ _)
      (Functor.inrCompSum' _ _ ≪≫
        (Functor.isoWhiskerRight (Functor.inrCompSum' X.over.proj W.over.proj)
          toConfigurations).symm ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.leftUnitor _).symm

/-- The inclusion of the base change of `X` in the sum of the base
changes, followed by `sumOverConfigurations`, is the base change of the inclusion of `X` in
`X + W`. -/
theorem inl_comp_sumOverConfigurations :
    (Contraction.GroupoidOver.inlOver X.overConfigurations.over W.overConfigurations.over).comp
      (sumOverConfigurations X W) = overConfigurationsMap (inlMap X W) :=
  Contraction.MapOver.ext rfl fun _ => by
    erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
    exact ContractionSystem.hom_ext (Equiv.ext fun _ => rfl)

/-- The inclusion of the base change of `W` in the sum of the base
changes, followed by `sumOverConfigurations`, is the base change of the inclusion of `W` in
`X + W`. -/
theorem inr_comp_sumOverConfigurations :
    (Contraction.GroupoidOver.inrOver X.overConfigurations.over W.overConfigurations.over).comp
      (sumOverConfigurations X W) = overConfigurationsMap (inrMap X W) :=
  Contraction.MapOver.ext rfl fun _ => by
    erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
    exact ContractionSystem.hom_ext (Equiv.ext fun _ => rfl)

/-- `Int_{(A,R)}` of `sumOverConfigurations`: the map over `R_k` from the
executions of the sum of the base changes of `X` and `W` to the executions of the base change of
`X + W`. -/
noncomputable abbrev sumExecutionsMap :
    ContractionSystem.MapOver
      (ContractionSystem.int stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).symbolSelection R A)
        (X.overConfigurations.sum W.overConfigurations))
      ((X.sum W).executions A R) :=
  ContractionSystem.intMap (sumOverConfigurations X W) stellarSystem_natural
    ((stellarSystem.{u, v} Symbol).symbolSelection R A)

/-- `Int_{(A,R)}` of the base change of the inclusion of `X` is
`Int_{(A,R)}` of the inclusion over `R_k` followed by `sumExecutionsMap` (Lemma 4.11(2),
`ContractionSystem.intMap_comp`). -/
theorem intMap_inl_functor :
    (ContractionSystem.intMap (overConfigurationsMap (inlMap X W)) stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).symbolSelection R A)).functor =
      (ContractionSystem.intMap (Y := X.overConfigurations.sum W.overConfigurations)
          (Contraction.GroupoidOver.inlOver X.overConfigurations.over W.overConfigurations.over)
          stellarSystem_natural ((stellarSystem.{u, v} Symbol).symbolSelection R A)).functor ⋙
        (sumExecutionsMap X W A R).functor := by
  rw [← inl_comp_sumOverConfigurations X W]
  exact congrArg Contraction.MapOver.functor
    (ContractionSystem.intMap_comp (Y := X.overConfigurations.sum W.overConfigurations)
      stellarSystem_natural _ _ _)

/-- `Int_{(A,R)}` of the base change of the inclusion of `W` is
`Int_{(A,R)}` of the inclusion over `R_k` followed by `sumExecutionsMap` (Lemma 4.11(2),
`ContractionSystem.intMap_comp`). -/
theorem intMap_inr_functor :
    (ContractionSystem.intMap (overConfigurationsMap (inrMap X W)) stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).symbolSelection R A)).functor =
      (ContractionSystem.intMap (Y := X.overConfigurations.sum W.overConfigurations)
          (Contraction.GroupoidOver.inrOver X.overConfigurations.over W.overConfigurations.over)
          stellarSystem_natural ((stellarSystem.{u, v} Symbol).symbolSelection R A)).functor ⋙
        (sumExecutionsMap X W A R).functor := by
  rw [← inr_comp_sumOverConfigurations X W]
  exact congrArg Contraction.MapOver.functor
    (ContractionSystem.intMap_comp (Y := X.overConfigurations.sum W.overConfigurations)
      stellarSystem_natural _ _ _)

/-- **The inclusion of `X` through the readings**: the
reading of `X` followed by `G_*` of the inclusion of `X` is `Int_{(A,R)}` of the inclusion over
`R_k`, then `sumExecutionsMap`, then the reading of `X + W`. -/
theorem reading_comp_mapInteractions_inlMap :
    X.reading A R ⋙ (mapInteractions (inlMap X W) A R).functor =
      (ContractionSystem.intMap (Y := X.overConfigurations.sum W.overConfigurations)
          (Contraction.GroupoidOver.inlOver X.overConfigurations.over W.overConfigurations.over)
          stellarSystem_natural ((stellarSystem.{u, v} Symbol).symbolSelection R A)).functor ⋙
        ((sumExecutionsMap X W A R).functor ⋙
          (X.sum W).reading A R) :=
  (reading_comp_mapInteractions (inlMap X W) A R).trans
    (congrArg (· ⋙ (X.sum W).reading A R)
      (intMap_inl_functor X W A R))

end StellarList.GroupoidOver

namespace StellarList.GroupoidOver
variable {Symbol : Type u} (W : StellarList.GroupoidOver.{u, v, x, x'} Symbol)
  (A : Set Symbol) (R : Set (Label Symbol))
  (hW : ∀ (w : W.overConfigurations.Obj) (r : (W.overConfigurations.over.proj.obj w).S),
    (stellarSystem.{u, v} Symbol).typ (W.overConfigurations.over.proj.obj w).C r ∉
      (stellarSystem.{u, v} Symbol).typesOn A)

/-- **The lone instances over `R_c`** (Paper I at main e351704d, Lemma 4.19, STR-062): when no label
of `W` is a literal on `A`, the map `ι_W` over `R_c` from `W` to `Int_{A,R}(W)`. An object goes
to its lone instance, with no link, read as an interaction: the functor is that of
`ContractionSystem.lone` followed by the reading. The components of its natural isomorphism are the
morphisms of `R_c` that `E`, full and faithful, carries to those of `ι_W` over `R_k` followed by
the reading, the bijections `r ↦ (1, r)`. -/
noncomputable def loneOver : Contraction.MapOver W.over (W.interactions A R).over :=
  Contraction.MapOver.ofBaseChange toConfigurationsFullyFaithful
    ((ContractionSystem.lone stellarSystem_natural stellarSystem_contract_empty
      (ContractionSystem.inert_symbolSelection R hW)).comp (W.readingOver A R))

/-- **`ι_W` over `R_c` is `ι_W` over `R_k` through the reading**: the base
change of `loneOver` to `R_k` is `ContractionSystem.lone` followed by the reading. -/
theorem loneOver_baseChange :
    (loneOver W A R hW).baseChange toConfigurations id =
      (ContractionSystem.lone stellarSystem_natural stellarSystem_contract_empty
        (ContractionSystem.inert_symbolSelection R hW)).comp (W.readingOver A R) :=
  Contraction.MapOver.baseChange_ofBaseChange _ _

/-- `ι_W` over `R_c` keeps weights and degrees (Paper I at main e351704d, Lemma 4.19,
STR-062). -/
theorem loneOver_keeps : (loneOver W A R hW).Keeps :=
  have h := (ContractionSystem.lone_keeps stellarSystem_natural stellarSystem_contract_empty
    (ContractionSystem.inert_symbolSelection R hW)).comp (W.readingOver_keeps A R)
  ⟨h.weight, h.degree⟩

end StellarList.GroupoidOver

namespace StellarList.GroupoidOver
variable {Symbol : Type u}
  (X W : StellarList.GroupoidOver.{u, v, max (v + 1) (max u v) x, max v x'} Symbol)
  (A : Set Symbol) (R : Set (Label Symbol))
  (hW : ∀ (w : W.overConfigurations.Obj) (r : (W.overConfigurations.over.proj.obj w).S),
    (stellarSystem.{u, v} Symbol).typ (W.overConfigurations.over.proj.obj w).C r ∉
      (stellarSystem.{u, v} Symbol).typesOn A)

/-- **The lone instances of `W` through the readings**:
`ι_W` over `R_c` followed by `G_*` of the inclusion of `W` is `ι_W` over `R_k` followed by
`Int_{(A,R)}` of the inclusion over `R_k`, then `sumExecutionsMap`, then the reading of `X + W`. -/
theorem loneOver_comp_mapInteractions_inrMap :
    (loneOver W A R hW).functor ⋙ (mapInteractions (inrMap X W) A R).functor =
      ((ContractionSystem.lone stellarSystem_natural stellarSystem_contract_empty
          (ContractionSystem.inert_symbolSelection R hW)).comp
        (ContractionSystem.intMap (Y := X.overConfigurations.sum W.overConfigurations)
          (Contraction.GroupoidOver.inrOver X.overConfigurations.over W.overConfigurations.over)
          stellarSystem_natural ((stellarSystem.{u, v} Symbol).symbolSelection R A))).functor ⋙
        ((sumExecutionsMap X W A R).functor ⋙
          (X.sum W).reading A R) :=
  congrArg ((ContractionSystem.lone stellarSystem_natural stellarSystem_contract_empty
      (ContractionSystem.inert_symbolSelection R hW)).functor ⋙ ·)
    ((reading_comp_mapInteractions (inrMap X W) A R).trans
      (congrArg (· ⋙ (X.sum W).reading A R)
        (intMap_inr_functor X W A R)))

/-- **The inclusion with `ι_W` over `R_c`** (Paper I at main e351704d, Corollary 4.23, STR-065,
read over `R_c`): the map `Int_{A,R}(X) + W → Int_{A,R}(X + W)` over `R_c` that is `G_*` of the
inclusion of `X` on `Int_{A,R}(X)`, and `ι_W` followed by `G_*` of the inclusion of `W` on
`W`. -/
noncomputable def sumInteractions :
    Contraction.MapOver ((X.interactions A R).over.sum W.over)
      ((X.sum W).interactions A R).over :=
  Contraction.MapOver.copair (mapInteractions (inlMap X W) A R)
    ((loneOver W A R hW).comp (mapInteractions (inrMap X W) A R))

/-- The inclusion with `ι_W` over `R_c` keeps weights and degrees. -/
theorem sumInteractions_keeps : (sumInteractions X W A R hW).Keeps :=
  Contraction.MapOver.copair_keeps
    (mapInteractions_keeps (G := inlMap X W) A R ⟨fun _ => rfl, fun _ => rfl⟩)
    ((loneOver_keeps W A R hW).comp
      (mapInteractions_keeps (G := inrMap X W) A R ⟨fun _ => rfl, fun _ => rfl⟩))

/-- The inclusion with `ι_W` over `R_k`, `ContractionSystem.sumLone`, for
the base changes of `X` and `W`. -/
noncomputable abbrev sumLoneConfigurations :
    ContractionSystem.MapOver
      ((ContractionSystem.int stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).symbolSelection R A) X.overConfigurations).sum
        W.overConfigurations)
      (ContractionSystem.int stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).symbolSelection R A)
        (X.overConfigurations.sum W.overConfigurations)) :=
  ContractionSystem.sumLone stellarSystem_natural stellarSystem_contract_empty
    (X := X.overConfigurations) (ContractionSystem.inert_symbolSelection R hW)

/-- **The inclusion with `ι_W` over `R_c` is the one over `R_k` through the
readings**: the sum of the reading of `X` and the identity of `W`, followed by `sumInteractions`,
is isomorphic to `sumLoneConfigurations` followed by `sumExecutionsMap` and the reading of `X + W`,
by the equalities `reading_comp_mapInteractions_inlMap` and `loneOver_comp_mapInteractions_inrMap`
on the two parts. -/
noncomputable def sumInteractionsIso :
    (X.reading A R).sum (𝟭 W.Obj) ⋙ (sumInteractions X W A R hW).functor ≅
      (sumLoneConfigurations X W A R hW).functor ⋙
        ((sumExecutionsMap X W A R).functor ⋙
          (X.sum W).reading A R) :=
  Functor.sumIsoExt (eqToIso (reading_comp_mapInteractions_inlMap X W A R))
    (eqToIso (loneOver_comp_mapInteractions_inrMap X W A R hW))

/-- **Sums over `R_c`** (Paper I at main e351704d, Corollary 4.23, STR-065, read
over `R_c`): when no label of `W` is a literal on `A`, the inclusion with `ι_W` over `R_c` is an
equivalence, `Int_{A,R}(X) + W ≃ Int_{A,R}(X + W)`, for every requirement `R`. Through the
readings it is the inclusion with `ι_W` over `R_k` (`stellarSystem_sumLone_isEquivalence`)
followed by `sumExecutionsMap`, and both are equivalences. -/
theorem sumInteractions_isEquivalence : (sumInteractions X W A R hW).functor.IsEquivalence := by
  have : (sumOverConfigurations X W).functor.IsEquivalence :=
    inferInstanceAs (𝟭 (X.Obj ⊕ W.Obj)).IsEquivalence
  have hT : (sumExecutionsMap X W A R).functor.IsEquivalence :=
    ContractionSystem.intMap_isEquivalence stellarSystem_natural _ (sumOverConfigurations X W)
  have hS : (sumLoneConfigurations X W A R hW).functor.IsEquivalence :=
    Contraction.stellarSystem_sumLone_isEquivalence (R := R) (X := X.overConfigurations)
      (W := W.overConfigurations) hW
  have hF : ((X.reading A R).sum (𝟭 W.Obj) ⋙
      (sumInteractions X W A R hW).functor).IsEquivalence :=
    (((sumLoneConfigurations X W A R hW).functor.asEquivalence.trans
      ((sumExecutionsMap X W A R).functor.asEquivalence.trans
        ((X.sum W).reading A R).asEquivalence)).changeFunctor
          (sumInteractionsIso X W A R hW).symm).isEquivalence_functor
  have : (X.readingOver A R).functor.IsEquivalence := X.isEquivalence_reading A R
  have hρ : ((X.reading A R).sum (𝟭 W.Obj)).IsEquivalence :=
    Contraction.MapOver.isEquivalence_sum (φ := X.readingOver A R)
      (ψ := Contraction.MapOver.id W.overConfigurations.over)
  exact Functor.isEquivalence_of_comp_left ((X.reading A R).sum (𝟭 W.Obj)) _

end StellarList.GroupoidOver

end Contraction
