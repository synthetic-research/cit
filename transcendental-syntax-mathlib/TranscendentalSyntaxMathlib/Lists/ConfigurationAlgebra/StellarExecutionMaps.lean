import TranscendentalSyntaxMathlib.Algebra.BaseChangeOfMaps
import TranscendentalSyntaxMathlib.ContractionSystems.MapsAndEquivalences
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.StellarReading

/-!
# Executions of programmes over `R_c` and their maps

Paper I (Structure) at main e351704d: Proposition 3.16 (STR-033), Definition 3.19 (STR-036),
*Equivalence over `R_c`*, and Lemma 3.20 (STR-037), *Execution respects equivalence*, for the
groupoids over Paper I's `R_c` on finite types of positions. The interactions are those of the
stellar reading (Lemma 4.12, STR-055, `StellarReading.lean`), and the proofs go through its
equivalence with the executions over `R_k` of stellar resolution.

* `GroupoidOver.interactions`: the groupoid `Int_{A,R}(X)` over `R_c`, with the functor `res` and
  the weights and degrees of the interactions. The reading is a map over `R_k` from
  `Int_{(A,R)}(X)` to its base change (`GroupoidOver.readingOver`), an equivalence
  (`GroupoidOver.isEquivalence_reading`) that keeps weights and degrees
  (`GroupoidOver.readingOver_keeps`).
* `GroupoidOver.mapInteractions`: the map `G_*` over `R_c` of a map `(G, a)` over `R_c`. It keeps
  the instances, applies `G` to the object at each, and moves the links along
  `(v, r) ↦ (v, a_{x_v}(r))`; on morphisms, `G_*(φ, g) = (φ, (G g_v)_v)`; its natural isomorphism
  is through `res` (`GroupoidOver.mapInteractionsRes`). Through the readings it is `Int_{(A,R)}` of
  the base change of `(G, a)` to `R_k`, by definition as functors
  (`GroupoidOver.reading_comp_mapInteractions`) and with the natural isomorphisms
  (`GroupoidOver.readingOver_comp_mapInteractions`). So it is an equivalence when the functor of
  `(G, a)` is (`GroupoidOver.mapInteractions_isEquivalence`), and it keeps weights and degrees when
  `(G, a)` does (`GroupoidOver.mapInteractions_keeps`).
* `Programme.execution`: the programme `X_A`, with `Req(X_A) = Req(X)`
  (`Programme.requirement_execution`), whose labels are labels of `X`
  (`Programme.labels_execution_subset`).
* `Programme.Equivalent`: `X ≃ Y`, equivalence over `R_c`; `Programme.Equivalent.execution`:
  `X ≃ Y` gives `X_A ≃ Y_A`, for `X` and `Y` in one universe.

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`: `MapOver.baseChange`
and `MapOver.baseChange_keeps` (`BaseChangeOfMaps.lean`); `IndexedFamily.MarkedPairs`,
`IndexedFamily.MarkedPairs.ext`, `IndexedFamily.MarkedPairs.map`, `IndexedFamily.MarkedPairs.marks`,
`IndexedFamily.MarkedPairs.mk`, `IndexedFamily.MarkedPairs.pairs`,
`IndexedFamily.PairProperty.holds`, `IndexedFamily.PairProperty.pairSets`,
`IndexedFamily.PairProperty.pairSets_map_val`, `IndexedFamily.PairProperty.val_eq_map_of_hom`,
`IndexedFamily.Pos`, `IndexedFamily.posEquiv` and `IndexedFamily.posMap` (`FamilyComponents.lean`);
`GroupoidOver.Bundled.Obj`, `GroupoidOver.Bundled.groupoid`, `GroupoidOver.Bundled.mk`,
`GroupoidOver.Bundled.over`, `GroupoidOver.baseChange`, `GroupoidOver.degree`, `GroupoidOver.mk`,
`GroupoidOver.proj`, `GroupoidOver.weight`, `MapOver`, `MapOver.Keeps`, `MapOver.Keeps.degree`,
`MapOver.Keeps.mk`, `MapOver.Keeps.weight`, `MapOver.comp`, `MapOver.ext`, `MapOver.functor`,
`MapOver.iso` and `MapOver.mk` (`GroupoidsOver.lean`); and `IndexedFamily`, `IndexedFamily.Index`,
`IndexedFamily.decEq`, `IndexedFamily.fintype`, `IndexedFamily.groupoid` and `IndexedFamily.member`
(`IndexedFamilies.lean`). From `TranscendentalSyntaxMathlib/ContractionSystems/`:
`ContractionSystem.Execution.toMarked`, `ContractionSystem.Family`, `ContractionSystem.Family.Pos`,
`ContractionSystem.GroupoidOver.positionsFunctor`, `ContractionSystem.fam`,
`ContractionSystem.famMap`, `ContractionSystem.famMapFunctor`, `ContractionSystem.famMapObj`,
`ContractionSystem.famMap_keeps`, `ContractionSystem.int` and `ContractionSystem.intMap`
(`Families.lean`); `ContractionSystem.intMap_isEquivalence` (`MapsAndEquivalences.lean`);
`ContractionSystem.MapOver.pos`, `ContractionSystem.MapOver.pos_naturality`,
`ContractionSystem.Marked.N`, `ContractionSystem.Marked.resEquiv`, `ContractionSystem.Marked.y` and
`ContractionSystem.map_sym2Equiv_comm` (`MarkedMatchings.lean`); `ContractionSystem.symbolSelection`
(`Multiplicities.lean`); and `ContractionSystem.ConfigurationHom.toEquiv`,
`ContractionSystem.Configurations`, `ContractionSystem.Configurations.C`,
`ContractionSystem.Configurations.S`, `ContractionSystem.Configurations.finite`,
`ContractionSystem.MapOver`, `ContractionSystem.hom_ext`,
`ContractionSystem.instGroupoidConfigurations`, `ContractionSystem.isoMk`,
`ContractionSystem.transport`, `ContractionSystem.transport_refl`, `Unmatched` and `sym2Equiv`
(`PartialSystems.lean`). From `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`: `Label`,
`Label.Complementary`, `Label.mk` and `PlacedLabelledList.label`
(`PlacedLabelledConfiguration.lean`); `StellarList.GroupoidOver`, `StellarList.GroupoidOver.list`,
`StellarList.GroupoidOver.overConfigurations`, `StellarList.Programme`,
`StellarList.Programme.casesOn`, `StellarList.Programme.mk`, `StellarList.Programme.one_le_degree`,
`StellarList.Programme.presented_labels_subset`, `StellarList.Programme.requirement`,
`StellarList.Programme.toGroupoidOver`, `StellarList.labels` and `StellarList.presented`
(`StellarGroupoids.lean`); `StellarList.GroupoidOver.AcceptedOn`,
`StellarList.GroupoidOver.Admissible`, `StellarList.GroupoidOver.CompleteOn`,
`StellarList.GroupoidOver.Connected`, `StellarList.GroupoidOver.InteractionGroupoid`,
`StellarList.GroupoidOver.IsInteraction`, `StellarList.GroupoidOver.Solvable`,
`StellarList.GroupoidOver.acceptedOn_occurrenceMap_iff`,
`StellarList.GroupoidOver.acceptedProperty`,
`StellarList.GroupoidOver.finite_hom_interactionGroupoid`,
`StellarList.GroupoidOver.interactionDegree`,
`StellarList.GroupoidOver.interactionDegree_eq_of_hom`,
`StellarList.GroupoidOver.interactionWeight`,
`StellarList.GroupoidOver.interactionWeight_eq_of_hom`, `StellarList.GroupoidOver.occurrenceMap`,
`StellarList.GroupoidOver.residualFunctor`, `StellarList.GroupoidOver.residualHom` and
`StellarList.GroupoidOver.solvable_of_mem` (`StellarInteractions.lean`);
`StellarList.GroupoidOver.degree_executions`, `StellarList.GroupoidOver.essSurj_reading`,
`StellarList.GroupoidOver.executions`, `StellarList.GroupoidOver.reading`,
`StellarList.GroupoidOver.readingFullyFaithful`, `StellarList.GroupoidOver.resEquiv_eq`,
`StellarList.GroupoidOver.res_execution` and `StellarList.GroupoidOver.weight_executions`
(`StellarReading.lean`); `StellarConfiguration` and `stellarSystem` (`StellarSystem.lean`); and
`StellarList`, `StellarList.Hom`, `StellarList.Hom.ext`, `StellarList.Hom.toEquiv`, `StellarList.S`,
`StellarList.instGroupoid`, `StellarList.list`, `StellarList.toConfigurations` and
`stellarSystem_natural` (`StellarSystemAxioms.lean`). No core declaration is used.
-/

open CategoryTheory
open scoped Classical

universe u v x x' y y'

namespace Contraction

namespace StellarList.GroupoidOver
variable {Symbol : Type u} (X : StellarList.GroupoidOver.{u, v, x, x'} Symbol)
  (A : Set Symbol) (R : Set (Label Symbol))

/-- **`Int_{A,R}(X)` as a groupoid over `R_c`** (Paper I at main e351704d, Definition 3.15,
STR-032, and Proposition 3.14(3), STR-031): the groupoid of the interactions of `X` accepted on `A`
relative to `R`, with finite hom-sets, over `R_c` by the residual functor `res`, with the weight
and the degree of each interaction. -/
noncomputable def interactions :
    StellarList.GroupoidOver.{u, v, max (v + 1) x, max v x'} Symbol where
  Obj := X.InteractionGroupoid A R
  finiteHom := X.finite_hom_interactionGroupoid A R
  «over» :=
    { proj := X.residualFunctor A R
      weight := fun a => X.interactionWeight a.obj
      degree := fun a => X.interactionDegree a.obj
      weight_eq_of_hom := fun g => X.interactionWeight_eq_of_hom g.hom
      degree_eq_of_hom := fun g => X.interactionDegree_eq_of_hom g.hom }

/-- The isomorphism of `R_k` at an execution `e`: the residual of `e` is `E` of the
residual of its reading, with the identity on positions (`res_execution`). -/
noncomputable def readingIso (e : (X.executions A R).Obj) :
    (X.executions A R).over.proj.obj e ≅
      toConfigurations.obj ((X.residualFunctor A R).obj ((X.reading A R).obj e)) :=
  ContractionSystem.isoMk (Equiv.refl _)
    (((stellarSystem.{u, v} Symbol).transport_refl _).trans (X.res_execution A R e))

/-- **The stellar reading as a map over `R_k`** (Paper I at main e351704d, Lemma 4.12, STR-055):
the reading of the executions `Int_{(A,R)}(X)` as interactions, with the natural isomorphism
`readingIso` from the residual of each execution to `E` of the residual of its reading. -/
noncomputable def readingOver :
    ContractionSystem.MapOver (X.executions A R) (X.interactions A R).overConfigurations where
  functor := X.reading A R
  iso := NatIso.ofComponents (X.readingIso A R)
    fun f => ContractionSystem.hom_ext (Equiv.ext fun o =>
      congrArg (fun s => s o) (X.resEquiv_eq A R f))

/-- The stellar reading is an equivalence: it is full and faithful
(`readingFullyFaithful`) and essentially surjective (`essSurj_reading`). -/
instance isEquivalence_reading : (X.reading A R).IsEquivalence where
  faithful := (X.readingFullyFaithful A R).faithful
  full := (X.readingFullyFaithful A R).full
  essSurj := inferInstance

/-- The stellar reading keeps weights and degrees (`weight_executions` and
`degree_executions`). -/
theorem readingOver_keeps : (X.readingOver A R).Keeps :=
  ⟨fun e => (X.weight_executions A R e).symm, fun e => (X.degree_executions A R e).symm⟩

end StellarList.GroupoidOver

namespace StellarList.GroupoidOver
variable {Symbol : Type u} {X X' : StellarList.GroupoidOver.{u, v, x, x'} Symbol}
  (G : Contraction.MapOver X.over X'.over) (A : Set Symbol) (R : Set (Label Symbol))

/-- The base change to `R_k` of a map `(G, a)` over `R_c`, along `E` and
the identity of weights. -/
noncomputable abbrev overConfigurationsMap :
    ContractionSystem.MapOver X.overConfigurations X'.overConfigurations :=
  MapOver.baseChange toConfigurations id G

/-- Moving a set of links of a family `F` along the bijection
`(v, r) ↦ (v, a_{x_v}(r))` of a map `(G, a)` over `R_c` is moving it along the positions of the
image of `F` under the base change of `(G, a)` to `R_k` (`ContractionSystem.famMap`). -/
theorem image_sym2_occurrenceMap (F : ContractionSystem.Family X.overConfigurations)
    (N : Finset (Sym2 F.Pos)) :
    N.image (Sym2.map (occurrenceMap (F := F)
      (F' := ContractionSystem.famMapObj (overConfigurationsMap G) F)
      (Equiv.refl _) fun v => G.iso.hom.app (F.member v))) =
      N.map (sym2Equiv ((ContractionSystem.famMap (overConfigurationsMap G)).pos F)).toEmbedding :=
  (Finset.map_eq_image
    (sym2Equiv ((ContractionSystem.famMap (overConfigurationsMap G)).pos F)).toEmbedding N).symm

/-- **`G_*` on objects** (Paper I at main e351704d, Lemma 3.20, STR-037): an interaction
accepted on `A` relative to `R` goes to the interaction with the same instances, `G` applied to the
object at each, and its links moved along `(v, r) ↦ (v, a_{x_v}(r))`; it is accepted by Lemma 3.13
(`acceptedOn_occurrenceMap_iff`). -/
noncomputable def mapInteractionsObj (a : X.InteractionGroupoid A R) :
    X'.InteractionGroupoid A R :=
  Functor.elementsMk _ (ContractionSystem.famMapObj (overConfigurationsMap G) a.obj)
    ⟨⟨a.val.1.pairs.map
        (sym2Equiv ((ContractionSystem.famMap (overConfigurationsMap G)).pos a.obj)).toEmbedding,
      fun _ => ()⟩,
      (acceptedOn_occurrenceMap_iff (F := a.obj)
        (F' := ContractionSystem.famMapObj (overConfigurationsMap G) a.obj) (φ := Equiv.refl _)
        (s := fun v => G.iso.hom.app (a.obj.member v)) (image_sym2_occurrenceMap G a.obj _) A R).2
          a.val.2⟩

/-- Moving links along a morphism of families commutes with moving them
along the positions of the image under the base change of a map `(G, a)` over `R_c`. -/
theorem links_map_naturality {F F' : ContractionSystem.Family X.overConfigurations} (f : F ⟶ F')
    (N : Finset (Sym2 F.Pos)) :
    (N.map (sym2Equiv
        ((ContractionSystem.famMap (overConfigurationsMap G)).pos F)).toEmbedding).image
        (Sym2.map (IndexedFamily.posMap X'.overConfigurations.positionsFunctor
          ((ContractionSystem.famMapFunctor (overConfigurationsMap G)).map f))) =
      (N.image (Sym2.map (IndexedFamily.posMap X.overConfigurations.positionsFunctor f))).map
        (sym2Equiv ((ContractionSystem.famMap (overConfigurationsMap G)).pos F')).toEmbedding :=
  ((Finset.map_eq_image (sym2Equiv (IndexedFamily.posEquiv
      X'.overConfigurations.positionsFunctor
      ((ContractionSystem.famMapFunctor (overConfigurationsMap G)).map f))).toEmbedding
        _).symm.trans
    (ContractionSystem.map_sym2Equiv_comm _ _ _ _
      (fun o => (ContractionSystem.famMap (overConfigurationsMap G)).pos_naturality f o) N)).trans
    (congrArg (fun M => M.map
      (sym2Equiv ((ContractionSystem.famMap (overConfigurationsMap G)).pos F')).toEmbedding)
      (Finset.map_eq_image (sym2Equiv (IndexedFamily.posEquiv
        X.overConfigurations.positionsFunctor f)).toEmbedding N))

/-- **`G_*` on morphisms** (Paper I at main e351704d, Lemma 3.20, STR-037):
`G_*(φ, g) = (φ, (G g_v)_v)`, the image of the morphism of families under the base change of
`(G, a)` to `R_k`. -/
noncomputable def mapInteractionsFunctor :
    X.InteractionGroupoid A R ⥤ X'.InteractionGroupoid A R where
  obj := mapInteractionsObj G A R
  map {_ b} g := Functor.Elements.homMk
    ((ContractionSystem.famMapFunctor (overConfigurationsMap G)).map g.hom)
    (Subtype.ext ((IndexedFamily.PairProperty.pairSets_map_val _ _ _).trans
      (IndexedFamily.MarkedPairs.ext ((links_map_naturality G g.hom _).trans
        (congrArg (fun N => N.map
          (sym2Equiv ((ContractionSystem.famMap (overConfigurationsMap G)).pos b.obj)).toEmbedding)
          (congrArg IndexedFamily.MarkedPairs.pairs
            (IndexedFamily.PairProperty.val_eq_map_of_hom g)).symm)) rfl)))
  map_id _ := Functor.Elements.hom_ext ((ContractionSystem.famMapFunctor _).map_id _)
  map_comp _ _ := Functor.Elements.hom_ext ((ContractionSystem.famMapFunctor _).map_comp _ _)

/-- The morphism of `R_c` from the residual of an interaction to the residual
of its image under `G_*`, by the components of `a` (`residualHom`, Lemma 3.13). -/
noncomputable def mapInteractionsRes (a : X.InteractionGroupoid A R) :
    (X.residualFunctor A R).obj a ⟶ (X'.residualFunctor A R).obj (mapInteractionsObj G A R a) :=
  residualHom (F := a.obj) (F' := ContractionSystem.famMapObj (overConfigurationsMap G) a.obj)
    (φ := Equiv.refl _) (s := fun v => G.iso.hom.app (a.obj.member v))
    (image_sym2_occurrenceMap G a.obj _)
    (X.solvable_of_mem A R a)

/-- **The map `G_*` over `R_c`** (Paper I at main e351704d, Lemma 3.20, STR-037): the functor
`G_*` from `Int_{A,R}(X)` to `Int_{A,R}(X')` of a map `(G, a)` over `R_c`, with its natural
isomorphism through `res`, `mapInteractionsRes`. -/
noncomputable def mapInteractions :
    Contraction.MapOver (X.interactions A R).over (X'.interactions A R).over where
  functor := mapInteractionsFunctor G A R
  iso := NatIso.ofComponents (fun a => (Groupoid.isoEquivHom _ _).symm (mapInteractionsRes G A R a))
    fun g => StellarList.Hom.ext (Equiv.ext fun o => Subtype.ext
      ((ContractionSystem.famMap (overConfigurationsMap G)).pos_naturality g.hom o.1).symm)

/-- **`G_*` is `Int_{(A,R)}` of `(G, a)` through the readings**, as
functors (Paper I at main e351704d, the paragraph after Lemma 3.20): the reading followed by
`G_*` is `Int_{(A,R)}` of the base change of `(G, a)` to `R_k` followed by the reading. It holds
by definition. -/
theorem reading_comp_mapInteractions :
    X.reading A R ⋙ (mapInteractions G A R).functor =
      (ContractionSystem.intMap (overConfigurationsMap G) stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).symbolSelection R A)).functor ⋙ X'.reading A R :=
  rfl

/-- **`G_*` is `Int_{(A,R)}` of `(G, a)` through the
readings**, as maps over `R_k`, with their natural isomorphisms: the reading followed by the base
change of `G_*` is `Int_{(A,R)}` of the base change of `(G, a)` followed by the reading. -/
theorem readingOver_comp_mapInteractions :
    (X.readingOver A R).comp ((mapInteractions G A R).baseChange toConfigurations id) =
      (ContractionSystem.intMap (overConfigurationsMap G) stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).symbolSelection R A)).comp (X'.readingOver A R) :=
  MapOver.ext rfl fun _ => by
    erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
    exact ContractionSystem.hom_ext (Equiv.ext fun _ => Subtype.ext rfl)

/-- **Execution respects equivalence** (Paper I at main e351704d, Lemma 3.20,
STR-037): when the functor of `(G, a)` is an equivalence, so is `G_*`, by `Int_{(A,R)}` of the
base change of `(G, a)` (Lemma 4.11(3), `ContractionSystem.intMap_isEquivalence`) and the
readings. -/
instance mapInteractions_isEquivalence [G.functor.IsEquivalence] :
    (mapInteractions G A R).functor.IsEquivalence := by
  have : (overConfigurationsMap G).functor.IsEquivalence := ‹G.functor.IsEquivalence›
  have h := ContractionSystem.intMap_isEquivalence stellarSystem_natural
    ((stellarSystem.{u, v} Symbol).symbolSelection R A) (overConfigurationsMap G)
  have : (X.reading A R ⋙ (mapInteractions G A R).functor).IsEquivalence := by
    rw [reading_comp_mapInteractions]
    exact ((ContractionSystem.intMap (overConfigurationsMap G) stellarSystem_natural
      ((stellarSystem.{u, v} Symbol).symbolSelection R A)).functor.asEquivalence.trans
        (X'.reading A R).asEquivalence).isEquivalence_functor
  exact Functor.isEquivalence_of_comp_left (X.reading A R) _

/-- `G_*` keeps weights and degrees when `(G, a)` does (Paper I at main e351704d,
Lemma 3.20, STR-037). -/
theorem mapInteractions_keeps {G : Contraction.MapOver X.over X'.over} (hG : G.Keeps) :
    (mapInteractions G A R).Keeps :=
  ⟨fun a => (ContractionSystem.famMap_keeps (overConfigurationsMap G)
      (MapOver.baseChange_keeps _ _ hG)).weight a.obj,
    fun a => (ContractionSystem.famMap_keeps (overConfigurationsMap G)
      (MapOver.baseChange_keeps _ _ hG)).degree a.obj⟩

end StellarList.GroupoidOver

namespace StellarList.Programme
variable {Symbol : Type u} (X : StellarList.Programme.{u, v, x, x'} Symbol) (A : Set Symbol)

/-- **The execution `X_A` of a programme** (Paper I at main e351704d, Definition 3.15 and
Proposition 3.16, STR-032 and STR-033): the groupoid `Int_A(X) = Int_{A,Req(X)}(X)` over `R_c`,
with the functor `res`, the weights and degrees of the interactions, and the requirement `Req(X)`.
It is a programme: an accepted interaction has an instance, so its degree, the sum of the degrees
of the objects at its instances, is at least `1`; and a label presented by a label of a residual is
presented by a label of `X`, so it is in `Req(X)`. -/
noncomputable def execution : StellarList.Programme.{u, v, max (v + 1) x, max v x'} Symbol where
  toGroupoidOver := X.toGroupoidOver.interactions A X.requirement
  requirement := X.requirement
  one_le_degree a := by
    obtain ⟨v₀⟩ := a.val.2.1.1
    exact (X.one_le_degree (a.obj.member v₀)).trans
      (Finset.single_le_sum (f := fun v => X.toGroupoidOver.over.degree (a.obj.member v))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v₀))
  presented_labels_subset a := by
    rintro b ⟨c, ⟨o, rfl⟩, hbc⟩
    exact X.presented_labels_subset (a.obj.member o.1.1) ⟨_, ⟨o.1.2, rfl⟩, hbc⟩

/-- `Req(X_A) = Req(X)` (Paper I at main e351704d, Proposition 3.16, STR-033). -/
theorem requirement_execution : (X.execution A).requirement = X.requirement :=
  rfl

/-- **Every label of `X_A` is a label of `X`** (Paper I at main e351704d,
Proposition 3.16, STR-033): the labels of the residual of an interaction are labels of the lists at
its instances. -/
theorem labels_execution_subset (a : (X.execution A).toGroupoidOver.Obj) :
    ((X.execution A).toGroupoidOver.list a).labels ⊆ ⋃ y, (X.toGroupoidOver.list y).labels := by
  rintro _ ⟨o, rfl⟩
  exact Set.mem_iUnion.2 ⟨a.obj.member o.1.1, o.1.2, rfl⟩

/-- **Equivalence over `R_c`** (Paper I at main e351704d, Definition 3.19, STR-036): `X ≃ Y` when
there is a map `(G, a)` over `R_c` whose functor is an equivalence of groupoids, that keeps weights
and degrees, with `Req(X) = Req(Y)`. -/
def Equivalent (X : StellarList.Programme.{u, v, x, x'} Symbol)
    (Y : StellarList.Programme.{u, v, y, y'} Symbol) : Prop :=
  ∃ G : Contraction.MapOver X.toGroupoidOver.over Y.toGroupoidOver.over,
    G.functor.IsEquivalence ∧ G.Keeps ∧ X.requirement = Y.requirement

/-- **`X ≃ Y` gives `X_A ≃ Y_A`** (Paper I at main e351704d, Lemma 3.20, STR-037, its last
sentence), by `G_*` for the requirement `Req(X) = Req(Y)`. -/
theorem Equivalent.execution {X Y : StellarList.Programme.{u, v, x, x'} Symbol}
    (h : X.Equivalent Y) (A : Set Symbol) : (X.execution A).Equivalent (Y.execution A) := by
  obtain ⟨G, hG, hk, hR⟩ := h
  obtain ⟨Y, R, h1, h2⟩ := Y
  subst hR
  exact ⟨StellarList.GroupoidOver.mapInteractions G A X.requirement,
    StellarList.GroupoidOver.mapInteractions_isEquivalence G A X.requirement,
    StellarList.GroupoidOver.mapInteractions_keeps A X.requirement hk, rfl⟩

end StellarList.Programme

end Contraction
