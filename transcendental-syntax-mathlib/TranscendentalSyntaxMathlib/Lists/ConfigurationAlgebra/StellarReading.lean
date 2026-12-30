import TranscendentalSyntaxMathlib.ContractionSystems.FamiliesOfExecutions
import TranscendentalSyntaxMathlib.ContractionSystems.Multiplicities
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.StellarInteractions

/-!
# The stellar reading

Paper I (Structure) at main 34894def, Lemma 4.12 (STR-055), *The stellar reading*, for the
groupoids over `R_c` on finite types of positions of
`Lists/ConfigurationAlgebra/StellarGroupoids.lean`, read over `R_k` of stellar resolution, with
the interactions of `Lists/ConfigurationAlgebra/StellarInteractions.lean`.

* **The product of a family** (`occurrenceList`, `conf_eq`): the configuration `∏_v C_{x_v}` of a
  family is the class of its occurrence list, the values `e_o` of Definition 3.7 with the
  variables of the members renamed apart, and the labels `ℓ_o`. The product is taken along a
  list of the instances (`values_listProd`); the values of distinct instances share no variable
  (`fst_eq_of_mem_vars_value`), so each product of two factors is the plain gluing of their lists
  (`apart_comap_tagEmbedding`, `glue_comap_tagEmbedding`).
* **Contraction** (`typ_conf`, `givesEquation_of_isPair`, `equations_eq_of_isMatching`,
  `contract_conf`, `contract_conf_eq_none`, `isSome_contract_conf_iff`): the types of the product
  are the labels; along a matching every link gives an equation, and the product contracts exactly
  when the interaction is solvable, to the configuration of its residual `res(Γ)`.
* **Executions and accepted interactions** (`linkMarks`, `symbolSelection_marks_pairTypes`,
  `typ_mem_required_iff`, `acceptedOn_of_isMarked`, `marks_eq_of_isMarked`,
  `isMarked_of_acceptedOn`): the selection `(A, R)` gives a link one mark when its symbol is in
  `A` and requires `R ∩ 𝕋_A`, so an object of `E_(A,R)(Fam(X))` whose links connect its family
  is an interaction accepted on `A` relative to `R`, with the marks `1` on its links, and
  conversely.
* **The reading** (`executions`, `reading`, `readingFullyFaithful`, `ofInteraction`,
  `readingEquiv`, `essSurj_reading`): `Int_{(A,R)}(X)` (`executions`) goes to `Int_{A,R}(X)`
  (`InteractionGroupoid`) by a functor that is full and faithful and a bijection of the objects;
  `E` carries the residual of Definition 3.8 to that of an execution (`res_execution`,
  `proj_obj_executions`, `resEquiv_eq`), and the weights and degrees agree
  (`weight_executions`, `degree_executions`); for a programme, with `R = Req(X)`,
  `X_A = Int_{(A, Req(X))}(X)` (`Programme.reading`).

The paper states the lemma for a groupoid over `R_c`, "such as a programme"; here it holds for
every groupoid over `R_c` on finite types of positions, and the two displays are read as the
reading, a functor that is full, faithful and a bijection of the objects.

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`:
`IndexedFamily.FamConnected`, `IndexedFamily.MarkedPairs`, `IndexedFamily.MarkedPairs.ext`,
`IndexedFamily.MarkedPairs.map`, `IndexedFamily.MarkedPairs.marks`, `IndexedFamily.MarkedPairs.mk`,
`IndexedFamily.MarkedPairs.pairs`, `IndexedFamily.Meets`, `IndexedFamily.PairProperty.holds`,
`IndexedFamily.PairProperty.pairSets`, `IndexedFamily.PairProperty.pairSets_map_val`,
`IndexedFamily.PairProperty.val_eq_map_of_hom`, `IndexedFamily.Pos`, `IndexedFamily.posEquiv` and
`IndexedFamily.posMap` (`FamilyComponents.lean`); `GroupoidOver.Bundled.Obj`,
`GroupoidOver.Bundled.groupoid`, `GroupoidOver.Bundled.over`, `GroupoidOver.degree`,
`GroupoidOver.proj` and `GroupoidOver.weight` (`GroupoidsOver.lean`); `IndexedFamily`,
`IndexedFamily.Index`, `IndexedFamily.decEq`, `IndexedFamily.fintype`, `IndexedFamily.groupoid` and
`IndexedFamily.member` (`IndexedFamilies.lean`); and `Selection`, `Selection.marks` and
`Selection.required` (`Selections.lean`). From `TranscendentalSyntaxMathlib/ContractionSystems/`:
`mem_pairSupport` and `pairSupport` (`ContractionSystem.lean`); `ContractionSystem.Execution`,
`ContractionSystem.Execution.connected`, `ContractionSystem.Execution.mk`,
`ContractionSystem.Execution.toMarked`, `ContractionSystem.Family`, `ContractionSystem.Family.Pos`,
`ContractionSystem.Family.conf`, `ContractionSystem.GroupoidOver.positionsFunctor`,
`ContractionSystem.fam`, `ContractionSystem.int` and `ContractionSystem.typ_prod` (`Families.lean`);
`ContractionSystem.GroupoidOver.decEqPositions`, `ContractionSystem.IsMarked`,
`ContractionSystem.IsMarked.complete`, `ContractionSystem.IsMarked.eq_zero`,
`ContractionSystem.IsMarked.isMatching`, `ContractionSystem.IsMarked.isSome`,
`ContractionSystem.IsMarked.le_marks`, `ContractionSystem.IsMarked.mk`,
`ContractionSystem.IsMarked.one_le`, `ContractionSystem.IsMarked.toMarked`,
`ContractionSystem.Marked.homOfMap`, `ContractionSystem.Marked.isMarked`,
`ContractionSystem.Marked.map_markedPairs` and `ContractionSystem.Marked.markedPairs`
(`FamiliesOfExecutions.lean`); `ContractionSystem.Marked`, `ContractionSystem.Marked.Hom.base`,
`ContractionSystem.Marked.N`, `ContractionSystem.Marked.c`, `ContractionSystem.Marked.contract_eq`,
`ContractionSystem.Marked.ext`, `ContractionSystem.Marked.isMatching`,
`ContractionSystem.Marked.res`, `ContractionSystem.Marked.resEquiv`, `ContractionSystem.Marked.y`
and `ContractionSystem.pairTypes` (`MarkedMatchings.lean`); `ContractionSystem.pairSym`,
`ContractionSystem.pairSym_mk_of_compl` and `ContractionSystem.symbolSelection`
(`Multiplicities.lean`); `ContractionSystem.Compl`, `ContractionSystem.Configurations`,
`ContractionSystem.Configurations.C`, `ContractionSystem.Configurations.S`,
`ContractionSystem.Configurations.finite`, `ContractionSystem.Configurations.mk`,
`ContractionSystem.GroupoidOver`, `ContractionSystem.IsMatching`, `ContractionSystem.IsPair`,
`ContractionSystem.contract`, `ContractionSystem.instGroupoidConfigurations`,
`ContractionSystem.sym`, `ContractionSystem.typ` and `Unmatched` (`PartialSystems.lean`); and
`ContractionSystem.ListPos`, `ContractionSystem.ListPos.exists_tag`,
`ContractionSystem.ListPos.tag`, `ContractionSystem.ListPos.tag_fst_mem`,
`ContractionSystem.ListPos.tag_injective`, `ContractionSystem.listProd`,
`ContractionSystem.mem_productOrder`, `ContractionSystem.prod`, `ContractionSystem.productOrder` and
`ContractionSystem.productOrder_nodup` (`ProductsOfFamilies.lean`). From
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`: `Item.mem_vars_rename`
(`Configuration.lean`); `Label.Complementary.head` (`ForgetLabels.lean`);
`PlacedLabelledList.label_toConfiguration_of_mem` (`LabelledLists.lean`); `Item.head` and
`Item.head_rename` (`Matching.lean`); `PlacedConfiguration`, `PlacedConfiguration.instMul`,
`PlacedConfiguration.mk`, `PlacedConfiguration.mk_mul_mk_of_apart`, `PlacedConfiguration.positions`,
`PlacedList`, `PlacedList.Apart`, `PlacedList.glue`, `PlacedList.item`, `PlacedList.mk` and
`PlacedList.positions` (`PlacedConfiguration.lean`); `Complementary`, `Complementary.symm`,
`PlacedConfiguration.contract`, `PlacedList.contractRep_of_not_solvable`,
`PlacedList.contractRep_of_principal`, `PlacedList.contractWith` and `PlacedList.equations`
(`PlacedContraction.lean`); `Item.IsInstance`, `Item.IsInstance.head_eq`, `Item.IsInstance.trans`,
`Item.isInstance_rename`, `Label`, `Label.Complementary`, `Label.Complementary.sym_eq`,
`Label.Complementary.symm`, `Label.head`, `Label.mk`, `Label.sym`, `PlacedLabelledConfiguration`,
`PlacedLabelledConfiguration.contract_of_values_eq_none`,
`PlacedLabelledConfiguration.contract_of_values_eq_some`, `PlacedLabelledConfiguration.instMul`,
`PlacedLabelledConfiguration.label`, `PlacedLabelledConfiguration.mul_values`,
`PlacedLabelledConfiguration.positions`, `PlacedLabelledConfiguration.residual`,
`PlacedLabelledConfiguration.values`, `PlacedLabelledList.isInstance`, `PlacedLabelledList.label`,
`PlacedLabelledList.mk`, `PlacedLabelledList.toConfiguration` and `PlacedLabelledList.values`
(`PlacedLabelledConfiguration.lean`); `PlacedConfiguration.comap`, `PlacedConfiguration.comap_mk`,
`PlacedConfiguration.map`, `PlacedConfiguration.map_comap`, `PlacedConfiguration.map_mk`,
`PlacedLabelledConfiguration.comap`, `PlacedLabelledConfiguration.comap_values`,
`PlacedLabelledConfiguration.ext_of_eqOn`, `PlacedLabelledConfiguration.map`,
`PlacedLabelledConfiguration.map_values`, `PlacedList.comap`, `PlacedList.item_map_apply`,
`PlacedList.map` and `PlacedList.mem_positions_comap` (`PositionMaps.lean`);
`IndexedFamily.instanceCode`, `IndexedFamily.instanceCode_injective` and
`PlacedConfiguration.mk_rename_of_injective` (`ProgrammeInteractions.lean`);
`StellarList.GroupoidOver`, `StellarList.GroupoidOver.list`,
`StellarList.GroupoidOver.overConfigurations`, `StellarList.Programme`,
`StellarList.Programme.requirement` and `StellarList.Programme.toGroupoidOver`
(`StellarGroupoids.lean`); `StellarList.GroupoidOver.AcceptedOn`,
`StellarList.GroupoidOver.Admissible`, `StellarList.GroupoidOver.CompleteOn`,
`StellarList.GroupoidOver.Connected`, `StellarList.GroupoidOver.GivesEquation`,
`StellarList.GroupoidOver.InteractionGroupoid`, `StellarList.GroupoidOver.IsInteraction`,
`StellarList.GroupoidOver.Required`, `StellarList.GroupoidOver.Solvable`,
`StellarList.GroupoidOver.acceptedProperty`, `StellarList.GroupoidOver.equations`,
`StellarList.GroupoidOver.interactionDegree`, `StellarList.GroupoidOver.interactionWeight`,
`StellarList.GroupoidOver.label`, `StellarList.GroupoidOver.mem_occurrenceValues_positions`,
`StellarList.GroupoidOver.occurrenceValues`, `StellarList.GroupoidOver.principal_unifier`,
`StellarList.GroupoidOver.residual`, `StellarList.GroupoidOver.residualFunctor`,
`StellarList.GroupoidOver.unifier`, `StellarList.GroupoidOver.value` and
`StellarList.Programme.InteractionGroupoid` (`StellarInteractions.lean`); `StellarConfiguration`,
`StellarConfiguration.config`, `StellarConfiguration.contract`,
`StellarConfiguration.contract_eq_none`, `StellarConfiguration.ext`, `StellarConfiguration.mul`,
`StellarConfiguration.mul_config`, `Unmatched.embedding`, `stellarSystem` and `stellarSystem_typ`
(`StellarSystem.lean`); and `StellarConfiguration.exists_contract_eq_some`,
`StellarConfiguration.label_contract`, `StellarList`, `StellarList.Hom.toEquiv`, `StellarList.S`,
`StellarList.instGroupoid`, `StellarList.list`, `StellarList.mem_positions`, `StellarList.mk`,
`StellarList.toConfigurations`, `StellarList.toStellarConfiguration` and `stellarSystem_natural`
(`StellarSystemAxioms.lean`). The core declarations used are `FiniteUnification.Equation`,
`FiniteUnification.Principal`, `FiniteUnification.Solves`, `Item`, `Item.rename`, `Item.subst`,
`Item.term`, `Item.vars`, `Sign`, `Term` and `Term.var`.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification CategoryTheory

open scoped Classical

universe u v x x'

namespace StellarList.GroupoidOver

variable {Symbol : Type u} (X : StellarList.GroupoidOver.{u, v, x, x'} Symbol)

/-! ## The product of a family -/

/-- **The occurrence list** of a family (Definition 3.7, STR-024): on the occurrences, the value
`e_o` and the label `ℓ_o` at each occurrence `o = (v, r)`, the label of `p(x_v)` at `r`. -/
noncomputable def occurrenceList (F : ContractionSystem.Family X.overConfigurations) :
    StellarList.{u, v} Symbol where
  S := F.Pos
  list :=
    { values := X.occurrenceValues F
      label := fun o => (X.list (F.member o.1)).list.label o.2
      isInstance := fun o _ => (Item.isInstance_rename _ _).trans
        ((X.list (F.member o.1)).list.isInstance o.2 ((X.list (F.member o.1)).mem_positions o.2)) }
  mem_positions := X.mem_occurrenceValues_positions F

/-- The variables of the value at an occurrence of an instance `v` are codes of pairs `(v, y)`. -/
theorem exists_pair_eq_of_mem_vars_value {F : ContractionSystem.Family X.overConfigurations}
    {o : F.Pos} {z : ℕ} (h : z ∈ (X.value F o).vars) :
    ∃ y, Nat.pair (IndexedFamily.instanceCode F o.1) y = z := by
  obtain ⟨y, -, hy⟩ := Item.mem_vars_rename.1 h
  exact ⟨y, hy⟩

/-- **The values at two instances share no variable**: a variable of the values at two
occurrences makes their instances equal. -/
theorem fst_eq_of_mem_vars_value {F : ContractionSystem.Family X.overConfigurations}
    {o o' : F.Pos} {z : ℕ} (h : z ∈ (X.value F o).vars) (h' : z ∈ (X.value F o').vars) :
    o.1 = o'.1 := by
  obtain ⟨y, rfl⟩ := X.exists_pair_eq_of_mem_vars_value h
  obtain ⟨y', hy'⟩ := X.exists_pair_eq_of_mem_vars_value h'
  exact IndexedFamily.instanceCode_injective F (Nat.pair_eq_pair.1 hy').1.symm

/-- The values at the occurrences of an instance `v`, read on the positions of `p(x_v)`: the
values of `p(x_v)`, renamed by the code of `v`. -/
theorem comap_occurrenceValues (F : ContractionSystem.Family X.overConfigurations)
    (v : F.Index) :
    (X.occurrenceValues F).comap (Function.Embedding.sigmaMk v) =
      ⟨(X.list (F.member v)).list.values.positions, fun r =>
        ((X.list (F.member v)).list.values.item r).rename
          (Nat.pair (IndexedFamily.instanceCode F v))⟩ :=
  congrArg₂ PlacedList.mk (Finset.ext fun r => iff_of_true
    (Finset.mem_preimage.2 (X.mem_occurrenceValues_positions F _))
    ((X.list (F.member v)).mem_positions r)) rfl

/-- The values at the occurrences of an instance `v`, read on the positions of `p(x_v)`, are a
variant of the values of `p(x_v)`. -/
theorem mk_comap_occurrenceValues (F : ContractionSystem.Family X.overConfigurations)
    (v : F.Index) :
    (PlacedConfiguration.mk (X.occurrenceValues F)).comap (Function.Embedding.sigmaMk v) =
      PlacedConfiguration.mk (X.list (F.member v)).list.values := by
  rw [PlacedConfiguration.comap_mk, X.comap_occurrenceValues F v]
  exact PlacedConfiguration.mk_rename_of_injective _ fun a b h => (Nat.pair_eq_pair.1 h).2

/-- The values of the configuration of the member at an instance are those of its list. -/
theorem values_member (F : ContractionSystem.Family X.overConfigurations) (v : F.Index) :
    (X.overConfigurations.over.proj.obj (F.member v)).C.config.values =
      PlacedConfiguration.mk (X.list (F.member v)).list.values :=
  rfl

/-- The tags of a list of instances, each once, as an embedding into the occurrences. -/
def tagEmbedding (F : ContractionSystem.Family X.overConfigurations) {l : List F.Index}
    (hl : l.Nodup) :
    ContractionSystem.ListPos (fun v => (X.overConfigurations.over.proj.obj (F.member v)).S) l ↪
      F.Pos :=
  ⟨ContractionSystem.ListPos.tag _ l, ContractionSystem.ListPos.tag_injective hl⟩

/-- Side by side, the values at the occurrences of `v` and those at the occurrences of the
instances of `l` are the values at the occurrences of the instances of `v :: l`. -/
theorem glue_comap_tagEmbedding (F : ContractionSystem.Family X.overConfigurations)
    {v : F.Index} {l : List F.Index} (hl : (v :: l).Nodup) :
    (((X.occurrenceValues F).comap (Function.Embedding.sigmaMk v)).map
        Function.Embedding.inl).glue
      (((X.occurrenceValues F).comap (X.tagEmbedding F (List.nodup_cons.1 hl).2)).map
        Function.Embedding.inr) =
      (X.occurrenceValues F).comap (X.tagEmbedding F hl) := by
  have hpos : ∀ o, o ∈ (X.occurrenceValues F).positions := X.mem_occurrenceValues_positions F
  refine congrArg₂ PlacedList.mk (Finset.ext fun q => iff_of_true ?_ ?_) (funext fun q => ?_)
  · rcases q with r | p
    · exact Finset.mem_union_left _
        (Finset.mem_map_of_mem _ (PlacedList.mem_positions_comap.2 (hpos _)))
    · exact Finset.mem_union_right _
        (Finset.mem_map_of_mem _ (PlacedList.mem_positions_comap.2 (hpos _)))
  · exact PlacedList.mem_positions_comap.2 (hpos _)
  · rcases q with r | p
    · have hr : (Sum.inl r : _ ⊕ ContractionSystem.ListPos
            (fun v => (X.overConfigurations.over.proj.obj (F.member v)).S) l) ∈
          (((X.occurrenceValues F).comap (Function.Embedding.sigmaMk v)).map
            Function.Embedding.inl).positions :=
        Finset.mem_map_of_mem Function.Embedding.inl (PlacedList.mem_positions_comap.2 (hpos _))
      rw [ite_eq_left hr]
      exact PlacedList.item_map_apply Function.Embedding.inl _ r
    · have hp : Sum.inr p ∉ (((X.occurrenceValues F).comap (Function.Embedding.sigmaMk v)).map
          Function.Embedding.inl).positions := fun h => by
        obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
        exact Sum.inl_ne_inr ha
      rw [ite_eq_right hp]
      exact PlacedList.item_map_apply Function.Embedding.inr _ p

/-- The values at the occurrences of `v` and those at the occurrences of the instances of `l`
are apart when `v` is not among them. -/
theorem apart_comap_tagEmbedding (F : ContractionSystem.Family X.overConfigurations)
    {v : F.Index} {l : List F.Index} (hl : (v :: l).Nodup) :
    (((X.occurrenceValues F).comap (Function.Embedding.sigmaMk v)).map
        Function.Embedding.inl).Apart
      (((X.occurrenceValues F).comap (X.tagEmbedding F (List.nodup_cons.1 hl).2)).map
        Function.Embedding.inr) := by
  intro q hq q' hq' z hz hz'
  obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hq
  obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hq'
  rw [PlacedList.item_map_apply] at hz hz'
  have h : v = (ContractionSystem.ListPos.tag _ l p).1 :=
    X.fst_eq_of_mem_vars_value (o := ⟨v, r⟩) (o' := ContractionSystem.ListPos.tag _ l p) hz hz'
  refine (List.nodup_cons.1 hl).1 ?_
  rw [h]
  exact ContractionSystem.ListPos.tag_fst_mem p

/-- **The product along a list of instances**, each once, is the class of the values at their
occurrences, read along the tags. -/
theorem values_listProd (F : ContractionSystem.Family X.overConfigurations) :
    ∀ (l : List F.Index) (hl : l.Nodup),
      ((stellarSystem.{u, v} Symbol).listProd
          (fun v => (X.overConfigurations.over.proj.obj (F.member v)).S)
          (fun v => (X.overConfigurations.over.proj.obj (F.member v)).C) l).config.values =
        (PlacedConfiguration.mk (X.occurrenceValues F)).comap (X.tagEmbedding F hl)
  | [], _ => by
    rw [PlacedConfiguration.comap_mk]
    exact congrArg PlacedConfiguration.mk (congrArg₂ PlacedList.mk
      (Finset.eq_empty_of_forall_notMem fun p => PEmpty.elim p).symm
      (funext fun p => PEmpty.elim p))
  | v :: l, hl => by
    change ((X.overConfigurations.over.proj.obj (F.member v)).C.mul
      ((stellarSystem.{u, v} Symbol).listProd
        (fun v => (X.overConfigurations.over.proj.obj (F.member v)).S)
        (fun v => (X.overConfigurations.over.proj.obj (F.member v)).C) l)).config.values = _
    rw [StellarConfiguration.mul_config, PlacedLabelledConfiguration.mul_values,
      PlacedLabelledConfiguration.map_values, PlacedLabelledConfiguration.map_values,
      values_listProd F l (List.nodup_cons.1 hl).2, values_member,
      ← X.mk_comap_occurrenceValues F v, PlacedConfiguration.comap_mk,
      PlacedConfiguration.comap_mk, PlacedConfiguration.map_mk, PlacedConfiguration.map_mk,
      PlacedConfiguration.mk_mul_mk_of_apart (X.apart_comap_tagEmbedding F hl),
      X.glue_comap_tagEmbedding F hl, PlacedConfiguration.comap_mk]
    rfl

/-- **The product of a family is the class of its occurrence list** (Paper I at main 34894def,
Lemma 4.12, STR-055: "the values of the product are those of the `p(x_v)` with their variables
renamed apart, as for the occurrences of Definition 3.7"): the configuration `∏_v C_{x_v}` of a
family is that of its occurrence list, with the values `e_o` and the labels `ℓ_o`. -/
theorem conf_eq (F : ContractionSystem.Family X.overConfigurations) :
    F.conf = (X.occurrenceList F).toStellarConfiguration := by
  refine StellarConfiguration.ext (PlacedLabelledConfiguration.ext_of_eqOn ?_ fun o _ => ?_)
  · have e : F.conf.config.values =
        ((stellarSystem.{u, v} Symbol).listProd
          (fun v => (X.overConfigurations.over.proj.obj (F.member v)).S)
          (fun v => (X.overConfigurations.over.proj.obj (F.member v)).C)
          (ContractionSystem.productOrder F.Index)).config.values.map
            (X.tagEmbedding F (ContractionSystem.productOrder_nodup F.Index)) :=
      rfl
    rw [e, X.values_listProd F _ (ContractionSystem.productOrder_nodup F.Index)]
    refine PlacedConfiguration.map_comap fun q _ => ?_
    obtain ⟨p, hp⟩ := ContractionSystem.ListPos.exists_tag
      (S := fun v => (X.overConfigurations.over.proj.obj (F.member v)).S)
      (ContractionSystem.mem_productOrder q.1) q.2
    exact ⟨p, hp⟩
  · refine (ContractionSystem.typ_prod (K := stellarSystem Symbol)
      (S := fun v => (X.overConfigurations.over.proj.obj (F.member v)).S)
      (fun v => (X.overConfigurations.over.proj.obj (F.member v)).C) o).trans ?_
    exact (PlacedLabelledList.label_toConfiguration_of_mem _
      ((X.list (F.member o.1)).mem_positions o.2)).trans
        (PlacedLabelledList.label_toConfiguration_of_mem (X.occurrenceList F).list
          (X.mem_occurrenceValues_positions F o)).symm

/-! ## Contraction of the product -/

section Contraction

variable {F : ContractionSystem.Family X.overConfigurations} {N : Finset (Sym2 F.Pos)}

/-- The types of the product of a family are the labels `ℓ_o` of its occurrences. -/
theorem typ_conf (o : F.Pos) : (stellarSystem.{u, v} Symbol).typ F.conf o = X.label F o := by
  rw [stellarSystem_typ, X.conf_eq F]
  exact PlacedLabelledList.label_toConfiguration_of_mem (X.occurrenceList F).list
    (X.mem_occurrenceValues_positions F o)

/-- The value at an occurrence has the sign and the symbol of its label (W1). -/
theorem head_value (F : ContractionSystem.Family X.overConfigurations) (o : F.Pos) :
    Item.head (X.value F o) = (X.label F o).head :=
  (Item.head_rename _ _).trans ((X.list (F.member o.1)).list.isInstance o.2
    ((X.list (F.member o.1)).mem_positions o.2)).head_eq

/-- **A pair of the product gives an equation**: the labels of a pair are complementary literals,
so the values, instances of them, are literals of one symbol with opposite signs. -/
theorem givesEquation_of_isPair {P : Sym2 F.Pos}
    (h : (stellarSystem.{u, v} Symbol).IsPair F.conf P) : X.GivesEquation F P := by
  obtain ⟨a, b, -, rfl, hc⟩ := h
  rw [X.typ_conf, X.typ_conf] at hc
  have hab : Contraction.Complementary (Item.head (X.value F a)) (Item.head (X.value F b)) := by
    rw [X.head_value, X.head_value]
    exact Label.Complementary.head hc
  intro o ho o' ho' hne
  rcases Sym2.mem_iff.1 ho with rfl | rfl <;> rcases Sym2.mem_iff.1 ho' with rfl | rfl
  · exact absurd rfl hne
  · exact hab
  · exact hab.symm
  · exact absurd rfl hne

/-- On a matching of the product, the equations `E(Γ)` are those of all the links. -/
theorem equations_eq_of_isMatching (h : (stellarSystem.{u, v} Symbol).IsMatching F.conf N) :
    X.equations F N = (X.occurrenceValues F).equations N := by
  rw [StellarList.GroupoidOver.equations,
    Finset.filter_true_of_mem fun P hP => X.givesEquation_of_isPair (h.1 P hP)]

/-- **The contraction of a solvable interaction** (Lemma 4.12, STR-055): along a matching of the
product of a family whose equations have a solution, the product contracts to the configuration
of the residual `res(Γ)` of Definition 3.8. -/
theorem contract_conf (h : (stellarSystem.{u, v} Symbol).IsMatching F.conf N)
    (hs : X.Solvable F N) :
    (stellarSystem.{u, v} Symbol).contract F.conf N =
      some (X.residual F N).toStellarConfiguration := by
  have hθ : Principal ((X.occurrenceValues F).equations N) (X.unifier F N) := by
    rw [← X.equations_eq_of_isMatching h]
    exact X.principal_unifier hs
  have hv : F.conf.config.values.contract N =
      some (PlacedConfiguration.mk ((X.occurrenceValues F).contractWith N (X.unifier F N))) := by
    rw [X.conf_eq F]
    exact PlacedList.contractRep_of_principal (fun p _ => X.mem_occurrenceValues_positions F p) hθ
  obtain ⟨D, hD, hDc⟩ := StellarConfiguration.exists_contract_eq_some
    (PlacedLabelledConfiguration.contract_of_values_eq_some hv)
  refine hD.trans (congrArg some (StellarConfiguration.ext
    (PlacedLabelledConfiguration.ext_of_eqOn ?_ fun o _ => ?_)))
  · rw [hDc, PlacedLabelledConfiguration.comap_values]
    refine (PlacedConfiguration.comap_mk _ _).trans (congrArg PlacedConfiguration.mk
      (congrArg₂ PlacedList.mk (Finset.ext fun o => iff_of_true ?_
        (@Finset.mem_univ _ (Fintype.ofFinite _) o)) rfl))
    refine Finset.mem_preimage.2 (Finset.mem_sdiff.2 ⟨X.mem_occurrenceValues_positions F _, ?_⟩)
    intro hp
    obtain ⟨t, ht, hot⟩ := mem_pairSupport.1 hp
    exact o.2 t ht hot
  · rw [StellarConfiguration.label_contract hD]
    exact (X.typ_conf o.1).trans (PlacedLabelledList.label_toConfiguration_of_mem
      (X.residual F N).list (@Finset.mem_univ _ (Fintype.ofFinite _) o)).symm

/-- Along a matching of the product whose equations have no solution, the product does not
contract. -/
theorem contract_conf_eq_none (h : (stellarSystem.{u, v} Symbol).IsMatching F.conf N)
    (hs : ¬ X.Solvable F N) : (stellarSystem.{u, v} Symbol).contract F.conf N = none := by
  refine StellarConfiguration.contract_eq_none
    (PlacedLabelledConfiguration.contract_of_values_eq_none ?_)
  rw [X.conf_eq F]
  refine PlacedList.contractRep_of_not_solvable fun ⟨ρ, hρ⟩ => hs ⟨ρ, ?_⟩
  rw [X.equations_eq_of_isMatching h]
  exact hρ

/-- **Solvable means contractible** (Lemma 4.12, STR-055): along a matching of the product, the
product contracts exactly when the equations of the links have a solution. -/
theorem isSome_contract_conf_iff (h : (stellarSystem.{u, v} Symbol).IsMatching F.conf N) :
    ((stellarSystem.{u, v} Symbol).contract F.conf N).isSome ↔ X.Solvable F N := by
  refine ⟨fun hc => by_contra fun hs => ?_, fun hs => by rw [X.contract_conf h hs]; rfl⟩
  rw [X.contract_conf_eq_none h hs] at hc
  simp at hc

end Contraction

/-! ## Executions of `(A, R)` and accepted interactions -/

section Acceptance

variable (A : Set Symbol) (R : Set (Label Symbol))
  {F : ContractionSystem.Family X.overConfigurations} {N : Finset (Sym2 F.Pos)}

variable {X} in
/-- The marks `1` on a set of links, and `0` on the other pairs of occurrences. -/
noncomputable def linkMarks (N : Finset (Sym2 F.Pos)) (t : Sym2 F.Pos) : ℕ :=
  if t ∈ N then 1 else 0

/-- The marks of the selection `(A, R)` on a link between complementary labels: one if their
symbol is in `A`, and none otherwise. -/
theorem symbolSelection_marks_pairTypes {o o' : F.Pos}
    (h : (X.label F o).Complementary (X.label F o')) :
    ((stellarSystem.{u, v} Symbol).symbolSelection R A).marks
        ((stellarSystem.{u, v} Symbol).pairTypes F.conf s(o, o')) =
      (X.label F o).sym.elim 0 fun f => if f ∈ A then 1 else 0 := by
  have hc : (stellarSystem.{u, v} Symbol).Compl ((stellarSystem.{u, v} Symbol).typ F.conf o)
      ((stellarSystem.{u, v} Symbol).typ F.conf o') := by
    rw [X.typ_conf, X.typ_conf]
    exact h
  show ((stellarSystem.{u, v} Symbol).pairSym
    (Sym2.map ((stellarSystem.{u, v} Symbol).typ F.conf) s(o, o'))).elim 0 _ = _
  rw [Sym2.map_mk, ContractionSystem.pairSym_mk_of_compl _ hc, X.typ_conf]
  rfl

/-- The types of the product required by `(A, R)` are those of the occurrences required on `A`
relative to `R`. -/
theorem typ_mem_required_iff (o : F.Pos) :
    (stellarSystem.{u, v} Symbol).typ F.conf o ∈
        ((stellarSystem.{u, v} Symbol).symbolSelection R A).required ↔
      X.Required A R F o := by
  rw [X.typ_conf]
  rfl

/-- **An object of `E_(A,R)(Fam(X))` whose links connect its family is an accepted interaction**
(Lemma 4.12, STR-055). -/
theorem acceptedOn_of_isMarked
    {M : IndexedFamily.MarkedPairs X.overConfigurations.positionsFunctor ℕ F}
    (h : ContractionSystem.IsMarked ((stellarSystem.{u, v} Symbol).symbolSelection R A) F M)
    (hc : X.Connected F M.pairs) : X.AcceptedOn A R F M.pairs := by
  refine ⟨⟨hc.1, fun P hP => ?_, h.isMatching.2⟩, fun P hP o ho o' ho' hne => ?_, hc,
    (X.isSome_contract_conf_iff h.isMatching).1 h.isSome,
    fun o ho => h.complete o ((X.typ_mem_required_iff A R o).2 ho)⟩
  · obtain ⟨a, b, hab, rfl, -⟩ := h.isMatching.1 P hP
    exact fun hd => hab (Sym2.mk_isDiag_iff.1 hd)
  · obtain ⟨a, b, -, rfl, hcab⟩ := h.isMatching.1 P hP
    rw [X.typ_conf, X.typ_conf] at hcab
    have hm := (h.one_le _ hP).trans (h.le_marks _ hP)
    rw [X.symbolSelection_marks_pairTypes A R hcab] at hm
    obtain ⟨f, hf, hfA⟩ : ∃ f, (X.label F a).sym = some f ∧ f ∈ A := by
      cases hs : (X.label F a).sym with
      | none =>
        rw [hs] at hm
        simp at hm
      | some f =>
        rw [hs] at hm
        by_cases hfA : f ∈ A
        · exact ⟨f, rfl, hfA⟩
        · simp [hfA] at hm
    rcases Sym2.mem_iff.1 ho with rfl | rfl <;> rcases Sym2.mem_iff.1 ho' with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨hcab, f, hfA, hf⟩
    · have h' : Label.Complementary (X.label F o') (X.label F o) := hcab
      exact ⟨h'.symm, f, hfA, h'.sym_eq.symm.trans hf⟩
    · exact absurd rfl hne

/-- The marks of an object of `E_(A,R)(Fam(X))` are `1` on its links and `0` elsewhere. -/
theorem marks_eq_of_isMarked
    {M : IndexedFamily.MarkedPairs X.overConfigurations.positionsFunctor ℕ F}
    (h : ContractionSystem.IsMarked ((stellarSystem.{u, v} Symbol).symbolSelection R A) F M) :
    M.marks = linkMarks M.pairs := by
  funext t
  by_cases ht : t ∈ M.pairs
  · have h1 := h.one_le _ ht
    have h2 := h.le_marks _ ht
    obtain ⟨a, b, -, rfl, hcab⟩ := h.isMatching.1 t ht
    rw [X.typ_conf, X.typ_conf] at hcab
    rw [X.symbolSelection_marks_pairTypes A R hcab] at h2
    have h3 : ((X.label F a).sym.elim 0 fun f => if f ∈ A then 1 else 0) ≤ 1 := by
      cases (X.label F a).sym with
      | none => exact Nat.zero_le 1
      | some f => by_cases hf : f ∈ A <;> simp [hf]
    rw [linkMarks, ite_eq_left ht]
    omega
  · rw [linkMarks, ite_eq_right ht]
    exact h.eq_zero t ht

/-- **An accepted interaction, with the marks `1` on its links, is an object of
`E_(A,R)(Fam(X))`** (Lemma 4.12, STR-055). -/
theorem isMarked_of_acceptedOn (h : X.AcceptedOn A R F N) :
    ContractionSystem.IsMarked ((stellarSystem.{u, v} Symbol).symbolSelection R A) F
      ⟨N, linkMarks N⟩ := by
  obtain ⟨⟨-, hd, hdisj⟩, hadm, -, hs, hcomp⟩ := h
  have hadm' : ∀ a b, s(a, b) ∈ N → a ≠ b ∧ (X.label F a).Complementary (X.label F b) ∧
      ∃ f ∈ A, (X.label F a).sym = some f := fun a b hP =>
    have hab : a ≠ b := fun e => hd _ hP (Sym2.mk_isDiag_iff.2 e)
    ⟨hab, hadm _ hP a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b) hab⟩
  have hm : (stellarSystem.{u, v} Symbol).IsMatching F.conf N := by
    refine ⟨fun P hP => ?_, hdisj⟩
    induction P using Sym2.ind with
    | mk a b =>
      obtain ⟨hab, hc, -⟩ := hadm' a b hP
      refine ⟨a, b, hab, rfl, ?_⟩
      rw [X.typ_conf, X.typ_conf]
      exact hc
  refine ⟨hm, (X.isSome_contract_conf_iff hm).2 hs,
    fun o ho => hcomp o ((X.typ_mem_required_iff A R o).1 ho), fun P hP => ?_, fun P hP => ?_,
    fun P hP => ?_⟩
  · show 1 ≤ linkMarks N P
    simp [linkMarks, hP]
  · induction P using Sym2.ind with
    | mk a b =>
      obtain ⟨-, hc, f, hfA, hf⟩ := hadm' a b hP
      show linkMarks N s(a, b) ≤ _
      rw [X.symbolSelection_marks_pairTypes A R hc, hf, linkMarks, ite_eq_left hP]
      show 1 ≤ if f ∈ A then 1 else 0
      simp [hfA]
  · show linkMarks N P = 0
    rw [linkMarks, ite_eq_right hP]

end Acceptance

/-! ## The stellar reading -/

section Reading

variable (A : Set Symbol) (R : Set (Label Symbol))

/-- **`Int_{(A, R)}(X)`** (Paper I at main 34894def, Definition 4.10(3), STR-053): the executions
of the selection `(A, R)` over `X` read over `R_k`, a groupoid over `R_k`. -/
noncomputable abbrev executions :=
  ContractionSystem.int stellarSystem_natural ((stellarSystem.{u, v} Symbol).symbolSelection R A)
    X.overConfigurations

/-- An execution of `(A, R)` over `X`, read as an interaction, is accepted on `A` relative to
`R`. -/
theorem acceptedOn_of_execution (e : (X.executions A R).Obj) :
    X.AcceptedOn A R e.toMarked.y e.toMarked.N :=
  X.acceptedOn_of_isMarked A R e.toMarked.isMarked e.connected

/-- The marks of an execution of `(A, R)` are `1` on its links and `0` elsewhere. -/
theorem marks_execution (e : (X.executions A R).Obj) : e.toMarked.c = linkMarks e.toMarked.N :=
  X.marks_eq_of_isMarked A R e.toMarked.isMarked

/-- The marked pairs of an execution of `(A, R)` are its links, with the marks `1`. -/
theorem markedPairs_execution (e : (X.executions A R).Obj) :
    e.toMarked.markedPairs = ⟨e.toMarked.N, linkMarks e.toMarked.N⟩ :=
  IndexedFamily.MarkedPairs.ext rfl (X.marks_execution A R e)

variable {X} in
/-- Moving a set of links with the marks `1` along a morphism of families gives its image, with
the marks `1`. -/
theorem map_linkMarks {F F' : ContractionSystem.Family X.overConfigurations} (f : F ⟶ F')
    (N : Finset (Sym2 F.Pos)) :
    IndexedFamily.MarkedPairs.map f ⟨N, linkMarks N⟩ =
      ⟨N.image (Sym2.map (IndexedFamily.posMap X.overConfigurations.positionsFunctor f)),
        linkMarks
          (N.image (Sym2.map (IndexedFamily.posMap X.overConfigurations.positionsFunctor f)))⟩ := by
  refine IndexedFamily.MarkedPairs.ext rfl (funext fun P => ?_)
  have key :
      Sym2.map (IndexedFamily.posEquiv X.overConfigurations.positionsFunctor f).symm P ∈ N ↔
        P ∈ N.image (Sym2.map (IndexedFamily.posMap X.overConfigurations.positionsFunctor f)) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine Finset.mem_image.2 ⟨_, h, ?_⟩
      show Sym2.map (IndexedFamily.posEquiv X.overConfigurations.positionsFunctor f)
        (Sym2.map (IndexedFamily.posEquiv X.overConfigurations.positionsFunctor f).symm P) = P
      rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 h
      show Sym2.map (IndexedFamily.posEquiv X.overConfigurations.positionsFunctor f).symm
        (Sym2.map (IndexedFamily.posEquiv X.overConfigurations.positionsFunctor f) Q) ∈ N
      rwa [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id]
  show linkMarks N _ = linkMarks _ P
  by_cases hP :
      P ∈ N.image (Sym2.map (IndexedFamily.posMap X.overConfigurations.positionsFunctor f))
  · rw [linkMarks, linkMarks, ite_eq_left hP, ite_eq_left (key.2 hP)]
  · rw [linkMarks, linkMarks, ite_eq_right hP, ite_eq_right (mt key.1 hP)]

/-- **The stellar reading** (Paper I at main 34894def, Lemma 4.12, STR-055): an execution
`((x_v)_{v ∈ V}, N, c)` of `(A, R)` over `X` goes to the interaction over `X` with the instances
`V`, the object `x_v` at each instance `v` and the links `N`, accepted on `A` relative to `R`,
and a morphism of executions to the same morphism of families. -/
noncomputable def reading : (X.executions A R).Obj ⥤ X.InteractionGroupoid A R where
  obj e := Functor.elementsMk _ e.toMarked.y
    ⟨⟨e.toMarked.N, fun _ => ()⟩, X.acceptedOn_of_execution A R e⟩
  map f := Functor.Elements.homMk (ContractionSystem.Marked.Hom.base f)
    (Subtype.ext ((IndexedFamily.PairProperty.pairSets_map_val _ _ _).trans
      (IndexedFamily.MarkedPairs.ext
        (congrArg IndexedFamily.MarkedPairs.pairs (ContractionSystem.Marked.map_markedPairs f) :)
        rfl)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The two groupoids have the same morphisms** (Lemma 4.12, STR-055): the stellar reading is
full and faithful. -/
noncomputable def readingFullyFaithful : (X.reading A R).FullyFaithful where
  preimage {e e'} g := ContractionSystem.Marked.homOfMap g.hom (by
    have h : e'.toMarked.N = e.toMarked.N.image
        (Sym2.map (IndexedFamily.posMap X.overConfigurations.positionsFunctor g.hom)) :=
      congrArg IndexedFamily.MarkedPairs.pairs (IndexedFamily.PairProperty.val_eq_map_of_hom g)
    rw [X.markedPairs_execution A R e, X.markedPairs_execution A R e']
    exact (map_linkMarks g.hom e.toMarked.N).trans
      (IndexedFamily.MarkedPairs.ext h.symm (congrArg linkMarks h.symm)))
  map_preimage _ := rfl
  preimage_map _ := rfl

variable {X} in
/-- Executions with the same object of `E_σ(Fam(X))` are the same. -/
theorem execution_ext {σ : Selection ℕ (Label Symbol)}
    {e e' : ContractionSystem.Execution σ X.overConfigurations} (h : e.toMarked = e'.toMarked) :
    e = e' := by
  cases e
  cases e'
  cases h
  rfl

/-- The execution of `(A, R)` of an accepted interaction: its family and its links, with the
marks `1` on the links. -/
noncomputable def ofInteraction (a : X.InteractionGroupoid A R) : (X.executions A R).Obj :=
  ⟨ContractionSystem.IsMarked.toMarked (X.isMarked_of_acceptedOn A R a.val.2), a.val.2.2.2.1⟩

/-- **The stellar reading is a bijection onto the objects** (Lemma 4.12, STR-055): every
accepted interaction is read from one execution of `(A, R)`, the one with its family, its links
and the marks `1`. -/
noncomputable def readingEquiv : (X.executions A R).Obj ≃ X.InteractionGroupoid A R where
  toFun := (X.reading A R).obj
  invFun := X.ofInteraction A R
  left_inv e := execution_ext (ContractionSystem.Marked.ext rfl HEq.rfl
    (heq_of_eq (X.marks_execution A R e).symm))
  right_inv _ := rfl

/-- The stellar reading is essentially surjective. -/
instance essSurj_reading : (X.reading A R).EssSurj where
  mem_essImage a :=
    ⟨(X.readingEquiv A R).symm a, ⟨eqToIso ((X.readingEquiv A R).apply_symm_apply a)⟩⟩

/-- **`E` carries the residual of Definition 3.8 to the residual** of an execution (Lemma 4.12,
STR-055): the residual configuration `C/N` of an execution is that of the residual `res(Γ)` of
its interaction. -/
theorem res_execution (e : (X.executions A R).Obj) :
    e.toMarked.res = (X.residual e.toMarked.y e.toMarked.N).toStellarConfiguration :=
  Option.some_injective _ (e.toMarked.contract_eq.symm.trans
    (X.contract_conf e.toMarked.isMatching (X.acceptedOn_of_execution A R e).2.2.2.1))

/-- Over `R_k`, an execution lies at `E` of the residual of its interaction (Lemma 4.12,
STR-055). -/
theorem proj_obj_executions (e : (X.executions A R).Obj) :
    (X.executions A R).over.proj.obj e =
      toConfigurations.obj ((X.residualFunctor A R).obj ((X.reading A R).obj e)) := by
  show (⟨Unmatched e.toMarked.N, e.toMarked.res⟩ : (stellarSystem.{u, v} Symbol).Configurations) = _
  rw [X.res_execution A R e]
  rfl

/-- On morphisms, the bijection of residual positions of a morphism of executions is that of the
residual functor on its reading (Lemma 4.12, STR-055). -/
theorem resEquiv_eq {e e' : (X.executions A R).Obj} (f : e ⟶ e') :
    (ContractionSystem.Marked.resEquiv f : Unmatched e.toMarked.N ≃ Unmatched e'.toMarked.N) =
      StellarList.Hom.toEquiv ((X.residualFunctor A R).map ((X.reading A R).map f)) :=
  Equiv.ext fun _ => Subtype.ext rfl

/-- **The weights agree** (Lemma 4.12, STR-055): the weight of an execution is that of its
interaction, `∏_v w(x_v)`. -/
theorem weight_executions (e : (X.executions A R).Obj) :
    (X.executions A R).over.weight e = X.interactionWeight e.toMarked.y :=
  rfl

/-- **The degrees agree** (Lemma 4.12, STR-055): the degree of an execution is that of its
interaction, `∑_v n(x_v)`. -/
theorem degree_executions (e : (X.executions A R).Obj) :
    (X.executions A R).over.degree e = X.interactionDegree e.toMarked.y :=
  rfl

end Reading

end StellarList.GroupoidOver

namespace StellarList.Programme

variable {Symbol : Type u} (X : StellarList.Programme.{u, v, x, x'} Symbol) (A : Set Symbol)

/-- **`X_A = Int_{(A, Req(X))}(X)`** (Paper I at main 34894def, Lemma 4.12, STR-055, second
display): the stellar reading of the executions of `(A, Req(X))` over a programme, onto its
execution `X_A = Int_{A, Req(X)}(X)`. -/
noncomputable abbrev reading :
    (X.toGroupoidOver.executions A X.requirement).Obj ⥤ X.InteractionGroupoid A :=
  X.toGroupoidOver.reading A X.requirement

end StellarList.Programme

end Contraction
