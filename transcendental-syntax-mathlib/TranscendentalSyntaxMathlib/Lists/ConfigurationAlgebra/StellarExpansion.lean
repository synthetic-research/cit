import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.StellarStaging

/-!
# Expansion and collapse over `R_c`

Paper I (Structure) at main e351704d, Theorem 4.24 (STR-066), *The staging theorem*, for
programmes over `R_c` on finite types of positions, whose clauses may carry groups: for `W` free
of `A`, expansion `Expand : Int_B(X_A + W) → Int_{A ∪ B}(X + W)` is an equivalence over `R_c` that
keeps weights and degrees, its quasi-inverse is collapse, and `Collapse ∘ Expand` and
`Expand ∘ Collapse` are isomorphic over `R_c` to the identities. The proof is the paper's:
expansion is the stellar reading of `Int_B(X_A + W)` read backwards, `Int_{(B, R₂)}` of the
inclusion with `ι_W` of Corollary 4.23 (STR-065) read in executions, `Θ` of the general form and
the stellar reading of `Int_{A ∪ B}(X + W)`; each is an equivalence with a chosen functor back,
the readings by Lemma 4.12 (STR-055), and `Θ` with collapse over `R_k`.

* `StellarList.GroupoidOver.readingEquivalence`: the stellar reading as an equivalence, with the
  functor back `ofInteraction`, on objects the inverse of the bijection `readingEquiv`
  (`readingEquivalence_inverse_obj`); `readingInvOver`, its map back over `R_k`.
* `StellarList.GroupoidOver.sumInteractionsEquivalence`: the inclusion with `ι_W` as an
  equivalence. Its functor back reads an interaction with an instance on `W` as that object of
  `W`, the interaction being that instance alone (`eq_of_isRight`, renamed by `loneIso`), and one
  whose instances all carry objects of `X` as an interaction over `X` (`unsumOf`).
* `StellarList.GroupoidOver.sumToExecutions`: the inclusion with `ι_W` read in the executions of
  `X + W`, with its instances and links at an interaction of `X` (`sumToExecutions_obj_inl_y`,
  `sumToExecutions_obj_inl_N`) and at an object of `W` (`sumToExecutions_obj_inr_y`,
  `sumToExecutions_obj_inr_N`), and its bijections (`sumToExecutions_map_inl_perm`).
* `StellarList.GroupoidOver.expandOver`: expansion, a map over `R_c` from
  `Int_{B,R₂}(Int_{A,R₁}(X) + W)` to `Int_{A ∪ B,R₂}(X + W)` that keeps weights and degrees
  (`expandOver_keeps`). On instances, links and morphisms it is the expansion of Definition
  4.17(1) of the two stages (`expandOver_obj_obj`, `expandOver_obj_member`,
  `expandOver_obj_pairs`, `expandOver_map_perm` and `expandOver_map_map_heq`). Under (a) and (b)
  it is an equivalence (`expansionEquivalence`, `expandOver_isEquivalence`); its quasi-inverse
  `collapseOver` keeps weights and degrees (`collapseOver_keeps`), and both composites are
  isomorphic over `R_c` to the identities (`collapseOver_comp_expandOver_isoOverBy` and
  `expandOver_comp_collapseOver_isoOverBy`). Through the readings, `collapseOver` is collapse
  over `R_k` (`expansionComposite_inverse`, `collapseOver_functor`, `collapseOver_obj` and
  `ContractionSystem.stagingMapEquivalence_inverse_obj`): an interaction goes to the family of
  the executions of its first-stage components, with the pairs of the second stage.
* `StellarList.Programme.expandOver` and `StellarList.Programme.collapseOver`: the programme form,
  for `W` free of `A`, with `R₁ = Req(X)`, `R₂ = Req(X) ∪ Req(W)` and `L` the labels of `X` and
  `W` (`expandOver_isEquivalence`, `expandOver_keeps`, `collapseOver_keeps`,
  `collapseOver_comp_expandOver_isoOver` and `expandOver_comp_collapseOver_isoOver`).

Readings, besides those of `StellarStaging.lean` in this folder: expansion over `R_c` is the map
over `R_c` whose base change is the composite above, so that it acts on instances, links and
morphisms through the readings; the instance of an object `w` of `W` at an instance `j` of `Γ` is
`(j, ⋆)`, for the lone instance `⋆` of `w`, which the paper's proof renames to `j`; collapse is the
functor back of the equivalence, made of the functors back above; and "isomorphic to the
identities" is read as isomorphic over `R_c` (`MapOver.IsoOverBy`). By hand remains
that these isomorphisms are the canonical renamings of instances: Lean has the renamings that
they are made of, `(D, u) ↦ u` for collapse over `R_k`
(`ContractionSystem.collapseMarkedHom_renames`) and `⋆ ↦ v₀` for the lone instance
(`loneIso_hom_perm`), but not the bijections of the composites.

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`:
`MapOver.baseChange`, `MapOver.baseChange_keeps`, `MapOver.ofBaseChange` and
`MapOver.ofBaseChange_keeps` (`BaseChangeOfMaps.lean`); `IndexedFamily.MarkedPairs`,
`IndexedFamily.MarkedPairs.ext`, `IndexedFamily.MarkedPairs.marks`, `IndexedFamily.MarkedPairs.mk`,
`IndexedFamily.MarkedPairs.pairs`, `IndexedFamily.Meets`, `IndexedFamily.PairProperty.holds`,
`IndexedFamily.PairProperty.pairSets` and `IndexedFamily.Pos` (`FamilyComponents.lean`);
`GroupoidOver.sum` and `sumGroupoid` (`GroupoidSums.lean`); `GroupoidOver.Bundled.Obj`,
`GroupoidOver.Bundled.groupoid`, `GroupoidOver.Bundled.over`, `GroupoidOver.baseChange`,
`GroupoidOver.proj`, `MapOver`, `MapOver.IsoOver`, `MapOver.IsoOverBy`, `MapOver.Keeps`,
`MapOver.Keeps.comp`, `MapOver.comp`, `MapOver.comp_quasiInverse_isoOverBy`, `MapOver.functor`,
`MapOver.id`, `MapOver.quasiInverse`, `MapOver.quasiInverse_comp_isoOverBy`,
`MapOver.quasiInverse_keeps` and `equivalenceOfPreimages` (`GroupoidsOver.lean`); `IndexedFamily`,
`IndexedFamily.Hom.map`, `IndexedFamily.Hom.mk`, `IndexedFamily.Hom.perm`, `IndexedFamily.Index`,
`IndexedFamily.decEq`, `IndexedFamily.fintype`, `IndexedFamily.groupoid`, `IndexedFamily.member` and
`IndexedFamily.mk` (`IndexedFamilies.lean`); and `Selection` and `Selection.instMonoid`
(`Selections.lean`). From `TranscendentalSyntaxMathlib/ContractionSystems/`:
`ContractionSystem.OverTypes` (`ComparingSelections.lean`); `ContractionSystem.Execution`,
`ContractionSystem.Execution.instGroupoid`, `ContractionSystem.Execution.toMarked`,
`ContractionSystem.Family`, `ContractionSystem.Family.Pos`,
`ContractionSystem.GroupoidOver.positionsFunctor`, `ContractionSystem.fam`,
`ContractionSystem.famMap`, `ContractionSystem.famMapObj`, `ContractionSystem.int`,
`ContractionSystem.intMap` and `ContractionSystem.intMap_keeps` (`Families.lean`);
`ContractionSystem.intMapEquivalence` (`MapsAndEquivalences.lean`); `ContractionSystem.MapOver.pos`,
`ContractionSystem.Marked.Hom.base`, `ContractionSystem.Marked.N`, `ContractionSystem.Marked.y` and
`map_sym2Equiv_refl` (`MarkedMatchings.lean`); `ContractionSystem.symbolSelection`,
`ContractionSystem.typesOn` and `IndexedFamily.eq_of_eqvGen_meets_empty` (`Multiplicities.lean`);
`ContractionSystem.Configurations`, `ContractionSystem.Configurations.C`,
`ContractionSystem.Configurations.S`, `ContractionSystem.MapOver`,
`ContractionSystem.instGroupoidConfigurations`, `ContractionSystem.sym`, `ContractionSystem.typ` and
`sym2Equiv` (`PartialSystems.lean`); `ContractionSystem.CoveringOn`,
`ContractionSystem.StagingConditionA`, `ContractionSystem.stagingMap`,
`ContractionSystem.stagingMapEquivalence` and `ContractionSystem.stagingMap_keeps`
(`StagingTheorem.lean`); and `ContractionSystem.expand` (`TwoStages.lean`). From
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`PlacedLabelledList.label_toConfiguration_of_mem` (`LabelledLists.lean`); `Label`,
`Label.Complementary`, `Label.mk`, `Label.sym`, `PlacedLabelledConfiguration.label`,
`PlacedLabelledList.label` and `PlacedLabelledList.toConfiguration`
(`PlacedLabelledConfiguration.lean`); `StellarList.GroupoidOver.interactions`,
`StellarList.GroupoidOver.mapInteractions`, `StellarList.GroupoidOver.overConfigurationsMap`,
`StellarList.GroupoidOver.readingOver`, `StellarList.GroupoidOver.readingOver_keeps` and
`StellarList.Programme.execution` (`StellarExecutionMaps.lean`); `StellarList.GroupoidOver.inlMap`,
`StellarList.GroupoidOver.inrMap`, `StellarList.GroupoidOver.loneOver`,
`StellarList.GroupoidOver.sum`, `StellarList.GroupoidOver.sumInteractions`,
`StellarList.GroupoidOver.sumInteractions_isEquivalence` and
`StellarList.GroupoidOver.sumInteractions_keeps` (`StellarExecutionSums.lean`);
`StellarList.GroupoidOver`, `StellarList.GroupoidOver.list`,
`StellarList.GroupoidOver.overConfigurations`, `StellarList.Programme`,
`StellarList.Programme.requirement` and `StellarList.Programme.toGroupoidOver`
(`StellarGroupoids.lean`); `StellarList.GroupoidOver.Admissible`,
`StellarList.GroupoidOver.CompleteOn`, `StellarList.GroupoidOver.Connected`,
`StellarList.GroupoidOver.InteractionGroupoid`, `StellarList.GroupoidOver.IsInteraction`,
`StellarList.GroupoidOver.Solvable`, `StellarList.GroupoidOver.acceptedProperty` and
`StellarList.GroupoidOver.label` (`StellarInteractions.lean`);
`StellarList.GroupoidOver.executions`, `StellarList.GroupoidOver.ofInteraction`,
`StellarList.GroupoidOver.reading`, `StellarList.GroupoidOver.readingEquiv` and
`StellarList.GroupoidOver.readingFullyFaithful` (`StellarReading.lean`);
`StellarList.GroupoidOver.allLabels`, `StellarList.GroupoidOver.overTypes_allLabels`,
`StellarList.Programme.FreeOf`, `StellarList.Programme.FreeOf.typ_notMem_typesOn`,
`StellarList.Programme.coveringOn_sum`, `StellarList.Programme.stagingConditionA_sum` and
`StellarList.Programme.sum` (`StellarStaging.lean`); `StellarConfiguration` and `stellarSystem`
(`StellarSystem.lean`); and `StellarList`, `StellarList.S`, `StellarList.instGroupoid`,
`StellarList.list`, `StellarList.mem_positions`, `StellarList.toConfigurations`,
`StellarList.toConfigurationsFullyFaithful`, `stellarSystem_local`, `stellarSystem_natural`,
`stellarSystem_staged` and `stellarSystem_typesKept` (`StellarSystemAxioms.lean`). No core
declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v x x'

namespace StellarList.GroupoidOver

variable {Symbol : Type u}

section Reading

variable (X : StellarList.GroupoidOver.{u, v, x, x'} Symbol) (A : Set Symbol)
  (R : Set (Label Symbol))

/-- **The stellar reading as an equivalence** (Paper I at main e351704d, Lemma 4.12, STR-055): the
reading, with the functor back that sends an accepted interaction to the execution with its
family, its links and the marks `1` (`ofInteraction`), and the identities as its counit. -/
noncomputable def readingEquivalence : (X.executions A R).Obj ≌ X.InteractionGroupoid A R :=
  equivalenceOfPreimages (X.readingFullyFaithful A R) (X.ofInteraction A R) fun a => Iso.refl a

/-- On objects, the functor back of `readingEquivalence` is the inverse of the bijection
`readingEquiv` of Lemma 4.12. -/
theorem readingEquivalence_inverse_obj :
    (X.readingEquivalence A R).inverse.obj = ⇑(X.readingEquiv A R).symm :=
  rfl

/-- The map back of the stellar reading over `R_k`, with the functor `ofInteraction`. -/
noncomputable def readingInvOver :
    Contraction.MapOver (X.interactions A R).overConfigurations.over (X.executions A R).over :=
  (X.readingOver A R).quasiInverse (X.readingEquivalence A R).inverse
    (X.readingEquivalence A R).counitIso

/-- The functor back of the stellar reading carries a morphism of interactions to the morphism of
executions with the same bijection and the same morphisms of instances, the one the reading
carries to it. -/
theorem readingEquivalence_inverse_map {a a' : X.InteractionGroupoid A R} (f : a ⟶ a') :
    (X.readingEquivalence A R).inverse.map f =
      (X.readingFullyFaithful A R).preimage (X := X.ofInteraction A R a)
        (Y := X.ofInteraction A R a') f :=
  congrArg ((X.readingFullyFaithful A R).preimage (X := X.ofInteraction A R a)
    (Y := X.ofInteraction A R a')) ((Category.id_comp (f ≫ 𝟙 a')).trans (Category.comp_id f))

end Reading

section Sums

variable (X W : StellarList.GroupoidOver.{u, v, max (v + 1) (max u v) x, max v x'} Symbol)
  (A : Set Symbol) (R : Set (Label Symbol))

/-- **An interaction over `X + W` on objects of `X` is one over `X`**: an interaction over `X + W`
whose family is the image of a family `F` of `X` under `inl` is read as the interaction over `X`
with the family `F` and the same links. -/
noncomputable def unsumOf (a : (X.sum W).InteractionGroupoid A R)
    (F : ContractionSystem.Family X.overConfigurations)
    (hF : a.obj = ContractionSystem.famMapObj (overConfigurationsMap (inlMap X W)) F) :
    X.InteractionGroupoid A R :=
  match a, hF with
  | @Functor.Elements.mk _ _ _ _ x, rfl => Functor.elementsMk _ F ⟨⟨x.1.pairs, fun _ => ()⟩, x.2⟩

/-- `G_*` of the inclusion of `X` in `X + W` carries `unsumOf a F hF` back to `a`. -/
theorem mapInteractions_inl_unsumOf (a : (X.sum W).InteractionGroupoid A R)
    (F : ContractionSystem.Family X.overConfigurations)
    (hF : a.obj = ContractionSystem.famMapObj (overConfigurationsMap (inlMap X W)) F) :
    (mapInteractions (inlMap X W) A R).functor.obj (unsumOf X W A R a F hF) = a := by
  match a, hF with
  | @Functor.Elements.mk _ _ _ _ x, rfl =>
    have hpos : (ContractionSystem.famMap (overConfigurationsMap (inlMap X W))).pos F =
        Equiv.refl _ := Equiv.ext fun _ => rfl
    have hN : x.1.pairs.map (sym2Equiv
        ((ContractionSystem.famMap (overConfigurationsMap (inlMap X W))).pos F)).toEmbedding =
        x.1.pairs := by
      rw [hpos]
      exact map_sym2Equiv_refl _
    exact congrArg (Functor.elementsMk _
      (ContractionSystem.famMapObj (overConfigurationsMap (inlMap X W)) F))
      (Subtype.ext (IndexedFamily.MarkedPairs.ext hN (funext fun _ => rfl)))

variable {X W A R}
  (hW : ∀ (w : W.overConfigurations.Obj) (r : (W.overConfigurations.over.proj.obj w).S),
    (stellarSystem.{u, v} Symbol).typ (W.overConfigurations.over.proj.obj w).C r ∉
      (stellarSystem.{u, v} Symbol).typesOn A)
include hW

/-- When no label of `W` is a literal on `A`, no label at an object of `W` in `X + W` is a
literal on `A`. -/
theorem label_notMem_typesOn_of_isRight {m : (X.sum W).overConfigurations.Obj}
    (hm : m.isRight) (r : ((X.sum W).overConfigurations.over.proj.obj m).S) :
    Label.mk (((X.sum W).list m).list.label r) ∉ (stellarSystem.{u, v} Symbol).typesOn A := by
  cases m with
  | inl y => cases hm
  | inr w =>
    have h : Label.mk (((X.sum W).list (Sum.inr w)).list.label r) =
        (stellarSystem.{u, v} Symbol).typ (W.overConfigurations.over.proj.obj w).C r :=
      (PlacedLabelledList.label_toConfiguration_of_mem _ ((W.list w).mem_positions r)).symm
    rw [h]
    exact hW w r

/-- **An interaction over `X + W` with an instance on `W` is that instance alone, with no link**
(Paper I at main e351704d, the proof of Corollary 4.23, STR-065, read over `R_c`): when no label
of `W` is a literal on `A`, no link has an end at an instance on `W`, as both ends of a link are
literals on `A`; so, the interaction being connected, it has one instance and no link. -/
theorem eq_of_isRight (a : (X.sum W).InteractionGroupoid A R) {v₀ : a.obj.Index}
    (hv₀ : (a.obj.member v₀).isRight) : (∀ v, v = v₀) ∧ a.val.1.pairs = ∅ := by
  have hend : ∀ P ∈ a.val.1.pairs, ∀ o ∈ P, (a.obj.member o.1).isRight = false := by
    intro P hP o ho
    have hd := a.val.2.1.2.1 P hP
    obtain ⟨-, f, hf, hsym⟩ :=
      a.val.2.2.1 P hP o ho _ (Sym2.other_mem ho) (Sym2.other_ne hd ho).symm
    by_contra hR
    exact label_notMem_typesOn_of_isRight hW (Bool.eq_true_of_not_eq_false hR) o.2
      ⟨f, hf, hsym⟩
  have hQ : ∀ v v', Relation.EqvGen (IndexedFamily.Meets
      (X.sum W).overConfigurations.positionsFunctor a.obj a.val.1.pairs) v v' →
      (a.obj.member v).isRight = (a.obj.member v').isRight := by
    intro v v' h
    induction h with
    | rel _ _ h =>
      obtain ⟨t, ht, p, hp, p', hp', rfl, rfl⟩ := h
      rw [hend t ht p hp, hend t ht p' hp']
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hall : ∀ v, (a.obj.member v).isRight := fun v =>
    (hQ v₀ v (a.val.2.2.2.1.2 v₀ v)).symm.trans hv₀
  have hN : a.val.1.pairs = ∅ := Finset.eq_empty_of_forall_notMem fun P hP =>
    Bool.false_ne_true ((hend P hP _ (Sym2.out_fst_mem P)).symm.trans (hall _))
  refine ⟨fun v => ?_, hN⟩
  have h := a.val.2.2.2.1.2 v v₀
  rw [hN] at h
  exact IndexedFamily.eq_of_eqvGen_meets_empty h

/-- **The lone instance of an object of `W` is renamed onto an interaction with one instance**:
for an interaction `a` over `X + W` whose one instance `v₀` carries `w`, with no link, the
isomorphism from `ι_W(w)`, read in `X + W`, onto `a` that renames the lone instance to `v₀`. -/
noncomputable def loneIso (a : (X.sum W).InteractionGroupoid A R) (v₀ : a.obj.Index)
    (w : W.Obj) (hw : a.obj.member v₀ = Sum.inr w) (hall : ∀ v, v = v₀)
    (hN : a.val.1.pairs = ∅) :
    ((loneOver W A R hW).comp (mapInteractions (inrMap X W) A R)).functor.obj w ≅ a :=
  (Groupoid.isoEquivHom
    (((loneOver W A R hW).comp (mapInteractions (inrMap X W) A R)).functor.obj w) a).symm
    ⟨⟨⟨fun _ => v₀, fun _ => PUnit.unit, fun _ => rfl, fun v => (hall v).symm⟩,
      fun _ => eqToHom hw.symm⟩,
      Subtype.ext (IndexedFamily.MarkedPairs.ext (Eq.trans rfl hN.symm) (funext fun _ => rfl))⟩

/-- **`loneIso` renames the lone instance to `v₀`**, the instance of `a` that carries `w`. -/
theorem loneIso_hom_perm (a : (X.sum W).InteractionGroupoid A R) (v₀ : a.obj.Index)
    (w : W.Obj) (hw : a.obj.member v₀ = Sum.inr w) (hall : ∀ v, v = v₀)
    (hN : a.val.1.pairs = ∅) :
    ⇑(loneIso hW a v₀ w hw hall hN).hom.hom.perm = fun _ => v₀ :=
  rfl

omit hW in
/-- An object of `Int_{A,R}(X + W)` read in `Int_{A,R}(X) + W`: an interaction with an instance on
`W` is the object of `W` at that instance, and an interaction whose instances all carry objects
of `X` is read over `X` (`unsumOf`). -/
noncomputable def sumInteractionsInvObj (a : (X.sum W).InteractionGroupoid A R) :
    (X.interactions A R).Obj ⊕ W.Obj :=
  if h : ∃ v, (a.obj.member v).isRight then
    Sum.inr ((a.obj.member h.choose).getRight h.choose_spec)
  else
    Sum.inl (unsumOf X W A R a
      { Index := a.obj.Index
        member := fun v => (a.obj.member v).getLeft (by
          cases hm : a.obj.member v with
          | inl _ => rfl
          | inr _ => exact absurd ⟨v, by simp [hm]⟩ h) }
      (congrArg (fun m => ({ Index := a.obj.Index, member := m } :
          ContractionSystem.Family (X.sum W).overConfigurations))
        (funext fun v => (Sum.inl_getLeft _ _).symm)))

/-- The isomorphism from the inclusion with `ι_W` of `sumInteractionsInvObj a` onto `a`: the
identity when every instance of `a` carries an object of `X`, and the renaming of the lone instance
(`loneIso`) when an instance carries an object of `W`. -/
noncomputable def sumInteractionsInvIso (a : (X.sum W).InteractionGroupoid A R) :
    (sumInteractions X W A R hW).functor.obj (sumInteractionsInvObj a) ≅ a := by
  unfold sumInteractionsInvObj
  split
  · next h =>
    exact loneIso hW a _ _ (Sum.inr_getRight _ _).symm (eq_of_isRight hW a h.choose_spec).1
      (eq_of_isRight hW a h.choose_spec).2
  · exact eqToIso (mapInteractions_inl_unsumOf X W A R a _ _)

/-- **The inclusion with `ι_W` over `R_c` as an equivalence** (Corollary 4.23, STR-065, read over
`R_c`): `sumInteractions`, with the functor back `sumInteractionsInvObj` and the isomorphisms
`sumInteractionsInvIso` as its counit. -/
noncomputable def sumInteractionsEquivalence :
    ((X.interactions A R).sum W).Obj ≌ ((X.sum W).interactions A R).Obj :=
  have := sumInteractions_isEquivalence X W A R hW
  equivalenceOfPreimages (.ofFullyFaithful (sumInteractions X W A R hW).functor)
    sumInteractionsInvObj (sumInteractionsInvIso hW)

end Sums

section Stages

variable (X W : StellarList.GroupoidOver.{u, v, max (v + 1) (max u v) x, max v x'} Symbol)
  (A : Set Symbol) (R : Set (Label Symbol))
  (hW : ∀ (w : W.overConfigurations.Obj) (r : (W.overConfigurations.over.proj.obj w).S),
    (stellarSystem.{u, v} Symbol).typ (W.overConfigurations.over.proj.obj w).C r ∉
      (stellarSystem.{u, v} Symbol).typesOn A)

/-- **From `Int_{A,R}(X) + W` to the executions of `X + W`**, over `R_k`: the base change of the
inclusion with `ι_W` (`sumInteractions`), followed by the map back of the reading of `X + W`,
which reads an interaction as the execution with its family, its links and the marks `1`. -/
noncomputable def sumToExecutions :
    ContractionSystem.MapOver ((X.interactions A R).sum W).overConfigurations
      ((X.sum W).executions A R) :=
  ((sumInteractions X W A R hW).baseChange toConfigurations id).comp
    ((X.sum W).readingInvOver A R)

/-- `sumToExecutions` at an interaction `δ` of `X`: the execution of `X + W` with the instances
of `δ`, each carrying the image under `inl` of its object, the links of `δ` and the marks `1`. -/
theorem sumToExecutions_obj_inl (δ : (X.interactions A R).Obj) :
    (sumToExecutions X W A R hW).functor.obj (Sum.inl δ) =
      (X.sum W).ofInteraction A R ((mapInteractions (inlMap X W) A R).functor.obj δ) :=
  rfl

/-- `sumToExecutions` at an object `w` of `W`: the execution of `X + W` with the lone instance
of `w`, carrying the image of `w` under `inr`, and no link. -/
theorem sumToExecutions_obj_inr (w : W.Obj) :
    (sumToExecutions X W A R hW).functor.obj (Sum.inr w) =
      (X.sum W).ofInteraction A R
        ((mapInteractions (inrMap X W) A R).functor.obj ((loneOver W A R hW).functor.obj w)) :=
  rfl

/-- **The instances of `sumToExecutions` at an interaction `δ` of `X`**: those of `δ`, each
carrying the image under `inl` of its object. -/
theorem sumToExecutions_obj_inl_y (δ : (X.interactions A R).Obj) :
    ((sumToExecutions X W A R hW).functor.obj (Sum.inl δ)).toMarked.y =
      ContractionSystem.famMapObj (overConfigurationsMap (inlMap X W)) δ.obj :=
  rfl

/-- **The links of `sumToExecutions` at an interaction `δ` of `X`**: those of `δ`, moved along
the bijections of `inl` on positions. -/
theorem sumToExecutions_obj_inl_N (δ : (X.interactions A R).Obj) :
    ((sumToExecutions X W A R hW).functor.obj (Sum.inl δ)).toMarked.N =
      δ.val.1.pairs.map (sym2Equiv ((ContractionSystem.famMap
        (overConfigurationsMap (inlMap X W))).pos δ.obj)).toEmbedding :=
  rfl

/-- **The instance of `sumToExecutions` at an object `w` of `W`**: one instance, carrying the
image of `w` under `inr`. -/
theorem sumToExecutions_obj_inr_y (w : W.Obj) :
    ((sumToExecutions X W A R hW).functor.obj (Sum.inr w)).toMarked.y =
      { Index := PUnit, member := fun _ => Sum.inr w } :=
  rfl

/-- **`sumToExecutions` at an object `w` of `W` has no link.** -/
theorem sumToExecutions_obj_inr_N (w : W.Obj) :
    ((sumToExecutions X W A R hW).functor.obj (Sum.inr w)).toMarked.N = ∅ :=
  rfl

/-- **`sumToExecutions` on morphisms of interactions of `X`** keeps their bijections. -/
theorem sumToExecutions_map_inl_perm {δ δ' : (X.interactions A R).Obj} (g : δ ⟶ δ') :
    ⇑((sumToExecutions X W A R hW).functor.map (X := Sum.inl δ) (Y := Sum.inl δ')
      (ULift.up g)).base.perm = ⇑g.hom.perm :=
  rfl

/-- `sumToExecutions` as an equivalence: the inclusion with `ι_W` as an equivalence
(`sumInteractionsEquivalence`), followed by the stellar reading of `X + W` read backwards. -/
noncomputable def sumToExecutionsEquivalence :
    ((X.interactions A R).sum W).Obj ≌ ((X.sum W).executions A R).Obj :=
  (sumInteractionsEquivalence (X := X) (R := R) hW).trans
    ((X.sum W).readingEquivalence A R).symm

end Stages

section Expansion

variable (X W : StellarList.GroupoidOver.{u, v, max (v + 1) (max u v) x, max v x'} Symbol)
  (A B : Set Symbol) (R₁ R₂ : Set (Label Symbol))
  (hW : ∀ (w : W.overConfigurations.Obj) (r : (W.overConfigurations.over.proj.obj w).S),
    (stellarSystem.{u, v} Symbol).typ (W.overConfigurations.over.proj.obj w).C r ∉
      (stellarSystem.{u, v} Symbol).typesOn A)
  {L : Set (Label Symbol)}
  (hY : (stellarSystem.{u, v} Symbol).OverTypes L (X.sum W).overConfigurations)
  (ha : (stellarSystem.{u, v} Symbol).StagingConditionA L R₁ R₂ A B)

/-- **Expansion over `R_k`**: the map back of the reading of `Int_{B,R₂}(Int_{A,R₁}(X) + W)`,
`Int_{(B,R₂)}` of `sumToExecutions`, `Θ` and the reading of `Int_{A ∪ B,R₂}(X + W)`. -/
noncomputable def expandConfigurations :
    ContractionSystem.MapOver (((X.interactions A R₁).sum W).interactions B R₂).overConfigurations
      ((X.sum W).interactions (A ∪ B) R₂).overConfigurations :=
  (((X.interactions A R₁).sum W).readingInvOver B R₂).comp
    ((ContractionSystem.intMap (sumToExecutions X W A R₁ hW) stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).symbolSelection R₂ B)).comp
      (((stellarSystem.{u, v} Symbol).stagingMap stellarSystem_typesKept stellarSystem_natural
          stellarSystem_local stellarSystem_staged hY ha).comp
        ((X.sum W).readingOver (A ∪ B) R₂)))

/-- **Expansion over `R_c`** (Paper I at main e351704d, Theorem 4.24, STR-066), for `W` whose
labels are not literals on `A`: the map over `R_c` from `Int_{B,R₂}(Int_{A,R₁}(X) + W)` to
`Int_{A ∪ B,R₂}(X + W)` whose base change is `expandConfigurations`. -/
noncomputable def expandOver :
    Contraction.MapOver (((X.interactions A R₁).sum W).interactions B R₂).over
      ((X.sum W).interactions (A ∪ B) R₂).over :=
  Contraction.MapOver.ofBaseChange toConfigurationsFullyFaithful
    (expandConfigurations X W A B R₁ R₂ hW hY ha)

/-- Expansion over `R_c` keeps weights and degrees, as the readings, their maps back, the
inclusion with `ι_W`, `Int` of a map that keeps them and `Θ` do. -/
theorem expandOver_keeps : (expandOver X W A B R₁ R₂ hW hY ha).Keeps :=
  Contraction.MapOver.ofBaseChange_keeps _ Function.injective_id
    ((MapOver.quasiInverse_keeps (((X.interactions A R₁).sum W).readingOver_keeps B R₂)).comp
      ((ContractionSystem.intMap_keeps (sumToExecutions X W A R₁ hW) stellarSystem_natural _
          ((Contraction.MapOver.baseChange_keeps toConfigurations id
            (sumInteractions_keeps X W A R₁ hW)).comp
            (MapOver.quasiInverse_keeps ((X.sum W).readingOver_keeps A R₁)))).comp
        (((stellarSystem.{u, v} Symbol).stagingMap_keeps stellarSystem_typesKept
          stellarSystem_natural stellarSystem_local stellarSystem_staged hY ha).comp
          ((X.sum W).readingOver_keeps (A ∪ B) R₂))))

/-- The two stages of an interaction `Γ` of `Int_{B,R₂}(Int_{A,R₁}(X) + W)`: `Int_{(B,R₂)}` of
`sumToExecutions` at the execution of `Γ` with the marks `1`. Its instance at an instance `j` of
`Γ` is the execution `sumToExecutions(x_j)`, and its links are those of `Γ`, moved along the
bijections of `sumToExecutions` on positions. -/
noncomputable abbrev stagesOf (Γ : (((X.interactions A R₁).sum W).interactions B R₂).Obj) :
    (ContractionSystem.int stellarSystem_natural
      ((stellarSystem.{u, v} Symbol).symbolSelection R₂ B) ((X.sum W).executions A R₁)).Obj :=
  (ContractionSystem.intMap (sumToExecutions X W A R₁ hW) stellarSystem_natural
    ((stellarSystem.{u, v} Symbol).symbolSelection R₂ B)).functor.obj
    (((X.interactions A R₁).sum W).ofInteraction B R₂ Γ)

/-- The family of the two stages of `Γ`: at each instance `j` of `Γ`, the execution
`sumToExecutions(x_j)`. -/
theorem stagesOf_y (Γ : (((X.interactions A R₁).sum W).interactions B R₂).Obj) :
    (stagesOf X W A B R₁ R₂ hW Γ).toMarked.y =
      ContractionSystem.famMapObj (sumToExecutions X W A R₁ hW) Γ.obj :=
  rfl

/-- The links of the two stages of `Γ`: those of `Γ`, moved along the bijections of
`sumToExecutions` on positions. -/
theorem stagesOf_N (Γ : (((X.interactions A R₁).sum W).interactions B R₂).Obj) :
    (stagesOf X W A B R₁ R₂ hW Γ).toMarked.N = Γ.val.1.pairs.map
      (sym2Equiv
        ((ContractionSystem.famMap (sumToExecutions X W A R₁ hW)).pos Γ.obj)).toEmbedding :=
  rfl

/-- **The instances of an expansion** (Paper I at main e351704d, Theorem 4.24 and Definition
4.17(1), STR-066): the family of `Expand(Γ)` is that of the expansion over `R_k`
(`ContractionSystem.expand`) of the two stages of `Γ`, the family `(x_{j,v})_{(j, v)}` of the
instances `v` of the executions `sumToExecutions(x_j)`. -/
theorem expandOver_obj_obj (Γ : (((X.interactions A R₁).sum W).interactions B R₂).Obj) :
    ((expandOver X W A B R₁ R₂ hW hY ha).functor.obj Γ).obj =
      ((ContractionSystem.expand stellarSystem_typesKept stellarSystem_natural stellarSystem_local
        stellarSystem_staged).functor.obj (stagesOf X W A B R₁ R₂ hW Γ)).toMarked.y :=
  rfl

/-- **The instances of an expansion, one by one** (Paper I at main e351704d, Theorem 4.24,
STR-066): the instance `(j, v)` of `Expand(Γ)` carries the object at the instance `v` of
`sumToExecutions(x_j)`: an object of `δ` under `inl` when `x_j` is an interaction `δ` of
`X_A` (`sumToExecutions_obj_inl_y`), and `w` under `inr` when `x_j` is an object `w` of `W`
(`sumToExecutions_obj_inr_y`). -/
theorem expandOver_obj_member (Γ : (((X.interactions A R₁).sum W).interactions B R₂).Obj)
    (j : Γ.obj.Index)
    (v : ((sumToExecutions X W A R₁ hW).functor.obj (Γ.obj.member j)).toMarked.y.Index) :
    ((expandOver X W A B R₁ R₂ hW hY ha).functor.obj Γ).obj.member ⟨j, v⟩ =
      ((sumToExecutions X W A R₁ hW).functor.obj (Γ.obj.member j)).toMarked.y.member v :=
  rfl

/-- **The links of an expansion** (Paper I at main e351704d, Theorem 4.24 and Definition 4.17(1),
STR-066): the links of `Expand(Γ)` are the pairs of the expansion over `R_k` of the two stages of
`Γ`, the links of the instances, `⊔_j N_j`, and those of `Γ`, moved along
`(j, (v, r)) ↦ ((j, v), r)`. -/
theorem expandOver_obj_pairs (Γ : (((X.interactions A R₁).sum W).interactions B R₂).Obj) :
    ((expandOver X W A B R₁ R₂ hW hY ha).functor.obj Γ).val.1.pairs =
      ((ContractionSystem.expand stellarSystem_typesKept stellarSystem_natural stellarSystem_local
        stellarSystem_staged).functor.obj (stagesOf X W A B R₁ R₂ hW Γ)).toMarked.N :=
  rfl

/-- **Expansion over `R_c` on morphisms**: the reading of `Θ` of `Int_{(B,R₂)}(sumToExecutions)`
of the morphism of executions with the same bijection and morphisms of instances. -/
theorem expandOver_map {Γ Γ' : (((X.interactions A R₁).sum W).interactions B R₂).Obj}
    (f : Γ ⟶ Γ') :
    (expandOver X W A B R₁ R₂ hW hY ha).functor.map f =
      ((X.sum W).reading (A ∪ B) R₂).map
        (((stellarSystem.{u, v} Symbol).stagingMap stellarSystem_typesKept stellarSystem_natural
          stellarSystem_local stellarSystem_staged hY ha).functor.map
          ((ContractionSystem.intMap (sumToExecutions X W A R₁ hW) stellarSystem_natural
            ((stellarSystem.{u, v} Symbol).symbolSelection R₂ B)).functor.map
            ((((X.interactions A R₁).sum W).readingFullyFaithful B R₂).preimage
              (X := ((X.interactions A R₁).sum W).ofInteraction B R₂ Γ)
              (Y := ((X.interactions A R₁).sum W).ofInteraction B R₂ Γ') f))) :=
  congrArg (fun g => ((X.sum W).reading (A ∪ B) R₂).map
      (((stellarSystem.{u, v} Symbol).stagingMap stellarSystem_typesKept stellarSystem_natural
        stellarSystem_local stellarSystem_staged hY ha).functor.map
        ((ContractionSystem.intMap (sumToExecutions X W A R₁ hW) stellarSystem_natural
          ((stellarSystem.{u, v} Symbol).symbolSelection R₂ B)).functor.map g)))
    (readingEquivalence_inverse_map ((X.interactions A R₁).sum W) B R₂ f)

/-- **The bijection of an expanded morphism** (Paper I at main e351704d, Definition 4.17(1), read
over `R_c`): for `f = (ψ, (g_j)_j)`, the bijection of `Expand(f)` is `(j, v) ↦ (ψ(j), φ_j(v))`,
where `φ_j` is the bijection of `sumToExecutions(g_j)`. -/
theorem expandOver_map_perm {Γ Γ' : (((X.interactions A R₁).sum W).interactions B R₂).Obj}
    (f : Γ ⟶ Γ') (j : Γ.obj.Index)
    (v : ((sumToExecutions X W A R₁ hW).functor.obj (Γ.obj.member j)).toMarked.y.Index) :
    ((expandOver X W A B R₁ R₂ hW hY ha).functor.map f).hom.perm ⟨j, v⟩ =
      ⟨f.hom.perm j,
        ((sumToExecutions X W A R₁ hW).functor.map (f.hom.map j)).base.perm v⟩ := by
  rw [expandOver_map]
  rfl

/-- **The morphisms of instances of an expanded morphism** (Paper I at main e351704d, Definition
4.17(1), read over `R_c`): at `(j, v)`, those of `sumToExecutions(g_j)` at `v`, read across the
equality of their ends. -/
theorem expandOver_map_map_heq {Γ Γ' : (((X.interactions A R₁).sum W).interactions B R₂).Obj}
    (f : Γ ⟶ Γ') (j : Γ.obj.Index)
    (v : ((sumToExecutions X W A R₁ hW).functor.obj (Γ.obj.member j)).toMarked.y.Index) :
    HEq (((expandOver X W A B R₁ R₂ hW hY ha).functor.map f).hom.map ⟨j, v⟩)
      (((sumToExecutions X W A R₁ hW).functor.map (f.hom.map j)).base.map v) := by
  rw [expandOver_map]
  rfl

variable (hb : (stellarSystem.{u, v} Symbol).CoveringOn L (A ∩ B) R₁)

/-- **The composite of the four equivalences of expansion over `R_c`**, under (a) and (b): the
stellar reading of `Int_{B,R₂}(Int_{A,R₁}(X) + W)` read backwards, `Int_{(B,R₂)}` of
`sumToExecutions` with the functor back `Int_{(B,R₂)}` of its map back
(`ContractionSystem.intMapEquivalence`), `Θ` with collapse as its functor back
(`ContractionSystem.stagingMapEquivalence`) and the stellar reading of
`Int_{A ∪ B,R₂}(X + W)`. -/
noncomputable def expansionComposite :
    (((X.interactions A R₁).sum W).interactions B R₂).Obj ≌
      ((X.sum W).interactions (A ∪ B) R₂).Obj :=
  (((X.interactions A R₁).sum W).readingEquivalence B R₂).symm.trans
    ((ContractionSystem.intMapEquivalence stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).symbolSelection R₂ B) (sumToExecutions X W A R₁ hW)
        (sumToExecutionsEquivalence X W A R₁ hW).inverse
        (sumToExecutionsEquivalence X W A R₁ hW).counitIso
        (sumToExecutionsEquivalence X W A R₁ hW).unitIso.symm
        fun y => ((sumToExecutionsEquivalence X W A R₁ hW).counit_app_functor y).symm).trans
      (((stellarSystem.{u, v} Symbol).stagingMapEquivalence stellarSystem_typesKept
          stellarSystem_natural stellarSystem_local stellarSystem_staged hY ha hb).trans
        ((X.sum W).readingEquivalence (A ∪ B) R₂)))

/-- **The functor of the composite is expansion over `R_c`**: the four equivalences compose to
the functor of `expandOver`. -/
theorem expansionComposite_functor :
    (expansionComposite X W A B R₁ R₂ hW hY ha hb).functor =
      (expandOver X W A B R₁ R₂ hW hY ha).functor :=
  rfl

/-- **The functor back of the composite is collapse, read through the readings**: the functor
back of the stellar reading of `Int_{A ∪ B,R₂}(X + W)` (`ofInteraction`), then that of `Θ`,
collapse over `R_k` (`ContractionSystem.stagingMapEquivalence_inverse_obj`), then
`Int_{(B,R₂)}` of the map back of `sumToExecutions`, then the stellar reading of
`Int_{B,R₂}(Int_{A,R₁}(X) + W)`. -/
theorem expansionComposite_inverse :
    (expansionComposite X W A B R₁ R₂ hW hY ha hb).inverse =
      ((((X.sum W).readingEquivalence (A ∪ B) R₂).inverse ⋙
        ((stellarSystem.{u, v} Symbol).stagingMapEquivalence stellarSystem_typesKept
          stellarSystem_natural stellarSystem_local stellarSystem_staged hY ha hb).inverse) ⋙
        (ContractionSystem.intMap ((sumToExecutions X W A R₁ hW).quasiInverse
            (sumToExecutionsEquivalence X W A R₁ hW).inverse
            (sumToExecutionsEquivalence X W A R₁ hW).counitIso) stellarSystem_natural
          ((stellarSystem.{u, v} Symbol).symbolSelection R₂ B)).functor) ⋙
        ((X.interactions A R₁).sum W).reading B R₂ :=
  rfl

/- The composite is used through `expansionComposite_functor`, `expansionComposite_inverse` and
its own unit and counit only: unfolding its functor back makes the elaborator compare large
terms. -/
attribute [irreducible] expansionComposite

/-- **Expansion over `R_c` as an equivalence with collapse as its functor back** (Paper I at main
e351704d, Theorem 4.24, STR-066), under (a) and (b): `expansionComposite`, written with the
functor of `expandOver`, which is its functor (`expansionComposite_functor`). -/
noncomputable def expansionEquivalence :
    (((X.interactions A R₁).sum W).interactions B R₂).Obj ≌
      ((X.sum W).interactions (A ∪ B) R₂).Obj :=
  (expansionComposite X W A B R₁ R₂ hW hY ha hb).changeFunctor
    (eqToIso (expansionComposite_functor X W A B R₁ R₂ hW hY ha hb))

include hb in
/-- **Expansion over `R_c` is an equivalence** (Theorem 4.24, STR-066), under (a) and (b). -/
theorem expandOver_isEquivalence : (expandOver X W A B R₁ R₂ hW hY ha).functor.IsEquivalence :=
  (expansionEquivalence X W A B R₁ R₂ hW hY ha hb).isEquivalence_functor

/-- **Collapse over `R_c`** (Paper I at main e351704d, Theorem 4.24, STR-066), under (a) and (b):
the map back of expansion over `R_c` whose functor is the functor back of
`expansionEquivalence`; it sends an interaction to its collapse, the interaction of its
first-stage components read in `Int_{A,R₁}(X) + W` (`collapseOver_obj`). -/
noncomputable def collapseOver :
    Contraction.MapOver ((X.sum W).interactions (A ∪ B) R₂).over
      (((X.interactions A R₁).sum W).interactions B R₂).over :=
  (expandOver X W A B R₁ R₂ hW hY ha).quasiInverse
    (expansionEquivalence X W A B R₁ R₂ hW hY ha hb).inverse
    (expansionEquivalence X W A B R₁ R₂ hW hY ha hb).counitIso

/-- Collapse over `R_c` keeps weights and degrees, as expansion over `R_c` does. -/
theorem collapseOver_keeps : (collapseOver X W A B R₁ R₂ hW hY ha hb).Keeps :=
  MapOver.quasiInverse_keeps (expandOver_keeps X W A B R₁ R₂ hW hY ha)

/-- **The functor of collapse over `R_c` is the functor back of the composite**, which
`expansionComposite_inverse` spells out. -/
theorem collapseOver_functor :
    (collapseOver X W A B R₁ R₂ hW hY ha hb).functor =
      (expansionComposite X W A B R₁ R₂ hW hY ha hb).inverse :=
  rfl

/-- **Collapse over `R_c` on objects** (Paper I at main e351704d, Theorem 4.24 and Definition
4.17(2), STR-066): an interaction `a` of `X + W` is read as the execution with the marks `1`,
collapsed over `R_k` (`ContractionSystem.stagingMapEquivalence_inverse_obj`, the family of the
executions of its first-stage components, with the pairs of the second stage), carried to
`Int_{A,R₁}(X) + W` instance by instance by the map back of `sumToExecutions`, and read. -/
theorem collapseOver_obj (a : ((X.sum W).interactions (A ∪ B) R₂).Obj) :
    (collapseOver X W A B R₁ R₂ hW hY ha hb).functor.obj a =
      (((X.interactions A R₁).sum W).reading B R₂).obj
        ((ContractionSystem.intMap ((sumToExecutions X W A R₁ hW).quasiInverse
            (sumToExecutionsEquivalence X W A R₁ hW).inverse
            (sumToExecutionsEquivalence X W A R₁ hW).counitIso) stellarSystem_natural
          ((stellarSystem.{u, v} Symbol).symbolSelection R₂ B)).functor.obj
          (((stellarSystem.{u, v} Symbol).stagingMapEquivalence stellarSystem_typesKept
            stellarSystem_natural stellarSystem_local stellarSystem_staged hY ha hb).inverse.obj
            ((X.sum W).ofInteraction (A ∪ B) R₂ a))) := by
  rw [collapseOver_functor, expansionComposite_inverse]
  rfl

/-- **`Expand ∘ Collapse` is isomorphic over `R_c` to the identity** (Theorem 4.24, STR-066), by
the counit of `expansionEquivalence`, made of the renamings of collapse
(`ContractionSystem.collapseIso`) and of the lone instances (`loneIso`). -/
theorem collapseOver_comp_expandOver_isoOverBy :
    ((collapseOver X W A B R₁ R₂ hW hY ha hb).comp
        (expandOver X W A B R₁ R₂ hW hY ha)).IsoOverBy (Contraction.MapOver.id _)
      (expansionEquivalence X W A B R₁ R₂ hW hY ha hb).counitIso :=
  Contraction.MapOver.quasiInverse_comp_isoOverBy (expandOver X W A B R₁ R₂ hW hY ha)
    (expansionEquivalence X W A B R₁ R₂ hW hY ha hb).inverse
    (expansionEquivalence X W A B R₁ R₂ hW hY ha hb).counitIso

/-- **`Collapse ∘ Expand` is isomorphic over `R_c` to the identity** (Theorem 4.24, STR-066), by
the inverse of the unit of `expansionEquivalence`: its components are the morphisms whose
expansions are the renamings. -/
theorem expandOver_comp_collapseOver_isoOverBy :
    ((expandOver X W A B R₁ R₂ hW hY ha).comp
        (collapseOver X W A B R₁ R₂ hW hY ha hb)).IsoOverBy (Contraction.MapOver.id _)
      (expansionEquivalence X W A B R₁ R₂ hW hY ha hb).unitIso.symm :=
  Contraction.MapOver.comp_quasiInverse_isoOverBy (expandOver X W A B R₁ R₂ hW hY ha)
    (expansionEquivalence X W A B R₁ R₂ hW hY ha hb).inverse
    (expansionEquivalence X W A B R₁ R₂ hW hY ha hb).counitIso
    (expansionEquivalence X W A B R₁ R₂ hW hY ha hb).unitIso.symm
    fun y => ((expansionEquivalence X W A B R₁ R₂ hW hY ha hb).counit_app_functor y).symm

end Expansion

end StellarList.GroupoidOver

namespace StellarList.Programme

variable {Symbol : Type u}
  (X W : StellarList.Programme.{u, v, max (v + 1) (max u v) x, max v x'} Symbol)
  {A : Set Symbol} (hW : W.FreeOf A) (B : Set Symbol)

/-- **Expansion** (Paper I at main e351704d, Theorem 4.24, STR-066), for `W` free of `A`: the map
over `R_c` from `Int_B(X_A + W)` to `Int_{A ∪ B}(X + W)` that replaces each instance carrying an
interaction `δ` of `X_A` by the instances of `δ`, with its links, and keeps the instances that
carry objects of `W`, each as the lone instance of its execution; with `R₁ = Req(X)`,
`R₂ = Req(X) ∪ Req(W)` and `L` the labels of `X + W`. -/
noncomputable def expandOver :
    Contraction.MapOver (((X.execution A).sum W).execution B).toGroupoidOver.over
      ((X.sum W).execution (A ∪ B)).toGroupoidOver.over :=
  GroupoidOver.expandOver X.toGroupoidOver W.toGroupoidOver A B X.requirement
    (X.requirement ∪ W.requirement) hW.typ_notMem_typesOn
    (X.sum W).toGroupoidOver.overTypes_allLabels (stagingConditionA_sum hW B _)

/-- **Expansion keeps weights and degrees** (Theorem 4.24, STR-066). -/
theorem expandOver_keeps : (expandOver X W hW B).Keeps :=
  GroupoidOver.expandOver_keeps _ _ _ _ _ _ _ _ _

/-- **Expansion is an equivalence** (Theorem 4.24, STR-066), for `W` free of `A`. -/
theorem expandOver_isEquivalence : (expandOver X W hW B).functor.IsEquivalence :=
  GroupoidOver.expandOver_isEquivalence _ _ _ _ _ _ _ _ _ (coveringOn_sum hW B)

/-- **Collapse** (Paper I at main e351704d, Theorem 4.24, STR-066), for `W` free of `A`: the
quasi-inverse of expansion, the map over `R_c` from `Int_{A ∪ B}(X + W)` to `Int_B(X_A + W)`. -/
noncomputable def collapseOver :
    Contraction.MapOver ((X.sum W).execution (A ∪ B)).toGroupoidOver.over
      (((X.execution A).sum W).execution B).toGroupoidOver.over :=
  GroupoidOver.collapseOver X.toGroupoidOver W.toGroupoidOver A B X.requirement
    (X.requirement ∪ W.requirement) hW.typ_notMem_typesOn
    (X.sum W).toGroupoidOver.overTypes_allLabels (stagingConditionA_sum hW B _)
    (coveringOn_sum hW B)

/-- **Collapse keeps weights and degrees** (Theorem 4.24, STR-066). -/
theorem collapseOver_keeps : (collapseOver X W hW B).Keeps :=
  GroupoidOver.collapseOver_keeps _ _ _ _ _ _ _ _ _ _

/-- **`Expand ∘ Collapse` is isomorphic over `R_c` to the identity** (Theorem 4.24, STR-066), by
the canonical renamings of instances, the counit of `GroupoidOver.expansionEquivalence`. -/
theorem collapseOver_comp_expandOver_isoOver :
    ((collapseOver X W hW B).comp (expandOver X W hW B)).IsoOver (Contraction.MapOver.id _) :=
  ⟨_, GroupoidOver.collapseOver_comp_expandOver_isoOverBy _ _ _ _ _ _ _ _ _ _⟩

/-- **`Collapse ∘ Expand` is isomorphic over `R_c` to the identity** (Theorem 4.24, STR-066), by
the inverse of the unit of `GroupoidOver.expansionEquivalence`. -/
theorem expandOver_comp_collapseOver_isoOver :
    ((expandOver X W hW B).comp (collapseOver X W hW B)).IsoOver (Contraction.MapOver.id _) :=
  ⟨_, GroupoidOver.expandOver_comp_collapseOver_isoOverBy _ _ _ _ _ _ _ _ _ _⟩

end StellarList.Programme

end Contraction
