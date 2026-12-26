import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledExecutions
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ProgrammeInteractions

/-!
# Executions of programmes over the groupoid of labelled lists

Paper II (Algebra) at main 67ceca11, Definition 4.7 (ALG-031), *Interactions and execution*, its
items (4) and (5), Theorem 4.9 (ALG-033), *Correspondence*, with its square, and the first
statement of Corollary 4.10 (ALG-034), *Presentation invariance*, for the paper's programmes:
groupoids over `Rcat` with weights in `k`, any groups and a requirement (`LabelledProgramme`,
Definition 4.6, `LabelledProgrammes.lean`), with finite hom-sets, positions in an infinite type
`Pos`, and `k` of characteristic `0`. The interactions and their residuals are those of
`ProgrammeInteractions.lean`.

The proof of Theorem 4.9 goes through Paper I's Lemma 4.12, *The stellar reading* (Paper I at main
67ceca11, STR-055): read over `R_k` of stellar resolution (`LabelledProgramme.toProgramme`),
`Int_{B,R}(X)` is the groupoid `GroupoidOver.Accepted B R`, by a reading that is full and faithful
and a bijection of the objects, keeps weights and degrees, and along which `E : Rcat → R_k`
carries each residual to the residual of the contraction (`famResidual_eq`). Theorem 4.9 over
`R_k` of stellar resolution (`labelledSystem_series_interactions`) then gives the formula, carried
to `Λ` (`LabelledProgramme.series_eq_map`, `map_algebraExecution`).

* `acceptedOn_image_iff`: an isomorphism of families carries accepted interactions to accepted
  ones, and back (Paper I, Lemma 3.13, *Transport*, STR-030, for the isomorphisms of families of one
  programme and for acceptance).
* `InteractionGroupoid` and `finite_hom_interactionGroupoid`: **Definition 4.7(4) and (5)**, the
  groupoid `Int_{B,R}(X)` of the accepted interactions and their isomorphisms, with finite
  hom-sets (Paper I, Proposition 3.14(1), STR-031).
* `toAccepted`, `toAcceptedFullyFaithful`, `acceptedEquiv` and `essSurj_toAccepted`: the stellar
  reading of the groupoid (Paper I, Lemma 4.12), through `IndexedFamily.PairProperty.elementsMap`,
  since an accepted interaction is a connected interaction of the selection `(B, R)`
  (`connected_of_acceptedOn`).
* `residualFunctor` and `residualFunctor_map_apply`: **the residual functor**
  `res : Int_{B,R}(X) → Rcat` (Definition 4.7(3) and (4); Paper I, Proposition 3.14(2)), which
  sends an isomorphism to the restriction of its occurrence map.
* `interactionGroupoidOver`, `interactions`, `execution` and `requirement_interactions`:
  **Definition 4.7(5)**, the programme `Int_{B,R}(X)` with the weights `w(Γ) = ∏_v w(x_v)`, the
  degrees `n(Γ) = ∑_v n(x_v)` and the requirement `Req(X)`, and the execution
  `X_B = Int_{B,Req(X)}(X)`; `finiteInEachDegree_interactions`: it is finite in each degree when
  `X` is.
* `series_interactions`: **Theorem 4.9**, `log E_{B,R}[e^{μ(X)}] = μ(Int_{B,R}(X))`, the sum of
  `w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)` over the classes of `Int_{B,R}(X)`, for every requirement set `R`;
  `series_execution`: its square, `μ(X_B) = μ(X)_B`.
* `series_execution_eq_of_series_eq`: **Corollary 4.10**, the first statement.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`LabelledProgramme.AcceptedOn`, `Solvable`, `residual`, `place`, `acceptedOn_iff`,
`mem_residual_positions`, `residual_label` and `famResidual_eq` (`ProgrammeInteractions.lean`);
`LabelledProgramme` with its fields, `toProgramme`, `series`, `series_eq_map` and
`FiniteInEachDegree`, `GroupoidOver.listLabels`, `labelledExecution` and `map_algebraExecution`
(`LabelledProgrammes.lean`); `LabelledLists`, `PlacedLabelledList.Hom.toEquiv`,
`PlacedLabelledList.Hom.ext` and `PlacedLabelledList.homOfExists` (`LabelledLists.lean`);
`labelledSystem` with `labelledSystem_typesKept`, `labelledSystem_natural` and
`labelledSystem_unitary` (`LabelledContractionSystem.lean`); `PlacedList.positions`
(`PlacedConfiguration.lean`); `Label`, `Label.mk`, `PlacedLabelledList.values` and
`PlacedLabelledList.toConfiguration` (`PlacedLabelledConfiguration.lean`); and
`labelledSystem_series_interactions` (`LabelledExecutions.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`: `positions` and `pairSupport`
(`ContractionSystem.lean`); `mem_positions_smul` (`Classes.lean`); `selectionOn`
(`SelectionLaw.lean`); `GroupoidOver.FamPos`, `posMap`, `positionsFunctor` and `IsFamMatching`
(`PlacedFamilies.lean`); `GroupoidOver.interactionProperty` (`Interactions.lean`);
`GroupoidOver.famContract`, `famContract_image`, `famResidual_eq_smul`, `placementPerm`,
`placementPerm_apply`, `Accepted`, `interactionGroupoid` and
`finiteInEachDegree_interactionGroupoid`, and `Programme.interactions` (`Executions.lean`);
`Configurations` with `mk`, `GroupoidOver.toValued`, `GroupoidOver.finiteInEachDegree_iff` and
`GroupoidOver.series_eq_of_fullyFaithful` (`ConfigurationGroupoid.lean`);
`GroupoidOver.constantCoeff_series` (`StagingCounts.lean`); and `Programme` with its fields, and
`presented_mono` (`WeightedStaging.lean`). From `TranscendentalSyntaxMathlib/Algebra/`:
`GroupoidOver` with its fields (`GroupoidsOver.lean`); `ValuedGroupoid` with its fields
(`GroupoidSeries.lean`); `IndexedFamily` with its fields, and `ValuedGroupoid.indexedFamilies`
(`IndexedFamilies.lean`); and `IndexedFamily.posMap_id`, `posMap_comp`, `famConnected_image`,
`MarkedPairs` with `mk` and its fields, `PairProperty` with its fields, `PairProperty.Elements`,
`PairProperty.connected`, `PairProperty.elementsMap`, `PairProperty.elementsMapFullyFaithful` and
`PairProperty.val_eq_map_of_hom` (`FamilyComponents.lean`). The list gives the package
declarations that the code writes; the module's terms also contain others, which are not listed:
instances, fields and constructors that Lean fills in, and declarations in the statements of those
listed or in the definitions that Lean unfolds. No core declaration is used.
-/

namespace Contraction

open CategoryTheory PowerSeries

universe u v u' v' u'' v''

namespace LabelledProgramme

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  {I : Type u'} [Groupoid.{v'} I] (X : LabelledProgramme k Symbol Pos I) [Infinite Pos]

/-! ## The interaction groupoid (Definition 4.7(4) and (5)) -/

section Groupoid

variable {B : Set Symbol} {R : Set (Label Symbol)}

/-- **Transport** (Paper I, Lemma "Transport"): an isomorphism of families carries the links of an
accepted interaction to those of an accepted interaction, and back. -/
theorem acceptedOn_image_iff {F F' : IndexedFamily.{u', 0} I} (f : F ⟶ F')
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) :
    X.AcceptedOn B R F' (N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f))) ↔
      X.AcceptedOn B R F N := by
  rw [acceptedOn_iff, acceptedOn_iff]
  have hI := (X.toProgramme.toGroupoidOver.interactionProperty
    ((labelledSystem k Symbol Pos).selectionOn B R)).holds_map f ⟨N, fun _ => ()⟩
  have hC := IndexedFamily.famConnected_image (S := X.toProgramme.toGroupoidOver.positionsFunctor)
    f N
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h1' := hI.1 h1
    refine ⟨⟨h1', hC.1 h2⟩, fun h0 => h3 ?_⟩
    rw [X.toProgramme.toGroupoidOver.famContract_image labelledSystem_natural f h1'.1, h0,
      Finsupp.mapDomain_zero]
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨hI.2 h1, hC.2 h2⟩, fun h0 => h3 ?_⟩
    rw [X.toProgramme.toGroupoidOver.famContract_image labelledSystem_natural f h1.1] at h0
    exact Finsupp.mapDomain_injective (MulAction.injective _)
      (h0.trans Finsupp.mapDomain_zero.symm)

variable (B R) in
/-- Being accepted on `B` relative to `R`, a property of sets of links kept by the isomorphisms of
families. -/
def acceptedProperty :
    IndexedFamily.PairProperty.{u', v', _, 0, 0} X.toProgramme.toGroupoidOver.positionsFunctor
      Unit where
  holds F A := X.AcceptedOn B R F A.pairs
  holds_map f A := X.acceptedOn_image_iff f A.pairs

variable (B R) in
/-- **The interaction groupoid** `Int_{B,R}(X)` (Definition 4.7(4) and (5)): the interactions
accepted on `B` relative to `R`, and as morphisms `Γ → Γ'` the isomorphisms `(φ, g)` of families,
a bijection `φ` of the instances with a morphism `g_v : x_v → x'_{φ(v)}` of `X` at each instance,
whose occurrence map `(v, r) ↦ (φ(v), p(g_v)(r))` carries the links of `Γ` onto those of `Γ'`. -/
abbrev InteractionGroupoid : Type _ := (X.acceptedProperty B R).Elements

variable (B R) in
/-- The interaction groupoid has finite hom-sets when `X` has. -/
theorem finite_hom_interactionGroupoid [∀ x x' : I, Finite (x ⟶ x')]
    (e e' : X.InteractionGroupoid B R) : Finite (e ⟶ e') :=
  inferInstance

/-- The links of an accepted interaction are a matching of the positions of its family, read over
`R_k` (`acceptedOn_iff`). -/
theorem isFamMatching_of_mem (e : X.InteractionGroupoid B R) :
    X.toProgramme.toGroupoidOver.IsFamMatching e.obj e.val.1.pairs :=
  (X.acceptedOn_iff.1 e.val.2).1.1.1

/-- An accepted interaction is solvable. -/
theorem solvable_of_mem (e : X.InteractionGroupoid B R) : X.Solvable e.obj e.val.1.pairs :=
  e.val.2.2.2.2.1

/-- Read over `R_k`, the contraction of an accepted interaction along its links is not `0`
(`acceptedOn_iff`). -/
theorem famContract_ne_zero_of_mem (e : X.InteractionGroupoid B R) :
    X.toProgramme.toGroupoidOver.famContract e.obj e.val.1.pairs ≠ 0 :=
  (X.acceptedOn_iff.1 e.val.2).2

variable (B R) in
/-- The links of an accepted interaction, read over `R_k`, are a connected interaction matching of
the selection `(B, R)` (`acceptedOn_iff`). -/
theorem connected_of_acceptedOn (F : IndexedFamily.{u', 0} I)
    (A : IndexedFamily.MarkedPairs X.toProgramme.toGroupoidOver.positionsFunctor Unit F)
    (h : (X.acceptedProperty B R).holds F A) :
    (X.toProgramme.toGroupoidOver.interactionProperty
      ((labelledSystem k Symbol Pos).selectionOn B R)).connected.holds F A :=
  (X.acceptedOn_iff.1 h).1

variable (B R) in
/-- **The stellar reading of the interaction groupoid** (Paper I, Lemma "The stellar reading"):
`Int_{B,R}(X)` goes to the groupoid `Accepted B R` of `X` read over `R_k`, its connected
interaction matchings of the selection `(B, R)` whose contraction is not `0`, with the same
families, links and morphisms. -/
noncomputable def toAccepted :
    X.InteractionGroupoid B R ⥤ X.toProgramme.toGroupoidOver.Accepted B R where
  obj e := ⟨(IndexedFamily.PairProperty.elementsMap (X.connected_of_acceptedOn B R)).obj e,
    (X.acceptedOn_iff.1 e.val.2).2⟩
  map g := InducedCategory.homMk
    ((IndexedFamily.PairProperty.elementsMap (X.connected_of_acceptedOn B R)).map g)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (B R) in
/-- The stellar reading of the interaction groupoid is full and faithful. -/
noncomputable def toAcceptedFullyFaithful : (X.toAccepted B R).FullyFaithful where
  preimage g :=
    (IndexedFamily.PairProperty.elementsMapFullyFaithful (X.connected_of_acceptedOn B R)).preimage
      g.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

variable (B R) in
/-- **The stellar reading is a bijection of the objects** (Paper I, Lemma "The stellar reading"):
every connected interaction matching of the selection `(B, R)` whose contraction is not `0` is an
accepted interaction, with the same family and links. -/
noncomputable def acceptedEquiv :
    X.InteractionGroupoid B R ≃ X.toProgramme.toGroupoidOver.Accepted B R where
  toFun := (X.toAccepted B R).obj
  invFun a := Functor.elementsMk _ a.1.obj ⟨a.1.val.1, X.acceptedOn_iff.2 ⟨a.1.val.2, a.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The stellar reading of the interaction groupoid is essentially surjective. -/
instance essSurj_toAccepted : (X.toAccepted B R).EssSurj where
  mem_essImage a := ⟨(X.acceptedEquiv B R).symm a, ⟨Iso.refl _⟩⟩

end Groupoid

/-! ## The residual functor and the programme of interactions (Definition 4.7(3)–(5)) -/

section Programme

variable {B : Set Symbol} {R : Set (Label Symbol)} {e e' : X.InteractionGroupoid B R}

/-- An isomorphism of accepted interactions carries the labelled configuration of the residual of
its source to that of its target, by its permutation of `Pos`. -/
theorem smul_residual (g : e ⟶ e') :
    X.toProgramme.toGroupoidOver.placementPerm g.hom •
        (X.residual e.obj e.val.1.pairs).toConfiguration =
      (X.residual e'.obj e'.val.1.pairs).toConfiguration := by
  rw [← famResidual_eq (X.solvable_of_mem e), ← famResidual_eq (X.solvable_of_mem e')]
  exact (X.toProgramme.toGroupoidOver.famResidual_eq_smul labelledSystem_natural
    labelledSystem_unitary g.hom (X.isFamMatching_of_mem e) (X.famContract_ne_zero_of_mem e)
    (congrArg IndexedFamily.MarkedPairs.pairs
      (IndexedFamily.PairProperty.val_eq_map_of_hom g))).symm

/-- A morphism of accepted interactions carries the positions of the residual of its source onto
those of the residual of its target, by the permutation of `Pos` of its placements. -/
theorem mem_residual_positions_iff (g : e ⟶ e') (p : Pos) :
    p ∈ (X.residual e.obj e.val.1.pairs).values.positions ↔
      X.toProgramme.toGroupoidOver.placementPerm g.hom p ∈
        (X.residual e'.obj e'.val.1.pairs).values.positions := by
  show p ∈ (labelledSystem k Symbol Pos).positions
      (X.residual e.obj e.val.1.pairs).toConfiguration ↔
    _ ∈ (labelledSystem k Symbol Pos).positions (X.residual e'.obj e'.val.1.pairs).toConfiguration
  rw [← X.smul_residual g]
  exact (labelledSystem k Symbol Pos).mem_positions_smul.symm

variable (B R) in
/-- **The residual functor** `res : Int_{B,R}(X) → Rcat` (Definition 4.7(3) and (4); Paper I,
Proposition "The residual functor"): an accepted interaction goes to its residual, and an
isomorphism to the restriction of its occurrence map to the unlinked occurrences, read on their
positions (`residualFunctor_map_apply`). -/
noncomputable def residualFunctor : X.InteractionGroupoid B R ⥤ LabelledLists Symbol Pos where
  obj e := X.residual e.obj e.val.1.pairs
  map g := PlacedLabelledList.homOfExists
    ((X.toProgramme.toGroupoidOver.placementPerm g.hom).subtypeEquiv
      (X.mem_residual_positions_iff g))
    ⟨X.toProgramme.toGroupoidOver.placementPerm g.hom, fun _ => rfl, X.smul_residual g⟩
  map_id e := PlacedLabelledList.Hom.ext (Equiv.ext fun p => Subtype.ext (by
    obtain ⟨o, -, ho⟩ := mem_residual_positions.1 p.2
    change X.toProgramme.toGroupoidOver.placementPerm (𝟙 e.obj) (p : Pos) = p
    rw [← ho, X.toProgramme.toGroupoidOver.placementPerm_apply]
    exact congrArg (X.place e.obj) (IndexedFamily.posMap_id o)))
  map_comp {e₁ _ e₃} f g := PlacedLabelledList.Hom.ext (Equiv.ext fun p => Subtype.ext (by
    obtain ⟨o, -, ho⟩ := mem_residual_positions.1 p.2
    change X.toProgramme.toGroupoidOver.placementPerm (f.hom ≫ g.hom) (p : Pos) =
      X.toProgramme.toGroupoidOver.placementPerm g.hom
        (X.toProgramme.toGroupoidOver.placementPerm f.hom p)
    rw [← ho, X.toProgramme.toGroupoidOver.placementPerm_apply,
      X.toProgramme.toGroupoidOver.placementPerm_apply,
      X.toProgramme.toGroupoidOver.placementPerm_apply]
    exact congrArg (X.place e₃.obj) (IndexedFamily.posMap_comp f.hom g.hom o)))

/-- The residual functor sends an isomorphism `(φ, g)` to its occurrence map, read on the
positions of the unlinked occurrences: the position of `(v, r)` goes to the position of
`(φ(v), p(g_v)(r))`. -/
theorem residualFunctor_map_apply (g : e ⟶ e') (o : X.toProgramme.toGroupoidOver.FamPos e.obj)
    (ho : o ∉ pairSupport e.val.1.pairs) :
    (PlacedLabelledList.Hom.toEquiv ((X.residualFunctor B R).map g)
      ⟨X.place e.obj o, mem_residual_positions.2 ⟨o, ho, rfl⟩⟩ : Pos) =
      X.place e'.obj (X.toProgramme.toGroupoidOver.posMap g.hom o) :=
  X.toProgramme.toGroupoidOver.placementPerm_apply g.hom o

variable (B R) in
/-- **The interaction groupoid over `Rcat`** (Definition 4.7(3) and (5)): `Int_{B,R}(X)`, over
`Rcat` by the residual functor, with the weight `w(Γ) = ∏_v w(x_v)` and the degree
`n(Γ) = ∑_v n(x_v)`. -/
noncomputable def interactionGroupoidOver :
    GroupoidOver (LabelledLists Symbol Pos) k (X.InteractionGroupoid B R) where
  proj := X.residualFunctor B R
  weight e := ∏ v, X.toGroupoidOver.weight (e.obj.member v)
  degree e := ∑ v, X.toGroupoidOver.degree (e.obj.member v)
  weight_eq_of_hom g :=
    X.toProgramme.toGroupoidOver.toValued.indexedFamilies.weight_eq_of_hom g.hom
  degree_eq_of_hom g :=
    X.toProgramme.toGroupoidOver.toValued.indexedFamilies.degree_eq_of_hom g.hom

/-- The labels of the residuals are labels of `X`. -/
theorem listLabels_interactionGroupoidOver_subset :
    (X.interactionGroupoidOver B R).listLabels ⊆ X.toGroupoidOver.listLabels := by
  rintro _ ⟨e, q, hq, rfl⟩
  obtain ⟨o, -, rfl⟩ := mem_residual_positions.1 hq
  exact ⟨e.obj.member o.1, o.2.1, o.2.2, congrArg Label.mk (residual_label o).symm⟩

variable (B R) in
/-- **The programme of the interactions** `Int_{B,R}(X)` (Definition 4.7(5)): the interaction
groupoid over `Rcat`, with the requirement `Req(X)`. Its degrees are at least `1`, since an
interaction has an instance, and it keeps the representation invariant, since the labels of the
residuals are labels of `X`. -/
noncomputable def interactions : LabelledProgramme k Symbol Pos (X.InteractionGroupoid B R) where
  toGroupoidOver := X.interactionGroupoidOver B R
  requirement := X.requirement
  one_le_degree e := by
    obtain ⟨v⟩ := e.val.2.1.1
    exact (X.one_le_degree (e.obj.member v)).trans
      (Finset.single_le_sum (f := fun w => X.toGroupoidOver.degree (e.obj.member w))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
  presented_labels_subset :=
    (LinearContractionSystem.presented_mono X.listLabels_interactionGroupoidOver_subset).trans
      X.presented_labels_subset

variable (B) in
/-- **The execution** `X_B := Int_B(X) = Int_{B,Req(X)}(X)` of a programme on a set of symbols `B`
(Definition 4.7(5)), with the residual functor, the weights, the degrees and the requirement
`Req(X)`. -/
noncomputable abbrev execution :
    LabelledProgramme k Symbol Pos (X.InteractionGroupoid B X.requirement) :=
  X.interactions B X.requirement

variable (B R) in
/-- Execution keeps the requirement (Definition 4.7(5)): `Req(Int_{B,R}(X)) = Req(X)`. -/
theorem requirement_interactions : (X.interactions B R).requirement = X.requirement :=
  rfl

variable (B R) in
/-- The programme of the interactions of a programme finite in each degree is finite in each
degree (Definition 4.7, by Lemma 4.8(3)). -/
theorem finiteInEachDegree_interactions (hX : X.FiniteInEachDegree) :
    (X.interactions B R).FiniteInEachDegree :=
  (LinearContractionSystem.GroupoidOver.finiteInEachDegree_iff
    (X := (X.interactions B R).toProgramme.toGroupoidOver)
    (X' := X.toProgramme.toGroupoidOver.interactionGroupoid labelledSystem_natural
      labelledSystem_unitary B R)
    (X.toAccepted B R) (X.toAcceptedFullyFaithful B R) fun _ => rfl).1
    (X.toProgramme.toGroupoidOver.finiteInEachDegree_interactionGroupoid labelledSystem_typesKept
      labelledSystem_natural labelledSystem_unitary X.one_le_degree hX B R)

end Programme

/-! ## Theorem 4.9 -/

section Correspondence

variable [CharZero k]

/-- **Theorem 4.9** (ALG-033), *Correspondence*: for a programme `X` with finite hom-sets, finite
in each degree, a set of symbols `B` and every requirement set `R`,
`log E_{B,R}[e^{μ(X)}] = ∑_{[Γ]} w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)`, summed over the classes of
`Int_{B,R}(X)`: the right side is the series `μ(Int_{B,R}(X))` of the programme of the
interactions. -/
theorem series_interactions [∀ x x' : I, Finite (x ⟶ x')] (hX : X.FiniteInEachDegree)
    (B : Set Symbol) (R : Set (Label Symbol)) :
    (X.interactions B R).series = labelledExecution k Symbol Pos R B X.series := by
  rw [series_eq_map (X.interactions B R), series_eq_map X, ← map_algebraExecution R B
    (LinearContractionSystem.GroupoidOver.constantCoeff_series _ X.toProgramme.one_le_degree)]
  congr 1
  rw [← labelledSystem_series_interactions X.toProgramme hX B R]
  exact (LinearContractionSystem.GroupoidOver.series_eq_of_fullyFaithful
    (X := (X.interactions B R).toProgramme.toGroupoidOver)
    (X' := (X.toProgramme.interactions labelledSystem_typesKept labelledSystem_natural
      labelledSystem_unitary B R).toGroupoidOver)
    (X.toAccepted B R) (X.toAcceptedFullyFaithful B R) (fun _ => rfl) (fun _ => rfl)
    fun e => ⟨eqToHom (congrArg (fun C => (⟨C⟩ : (labelledSystem k Symbol Pos).Configurations))
      (famResidual_eq (X.solvable_of_mem e)).symm)⟩).symm

/-- **The square of Theorem 4.9** (ALG-033): with `R = Req(X)`, the series of the execution is the
execution of the series, `μ(X_B) = μ(X)_B = log E_{B,Req(X)}[e^{μ(X)}]`. -/
theorem series_execution [∀ x x' : I, Finite (x ⟶ x')] (hX : X.FiniteInEachDegree)
    (B : Set Symbol) :
    (X.execution B).series = labelledExecution k Symbol Pos X.requirement B X.series :=
  X.series_interactions hX B X.requirement

/-- **Corollary 4.10** (ALG-034), *Presentation invariance*, its first statement: programmes with
finite hom-sets, finite in each degree, with the same series and the same requirement have
executions with the same series. -/
theorem series_execution_eq_of_series_eq {J : Type u''} [Groupoid.{v''} J]
    [∀ x x' : I, Finite (x ⟶ x')] [∀ y y' : J, Finite (y ⟶ y')]
    {Y : LabelledProgramme k Symbol Pos J} (hX : X.FiniteInEachDegree)
    (hY : Y.FiniteInEachDegree) (hs : X.series = Y.series) (hr : X.requirement = Y.requirement)
    (B : Set Symbol) : (X.execution B).series = (Y.execution B).series := by
  rw [X.series_execution hX B, Y.series_execution hY B, hs, hr]

end Correspondence

end LabelledProgramme

end Contraction
