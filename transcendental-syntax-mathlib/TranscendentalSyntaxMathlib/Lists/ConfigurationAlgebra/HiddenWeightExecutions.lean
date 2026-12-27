import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.HiddenWeightSystem
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ProgrammeExecutions

/-!
# Executions weighted by hidden parameters

Paper II (Algebra) at main 53df42cb, Theorem 6.14(2) (ALG-155), *Counting hidden parameters*: for
a programme `X` finite in each degree, a set of symbols `B` and a requirement set `R`,
`log E^{(q)}_{B,R}[e^{μ(X)}] = ∑_{[Γ]} q^{hid(Γ)} w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)`, over the classes
of `Int_{B,R}(X)`, where `E^{(q)}_{B,R}` is the expectation of `Confs_q`
(`hiddenWeightSystem`, `HiddenWeightSystem.lean`). Items (1) and (3) of the theorem are not proved
here; (1) is in `HiddenWeightSystem.lean` and `ConfigurationHiddenParameters.lean`.

**Reading.** As in Theorem 4.9 (`ProgrammeExecutions.lean`), the paper's programmes are those over
`Rcat` (`LabelledProgramme`), with finite hom-sets, positions in an infinite type `Pos`, and `k` of
characteristic `0`. `Confs_q` has the labelled configurations and transports of stellar
resolution, so a groupoid over `R_k` of stellar resolution is one over `R_k` of `Confs_q`, with
the same weights, degrees and series (`GroupoidOver.toHiddenWeight`); and `Λ(Confs_q)` is `Λ(𝕂)`,
read as `Λ` by `labelledAlgEquiv`, as in Theorem 4.9. For an interaction `Γ`,
`hid(Γ) = hid(C_Γ, M_Γ)` is read on its family over `R_k`: the hidden count of the configuration
of the placed family along the placed links (`GroupoidOver.famHiddenCount`).

**Equality kinds.** The formula is an equality of power series over `Λ`; its form over `R_k`
(`GroupoidOver.algebraExecution_hiddenWeightSystem`) is an equality of power series over
`Λ(Confs_q) = Λ(𝕂)`.

**Proof route.** The paper's: Theorem 3.15 applies to `Confs_q`, by (1)
(`seriesLog_coefficientwise_algebraExpectation`). The connected interactions of the selection
`(B, R)` are those of stellar resolution, and by (C1) and (C4) the value of each is the class of
its contraction, which in `Confs_q` is `q^{hid(C_F, N)}` times the contraction in stellar
resolution (`famValue_toHiddenWeight`). So the interactions whose contraction is `0` in stellar
resolution have the value `0` and add nothing (`ValuedGroupoid.algebraSeries_restrict`), and the
others are those of `Int_{B,R}(X)` (`GroupoidOver.Accepted`), each with the value `q^{hid(Γ)}`
times the class of `res(Γ)`, by (U) for stellar resolution (`famValue_eq_single`); the factor
`q^{hid(Γ)}` moves into the weight (`ValuedGroupoid.algebraSeries_eq_series_of_smul`). The proof
uses (C1)-(C4) of `Confs_q` and (U) of stellar resolution, and not (U) of `Confs_q`, which fails
unless `q = 0` or `q = 1`. For a programme over `Rcat`, the stellar reading of `Int_{B,R}(X)`
(`LabelledProgramme.toAccepted`) then carries the formula over `R_k` to the programme.

* `Configurations.toHiddenWeight` and `GroupoidOver.toHiddenWeight`: a groupoid over `R_k` of
  stellar resolution, read over `R_k` of `Confs_q`.
* `GroupoidOver.famHiddenCount` and `famHiddenCount_image`: `hid(C_F, N)`, which an isomorphism
  of families keeps.
* `GroupoidOver.famContract_toHiddenWeight` and `famValue_toHiddenWeight`: in `Confs_q` the
  contraction and the value of a matching gain the factor `q^{hid(C_F, N)}`.
* `GroupoidOver.hiddenInteractionGroupoid`: `Int_{B,R}(X)` over `R_k` with the weights
  `q^{hid(Γ)} w(Γ)`; `GroupoidOver.algebraExecution_hiddenWeightSystem`: **Theorem 6.14(2) over
  `R_k`**, for a groupoid over `R_k` of stellar resolution with finite hom-sets, degrees at least
  `1` and finitely many classes in each degree.
* `LabelledProgramme.hiddenInteractionGroupoidOver`: `Int_{B,R}(X)` over `Rcat` with the weights
  `q^{hid(Γ)} w(Γ)`, finite in each degree as in Theorem 4.9, since only the weights change
  (`LabelledProgramme.finiteInEachDegree_hiddenInteractionGroupoidOver`);
  `LabelledProgramme.map_algebraExecution_hiddenWeightSystem`: **Theorem 6.14(2)**.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`hiddenWeightSystem`, `hiddenWeightSystem_typesKept`, `hiddenWeightSystem_natural`,
`hiddenWeightSystem_local` and `hiddenWeightSystem_staged` (`HiddenWeightSystem.lean`);
`PlacedLabelledConfiguration.hiddenCount` and `hiddenCount_smul`
(`ConfigurationHiddenParameters.lean`); `labelledSystem`, `labelledSystem_typesKept`,
`labelledSystem_natural`, `labelledSystem_staged` and `labelledSystem_unitary`
(`LabelledContractionSystem.lean`); `Label` (`PlacedLabelledConfiguration.lean`); `LabelledLists`
(`LabelledLists.lean`); `LabelledConfigurationAlgebra` (`LabelledConfiguration.lean`);
`labelledAlgEquiv` (`ForgetLabelledPositions.lean`); `LabelledProgramme` with `toProgramme`,
`one_le_degree` and `FiniteInEachDegree`, and `GroupoidOver.overConfigurations`,
`labelledValued`, `labelledSeries` and `labelledSeries_eq_map` (`LabelledProgrammes.lean`);
`LabelledProgramme.famResidual_eq` (`ProgrammeInteractions.lean`); and
`LabelledProgramme.InteractionGroupoid`, `solvable_of_mem`, `toAccepted`,
`toAcceptedFullyFaithful`, `residualFunctor`, `interactionGroupoidOver` and
`finiteInEachDegree_interactions` (`ProgrammeExecutions.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`:
`LinearContractionSystem.Configurations` with the constructor `mk` and the field `conf`,
`LinearContractionSystem.ConfigurationHom.mk`, `toEquiv` and `exists_perm`, and `GroupoidOver`
with `toValued`, `series`, `FiniteInEachDegree` and
`series_eq_of_fullyFaithful` (`ConfigurationGroupoid.lean`); `LinearContractionSystem.ClassAlgebra`
(`ClassAlgebra.lean`); `LinearContractionSystem.Programme.toGroupoidOver`
(`WeightedStaging.lean`); `algebraExecution` (`SeriesLaws.lean`); `selectionOn`
(`SelectionLaw.lean`); `GroupoidOver.FamPos`, `posMap`, `placedConf`, `placedPos`, `placement`,
`IsFamMatching` and `famValue` (`PlacedFamilies.lean`);
`GroupoidOver.connectedValued` (`Interactions.lean`);
`GroupoidOver.connectedValued_selectionOn_weight`, `famValue_of_staged` and
`seriesLog_coefficientwise_algebraExpectation` (`ContractionCorrespondence.lean`); and
`GroupoidOver.famContract`, `famContract_ne_zero`, `famValue_eq_single`, `placementPerm_smul`,
`image_placementPerm`, `Accepted`, `isFamMatching_accepted`, `pairs_eq_of_hom` and
`residualFunctor` (`Executions.lean`). From
`TranscendentalSyntaxMathlib/Algebra/`: `GroupoidOver` with the fields `proj`, `weight`, `degree`,
`weight_eq_of_hom` and `degree_eq_of_hom` (`GroupoidsOver.lean`);
`ValuedGroupoid.FiniteInEachDegree` and the fields `ValuedGroupoid.weight`, `degree`,
`weight_eq_of_hom` and `degree_eq_of_hom` (`GroupoidSeries.lean`);
`IndexedFamily` and `ValuedGroupoid.indexedFamilies` (`IndexedFamilies.lean`);
`IndexedFamily.MarkedPairs` with the field `pairs`, and `PairProperty.val_eq_map_of_hom`
(`FamilyComponents.lean`); and
`ValuedGroupoid.algebraSeries_restrict` and `algebraSeries_eq_series_of_smul`
(`FullSubgroupoids.lean`). No core declaration is used.
The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open CategoryTheory

universe u v u' v'

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]

namespace LinearContractionSystem

/-- The configurations of stellar resolution as those of `Confs_q`: the identity on labelled
configurations and on transports, as `configurationsMap` is for the configurations of a base change
`𝕂_L` (`BaseChangeCorrespondence.lean`). -/
def Configurations.toHiddenWeight (q : k) : (labelledSystem k Symbol Pos).Configurations ⥤
    (hiddenWeightSystem k Symbol Pos q).Configurations where
  obj C := ⟨C.conf⟩
  map f := ⟨f.toEquiv, f.exists_perm⟩

namespace GroupoidOver

variable {Y : Type u'} [Groupoid.{v'} Y] (q : k) (X : (labelledSystem k Symbol Pos).GroupoidOver Y)

/-- A groupoid over `R_k` of stellar resolution, read over `R_k` of `Confs_q`, with the same
weights and degrees, as `GroupoidOver.baseChange` reads a groupoid over `R_k` over the
configurations of a base change `𝕂_L` (`BaseChangeCorrespondence.lean`). Its series is the series
`μ(X)` of `X`, by definition. -/
noncomputable def toHiddenWeight : (hiddenWeightSystem k Symbol Pos q).GroupoidOver Y where
  proj := X.proj ⋙ Configurations.toHiddenWeight q
  weight := X.weight
  degree := X.degree
  weight_eq_of_hom := X.weight_eq_of_hom
  degree_eq_of_hom := X.degree_eq_of_hom

variable [Infinite Pos]

/-- **The hidden count** `hid(C_F, N)` of a set of pairs of positions of a family: the number of
hidden parameters of the configuration of the placed family along the placed pairs. -/
noncomputable def famHiddenCount (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) : ℕ :=
  (X.placedConf F (X.placement F)).hiddenCount
    (N.image (Sym2.map (X.placedPos F (X.placement F))))

/-- An isomorphism of families keeps the hidden count. -/
theorem famHiddenCount_image {F F' : IndexedFamily Y} (f : F ⟶ F')
    (N : Finset (Sym2 (X.FamPos F))) :
    X.famHiddenCount F' (N.image (Sym2.map (X.posMap f))) = X.famHiddenCount F N := by
  rw [famHiddenCount, famHiddenCount, ← X.image_placementPerm f N, ← X.placementPerm_smul f,
    PlacedLabelledConfiguration.hiddenCount_smul]

/-- In `Confs_q` the contraction of a set of pairs of a family gains the factor
`q^{hid(C_F, N)}`. -/
theorem famContract_toHiddenWeight (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) :
    (X.toHiddenWeight q).famContract F N = q ^ X.famHiddenCount F N • X.famContract F N :=
  rfl

/-- In `Confs_q` the value of a matching of a family gains the factor `q^{hid(C_F, N)}`. -/
theorem famValue_toHiddenWeight [CharZero k] {F : IndexedFamily Y}
    {N : Finset (Sym2 (X.FamPos F))} (hN : X.IsFamMatching F N) :
    (X.toHiddenWeight q).famValue F N = q ^ X.famHiddenCount F N • X.famValue F N := by
  rw [(X.toHiddenWeight q).famValue_of_staged hiddenWeightSystem_typesKept
      hiddenWeightSystem_staged hN,
    X.famValue_of_staged labelledSystem_typesKept labelledSystem_staged hN, ← map_smul]
  rfl

variable (B : Set Symbol) (R : Set (Label Symbol))

/-- **`Int_{B,R}(X)` weighted by hidden parameters**: the interaction groupoid of stellar
resolution, over `R_k` by the residual functor, with the weight `q^{hid(Γ)} w(Γ)`, where
`hid(Γ) = hid(C_Γ, M_Γ)`, and the degree `n(Γ)`. -/
noncomputable def hiddenInteractionGroupoid :
    (labelledSystem k Symbol Pos).GroupoidOver (X.Accepted B R) where
  proj := X.residualFunctor labelledSystem_natural labelledSystem_unitary B R
  weight a := q ^ X.famHiddenCount a.1.obj a.1.val.1.pairs *
    X.toValued.indexedFamilies.weight a.1.obj
  degree a := X.toValued.indexedFamilies.degree a.1.obj
  weight_eq_of_hom {a a'} g := by
    rw [X.pairs_eq_of_hom g.hom, X.famHiddenCount_image,
      X.toValued.indexedFamilies.weight_eq_of_hom g.hom.hom]
  degree_eq_of_hom g := X.toValued.indexedFamilies.degree_eq_of_hom g.hom.hom

/-- **Theorem 6.14(2) over `R_k`** (ALG-155), *Counting hidden parameters*: for a groupoid `X`
over `R_k` of stellar resolution with finite hom-sets, degrees at least `1` and finitely many
classes in each degree,
`log E^{(q)}_{B,R}[e^{μ(X)}] = ∑_{[Γ]} q^{hid(Γ)} w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)`, summed over the
classes of `Int_{B,R}(X)`. -/
theorem algebraExecution_hiddenWeightSystem [CharZero k] [∀ y y' : Y, Finite (y ⟶ y')]
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    (hiddenWeightSystem k Symbol Pos q).algebraExecution R B X.series =
      (X.hiddenInteractionGroupoid q B R).series := by
  have hres := ValuedGroupoid.algebraSeries_restrict
    ((X.toHiddenWeight q).connectedValued hiddenWeightSystem_typesKept hiddenWeightSystem_natural
      ((hiddenWeightSystem k Symbol Pos q).selectionOn B R))
    (P := fun e => X.famContract e.obj e.val.1.pairs ≠ 0)
    fun e he h0 => (X.toHiddenWeight q).famContract_ne_zero hiddenWeightSystem_typesKept
      hiddenWeightSystem_staged e.val.2.1.1 he ((X.famContract_toHiddenWeight q e.obj
        e.val.1.pairs).trans ((congrArg (q ^ X.famHiddenCount e.obj e.val.1.pairs • ·) h0).trans
          (smul_zero _)))
  refine ((X.toHiddenWeight q).seriesLog_coefficientwise_algebraExpectation
    hiddenWeightSystem_typesKept hiddenWeightSystem_natural hiddenWeightSystem_local R B hn
    hX).trans (hres.symm.trans ?_)
  exact ValuedGroupoid.algebraSeries_eq_series_of_smul
    (X := (X.hiddenInteractionGroupoid q B R).toValued)
    (fun a => q ^ X.famHiddenCount a.1.obj a.1.val.1.pairs)
    (fun a => congrArg (q ^ X.famHiddenCount a.1.obj a.1.val.1.pairs * ·)
      ((X.toHiddenWeight q).connectedValued_selectionOn_weight hiddenWeightSystem_typesKept
        hiddenWeightSystem_natural B R a.1).symm) (fun _ => rfl)
    fun a => (X.famValue_toHiddenWeight q (X.isFamMatching_accepted a)).trans
      (congrArg (q ^ X.famHiddenCount a.1.obj a.1.val.1.pairs • ·)
        (X.famValue_eq_single labelledSystem_typesKept labelledSystem_staged labelledSystem_unitary
          (X.isFamMatching_accepted a) a.2))

end GroupoidOver

end LinearContractionSystem

namespace LabelledProgramme

variable {I : Type u'} [Groupoid.{v'} I] (X : LabelledProgramme k Symbol Pos I) [Infinite Pos]
  (q : k) (B : Set Symbol) (R : Set (Label Symbol))

/-- **`Int_{B,R}(X)` weighted by hidden parameters**, over `Rcat`: the interaction groupoid of the
programme, over `Rcat` by the residual functor, with the weight `q^{hid(Γ)} w(Γ)`, where
`hid(Γ) = hid(C_Γ, M_Γ)` is read over `R_k`, and the degree `n(Γ)`. -/
noncomputable def hiddenInteractionGroupoidOver :
    GroupoidOver (LabelledLists Symbol Pos) k (X.InteractionGroupoid B R) where
  proj := X.residualFunctor B R
  weight e := q ^ X.toProgramme.toGroupoidOver.famHiddenCount e.obj e.val.1.pairs *
    (X.interactionGroupoidOver B R).weight e
  degree := (X.interactionGroupoidOver B R).degree
  weight_eq_of_hom {e e'} g := congrArg₂ (fun (n : ℕ) (w : k) => q ^ n * w)
    ((congrArg (X.toProgramme.toGroupoidOver.famHiddenCount e'.obj)
      (congrArg IndexedFamily.MarkedPairs.pairs
        (IndexedFamily.PairProperty.val_eq_map_of_hom g))).trans
      (X.toProgramme.toGroupoidOver.famHiddenCount_image g.hom e.val.1.pairs))
    ((X.interactionGroupoidOver B R).weight_eq_of_hom g)
  degree_eq_of_hom := (X.interactionGroupoidOver B R).degree_eq_of_hom

/-- `Int_{B,R}(X)` weighted by hidden parameters is finite in each degree, as `Int_{B,R}(X)` is in
Theorem 4.9 (`finiteInEachDegree_interactions`): only the weights change. -/
theorem finiteInEachDegree_hiddenInteractionGroupoidOver (hX : X.FiniteInEachDegree) :
    (X.hiddenInteractionGroupoidOver q B R).labelledValued.FiniteInEachDegree :=
  X.finiteInEachDegree_interactions B R hX

/-- **Theorem 6.14(2)** (ALG-155), *Counting hidden parameters*: for a programme `X` with finite
hom-sets, finite in each degree, a set of symbols `B` and every requirement set `R`,
`log E^{(q)}_{B,R}[e^{μ(X)}] = ∑_{[Γ]} q^{hid(Γ)} w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)`, summed over the
classes of `Int_{B,R}(X)`, with `Λ(Confs_q) = Λ(𝕂)` read as `Λ`. Weighted by hidden parameters,
`Int_{B,R}(X)` is finite in each degree, as in Theorem 4.9, since only the weights change
(`finiteInEachDegree_hiddenInteractionGroupoidOver`, from `finiteInEachDegree_interactions`). -/
theorem map_algebraExecution_hiddenWeightSystem [CharZero k] [∀ x x' : I, Finite (x ⟶ x')]
    (hX : X.FiniteInEachDegree) :
    PowerSeries.map (labelledAlgEquiv k Symbol Pos :
        (labelledSystem k Symbol Pos).ClassAlgebra →+* LabelledConfigurationAlgebra k Symbol)
        ((hiddenWeightSystem k Symbol Pos q).algebraExecution R B
          X.toProgramme.toGroupoidOver.series) =
      (X.hiddenInteractionGroupoidOver q B R).labelledSeries := by
  rw [(X.hiddenInteractionGroupoidOver q B R).labelledSeries_eq_map,
    X.toProgramme.toGroupoidOver.algebraExecution_hiddenWeightSystem q B R X.one_le_degree hX]
  congr 1
  exact LinearContractionSystem.GroupoidOver.series_eq_of_fullyFaithful
    (X := (X.hiddenInteractionGroupoidOver q B R).overConfigurations)
    (X' := X.toProgramme.toGroupoidOver.hiddenInteractionGroupoid q B R)
    (X.toAccepted B R) (X.toAcceptedFullyFaithful B R) (fun _ => rfl) (fun _ => rfl)
    fun e => ⟨eqToHom (congrArg (fun C => (⟨C⟩ : (labelledSystem k Symbol Pos).Configurations))
      (famResidual_eq (X.solvable_of_mem e)).symm)⟩

end LabelledProgramme

end Contraction
