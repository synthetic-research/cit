import TranscendentalSyntaxMathlib.Algebra.FullSubgroupoids
import TranscendentalSyntaxMathlib.ContractionSystems.WeightedStaging

/-!
# Executions of programmes

Paper II (Algebra) at main 556a49f3: Definition 4.7 (ALG-031), *Interactions and execution*;
Theorem 4.9 (ALG-033), *Correspondence*; Corollary 4.10 (ALG-034), *Presentation invariance*; and
Theorem 5.24 (ALG-063), *Weighted staging*, with its two cases after its proof. All of these are
for groupoids and programmes over `R_k` of a linear contraction system that satisfies (C1)–(C4)
and (U), with infinitely many positions, over a field of characteristic `0`. Paper II's
Lemma 4.8 is stated for unitary systems, so (U) is not a new condition. The executions are built
as programmes, so Theorem 5.24 holds for the three executions it names, and not only for the
executions of their series (`Programme.algebraExecution_algebraExecution_sum`).

Definition 4.7 is stated in stellar resolution, through unifiers. Here the interactions of a
groupoid over `R_k` are read in any such system, as in Paper I: `Int_{B,R}(X)` below is Paper I's
execution `Int_{(B,R)}(X)` of the selection `(B, R)`, which Paper II recalls in Section 4.3. In
stellar resolution it is the `Int_{B,R}(X)` of Definition 4.7(5) by Paper I's Lemma "The stellar
reading"; and a programme of the paper, over `Rcat`, is a groupoid over `R_k` of stellar
resolution by Paper I's Lemma "Stellar resolution is a contraction system". Neither reading is
proved here. Both are proved for the paper's programmes over `Rcat`, in
`Lists/ConfigurationAlgebra/`: the second by `LabelledProgramme.toProgramme` and
`LabelledProgramme.series_eq_map` (`LabelledProgrammes.lean`), and the first by
`LabelledProgramme.toAccepted` (`ProgrammeExecutions.lean`).

* `residual`: the residual `C/N` of a matching whose contraction is one configuration `D`, which
  is `D` (`residual_eq`).
* For a family `F` of objects of a groupoid `X` over `R_k`, placed in the configuration `C_F`:
  * the contraction `C_F/N` of a set of pairs of its positions (`GroupoidOver.famContract`), and
    its residual (`GroupoidOver.famResidual`);
  * the permutation of `Pos` of a morphism of families (`GroupoidOver.placementPerm`), which
    carries `C_F` and its placed positions to those of the target;
  * under (C2), this permutation carries the contraction along `N` to the contraction along the
    image of `N` (`GroupoidOver.famContract_image`);
  * under (U), when that contraction is not `0`, it carries the residual to the residual
    (`GroupoidOver.famResidual_eq_smul`), whose positions are placed positions of `F`
    (`GroupoidOver.exists_placedPos_of_mem_famResidual`).
* `GroupoidOver.Accepted B R`: the interaction groupoid `Int_{B,R}(X)`, Paper I's execution
  `Int_{(B,R)}(X)` of the selection `(B, R)` (Section 4.3); in stellar resolution it is that of
  Definition 4.7(5) by Paper I's Lemma "The stellar reading", which is not proved here; for the
  programmes over `Rcat` it is proved in `Lists/ConfigurationAlgebra/ProgrammeExecutions.lean`
  (`LabelledProgramme.toAccepted`).
  * It is the full subgroupoid (`FullSubgroupoid`) of the connected interactions of the selection
    `(B, R)` on the *solvable* ones, those whose contraction is not `0`. The connected interactions
    of `(B, R)` are those on `B` that are complete for `R ∩ 𝕋_B` (`isInteraction_selectionOn_iff`).
  * Under (C1) and (C4), every connected interaction of nonzero value is solvable
    (`GroupoidOver.famContract_ne_zero`).
  * Under (C1), (C4) and (U), the value of each solvable interaction is the class of its residual
    (`GroupoidOver.famValue_eq_single`).
* The interaction groupoid over `R_k`, under (C2) and (U):
  * `GroupoidOver.residualFunctor`: the residual functor `res : Int_{B,R}(X) → R_k`. It sends a
    morphism to the bijection of the positions of the residuals (`GroupoidOver.residualHom`).
  * `GroupoidOver.interactionGroupoid`: `Int_{B,R}(X)` as a groupoid over `R_k`, with the weights
    `w(Γ) = ∏_v w(x_v)` and the degrees `n(Γ) = ∑_v n(x_v)`.
  * It is finite in each degree when `X` is (`GroupoidOver.finiteInEachDegree_interactionGroupoid`).
  * Under (C1), its labels are labels of `X` (`GroupoidOver.labels_interactionGroupoid_subset`).
* `GroupoidOver.series_interactionGroupoid`: **Theorem 4.9 for groupoids over `R_k`**, for every
  requirement set `R`: `μ(Int_{B,R}(X)) = log E_{B,R}[e^{μ(X)}]`. It follows from Theorem 3.15
  (`GroupoidOver.seriesLog_coefficientwise_algebraExpectation`), since the classes of value `0` add
  nothing to the series (`ValuedGroupoid.algebraSeries_restrict`).
* Programmes:
  * `Programme.interactions` and `Programme.execution`: `Int_{B,R}(X)` and the execution `X_B` of
    a programme, as programmes with the requirement `Req(X)` (`Programme.requirement_interactions`),
    finite in each degree when `X` is (`Programme.finiteInEachDegree_interactions`).
  * `Programme.series_interactions`: **Theorem 4.9** for programmes, and
    `Programme.series_execution` its square, `μ(X_B) = log E_{B,Req(X)}[e^{μ(X)}]`.
  * `Programme.series_execution_eq_of_series_eq`: **Corollary 4.10**, the first statement.
  * `Programme.series_execution_sum_execution`: **Theorem 5.24 for programmes**,
    `μ((X_A + Y)_B) = μ((X + Y)_{A ∪ B})`. Both sides have the requirement `Req(X) ∪ Req(Y)`
    (`Programme.requirement_execution_sum_execution`).
  * Its two cases after its proof: staging, `μ((X_A)_B) = μ(X_{A ∪ B})`
    (`Programme.series_execution_execution`), with `μ(X_∅) = μ(X)`
    (`Programme.series_execution_empty`); and the module law, `μ((X + Y)_A) = μ(X_A + Y)` under
    (P1) and (P2) (`Programme.series_execution_sum`).

The package declarations used are:
* `LinearContractionSystem` with its fields `contract`, `positions` and `positions_contract`, and
  `TypesKept`, `Natural`, `Local`, `Staged` and `Unitary`
  (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`);
* `mem_positions_smul` (`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`);
* `classOf`, `toClassAlgebra` and `toClassAlgebra_single`
  (`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`);
* `Configurations`, `ConfigurationHom` with `ext`, and `GroupoidOver` with `toValued`, `series`
  and `FiniteInEachDegree`
  (`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`);
* `IndexedFamily` and `ValuedGroupoid.indexedFamilies`
  (`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`);
* `IndexedFamily.posMap_id`, `IndexedFamily.posMap_comp`, `IndexedFamily.MarkedPairs`,
  `IndexedFamily.PairProperty.connected` and `IndexedFamily.PairProperty.val_eq_map_of_hom`
  (`TranscendentalSyntaxMathlib/Algebra/FamilyComponents.lean`);
* `GroupoidOver.FamPos`, `posMap`, `placedPos`, `placedConf`, `placement`,
  `isPlacement_placement`, `exists_perm_placedConf`, `isPlacement_pullPlacement`,
  `placedConf_pullPlacement`, `placedPos_pullPlacement`, `mem_positions_placedConf`,
  `typ_placedConf`, `IsFamMatching`, `isFamMatching_iff` and `famValue`
  (`TranscendentalSyntaxMathlib/ContractionSystems/PlacedFamilies.lean`);
* `GroupoidOver.ConnectedInteractions`, `interactionProperty`, `connectedValued`,
  `finiteInEachDegree_pairsValued` and `one_le_connectedValued_degree`
  (`TranscendentalSyntaxMathlib/ContractionSystems/Interactions.lean`);
* `GroupoidOver.seriesLog_coefficientwise_algebraExpectation`, `connectedValued_selectionOn_weight`
  and `famValue_of_staged`
  (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionCorrespondence.lean`);
* `Selection` (`TranscendentalSyntaxMathlib/Algebra/Selections.lean`) and `selectionOn`
  (`TranscendentalSyntaxMathlib/ContractionSystems/SelectionLaw.lean`);
* `Full.covering` (`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`);
* `algebraExecution`, `algebraExecution_algebraExecution` and `algebraExecution_empty`
  (`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`);
* `GroupoidOver.constantCoeff_series`
  (`TranscendentalSyntaxMathlib/ContractionSystems/StagingCounts.lean`);
* `presented_mono`, `full_of_presented_subset`, `GroupoidOver.labels`, `typesIn_labels`,
  `GroupoidOver.FiniteInEachDegree.sum`, `series_sum` and `series_mem_seriesIn_typedAlgebra`, and
  `Programme` with its fields, `sum`, `Private` and `algebraExecution_algebraExecution_sum`
  (`TranscendentalSyntaxMathlib/ContractionSystems/WeightedStaging.lean`);
* `FullSubgroupoid`, `ValuedGroupoid.restrict`, `ValuedGroupoid.FiniteInEachDegree.restrict`,
  `ValuedGroupoid.algebraSeries_restrict` and `ValuedGroupoid.algebraSeries_eq_series`
  (`TranscendentalSyntaxMathlib/Algebra/FullSubgroupoids.lean`).

No core declaration is used.
-/

namespace Contraction

open Finset CategoryTheory PowerSeries

universe u v u' v'

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## The residual of a matching -/

open Classical in
/-- **The residual** `C/N` of a matching whose contraction is one configuration `D`
(Definition 4.7(3), read under (U)): the configuration `D`. When the contraction is not one
configuration, the residual is `C`, a value that no statement reads. -/
noncomputable def residual (C : Conf) (N : Finset (Sym2 Pos)) : Conf :=
  if h : ∃ D, K.contract C N = Finsupp.single D 1 then h.choose else C

variable {K}

theorem residual_eq {C D : Conf} {N : Finset (Sym2 Pos)}
    (h : K.contract C N = Finsupp.single D 1) : K.residual C N = D := by
  have h' : ∃ D, K.contract C N = Finsupp.single D 1 := ⟨D, h⟩
  rw [residual, dite_eq_left h']
  exact Finsupp.single_left_injective one_ne_zero (h'.choose_spec.symm.trans h)

namespace GroupoidOver

variable {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y) [Infinite Pos]

/-! ## The contraction and the residual of a family -/

/-- The contraction `C_F/N` of a set of pairs of positions of a family, in the configuration of the
placed family. -/
noncomputable def famContract (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) :
    Conf →₀ k :=
  K.contract (X.placedConf F (X.placement F)) (N.image (Sym2.map (X.placedPos F (X.placement F))))

/-- **The residual** `res(F, N) = C_F/N` of a set of pairs of positions of a family. -/
noncomputable def famResidual (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) : Conf :=
  K.residual (X.placedConf F (X.placement F)) (N.image (Sym2.map (X.placedPos F (X.placement F))))

variable {F F' F'' : IndexedFamily Y}

/-- A morphism of families gives a permutation of `Pos` that carries the placed configuration of
its source to that of its target, and each placed position to the placed position of its image. -/
theorem exists_perm_placement (f : F ⟶ F') : ∃ ρ : Equiv.Perm Pos,
    ρ • X.placedConf F (X.placement F) = X.placedConf F' (X.placement F') ∧
      ∀ x, ρ (X.placedPos F (X.placement F) x) =
        X.placedPos F' (X.placement F') (X.posMap f x) := by
  obtain ⟨ρ, hC, hx⟩ := exists_perm_placedConf (X.isPlacement_placement F)
    (isPlacement_pullPlacement f (X.isPlacement_placement F'))
  exact ⟨ρ, hC.trans (placedConf_pullPlacement f (X.isPlacement_placement F')),
    fun x => (hx x).trans (placedPos_pullPlacement f _ x)⟩

/-- The permutation of `Pos` of a morphism of families, chosen. -/
noncomputable def placementPerm (f : F ⟶ F') : Equiv.Perm Pos :=
  (X.exists_perm_placement f).choose

theorem placementPerm_smul (f : F ⟶ F') :
    X.placementPerm f • X.placedConf F (X.placement F) = X.placedConf F' (X.placement F') :=
  (X.exists_perm_placement f).choose_spec.1

theorem placementPerm_apply (f : F ⟶ F') (x : X.FamPos F) :
    X.placementPerm f (X.placedPos F (X.placement F) x) =
      X.placedPos F' (X.placement F') (X.posMap f x) :=
  (X.exists_perm_placement f).choose_spec.2 x

/-- The permutation of a morphism carries the placed pairs of a set of pairs to the placed pairs of
its image. -/
theorem image_placementPerm (f : F ⟶ F') (N : Finset (Sym2 (X.FamPos F))) :
    (N.image (Sym2.map (X.placedPos F (X.placement F)))).image (Sym2.map (X.placementPerm f)) =
      (N.image (Sym2.map (X.posMap f))).image (Sym2.map (X.placedPos F' (X.placement F'))) := by
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun P _ => ?_
  simp only [Function.comp_apply, Sym2.map_map]
  congr 1
  funext x
  exact X.placementPerm_apply f x

/-- Under (C2), a morphism of families carries the contraction of a matching to the contraction of
its image, by its permutation of `Pos`. -/
theorem famContract_image (h2 : K.Natural) (f : F ⟶ F') {N : Finset (Sym2 (X.FamPos F))}
    (hN : X.IsFamMatching F N) :
    X.famContract F' (N.image (Sym2.map (X.posMap f))) =
      Finsupp.mapDomain (X.placementPerm f • ·) (X.famContract F N) := by
  rw [famContract, famContract,
    ← h2 (X.placementPerm f) ((isFamMatching_iff (X.isPlacement_placement F)).1 hN),
    X.placementPerm_smul f, X.image_placementPerm f N]

/-- Under (U), a matching of a family whose contraction is not `0` contracts to its residual. -/
theorem famContract_eq_single (hU : K.Unitary) {N : Finset (Sym2 (X.FamPos F))}
    (hN : X.IsFamMatching F N) (h : X.famContract F N ≠ 0) :
    X.famContract F N = Finsupp.single (X.famResidual F N) 1 := by
  rcases hU ((isFamMatching_iff (X.isPlacement_placement F)).1 hN) with h0 | ⟨D, hD⟩
  · exact absurd h0 h
  · rw [famResidual, residual_eq hD]
    exact hD

theorem famResidual_mem_support (hU : K.Unitary) {N : Finset (Sym2 (X.FamPos F))}
    (hN : X.IsFamMatching F N) (h : X.famContract F N ≠ 0) :
    X.famResidual F N ∈ (X.famContract F N).support := by
  rw [X.famContract_eq_single hU hN h, Finsupp.mem_support_single]
  exact ⟨rfl, one_ne_zero⟩

/-- Under (U), the positions of the residual of a matching whose contraction is not `0` are placed
positions of the family. -/
theorem exists_placedPos_of_mem_famResidual (hU : K.Unitary) {N : Finset (Sym2 (X.FamPos F))}
    (hN : X.IsFamMatching F N) (h : X.famContract F N ≠ 0) {p : Pos}
    (hp : p ∈ K.positions (X.famResidual F N)) : ∃ x, X.placedPos F (X.placement F) x = p := by
  have hpos := K.positions_contract ((isFamMatching_iff (X.isPlacement_placement F)).1 hN) _
    (X.famResidual_mem_support hU hN h)
  rw [hpos, Finset.mem_sdiff] at hp
  exact (mem_positions_placedConf (X.isPlacement_placement F)).1 hp.1

/-- Under (C2) and (U), a morphism of families carries the residual of a matching whose
contraction is not `0` to the residual of its image, by its permutation of `Pos`. -/
theorem famResidual_eq_smul (h2 : K.Natural) (hU : K.Unitary) (f : F ⟶ F')
    {N : Finset (Sym2 (X.FamPos F))} {N' : Finset (Sym2 (X.FamPos F'))}
    (hN : X.IsFamMatching F N) (h : X.famContract F N ≠ 0)
    (hN' : N' = N.image (Sym2.map (X.posMap f))) :
    X.famResidual F' N' = X.placementPerm f • X.famResidual F N := by
  subst hN'
  have hc := X.famContract_image h2 f hN
  rw [X.famContract_eq_single hU hN h, Finsupp.mapDomain_single] at hc
  exact residual_eq hc

/-- **The residual of a morphism** of families (Definition 4.7(4), the residual functor on
morphisms): the bijection of the positions of the residuals that its permutation of `Pos` gives,
a morphism of `R_k`. -/
noncomputable def residualHom (h2 : K.Natural) (hU : K.Unitary) (f : F ⟶ F')
    {N : Finset (Sym2 (X.FamPos F))} {N' : Finset (Sym2 (X.FamPos F'))}
    (hN : X.IsFamMatching F N) (h : X.famContract F N ≠ 0)
    (hN' : N' = N.image (Sym2.map (X.posMap f))) :
    K.ConfigurationHom ⟨X.famResidual F N⟩ ⟨X.famResidual F' N'⟩ :=
  ⟨(X.placementPerm f).subtypeEquiv fun p => by
      rw [X.famResidual_eq_smul h2 hU f hN h hN']
      exact K.mem_positions_smul.symm,
    X.placementPerm f, fun _ => rfl, (X.famResidual_eq_smul h2 hU f hN h hN').symm⟩

theorem residualHom_apply (h2 : K.Natural) (hU : K.Unitary) (f : F ⟶ F')
    {N : Finset (Sym2 (X.FamPos F))} {N' : Finset (Sym2 (X.FamPos F'))}
    (hN : X.IsFamMatching F N) (h : X.famContract F N ≠ 0)
    (hN' : N' = N.image (Sym2.map (X.posMap f))) (p : K.positions (X.famResidual F N)) :
    ((X.residualHom h2 hU f hN h hN').toEquiv p : Pos) = X.placementPerm f p :=
  rfl

/-! ## The interaction groupoid -/

omit [Infinite Pos] in
/-- The pairs of the target of a morphism of connected interactions are the images of those of its
source. -/
theorem pairs_eq_of_hom {σ : Selection k Ty} {e e' : X.ConnectedInteractions σ} (g : e ⟶ e') :
    e'.val.1.pairs = e.val.1.pairs.image (Sym2.map (X.posMap g.hom)) :=
  congrArg IndexedFamily.MarkedPairs.pairs (IndexedFamily.PairProperty.val_eq_map_of_hom g)

/-- **The interaction groupoid** `Int_{B,R}(X)` of a groupoid over `R_k`: Paper I's execution
`Int_{(B,R)}(X)` of the selection `(B, R)` (Section 4.3), the full subgroupoid of the connected
interactions of `(B, R)`, those on `B` that are complete for `R ∩ 𝕋_B`
(`isInteraction_selectionOn_iff`), on the *solvable* ones, whose contraction `C_F/N` is not `0`.
In stellar resolution it is the `Int_{B,R}(X)` of Definition 4.7(5) by Paper I's Lemma "The
stellar reading", which is not proved here; for the programmes over `Rcat` it is proved in
`Lists/ConfigurationAlgebra/ProgrammeExecutions.lean` (`LabelledProgramme.toAccepted`). -/
abbrev Accepted (B : Set Sym) (R : Set Ty) : Type _ :=
  FullSubgroupoid (X.ConnectedInteractions (K.selectionOn B R))
    fun e => X.famContract e.obj e.val.1.pairs ≠ 0

variable {B : Set Sym} {R : Set Ty}

theorem isFamMatching_accepted (a : X.Accepted B R) :
    X.IsFamMatching a.1.obj a.1.val.1.pairs :=
  a.1.val.2.1.1

/-- **The residual functor** `res : Int_{B,R}(X) → R_k` (Definition 4.7(3) and (4)), under (C2)
and (U): an accepted interaction goes to its residual, and a morphism to the bijection of the
positions of the residuals that it gives. -/
noncomputable def residualFunctor (h2 : K.Natural) (hU : K.Unitary) (B : Set Sym) (R : Set Ty) :
    X.Accepted B R ⥤ K.Configurations where
  obj a := ⟨X.famResidual a.1.obj a.1.val.1.pairs⟩
  map {a _} g := X.residualHom h2 hU g.hom.hom (X.isFamMatching_accepted a) a.2
    (X.pairs_eq_of_hom g.hom)
  map_id a := ConfigurationHom.ext (Equiv.ext fun p => Subtype.ext (by
    obtain ⟨x, hx⟩ := X.exists_placedPos_of_mem_famResidual hU (X.isFamMatching_accepted a) a.2
      p.2
    change X.placementPerm (𝟙 a.1.obj) p = p
    rw [← hx, X.placementPerm_apply]
    exact congrArg (X.placedPos _ _) (IndexedFamily.posMap_id x)))
  map_comp {a b _} f g := ConfigurationHom.ext (Equiv.ext fun p => Subtype.ext (by
    obtain ⟨x, hx⟩ := X.exists_placedPos_of_mem_famResidual hU (X.isFamMatching_accepted a) a.2
      p.2
    change X.placementPerm (f.hom.hom ≫ g.hom.hom) p =
      X.placementPerm g.hom.hom (X.placementPerm f.hom.hom p)
    rw [← hx, X.placementPerm_apply, X.placementPerm_apply, X.placementPerm_apply]
    exact congrArg (X.placedPos _ _) (IndexedFamily.posMap_comp f.hom.hom g.hom.hom x)))

/-- **The interaction groupoid over `R_k`** (Definition 4.7(5)), under (C2) and (U):
`Int_{B,R}(X)`, over `R_k` by the residual functor, with the weight `w(Γ) = ∏_v w(x_v)` and the
degree `n(Γ) = ∑_v n(x_v)`. -/
noncomputable def interactionGroupoid (h2 : K.Natural) (hU : K.Unitary) (B : Set Sym)
    (R : Set Ty) : K.GroupoidOver (X.Accepted B R) where
  proj := X.residualFunctor h2 hU B R
  weight a := X.toValued.indexedFamilies.weight a.1.obj
  degree a := X.toValued.indexedFamilies.degree a.1.obj
  weight_eq_of_hom g := X.toValued.indexedFamilies.weight_eq_of_hom g.hom.hom
  degree_eq_of_hom g := X.toValued.indexedFamilies.degree_eq_of_hom g.hom.hom

/-- The interaction groupoid is finite in each degree when `X` is and has degrees at least `1`
(Definition 4.7, by Lemma 4.8(3)). -/
theorem finiteInEachDegree_interactionGroupoid (h1 : K.TypesKept) (h2 : K.Natural)
    (hU : K.Unitary) (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) (B : Set Sym)
    (R : Set Ty) : (X.interactionGroupoid h2 hU B R).FiniteInEachDegree := fun d =>
  ValuedGroupoid.FiniteInEachDegree.restrict
    (finiteInEachDegree_pairsValued h1 h2 (K.selectionOn B R).marks
      (X.interactionProperty (K.selectionOn B R)).connected (fun h => h.1.1) hn hX)
    (fun e => X.famContract e.obj e.val.1.pairs ≠ 0) d

/-- Under (C1) and (U), the labels of the residuals are labels of `X`. -/
theorem labels_interactionGroupoid_subset (h1 : K.TypesKept) (h2 : K.Natural) (hU : K.Unitary)
    (B : Set Sym) (R : Set Ty) : (X.interactionGroupoid h2 hU B R).labels ⊆ X.labels := by
  rintro _ ⟨a, p, hp, rfl⟩
  obtain ⟨x, rfl⟩ := X.exists_placedPos_of_mem_famResidual hU (X.isFamMatching_accepted a) a.2 hp
  exact ⟨a.1.obj.member x.1, x.2.1, x.2.2,
    ((h1 ((isFamMatching_iff (X.isPlacement_placement a.1.obj)).1 (X.isFamMatching_accepted a)) _
      (X.famResidual_mem_support hU (X.isFamMatching_accepted a) a.2) _ hp).trans
      (typ_placedConf (X.isPlacement_placement a.1.obj) x)).symm⟩

section Series

variable [CharZero k]

/-- Under (C1), (C4) and (U), the value of a matching of a family whose contraction is not `0` is
the class of its residual. -/
theorem famValue_eq_single (h1 : K.TypesKept) (h4 : K.Staged) (hU : K.Unitary)
    {F : IndexedFamily Y} {N : Finset (Sym2 (X.FamPos F))} (hN : X.IsFamMatching F N)
    (h : X.famContract F N ≠ 0) :
    X.famValue F N = MonoidAlgebra.single (K.classOf (X.famResidual F N)) 1 := by
  rw [X.famValue_of_staged h1 h4 hN]
  change K.toClassAlgebra (X.famContract F N) = _
  rw [X.famContract_eq_single hU hN h, toClassAlgebra_single]

/-- Under (C1) and (C4), a matching of a family of nonzero value has a contraction other than
`0`. -/
theorem famContract_ne_zero (h1 : K.TypesKept) (h4 : K.Staged) {F : IndexedFamily Y}
    {N : Finset (Sym2 (X.FamPos F))} (hN : X.IsFamMatching F N) (h : X.famValue F N ≠ 0) :
    X.famContract F N ≠ 0 := by
  intro h0
  apply h
  rw [X.famValue_of_staged h1 h4 hN]
  change K.toClassAlgebra (X.famContract F N) = 0
  rw [h0, map_zero]

/-- **Theorem 4.9** (ALG-033), *Correspondence*, for groupoids over `R_k` of a linear contraction
system that satisfies (C1)–(C4) and (U), with infinitely many positions, over a field of
characteristic `0`: for `X` with finite hom-sets, degrees at least `1` and finitely many classes in
each degree, a set of symbols `B` and every requirement set `R`,
`μ(Int_{B,R}(X)) = log E_{B,R}[e^{μ(X)}]`. -/
theorem series_interactionGroupoid (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (h4 : K.Staged) (hU : K.Unitary) [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) (B : Set Sym) (R : Set Ty) :
    (X.interactionGroupoid h2 hU B R).series = K.algebraExecution R B X.series := by
  have hres := ValuedGroupoid.algebraSeries_restrict (X.connectedValued h1 h2 (K.selectionOn B R))
    (P := fun e => X.famContract e.obj e.val.1.pairs ≠ 0)
    fun e he => X.famContract_ne_zero h1 h4 e.val.2.1.1 he
  rw [algebraExecution, X.seriesLog_coefficientwise_algebraExpectation h1 h2 h3 R B hn hX, ← hres]
  exact (ValuedGroupoid.algebraSeries_eq_series (X := (X.interactionGroupoid h2 hU B R).toValued)
    (X' := (X.connectedValued h1 h2 (K.selectionOn B R)).restrict
      fun e => X.famContract e.obj e.val.1.pairs ≠ 0)
    (fun a => X.connectedValued_selectionOn_weight h1 h2 B R a.1) (fun _ => rfl)
    fun a => X.famValue_eq_single h1 h4 hU (X.isFamMatching_accepted a) a.2).symm

end Series

end GroupoidOver

/-! ## Executions of programmes -/

namespace Programme

variable {I : Type u} [Groupoid.{v} I] {J : Type u'} [Groupoid.{v'} J] [Infinite Pos]

/-- **The programme of the interactions** `Int_{B,R}(X)` of a programme (Definition 4.7(5)), under
(C1), (C2) and (U): the interaction groupoid over `R_k`, with the requirement `Req(X)`. Its degrees
are at least `1`, since an interaction has an instance, and it keeps the representation invariant,
since under (C1) the labels of the residuals are labels of `X`. -/
noncomputable def interactions (h1 : K.TypesKept) (h2 : K.Natural) (hU : K.Unitary)
    (X : K.Programme I) (B : Set Sym) (R : Set Ty) :
    K.Programme (X.toGroupoidOver.Accepted B R) where
  toGroupoidOver := X.toGroupoidOver.interactionGroupoid h2 hU B R
  requirement := X.requirement
  one_le_degree a := GroupoidOver.one_le_connectedValued_degree h1 h2 _ X.one_le_degree a.1
  presented_labels_subset := (presented_mono
    (X.toGroupoidOver.labels_interactionGroupoid_subset h1 h2 hU B R)).trans
      X.presented_labels_subset

/-- **The execution** `X_B := Int_B(X) = Int_{B,Req(X)}(X)` of a programme on a set of symbols `B`
(Definition 4.7(5)), with the requirement `Req(X)`. -/
noncomputable abbrev execution (h1 : K.TypesKept) (h2 : K.Natural) (hU : K.Unitary)
    (X : K.Programme I) (B : Set Sym) : K.Programme (X.toGroupoidOver.Accepted B X.requirement) :=
  X.interactions h1 h2 hU B X.requirement

/-- Execution keeps the requirement (Definition 4.7(5)): `Req(Int_{B,R}(X)) = Req(X)`. -/
theorem requirement_interactions (h1 : K.TypesKept) (h2 : K.Natural) (hU : K.Unitary)
    (X : K.Programme I) (B : Set Sym) (R : Set Ty) :
    (X.interactions h1 h2 hU B R).requirement = X.requirement :=
  rfl

/-- Both sides of Theorem 5.24 have the requirement `Req(X) ∪ Req(Y)`. -/
theorem requirement_execution_sum_execution (h1 : K.TypesKept) (h2 : K.Natural)
    (hU : K.Unitary) (X : K.Programme I) (Y : K.Programme J) (A B : Set Sym) :
    (((X.execution h1 h2 hU A).sum Y).execution h1 h2 hU B).requirement =
        X.requirement ∪ Y.requirement ∧
      ((X.sum Y).execution h1 h2 hU (A ∪ B)).requirement = X.requirement ∪ Y.requirement :=
  ⟨rfl, rfl⟩

/-- The programme of the interactions of a programme finite in each degree is finite in each
degree. -/
theorem finiteInEachDegree_interactions (h1 : K.TypesKept) (h2 : K.Natural) (hU : K.Unitary)
    {X : K.Programme I} (hX : X.toGroupoidOver.FiniteInEachDegree) (B : Set Sym) (R : Set Ty) :
    (X.interactions h1 h2 hU B R).toGroupoidOver.FiniteInEachDegree :=
  X.toGroupoidOver.finiteInEachDegree_interactionGroupoid h1 h2 hU X.one_le_degree hX B R

variable [CharZero k]

/-- **Theorem 4.9** (ALG-033), *Correspondence*, for programmes of a linear contraction system that
satisfies (C1)–(C4) and (U), with infinitely many positions, over a field of characteristic `0`:
for a programme `X` with finite hom-sets, finite in each degree, a set of symbols `B` and every
requirement set `R`, `μ(Int_{B,R}(X)) = log E_{B,R}[e^{μ(X)}]`. -/
theorem series_interactions (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
    (hU : K.Unitary) {X : K.Programme I} [∀ x x' : I, Finite (x ⟶ x')]
    (hX : X.toGroupoidOver.FiniteInEachDegree) (B : Set Sym) (R : Set Ty) :
    (X.interactions h1 h2 hU B R).toGroupoidOver.series =
      K.algebraExecution R B X.toGroupoidOver.series :=
  X.toGroupoidOver.series_interactionGroupoid h1 h2 h3 h4 hU X.one_le_degree hX B R

/-- **The square of Theorem 4.9** (ALG-033): the series of the execution is the execution of the
series, `μ(X_B) = log E_{B,Req(X)}[e^{μ(X)}]`. -/
theorem series_execution (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
    (hU : K.Unitary) {X : K.Programme I} [∀ x x' : I, Finite (x ⟶ x')]
    (hX : X.toGroupoidOver.FiniteInEachDegree) (B : Set Sym) :
    (X.execution h1 h2 hU B).toGroupoidOver.series =
      K.algebraExecution X.requirement B X.toGroupoidOver.series :=
  series_interactions h1 h2 h3 h4 hU hX B X.requirement

/-- **Theorem 5.24** (ALG-063), *Weighted staging*, for programmes of a linear contraction system
that satisfies (C1)–(C4) and (U), with infinitely many positions, over a field of characteristic
`0`: for programmes `X` and `Y` with finite hom-sets, finite in each degree, and `Y` with (P1) and
(P2) relative to `X` and `A`, `μ((X_A + Y)_B) = μ((X + Y)_{A ∪ B})`. Both sides have the
requirement `Req(X) ∪ Req(Y)` (`requirement_execution_sum_execution`). -/
theorem series_execution_sum_execution (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (h4 : K.Staged) (hU : K.Unitary) {X : K.Programme I} {Y : K.Programme J}
    [∀ x x' : I, Finite (x ⟶ x')] [∀ y y' : J, Finite (y ⟶ y')]
    (hX : X.toGroupoidOver.FiniteInEachDegree) (hY : Y.toGroupoidOver.FiniteInEachDegree)
    {A B : Set Sym} (hP : Y.Private X A) :
    (((X.execution h1 h2 hU A).sum Y).execution h1 h2 hU B).toGroupoidOver.series =
      ((X.sum Y).execution h1 h2 hU (A ∪ B)).toGroupoidOver.series := by
  have hXA := finiteInEachDegree_interactions h1 h2 hU hX A X.requirement
  rw [series_execution (X := (X.execution h1 h2 hU A).sum Y) h1 h2 h3 h4 hU
      (GroupoidOver.FiniteInEachDegree.sum hXA hY),
    series_execution (X := X.sum Y) h1 h2 h3 h4 hU (GroupoidOver.FiniteInEachDegree.sum hX hY),
    show ((X.execution h1 h2 hU A).sum Y).toGroupoidOver.series =
        (X.execution h1 h2 hU A).toGroupoidOver.series + Y.toGroupoidOver.series from
      GroupoidOver.series_sum hXA hY,
    series_execution h1 h2 h3 h4 hU hX]
  exact algebraExecution_algebraExecution_sum h1 h2 h3 h4 hX hY hP

/-- **Corollary 4.10** (ALG-034), *Presentation invariance*, for programmes: two programmes with
finite hom-sets, finite in each degree, with the same series and the same requirement, have
executions with the same series on every set of symbols. -/
theorem series_execution_eq_of_series_eq (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (h4 : K.Staged) (hU : K.Unitary) {X : K.Programme I} {Y : K.Programme J}
    [∀ x x' : I, Finite (x ⟶ x')] [∀ y y' : J, Finite (y ⟶ y')]
    (hX : X.toGroupoidOver.FiniteInEachDegree) (hY : Y.toGroupoidOver.FiniteInEachDegree)
    (hs : X.toGroupoidOver.series = Y.toGroupoidOver.series)
    (hr : X.requirement = Y.requirement) (B : Set Sym) :
    (X.execution h1 h2 hU B).toGroupoidOver.series =
      (Y.execution h1 h2 hU B).toGroupoidOver.series := by
  rw [series_execution h1 h2 h3 h4 hU hX, series_execution h1 h2 h3 h4 hU hY, hs, hr]

/-- The execution on no symbol keeps the series (Corollary 5.17(1), ALG-056, for programmes):
`μ(X_∅) = μ(X)`. -/
theorem series_execution_empty (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (h4 : K.Staged) (hU : K.Unitary) {X : K.Programme I} [∀ x x' : I, Finite (x ⟶ x')]
    (hX : X.toGroupoidOver.FiniteInEachDegree) :
    (X.execution h1 h2 hU ∅).toGroupoidOver.series = X.toGroupoidOver.series := by
  rw [series_execution h1 h2 h3 h4 hU hX]
  exact K.algebraExecution_empty h1 h2 h4 _ (X.toGroupoidOver.constantCoeff_series X.one_le_degree)

/-- **Staging for programmes** (the case of Theorem 5.24, ALG-063, where `Y` is the empty
programme, after its proof): `μ((X_A)_B) = μ(X_{A ∪ B})`. By the representation invariant the
labels of `X` are in the full regime for `A ∩ B` and `Req(X)` (Lemma 5.3(1), ALG-044). -/
theorem series_execution_execution (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (h4 : K.Staged) (hU : K.Unitary) {X : K.Programme I} [∀ x x' : I, Finite (x ⟶ x')]
    (hX : X.toGroupoidOver.FiniteInEachDegree) (A B : Set Sym) :
    ((X.execution h1 h2 hU A).execution h1 h2 hU B).toGroupoidOver.series =
      (X.execution h1 h2 hU (A ∪ B)).toGroupoidOver.series := by
  rw [series_execution (X := X.execution h1 h2 hU A) h1 h2 h3 h4 hU
      (finiteInEachDegree_interactions h1 h2 hU hX A X.requirement),
    series_execution h1 h2 h3 h4 hU hX A, series_execution h1 h2 h3 h4 hU hX (A ∪ B)]
  exact K.algebraExecution_algebraExecution h1 h2 h4
    (full_of_presented_subset X.presented_labels_subset (A ∩ B)).covering
    (X.toGroupoidOver.constantCoeff_series X.one_le_degree)
    (X.toGroupoidOver.series_mem_seriesIn_typedAlgebra X.toGroupoidOver.typesIn_labels)

/-- **The module law for programmes** (the case of Theorem 5.24, ALG-063, where `B = ∅`, after its
proof): for `Y` with (P1) and (P2) relative to `X` and `A`, `μ((X + Y)_A) = μ(X_A + Y)`. -/
theorem series_execution_sum (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (h4 : K.Staged) (hU : K.Unitary) {X : K.Programme I} {Y : K.Programme J}
    [∀ x x' : I, Finite (x ⟶ x')] [∀ y y' : J, Finite (y ⟶ y')]
    (hX : X.toGroupoidOver.FiniteInEachDegree) (hY : Y.toGroupoidOver.FiniteInEachDegree)
    {A : Set Sym} (hP : Y.Private X A) :
    ((X.sum Y).execution h1 h2 hU A).toGroupoidOver.series =
      ((X.execution h1 h2 hU A).sum Y).toGroupoidOver.series := by
  have h := series_execution_sum_execution h1 h2 h3 h4 hU hX hY (B := ∅) hP
  rw [Set.union_empty] at h
  rw [← h]
  exact series_execution_empty (X := (X.execution h1 h2 hU A).sum Y) h1 h2 h3 h4 hU
    (GroupoidOver.FiniteInEachDegree.sum (finiteInEachDegree_interactions h1 h2 hU hX A _) hY)

end Programme

end LinearContractionSystem

end Contraction
