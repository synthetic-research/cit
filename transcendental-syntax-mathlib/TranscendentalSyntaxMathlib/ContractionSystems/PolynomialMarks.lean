import TranscendentalSyntaxMathlib.Algebra.ExponentialMaps
import TranscendentalSyntaxMathlib.ContractionSystems.SolvableInteractions

/-!
# The matching identity and the contraction correspondence for marks in `k[τ]`

Paper II (Algebra) at main 56c3623e, Proposition 3.14, *Matching identity* (ALG-021), and
Theorem 3.15, *Contraction correspondence* (ALG-022), for marks in `k[τ]`, where the paper reads
them: in `Λ(𝕂)[τ]` and in `Λ(𝕂)[τ][[z]]`. `BaseChange.lean` and `BaseChangeCorrespondence.lean`
prove both for marks in a field `L` that contains `k`, on the base change `𝕂_L`, and so in
`Λ(𝕂_{k(τ)})`. Here the map `Λ(𝕂)[τ] → Λ(𝕂_{k(τ)})` that reads the coefficients in `k(τ)` brings
them back: it is injective and commutes with `D_m`, `cp_q` and the exponential, and with infinitely
many positions it is a ring homomorphism. The marks lie in a commutative ring `R` with an injective
map into a field `L` that contains `k`, such as `k[τ] = MvPolynomial ι k` in
`k(τ) = FractionRing (MvPolynomial ι k)`.

* `ClassAlgebraOver R`: `Λ(𝕂)` with coefficients in `R`, which is `Λ(𝕂)[τ]` for `R = k[τ]`.
  `extendCoeffs R` reads `Λ(𝕂)` in it (`extendCoeffs_single`), a ring homomorphism with
  infinitely many positions (`extendCoeffsRingHom`, `extendCoeffsRingHom_apply`); a class with a
  coefficient `a` is `a` times the class of its representative (`single_eq_smul_extendCoeffs`).
* On `Λ(𝕂)[τ]`, for marks `m` in `R` and required types `q`: `D_m`, with
  `D_m [C] = ∑_P m(P) [C/P]` (`classWeightedOver`, `classWeightedOver_single`); `cp_q`
  (`classProjectTypesOver`, `classProjectTypesOver_single`); and `cp_q e^{D_m}`
  (`selectionExpectationOver`), with the exponential of `D_m` read over `k`.
* `coeffsToField L`: the map `Λ(𝕂)[τ] → Λ(𝕂_L)` that reads the coefficients in `L`
  (`coeffsToField_single`, `coeffsToField_smul`), which after `extendCoeffs` is the map
  `Λ(𝕂) → Λ(𝕂_L)` of `BaseChange.lean` (`coeffsToField_extendCoeffs`). It is injective when
  `R → L` is (`coeffsToField_injective`), and it commutes with `D_m`
  (`coeffsToField_classWeightedOver`, `coeffsToField_comp_classWeightedOver`), with `cp_q`
  (`coeffsToField_classProjectTypesOver`, through `toAlgebraEnd_projectTypes_toClassAlgebra` on
  `Λ(𝕂_L)`), with `e^{D_m}` (`coeffsToField_locExp`) and with `cp_q e^{D_m}`
  (`coeffsToField_selectionExpectationOver`); so `D_m` is locally nilpotent on `Λ(𝕂)[τ]`
  (`locallyNilpotent_classWeightedOver`). With infinitely many positions it is a ring
  homomorphism (`coeffsToFieldRingHom`, `coeffsToFieldRingHom_apply`,
  `coeffsToFieldRingHom_injective`), which commutes with `cp_q e^{D_m}` applied coefficientwise
  (`map_coefficientwise_selectionExpectationOver`).
* `inv_factorial_smul_classWeightedOver_pow` and `locExp_classWeightedOver_single`:
  **Proposition 3.14** in `Λ(𝕂)[τ]`, under (C1) and the standing axiom (C2):
  `D_m^n [C] / n! = ∑_{|N| = n} m(N) val(C, N)` and `e^{D_m} [C] = ∑_N m(N) val(C, N)`, with
  `m(N) = ∏_{P ∈ N} m(P)` in `R`; for marks in `k[τ]`,
  `inv_factorial_smul_classWeightedOver_pow_polynomial` and
  `locExp_classWeightedOver_single_polynomial`.
* `GroupoidOver.connectedValuedOver`: the connected interactions `Γ = (F, N)` complete for `q`
  whose pairs have nonzero marks, with the weight `w(F)`, the degree `n(F)` and the value
  `m(N) val(Γ)` in `Λ(𝕂)[τ]` (`GroupoidOver.connectedValuedOver_weight`,
  `GroupoidOver.connectedValuedOver_degree`, `GroupoidOver.connectedValuedOver_value`), where
  `m(N)` is the product of the marks in `R` (`GroupoidOver.famMarksOver`, kept by morphisms:
  `GroupoidOver.famMarksOver_image`); finite in each degree
  (`GroupoidOver.finiteInEachDegree_connectedValuedOver`). These are the connected interactions
  of `σ̄`, the selection that marks by `1` the pairs with nonzero marks, read in `k`
  (`GroupoidOver.famMarks_castMarks_supportMarks_ne_zero_iff`); a full and faithful, essentially
  surjective functor carries them to the connected interactions of the marks read in `L`
  (`GroupoidOver.famMarks_baseChange_ne_zero_iff`,
  `GroupoidOver.connected_holds_castMarks_supportMarks_iff`,
  `GroupoidOver.connectedInteractionsToField`,
  `GroupoidOver.connectedInteractionsToFieldFullyFaithful`). The coefficient map carries each term
  to the term of `BaseChangeCorrespondence.lean` (`GroupoidOver.famMarks_baseChange_comp`,
  `GroupoidOver.coeffsToField_algebraTerm_connectedValuedOver`), and so the series to its series
  (`GroupoidOver.map_algebraSeries_connectedValuedOver`, by
  `ValuedGroupoid.map_algebraSeries_of_fullyFaithful`).
* `GroupoidOver.seriesLog_coefficientwise_selectionExpectationOver`: **Theorem 3.15** in
  `Λ(𝕂)[τ][[z]]`, under (C1)–(C3), with infinitely many positions and `L` of characteristic `0`:
  `log cp_q e^{D_m} e^{μ(X)} = ∑_{[Γ]} m(N) w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ)`, with `μ(X)` read in
  `Λ(𝕂)[τ]`, over the classes of the connected interactions complete for `q` whose pairs have
  nonzero marks; for marks in `k[τ]`, over a field `k` of characteristic `0`,
  `GroupoidOver.seriesLog_coefficientwise_selectionExpectationOver_polynomial`.
* `GroupoidOver.executionEquivSolvableOver`: under (C2), Paper I's execution `Int_σ̄(X)` is the
  groupoid of the solvable connected interactions of `σ̄` read in `k`, since `σ̄` of `σ̄` is `σ̄`
  (`Selection.supportMarks_castMarks_supportMarks`). With `GroupoidOver.famValue_ne_zero_iff` and
  `GroupoidOver.connectedValued_value_executionToSolvable` for `σ̄` read in `k`, under (C1), (C4)
  and (U), the classes of the sum with `val(Γ) ≠ 0` are those of `Int_σ̄(X)`, and `val(Γ)` is the
  class of the residual.

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`: `Selection` with
`Selection.ext` and `Selection.castMarks` (`Selections.lean`); `seriesExp`, `seriesLog`,
`seriesLog_seriesExp` and `map_seriesExp` (`PowerSeries.lean`); `LocallyNilpotent` and `locExp`
(`Exponential.lean`); `pow_apply_intertwine`, `locExp_intertwine`,
`LocallyNilpotent.of_injective`, `restrictScalars_pow_apply`, `LocallyNilpotent.restrictScalars`
and `locExp_restrictScalars` (`ExponentialMaps.lean`); `GroupoidOver` with `weight` and `degree`
(`GroupoidsOver.lean`); `IsoClasses`, `isoClass`, `ValuedGroupoid` with `weight`, `degree`,
`value`, `weight_eq_of_hom`, `degree_eq_of_hom`, `degree_out`, `term`, `series`, `coeff_series`
and `FiniteInEachDegree`, and `ValuedGroupoid.classMap`, `classMap_bijective` and
`natCard_hom_self_map` (`GroupoidSeries.lean`); `ValuedGroupoid.algebraTerm`, `algebraTerm_out`,
`algebraSeries`, `coeff_algebraSeries` and `constantCoeff_algebraSeries` (`FibredSeries.lean`);
`IndexedFamily` with `member`, and `ValuedGroupoid.indexedFamilies` (`IndexedFamilies.lean`); and
`IndexedFamily.Pos`, `posMap`, `posMap_injective` and `FamConnected`, `MarkedPairs` with `map`
and `map_pairs`, and `PairProperty.holds`, `pairSets`, `connected` and `val_eq_map_of_hom`
(`FamilyComponents.lean`). From `TranscendentalSyntaxMathlib/ContractionSystems/`:
`LinearContractionSystem` with `positions`, `TypesKept`, `Natural`, `Local` and `contract`
(`ContractionSystem.lean`); `pairs`, `edge`, `weighted` and `weighted_single`
(`SelectedContractions.lean`); `Classes`, `rep`, `classOf`, `classOf_rep`, `ClassAlgebra`,
`toClassAlgebra` and `toClassAlgebra_single` (`ClassAlgebra.lean`); `Orbits`, `toOrbits`,
`descend` and `descend_toOrbits` (`Classes.lean`); `toAlgebraEnd` and `toAlgebraEnd_mul`
(`ClassSeries.lean`); `classWeighted`, `classWeighted_single` and
`locallyNilpotent_classWeighted` (`ContractionFlow.lean`); `locExp_conj` (`FlowOperators.lean`);
`TypesOutside`, `projectTypes`, `projectTypes_single_of_outside`,
`projectTypes_single_of_not_outside`, `projectTypes_equivariant`,
`locallyNilpotent_descend_weighted`, `classSelectionExpectation`, `classSelectionExpectation_eq`
and `algebraSelectionExpectation` (`SelectionLaw.lean`); `matchings`, `markProd` and
`averagedValue` (`AveragedValues.lean`); `Configurations` and `GroupoidOver` with `config`,
`toValued`, `series` and `FiniteInEachDegree` (`ConfigurationGroupoid.lean`);
`GroupoidOver.FamPos`, `famTyp`, `famTyp_posMap`, `posMap`, `positionsFunctor`, `IsFamMatching`,
`FamComplete`, `famMarks`, `famValue` and `famValue_image` (`PlacedFamilies.lean`);
`GroupoidOver.Interactions`, `interactionProperty`, `ConnectedInteractions`,
`interactionsValued`, `connectedValued`, `finiteInEachDegree_pairsValued` and
`one_le_connectedValued_degree` (`Interactions.lean`);
`GroupoidOver.coefficientwise_seriesExp_series` (`ContractionCorrespondence.lean`);
`GroupoidOver.algebraSeries_interactionsValued` (`InteractionComponents.lean`); `coefficientwise`
and `coeff_coefficientwise` (`MultiplicityOperators.lean`); `GroupoidOver.famContract`
(`Executions.lean`); `baseChange`, `baseChange_contract`, `TypesKept.baseChange`,
`Natural.baseChange`, `Local.baseChange`, `classAlgebraMap`, `classAlgebraRingHom`,
`classAlgebraRingHom_apply`, `toClassAlgebra_mapRange`, `toClassAlgebra_baseChange_single`,
`inv_factorial_smul_classWeighted_pow_baseChange` and `locExp_classWeighted_single_baseChange`
(`BaseChange.lean`); `GroupoidOver.baseChange`, `series_baseChange`,
`connectedValued_baseChange_weight` and `connectedValued_baseChange_value`
(`BaseChangeCorrespondence.lean`); `Selection.truncMarks` and `truncMarks_marks`, and
`GroupoidOver.Execution` with `familyGroupoid`, `Matchings`, `markedMatchings`,
`MarkedMatching.pairs` and `famPairs` (`SelectionGroupoids.lean`); and `Selection.supportMarks`,
`supportMarks_marks_of_eq_zero`, `supportMarks_marks_of_ne_zero`, `supportMarks_marks_le_one`,
`supportMarks_castMarks`, `GroupoidOver.SolvableInteractions` and `executionEquivSolvable`
(`SolvableInteractions.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory MultiplicityOperators

universe u v u' v'

namespace ValuedGroupoid

/-- A fully faithful, essentially surjective functor that keeps degrees, with an injective ring
homomorphism of the algebras that carries the term of each object to that of its image, carries
the series with values in an algebra to that of the target. -/
theorem map_algebraSeries_of_fullyFaithful {k k' A A' : Type*} [Field k] [Field k'] [CommRing A]
    [Algebra k A] [CommRing A'] [Algebra k' A'] {Y : Type u} [Groupoid.{v} Y] {Y' : Type u'}
    [Groupoid.{v'} Y'] (X : ValuedGroupoid k A Y) (X' : ValuedGroupoid k' A' Y') (φ : A →+* A')
    (hφ : Function.Injective φ) {G : Y ⥤ Y'} (hG : G.FullyFaithful) [G.EssSurj]
    (hdeg : ∀ y, X'.degree (G.obj y) = X.degree y)
    (hterm : ∀ y, φ (X.algebraTerm y) = X'.algebraTerm (G.obj y)) :
    PowerSeries.map φ X.algebraSeries = X'.algebraSeries := by
  have hsum : ∀ g : IsoClasses Y → A, φ (∑ᶠ κ, g κ) = ∑ᶠ κ, φ (g κ) := fun g =>
    φ.toAddMonoidHom.map_finsum_of_injective hφ g
  have hsum' : ∀ (p : Prop) (a : p → A), φ (∑ᶠ h, a h) = ∑ᶠ h, φ (a h) := fun _ a =>
    φ.toAddMonoidHom.map_finsum_of_injective hφ a
  have hcl : ∀ κ : IsoClasses Y, X'.degree (classMap G κ).out = X.degree κ.out := fun κ => by
    rw [classMap, X'.degree_out, hdeg]
  refine PowerSeries.ext fun d => ?_
  rw [PowerSeries.coeff_map, coeff_algebraSeries, coeff_algebraSeries, hsum]
  simp only [hsum']
  refine finsum_mem_eq_of_bijOn (s := {κ : IsoClasses Y | X.degree κ.out = d})
    (t := {κ' : IsoClasses Y' | X'.degree κ'.out = d}) (classMap G) ⟨fun κ hκ => ?_,
      fun κ _ κ' _ h' => (classMap_bijective hG).1 h', fun κ' hκ' => ?_⟩ fun κ _ => ?_
  · rw [Set.mem_ofPred_eq, hcl]
    exact hκ
  · obtain ⟨κ, rfl⟩ := (classMap_bijective hG).2 κ'
    refine ⟨κ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← hcl]
    exact hκ'
  · rw [classMap, X'.algebraTerm_out, hterm]

end ValuedGroupoid

namespace Selection

variable {Ty : Type*}

/-- `σ̄` of `σ̄`, read in a ring of characteristic `0`, is `σ̄`: its marks are `0` and `1`. -/
theorem supportMarks_castMarks_supportMarks (k : Type*) [AddMonoidWithOne k] [CharZero k]
    {R : Type*} [Zero R] (σ : Selection R Ty) :
    (castMarks k σ.supportMarks).supportMarks = σ.supportMarks := by
  rw [supportMarks_castMarks]
  refine Selection.ext (funext fun e => ?_) rfl
  rw [truncMarks_marks]
  exact min_eq_left (supportMarks_marks_le_one σ e)

end Selection

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- `cp_q` on `Λ(𝕂)` sends the class of a formal combination of configurations to the class of its
projection. -/
theorem toAlgebraEnd_projectTypes_toClassAlgebra (q : Set Ty) (w : Conf →₀ k) :
    K.toAlgebraEnd (descend (Equiv.Perm Pos) (K.projectTypes q)) (K.toClassAlgebra w) =
      K.toClassAlgebra (K.projectTypes q w) := by
  change MonoidAlgebra.ofCoeff (M := K.Classes)
      (descend (Equiv.Perm Pos) (K.projectTypes q) (toOrbits w)) =
    MonoidAlgebra.ofCoeff (M := K.Classes) (toOrbits (G := Equiv.Perm Pos) (K.projectTypes q w))
  rw [descend_toOrbits (K.projectTypes_equivariant q)]

/-! ## The class algebra with coefficients in a ring -/

section Coefficients

/-- **The class algebra with coefficients in a ring `R`**: the formal combinations of the classes
of `𝕂` with coefficients in `R`, which is `Λ(𝕂)[τ]` for `R = k[τ]`. -/
abbrev ClassAlgebraOver (R : Type*) [Semiring R] : Type _ := MonoidAlgebra R K.Classes

variable (R : Type*) [CommRing R] [Algebra k R]

/-- The map `Λ(𝕂) → Λ(𝕂)[τ]` that reads the coefficients in `R`. -/
noncomputable def extendCoeffs : K.ClassAlgebra →ₗ[k] K.ClassAlgebraOver R where
  toFun x := MonoidAlgebra.map (algebraMap k R).toAddMonoidHom x
  map_add' := MonoidAlgebra.map_add _
  map_smul' c x := by
    change MonoidAlgebra.map (M := K.Classes) (algebraMap k R).toAddMonoidHom (c • x) =
      c • MonoidAlgebra.map (M := K.Classes) (algebraMap k R).toAddMonoidHom x
    ext a
    simp [Algebra.smul_def]

/-- The map reads the coefficient of a class in `R`. -/
theorem extendCoeffs_single (x : K.Classes) (a : k) :
    K.extendCoeffs R (MonoidAlgebra.single x a) = MonoidAlgebra.single x (algebraMap k R a) :=
  MonoidAlgebra.map_single _ _ _

variable {R}

/-- A class with a coefficient `a` in `R` is `a` times the class of its representative. -/
theorem single_eq_smul_extendCoeffs (x : K.Classes) (a : R) :
    (MonoidAlgebra.single x a : K.ClassAlgebraOver R) =
      a • K.extendCoeffs R (K.toClassAlgebra (Finsupp.single (K.rep x) 1)) := by
  rw [toClassAlgebra_single, classOf_rep, extendCoeffs_single, map_one,
    MonoidAlgebra.smul_single', mul_one]

/-- **The operator `D_m` on `Λ(𝕂)[τ]`**, for marks `m` in `R`: `D_m [C] = ∑_P m(P) [C/P]`, over the
pairs `P` of the representative `C` of a class, extended `R`-linearly. -/
noncomputable def classWeightedOver (m : Sym2 Ty → R) : Module.End R (K.ClassAlgebraOver R) :=
  Finsupp.linearCombination R (fun x : K.Classes => ∑ P ∈ K.pairs (K.rep x),
      m (K.edge (K.rep x) P) • K.extendCoeffs R (K.toClassAlgebra (K.contract (K.rep x) {P}))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- `D_m (a [C]) = a ∑_P m(P) [C/P]`, for the representative `C` of a class. -/
theorem classWeightedOver_single (m : Sym2 Ty → R) (x : K.Classes) (a : R) :
    K.classWeightedOver m (MonoidAlgebra.single x a) =
      a • ∑ P ∈ K.pairs (K.rep x),
        m (K.edge (K.rep x) P) •
          K.extendCoeffs R (K.toClassAlgebra (K.contract (K.rep x) {P})) := by
  simp [classWeightedOver, Finsupp.linearCombination_single]

open Classical in
/-- **The projection `cp_q` on `Λ(𝕂)[τ]`**: it keeps a class when its representative has no type
in `q`, and sends it to `0` otherwise, extended `R`-linearly. -/
noncomputable def classProjectTypesOver (q : Set Ty) : Module.End R (K.ClassAlgebraOver R) :=
  Finsupp.linearCombination R (fun x : K.Classes =>
      if K.TypesOutside q (K.rep x) then MonoidAlgebra.single x 1 else 0) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

omit [Algebra k R] in
open Classical in
/-- `cp_q (a [C])` is `a [C]` when `C` has no type in `q`, and `0` otherwise. -/
theorem classProjectTypesOver_single (q : Set Ty) (x : K.Classes) (a : R) :
    K.classProjectTypesOver q (MonoidAlgebra.single x a) =
      if K.TypesOutside q (K.rep x) then MonoidAlgebra.single x a else 0 := by
  simp only [classProjectTypesOver, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single]
  split_ifs <;> simp

/-- **`cp_q e^{D_m}` on `Λ(𝕂)[τ]`**, for marks `m` in `R` and required types `q`, a `k`-linear
operator: the exponential is that of `D_m` read over `k`. -/
noncomputable def selectionExpectationOver (m : Sym2 Ty → R) (q : Set Ty) :
    Module.End k (K.ClassAlgebraOver R) :=
  (K.classProjectTypesOver q).restrictScalars k * locExp ((K.classWeightedOver m).restrictScalars k)

end Coefficients

/-! ## Reading the coefficients in a field -/

section Field

variable {R : Type*} [CommRing R] [Algebra k R] (L : Type*) [Field L] [Algebra k L]
  [Algebra R L] [IsScalarTower k R L]

/-- The map `Λ(𝕂)[τ] → Λ(𝕂_L)` that reads the coefficients in a field `L` that contains `R`, such
as `k[τ] → k(τ)`: the classes of `𝕂_L` are those of `𝕂`. -/
noncomputable def coeffsToField : K.ClassAlgebraOver R →ₗ[k] (K.baseChange L).ClassAlgebra where
  toFun y := MonoidAlgebra.map (algebraMap R L).toAddMonoidHom y
  map_add' := MonoidAlgebra.map_add _
  map_smul' c y := by
    change MonoidAlgebra.map (M := K.Classes) (algebraMap R L).toAddMonoidHom (c • y) =
      c • MonoidAlgebra.map (M := K.Classes) (algebraMap R L).toAddMonoidHom y
    ext a
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k R L]

/-- The map reads the coefficient of a class in `L`. -/
theorem coeffsToField_single (x : K.Classes) (a : R) :
    K.coeffsToField L (MonoidAlgebra.single x a) =
      (MonoidAlgebra.single x (algebraMap R L a) : (K.baseChange L).ClassAlgebra) :=
  MonoidAlgebra.map_single _ _ _

/-- The map reads a coefficient in `R` in `L`. -/
theorem coeffsToField_smul (a : R) (y : K.ClassAlgebraOver R) :
    K.coeffsToField L (a • y) = algebraMap R L a • K.coeffsToField L y := by
  change MonoidAlgebra.map (M := K.Classes) (algebraMap R L).toAddMonoidHom (a • y) =
    algebraMap R L a • MonoidAlgebra.map (M := K.Classes) (algebraMap R L).toAddMonoidHom y
  ext b
  simp [Algebra.smul_def]

/-- Reading the coefficients of `Λ(𝕂)` in `R` and then in `L` reads them in `L`. -/
theorem coeffsToField_extendCoeffs (x : K.ClassAlgebra) :
    K.coeffsToField L (K.extendCoeffs R x) = K.classAlgebraMap L x := by
  change MonoidAlgebra.map (M := K.Classes) (algebraMap R L).toAddMonoidHom
      (MonoidAlgebra.map (M := K.Classes) (algebraMap k R).toAddMonoidHom x) =
    MonoidAlgebra.map (M := K.Classes) (algebraMap k L).toAddMonoidHom x
  ext b
  simp [IsScalarTower.algebraMap_apply k R L]

/-- **The coefficient map is injective** when the map `R → L` is, as `k[τ] → k(τ)` is. -/
theorem coeffsToField_injective (hRL : Function.Injective (algebraMap R L)) :
    Function.Injective (K.coeffsToField (R := R) L) :=
  MonoidAlgebra.map_injective _ hRL

/-- **The coefficient map commutes with `D_m`**: `D_m` on `Λ(𝕂)[τ]`, read in `L`, is `D_m` of the
base change for the marks read in `L`. -/
theorem coeffsToField_classWeightedOver (m : Sym2 Ty → R) (y : K.ClassAlgebraOver R) :
    K.coeffsToField L (K.classWeightedOver m y) =
      (K.baseChange L).classWeighted (algebraMap R L ∘ m) (K.coeffsToField L y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]
  | single x a =>
    rw [classWeightedOver_single, coeffsToField_smul, map_sum, coeffsToField_single]
    refine Eq.trans ?_
      ((K.baseChange L).classWeighted_single (algebraMap R L ∘ m) x (algebraMap R L a)).symm
    rw [weighted_single, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [coeffsToField_smul, coeffsToField_extendCoeffs, map_smul, baseChange_contract,
      toClassAlgebra_mapRange]
    rfl

theorem coeffsToField_comp_classWeightedOver (m : Sym2 Ty → R) :
    K.coeffsToField L ∘ₗ (K.classWeightedOver m).restrictScalars k =
      ((K.baseChange L).classWeighted (algebraMap R L ∘ m)).restrictScalars k ∘ₗ
        K.coeffsToField L :=
  LinearMap.ext (K.coeffsToField_classWeightedOver L m)

/-- **The coefficient map commutes with `cp_q`.** -/
theorem coeffsToField_classProjectTypesOver (q : Set Ty) (y : K.ClassAlgebraOver R) :
    K.coeffsToField L (K.classProjectTypesOver q y) =
      (K.baseChange L).toAlgebraEnd
        (descend (Equiv.Perm Pos) ((K.baseChange L).projectTypes q)) (K.coeffsToField L y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]
  | single x a =>
    rw [classProjectTypesOver_single, K.single_eq_smul_extendCoeffs x a, coeffsToField_smul,
      coeffsToField_extendCoeffs, ← toClassAlgebra_baseChange_single, map_smul,
      (K.baseChange L).toAlgebraEnd_projectTypes_toClassAlgebra]
    by_cases h : K.TypesOutside q (K.rep x)
    · have h' : (K.baseChange L).TypesOutside q (K.rep x) := h
      rw [ite_eq_left h, (K.baseChange L).projectTypes_single_of_outside h', coeffsToField_smul,
        coeffsToField_extendCoeffs, ← toClassAlgebra_baseChange_single]
    · have h' : ¬ (K.baseChange L).TypesOutside q (K.rep x) := h
      rw [ite_eq_right h, (K.baseChange L).projectTypes_single_of_not_outside h', map_zero,
        map_zero,
        smul_zero]

variable {L}

/-- `D_m` on `Λ(𝕂)[τ]` is locally nilpotent, when `R` embeds in a field `L`. -/
theorem locallyNilpotent_classWeightedOver (h2 : K.Natural)
    (hRL : Function.Injective (algebraMap R L)) (m : Sym2 Ty → R) :
    LocallyNilpotent ((K.classWeightedOver m).restrictScalars k) :=
  LocallyNilpotent.of_injective (K.coeffsToField L) (K.coeffsToField_injective L hRL)
    ((K.baseChange L).locallyNilpotent_classWeighted h2.baseChange _).restrictScalars
    (K.coeffsToField_comp_classWeightedOver L m)

/-- **The coefficient map commutes with `e^{D_m}`.** -/
theorem coeffsToField_locExp (h2 : K.Natural) (hRL : Function.Injective (algebraMap R L))
    (m : Sym2 Ty → R) (y : K.ClassAlgebraOver R) :
    K.coeffsToField L (locExp ((K.classWeightedOver m).restrictScalars k) y) =
      locExp ((K.baseChange L).classWeighted (algebraMap R L ∘ m)) (K.coeffsToField L y) := by
  have hD := (K.baseChange L).locallyNilpotent_classWeighted h2.baseChange (algebraMap R L ∘ m)
  rw [locExp_intertwine (K.coeffsToField L) (K.locallyNilpotent_classWeightedOver h2 hRL m)
    hD.restrictScalars (K.coeffsToField_comp_classWeightedOver L m), locExp_restrictScalars hD]

/-- **The coefficient map commutes with `cp_q e^{D_m}`**: read in `L`, it is `E_σ` of the base
change for the selection `σ` of the marks read in `L`. -/
theorem coeffsToField_selectionExpectationOver (h2 : K.Natural)
    (hRL : Function.Injective (algebraMap R L)) (m : Sym2 Ty → R) (q : Set Ty)
    (y : K.ClassAlgebraOver R) :
    K.coeffsToField L (K.selectionExpectationOver m q y) =
      (K.baseChange L).algebraSelectionExpectation ⟨algebraMap R L ∘ m, q⟩
        (K.coeffsToField L y) := by
  have hD := locallyNilpotent_descend_weighted (K := K.baseChange L) h2.baseChange
    (algebraMap R L ∘ m)
  rw [selectionExpectationOver, mul_apply_eq_comp, LinearMap.restrictScalars_apply,
    coeffsToField_classProjectTypesOver, K.coeffsToField_locExp h2 hRL,
    algebraSelectionExpectation, (K.baseChange L).classSelectionExpectation_eq h2.baseChange,
    toAlgebraEnd_mul,
    mul_apply_eq_comp]
  congr 1
  exact LinearMap.congr_fun
    (locExp_conj hD (MonoidAlgebra.coeffLinearEquiv (M := (K.baseChange L).Classes) L).symm) _

/-- **Proposition 3.14** (ALG-021), first display, for marks `m` in `R` that a field `L` contains,
in `Λ(𝕂)[τ]` for `R = k[τ]`: under (C1) and the standing axiom (C2),
`D_m^n/n! [C] = ∑_{|N| = n} m(N) val(C, N)`, with `m(N) = ∏_{P ∈ N} m(P)` in `R`. -/
theorem inv_factorial_smul_classWeightedOver_pow (h1 : K.TypesKept) (h2 : K.Natural)
    (hRL : Function.Injective (algebraMap R L)) (m : Sym2 Ty → R) (n : ℕ) (C : Conf) :
    ((n.factorial : k)⁻¹) • (K.classWeightedOver m ^ n)
        (K.extendCoeffs R (K.toClassAlgebra (Finsupp.single C 1))) =
      ∑ N ∈ K.matchings C with N.card = n,
        (∏ P ∈ N, m (K.edge C P)) • K.extendCoeffs R (K.averagedValue C N) := by
  refine K.coeffsToField_injective L hRL ?_
  rw [map_smul, ← restrictScalars_pow_apply (k := k),
    pow_apply_intertwine (K.coeffsToField L) (K.coeffsToField_comp_classWeightedOver L m),
    restrictScalars_pow_apply, coeffsToField_extendCoeffs, ← toClassAlgebra_baseChange_single,
    ← algebraMap_smul L, map_inv₀, map_natCast,
    inv_factorial_smul_classWeighted_pow_baseChange h1 h2, map_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [coeffsToField_smul, coeffsToField_extendCoeffs, map_prod]
  rfl

/-- **Proposition 3.14** (ALG-021), second display, for marks `m` in `R` that a field `L`
contains, in `Λ(𝕂)[τ]` for `R = k[τ]`: under (C1) and the standing axiom (C2),
`e^{D_m} [C] = ∑_N m(N) val(C, N)`. -/
theorem locExp_classWeightedOver_single (h1 : K.TypesKept) (h2 : K.Natural)
    (hRL : Function.Injective (algebraMap R L)) (m : Sym2 Ty → R) (C : Conf) :
    locExp ((K.classWeightedOver m).restrictScalars k)
        (K.extendCoeffs R (K.toClassAlgebra (Finsupp.single C 1))) =
      ∑ N ∈ K.matchings C, (∏ P ∈ N, m (K.edge C P)) • K.extendCoeffs R (K.averagedValue C N) := by
  refine K.coeffsToField_injective L hRL ?_
  rw [K.coeffsToField_locExp h2 hRL, coeffsToField_extendCoeffs,
    ← toClassAlgebra_baseChange_single, locExp_classWeighted_single_baseChange h1 h2, map_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [coeffsToField_smul, coeffsToField_extendCoeffs, map_prod]
  rfl

end Field

/-! ## The ring homomorphisms, with infinitely many positions -/

section RingHoms

variable [Infinite Pos] (R : Type*) [CommRing R] [Algebra k R]

/-- With infinitely many positions, `Λ(𝕂) → Λ(𝕂)[τ]` is a ring homomorphism. -/
noncomputable def extendCoeffsRingHom : K.ClassAlgebra →+* K.ClassAlgebraOver R :=
  MonoidAlgebra.mapRingHom K.Classes (algebraMap k R)

theorem extendCoeffsRingHom_apply (x : K.ClassAlgebra) :
    K.extendCoeffsRingHom R x = K.extendCoeffs R x :=
  rfl

variable {R} (L : Type*) [Field L] [Algebra k L] [Algebra R L] [IsScalarTower k R L]

/-- With infinitely many positions, `Λ(𝕂)[τ] → Λ(𝕂_L)` is a ring homomorphism. -/
noncomputable def coeffsToFieldRingHom : K.ClassAlgebraOver R →+* (K.baseChange L).ClassAlgebra :=
  MonoidAlgebra.mapRingHom K.Classes (algebraMap R L)

theorem coeffsToFieldRingHom_apply (y : K.ClassAlgebraOver R) :
    K.coeffsToFieldRingHom L y = K.coeffsToField L y :=
  rfl

theorem coeffsToFieldRingHom_injective (hRL : Function.Injective (algebraMap R L)) :
    Function.Injective (K.coeffsToFieldRingHom (R := R) L) :=
  fun _ _ h => K.coeffsToField_injective L hRL h

variable {L}

/-- **The coefficient map commutes with `cp_q e^{D_m}` applied coefficientwise** to series. -/
theorem map_coefficientwise_selectionExpectationOver (h2 : K.Natural)
    (hRL : Function.Injective (algebraMap R L)) (m : Sym2 Ty → R) (q : Set Ty)
    (F : PowerSeries (K.ClassAlgebraOver R)) :
    PowerSeries.map (K.coeffsToFieldRingHom L)
        (coefficientwise (K.selectionExpectationOver m q) F) =
      coefficientwise ((K.baseChange L).algebraSelectionExpectation ⟨algebraMap R L ∘ m, q⟩)
        (PowerSeries.map (K.coeffsToFieldRingHom L) F) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_coefficientwise, coeff_coefficientwise, PowerSeries.coeff_map,
    coeffsToFieldRingHom_apply, coeffsToFieldRingHom_apply,
    K.coeffsToField_selectionExpectationOver h2 hRL]

end RingHoms

namespace GroupoidOver

variable {K} {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y)

section Marks

variable {M : Type*} [CommMonoid M]

/-- The product `m(N)` of the marks of the pairs of a set of pairs of positions of a family, for
marks in a commutative monoid `M`, such as `k[τ]`. -/
def famMarksOver (m : Sym2 Ty → M) (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) : M :=
  ∏ P ∈ N, m (P.map (X.famTyp F))

/-- Morphisms of families keep the product of the marks. -/
theorem famMarksOver_image (m : Sym2 Ty → M) {F F' : IndexedFamily Y} (f : F ⟶ F')
    (N : Finset (Sym2 (X.FamPos F))) :
    X.famMarksOver m F' (N.image (Sym2.map (X.posMap f))) = X.famMarksOver m F N := by
  rw [famMarksOver, Finset.prod_image fun P _ Q _ h =>
    Sym2.map.injective (IndexedFamily.posMap_injective (S := X.positionsFunctor) f) h]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [Sym2.map_map]
  congr 2
  funext x
  exact X.famTyp_posMap f x

end Marks

section Interactions

variable {R : Type*} [CommRing R] {L : Type*} [Field L] [Algebra k L] [Algebra R L]

/-- A set of pairs of a family has nonzero marks for `σ̄`, read in `k`, exactly when each of its
pairs has a nonzero mark. -/
theorem famMarks_castMarks_supportMarks_ne_zero_iff (m : Sym2 Ty → R) (q : Set Ty)
    (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) :
    X.famMarks (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks).marks F N ≠ 0 ↔
      ∀ P ∈ N, m (P.map (X.famTyp F)) ≠ 0 := by
  rw [famMarks, Finset.prod_ne_zero_iff]
  refine forall₂_congr fun P _ => ?_
  change (((⟨m, q⟩ : Selection R Ty).supportMarks.marks (P.map (X.famTyp F)) : ℕ) : k) ≠ 0 ↔ _
  by_cases h : m (P.map (X.famTyp F)) = 0
  · rw [Selection.supportMarks_marks_of_eq_zero (σ := (⟨m, q⟩ : Selection R Ty)) h, Nat.cast_zero]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h h'⟩
  · rw [Selection.supportMarks_marks_of_ne_zero (σ := (⟨m, q⟩ : Selection R Ty)) h, Nat.cast_one]
    exact ⟨fun _ => h, fun _ => one_ne_zero⟩

/-- A set of pairs of a family has nonzero marks read in `L` exactly when each of its pairs has a
nonzero mark, when the map `R → L` is injective. -/
theorem famMarks_baseChange_ne_zero_iff (hRL : Function.Injective (algebraMap R L))
    (m : Sym2 Ty → R) (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) :
    (X.baseChange L).famMarks (algebraMap R L ∘ m) F N ≠ 0 ↔
      ∀ P ∈ N, m (P.map (X.famTyp F)) ≠ 0 := by
  change (∏ P ∈ N, algebraMap R L (m (P.map (X.famTyp F)))) ≠ 0 ↔ _
  rw [Finset.prod_ne_zero_iff]
  exact forall₂_congr fun P _ => map_ne_zero_iff _ hRL

/-- The marks read in `L` of a set of pairs of a family are its marks in `R`, read in `L`. -/
theorem famMarks_baseChange_comp (m : Sym2 Ty → R) (F : IndexedFamily Y)
    (N : Finset (Sym2 (X.FamPos F))) :
    (X.baseChange L).famMarks (algebraMap R L ∘ m) F N =
      algebraMap R L (X.famMarksOver m F N) := by
  rw [famMarksOver, map_prod]
  rfl

/-- The connected interactions of `σ̄`, read in `k`, are those of the marks read in `L`: the same
families and pairs. -/
theorem connected_holds_castMarks_supportMarks_iff (hRL : Function.Injective (algebraMap R L))
    (m : Sym2 Ty → R) (q : Set Ty) {F : IndexedFamily.{u, 0} Y}
    (A : IndexedFamily.MarkedPairs X.positionsFunctor Unit F) :
    (X.interactionProperty
        (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks)).connected.holds F A ↔
      ((X.baseChange L).interactionProperty ⟨algebraMap R L ∘ m, q⟩).connected.holds F A :=
  and_congr (and_congr Iff.rfl (and_congr Iff.rfl
    ((X.famMarks_castMarks_supportMarks_ne_zero_iff m q F A.pairs).trans
      (X.famMarks_baseChange_ne_zero_iff hRL m F A.pairs).symm))) Iff.rfl

variable (L) in
/-- **The connected interactions of `σ̄` are those of the marks read in `L`**: the same families,
pairs and morphisms, when the map `R → L` is injective. -/
noncomputable def connectedInteractionsToField (hRL : Function.Injective (algebraMap R L))
    (m : Sym2 Ty → R) (q : Set Ty) :
    X.ConnectedInteractions (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks) ⥤
      (X.baseChange L).ConnectedInteractions ⟨algebraMap R L ∘ m, q⟩ where
  obj e := Functor.elementsMk _ e.obj
    ⟨e.val.1, (X.connected_holds_castMarks_supportMarks_iff hRL m q e.val.1).1 e.val.2⟩
  map g := ⟨g.hom, Subtype.ext (IndexedFamily.PairProperty.val_eq_map_of_hom g).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (L) in
/-- The reading of the connected interactions of `σ̄` in `L` is full and faithful. -/
def connectedInteractionsToFieldFullyFaithful (hRL : Function.Injective (algebraMap R L))
    (m : Sym2 Ty → R) (q : Set Ty) : (X.connectedInteractionsToField L hRL m q).FullyFaithful where
  preimage g := ⟨g.hom, Subtype.ext (IndexedFamily.PairProperty.val_eq_map_of_hom g).symm⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Every connected interaction of the marks read in `L` comes from one of `σ̄`. -/
instance (hRL : Function.Injective (algebraMap R L)) (m : Sym2 Ty → R) (q : Set Ty) :
    (X.connectedInteractionsToField L hRL m q).EssSurj where
  mem_essImage b := ⟨Functor.elementsMk _ b.obj
    ⟨b.val.1, (X.connected_holds_castMarks_supportMarks_iff hRL m q b.val.1).2 b.val.2⟩,
    ⟨Iso.refl _⟩⟩

variable [Algebra k R] [Infinite Pos]

/-- **The valued groupoid of the connected interactions for marks `m` in `R`**, with values in
`Λ(𝕂)[τ]` for `R = k[τ]`: the connected interactions `Γ = (F, N)` complete for `q` whose pairs
have nonzero marks, which are those of `σ̄` read in `k`, with the weight `w(F)` in `k`, the degree
`n(F)` and the value `m(N) val(Γ)`, so that the term of `Γ` is `m(N) w(Γ)/|Aut Γ| val(Γ)`. -/
noncomputable def connectedValuedOver (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → R)
    (q : Set Ty) : ValuedGroupoid k (K.ClassAlgebraOver R)
      (X.ConnectedInteractions (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks)) where
  weight e := X.toValued.indexedFamilies.weight e.obj
  degree e := X.toValued.indexedFamilies.degree e.obj
  value e :=
    X.famMarksOver m e.obj e.val.1.pairs • K.extendCoeffs R (X.famValue e.obj e.val.1.pairs)
  weight_eq_of_hom f := X.toValued.indexedFamilies.weight_eq_of_hom f.hom
  degree_eq_of_hom f := X.toValued.indexedFamilies.degree_eq_of_hom f.hom
  value_eq_of_hom {e _} f := by
    rw [IndexedFamily.PairProperty.val_eq_map_of_hom f, IndexedFamily.MarkedPairs.map_pairs,
      famMarksOver_image, famValue_image h1 h2 f.hom e.val.2.1.1]

theorem connectedValuedOver_weight (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → R)
    (q : Set Ty)
    (e : X.ConnectedInteractions (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks)) :
    (X.connectedValuedOver h1 h2 m q).weight e = ∏ v, X.weight (e.obj.member v) :=
  rfl

theorem connectedValuedOver_degree (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → R)
    (q : Set Ty)
    (e : X.ConnectedInteractions (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks)) :
    (X.connectedValuedOver h1 h2 m q).degree e = ∑ v, X.degree (e.obj.member v) :=
  rfl

theorem connectedValuedOver_value (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → R)
    (q : Set Ty)
    (e : X.ConnectedInteractions (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks)) :
    (X.connectedValuedOver h1 h2 m q).value e =
      X.famMarksOver m e.obj e.val.1.pairs • K.extendCoeffs R (X.famValue e.obj e.val.1.pairs) :=
  rfl

/-- The groupoid is finite in each degree when `X` is and has degrees at least `1`. -/
theorem finiteInEachDegree_connectedValuedOver (h1 : K.TypesKept) (h2 : K.Natural)
    (m : Sym2 Ty → R) (q : Set Ty) (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    (X.connectedValuedOver h1 h2 m q).FiniteInEachDegree := fun d =>
  finiteInEachDegree_pairsValued h1 h2
    (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks).marks
    (X.interactionProperty (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks)).connected
    (fun h => h.1.1) hn hX d

/-- **For marks in `R`, Paper I's execution `Int_σ̄(X)` is the groupoid of the solvable connected
interactions of `σ̄` read in `k`**, under (C2), by an equivalence of groupoids: `σ̄` of `σ̄` is `σ̄`
(`Selection.supportMarks_castMarks_supportMarks`). -/
noncomputable def executionEquivSolvableOver [CharZero k] (h2 : K.Natural) (m : Sym2 Ty → R)
    (q : Set Ty) :
    X.Execution h2 (⟨m, q⟩ : Selection R Ty).supportMarks ≌
      X.SolvableInteractions (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks) := by
  have e :=
    X.executionEquivSolvable h2 (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks)
  rwa [Selection.supportMarks_castMarks_supportMarks] at e

variable [IsScalarTower k R L]

/-- The coefficient map carries the term of a connected interaction of `σ̄` to that of the same
interaction for the marks read in `L`. -/
theorem coeffsToField_algebraTerm_connectedValuedOver (hRL : Function.Injective (algebraMap R L))
    (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → R) (q : Set Ty)
    (e : X.ConnectedInteractions (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks)) :
    K.coeffsToField L ((X.connectedValuedOver h1 h2 m q).algebraTerm e) =
      ((X.baseChange L).connectedValued h1.baseChange h2.baseChange
        ⟨algebraMap R L ∘ m, q⟩).algebraTerm
          ((X.connectedInteractionsToField L hRL m q).obj e) := by
  have hw : ((X.baseChange L).connectedValued h1.baseChange h2.baseChange
      ⟨algebraMap R L ∘ m, q⟩).weight ((X.connectedInteractionsToField L hRL m q).obj e) =
        algebraMap R L (X.famMarksOver m e.obj e.val.1.pairs) *
          algebraMap k L (∏ v, X.weight (e.obj.member v)) := by
    rw [X.connectedValued_baseChange_weight h1 h2, ← X.famMarks_baseChange_comp]
    rfl
  have hv : ((X.baseChange L).connectedValued h1.baseChange h2.baseChange
      ⟨algebraMap R L ∘ m, q⟩).value ((X.connectedInteractionsToField L hRL m q).obj e) =
        K.classAlgebraMap L (X.famValue e.obj e.val.1.pairs) :=
    X.connectedValued_baseChange_value h1 h2 _ _
  rw [ValuedGroupoid.algebraTerm, ValuedGroupoid.algebraTerm, hw, hv,
    ValuedGroupoid.natCard_hom_self_map (X.connectedInteractionsToFieldFullyFaithful L hRL m q) e,
    connectedValuedOver_weight, connectedValuedOver_value, map_smul, coeffsToField_smul,
    coeffsToField_extendCoeffs, ← smul_assoc]
  congr 1
  rw [Algebra.smul_def, map_div₀, map_natCast]
  ring

/-- The coefficient map carries the series of the connected interactions of `σ̄`, with values in
`Λ(𝕂)[τ]`, to the series of the connected interactions of the marks read in `L`. -/
theorem map_algebraSeries_connectedValuedOver (hRL : Function.Injective (algebraMap R L))
    (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → R) (q : Set Ty) :
    PowerSeries.map (K.coeffsToFieldRingHom L) (X.connectedValuedOver h1 h2 m q).algebraSeries =
      ((X.baseChange L).connectedValued h1.baseChange h2.baseChange
        ⟨algebraMap R L ∘ m, q⟩).algebraSeries :=
  ValuedGroupoid.map_algebraSeries_of_fullyFaithful _ _ _
    (K.coeffsToFieldRingHom_injective L hRL)
    (X.connectedInteractionsToFieldFullyFaithful L hRL m q) (fun _ => rfl) fun e => by
      rw [coeffsToFieldRingHom_apply]
      exact X.coeffsToField_algebraTerm_connectedValuedOver hRL h1 h2 m q e

/-- **Theorem 3.15** (ALG-022), *Contraction correspondence*, for marks `m` in a commutative ring
`R` that a field `L` of characteristic `0` contains, such as `k[τ]` in `k(τ)`, in `Λ(𝕂)[τ][[z]]`:
in a linear contraction system with (C1)–(C3) and infinitely many positions, for required types
`q` and a groupoid `X` over `R_k` with finite hom-sets, weights in `k`, degrees at least `1` and
finitely many classes in each degree,
`log cp_q e^{D_m} e^{μ(X)} = ∑_{[Γ]} m(N) w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ)`, summed over the classes of
the connected interactions `Γ = (F, N)` complete for `q` whose pairs have nonzero marks. -/
theorem seriesLog_coefficientwise_selectionExpectationOver [Algebra ℚ R] [CharZero L]
    (hRL : Function.Injective (algebraMap R L)) (h1 : K.TypesKept) (h2 : K.Natural)
    (h3 : K.Local) (m : Sym2 Ty → R) (q : Set Ty) [∀ y y' : Y, Finite (y ⟶ y')]
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    seriesLog (coefficientwise (K.selectionExpectationOver m q)
        (seriesExp (PowerSeries.map (K.extendCoeffsRingHom R) X.series))) =
      (X.connectedValuedOver h1 h2 m q).algebraSeries := by
  have hA0 : PowerSeries.constantCoeff (X.connectedValuedOver h1 h2 m q).algebraSeries = 0 :=
    (X.connectedValuedOver h1 h2 m q).constantCoeff_algebraSeries fun e =>
      one_le_connectedValued_degree h1 h2
        (Selection.castMarks k (⟨m, q⟩ : Selection R Ty).supportMarks) hn e
  have hX0 : PowerSeries.constantCoeff X.series = 0 := by
    change PowerSeries.constantCoeff X.toValued.series = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ValuedGroupoid.coeff_series]
    have h : {κ : IsoClasses Y | X.toValued.degree κ.out = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun κ hκ => Nat.one_le_iff_ne_zero.mp (hn κ.out) hκ
    rw [h]
    exact finsum_mem_empty
  have hμ : PowerSeries.constantCoeff (PowerSeries.map (K.extendCoeffsRingHom R) X.series) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hX0, map_zero]
  have hmap : PowerSeries.map (K.coeffsToFieldRingHom L)
      (PowerSeries.map (K.extendCoeffsRingHom R) X.series) = (X.baseChange L).series := by
    rw [X.series_baseChange L hX]
    ext d
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
      coeffsToFieldRingHom_apply, extendCoeffsRingHom_apply, coeffsToField_extendCoeffs,
      classAlgebraRingHom_apply]
  suffices h : coefficientwise (K.selectionExpectationOver m q)
      (seriesExp (PowerSeries.map (K.extendCoeffsRingHom R) X.series)) =
        seriesExp (X.connectedValuedOver h1 h2 m q).algebraSeries by
    rw [h, seriesLog_seriesExp hA0]
  refine PowerSeries.map_injective (K.coeffsToFieldRingHom L)
    (K.coeffsToFieldRingHom_injective L hRL) ?_
  rw [K.map_coefficientwise_selectionExpectationOver h2 hRL, map_seriesExp _ hμ, hmap,
    (X.baseChange L).coefficientwise_seriesExp_series h1.baseChange h2.baseChange _ hn hX,
    algebraSeries_interactionsValued h1.baseChange h2.baseChange _ h3.baseChange hn hX,
    map_seriesExp _ hA0, X.map_algebraSeries_connectedValuedOver hRL h1 h2 m q]

end Interactions

/-! ## Marks in `k[τ]` -/

section Polynomial

variable [Infinite Pos] [CharZero k] {ι : Type*}

/-- **Theorem 3.15** (ALG-022), *Contraction correspondence*, for marks in `k[τ]`, the polynomials
`MvPolynomial ι k` in the formal parameters `τ_i`, in `Λ(𝕂)[τ][[z]]`: in a linear contraction
system with (C1)–(C3) and infinitely many positions over a field of characteristic `0`, for marks
`m` in `k[τ]`, required types `q` and a groupoid `X` over `R_k` with finite hom-sets, weights in
`k`, degrees at least `1` and finitely many classes in each degree,
`log cp_q e^{D_m} e^{μ(X)} = ∑_{[Γ]} m(N) w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ)`, summed over the classes of
the connected interactions `Γ = (F, N)` complete for `q` whose pairs have nonzero marks. -/
theorem seriesLog_coefficientwise_selectionExpectationOver_polynomial (h1 : K.TypesKept)
    (h2 : K.Natural) (h3 : K.Local) (m : Sym2 Ty → MvPolynomial ι k) (q : Set Ty)
    [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    seriesLog (coefficientwise (K.selectionExpectationOver m q)
        (seriesExp (PowerSeries.map (K.extendCoeffsRingHom (MvPolynomial ι k)) X.series))) =
      (X.connectedValuedOver h1 h2 m q).algebraSeries :=
  X.seriesLog_coefficientwise_selectionExpectationOver (L := FractionRing (MvPolynomial ι k))
    (IsFractionRing.injective _ _) h1 h2 h3 m q hn hX

end Polynomial

end GroupoidOver

section Polynomial

variable {ι : Type*}

/-- **Proposition 3.14** (ALG-021), first display, for marks in `k[τ] = MvPolynomial ι k`, in
`Λ(𝕂)[τ]`: under (C1) and the standing axiom (C2), `D_m^n/n! [C] = ∑_{|N| = n} m(N) val(C, N)`. -/
theorem inv_factorial_smul_classWeightedOver_pow_polynomial (h1 : K.TypesKept) (h2 : K.Natural)
    (m : Sym2 Ty → MvPolynomial ι k) (n : ℕ) (C : Conf) :
    ((n.factorial : k)⁻¹) • (K.classWeightedOver m ^ n)
        (K.extendCoeffs (MvPolynomial ι k) (K.toClassAlgebra (Finsupp.single C 1))) =
      ∑ N ∈ K.matchings C with N.card = n,
        (∏ P ∈ N, m (K.edge C P)) • K.extendCoeffs (MvPolynomial ι k) (K.averagedValue C N) :=
  K.inv_factorial_smul_classWeightedOver_pow (L := FractionRing (MvPolynomial ι k)) h1 h2
    (IsFractionRing.injective _ _) m n C

/-- **Proposition 3.14** (ALG-021), second display, for marks in `k[τ] = MvPolynomial ι k`, in
`Λ(𝕂)[τ]`: under (C1) and the standing axiom (C2), `e^{D_m} [C] = ∑_N m(N) val(C, N)`. -/
theorem locExp_classWeightedOver_single_polynomial (h1 : K.TypesKept) (h2 : K.Natural)
    (m : Sym2 Ty → MvPolynomial ι k) (C : Conf) :
    locExp ((K.classWeightedOver m).restrictScalars k)
        (K.extendCoeffs (MvPolynomial ι k) (K.toClassAlgebra (Finsupp.single C 1))) =
      ∑ N ∈ K.matchings C,
        (∏ P ∈ N, m (K.edge C P)) • K.extendCoeffs (MvPolynomial ι k) (K.averagedValue C N) :=
  K.locExp_classWeightedOver_single (L := FractionRing (MvPolynomial ι k)) h1 h2
    (IsFractionRing.injective _ _) m C

end Polynomial

end LinearContractionSystem

end Contraction
