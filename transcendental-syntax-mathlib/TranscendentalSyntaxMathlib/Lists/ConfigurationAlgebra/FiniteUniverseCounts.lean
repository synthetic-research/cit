import TranscendentalSyntaxMathlib.Algebra.BurnsideCounts
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.FiniteUniverse

/-!
# Counts over a finite universe: the classes with a given residual

Paper II (Algebra) at main 53df42cb, Proposition 6.12(2) (ALG-083), *Counts over a finite
universe*. Let `X` be a flat programme, `U` a finite universe for `X` with `q` elements
(`FiniteUniverse.lean`), `Γ` an accepted interaction and `K` a labelled list, and let `Gr_K(Γ)` be
the set of the ground substitutions `ν'` of `res(Γ)` with values in `U` for which `res(Γ)[ν']` is
a variant of `K`. The classes of `Int_{B,R}(X^{gr,U})` over the class of `Γ` with residuals
variants of `K` number `N_K(Γ) = ∑_{[ν']} Pol_{Stab(ν'), Y}(q)`, the sum over the orbits of
`Aut Γ` on `Gr_K(Γ)`, where `Y = Par(Γ) ∖ Par_res(Γ)` is the set of the hidden parameters, on
which `Stab(ν') ≤ Aut Γ` acts through `μ`. If `q ≥ 2`, then `N_K(Γ)` is `q^{hid(Γ)}` times the
number of these orbits exactly when every `Stab(ν')` fixes every hidden parameter, and it is the
number of these orbits exactly when `hid(Γ) = 0` or `Gr_K(Γ)` is empty. This module proves
Proposition 6.12(2), and, on the way, the natural transformation `ε : Sol_U ⇒ Gr_U ∘ res` of
Theorem 6.7(4) with `U`.

**Reading.** As in `FiniteUniverse.lean`, positions lie in an infinite type, `res(Γ)` is read with
Lean's principal unifier of `E(Γ)`, flatness is read on the interactions admissible on every
symbol, and a ground solution is kept by its components. A variant is an isomorphism of `Rcat`
(`LabelledLists`). A class over the class of `Γ` with residuals variants of `K` is a class of
`Int_{B,R}(X^{gr,U})` with an object that lies over the class of `Γ` (`forgetGround`, as in
`groundClassesEquiv`) and whose residual is a variant of `K`. `Aut Γ` acts on `Sol_U(Γ)` and on
`Gr_U(res(Γ))` through the functors `Sol_U` and `Gr_U ∘ res` (`autMulAction`), and on the hidden
parameters through `μ` (`hiddenPerm`); the sum takes the chosen element `ω.out` of each orbit `ω`.
`X` has finite hom-sets, as the groupoids of Paper II have, so that `Aut Γ` is finite; it need not
be finite in each degree.

**Equality kinds.** The count is an equality of rational numbers: the number of classes, as the
cardinality of a type, and the sum of the values of the polynomials at `q`. The cases for `q ≥ 2`
are equivalences of propositions.

**Proof route.** The paper's. By Theorem 6.7(2) with `U` (`groundClassesEquiv`), and since the
residual of `Γ^σ` is a variant of `res(Γ)[ε_Γ(σ)]` (Theorem 6.7(3) with `U`,
`groundInteractions_residuals_of_flat`), the classes are the orbits of `Aut Γ` on the ground
solutions `σ` with `ε_Γ(σ) ∈ Gr_K(Γ)`. By Proposition 6.8(1), (2) and (4) with `U`,
`σ = θν ↦ (ν|_Y, ε_Γ(σ))` is a bijection onto `U^Y × Gr_K(Γ)` that carries the action of `α` to
`(a, ν') ↦ (a ∘ μ_α⁻¹, Gr_U(res(α))(ν'))`; so the orbits correspond, and Burnside's lemma on the
product (`card_orbits_maps_prod` and its two cases, `BurnsideCounts.lean`) gives the count.

* `LabelledProgramme.parameterPerm` and `hiddenPerm`: `α ↦ μ_α`, homomorphisms from `Aut Γ` to the
  permutations of `Par(Γ)` and of the hidden parameters; `parametersMulAction` and
  `hiddenParametersMulAction`: the actions of `Aut Γ` on them; `finite_aut`: `Aut Γ` is finite.
* `residualGroundSubstOfFlat_map` and `residualGroundSubstsOfFlat`: **the natural transformation
  `ε : Sol_U ⇒ Gr_U ∘ res`**, the first clause of Theorem 6.7(4) with `U`;
  `residualGroundSubstsOfFlat_smul`: `ε_Γ` commutes with `Aut Γ`.
* `residualVariants`: `Gr_K(Γ)`, kept by `Aut Γ`; `isIsomorphic_residual_groundInteractions`: the
  residual of `Γ^σ` is a variant of `res(Γ)[ε_Γ(σ)]`; `residualVariantSolutions`: the `σ` with
  `ε_Γ(σ) ∈ Gr_K(Γ)`.
* `parametersSplitEquiv`, `groundSolutionsSplitEquiv` and `residualVariantSolutionsEquiv`: ground
  solutions as pairs; `parametersEquivOfFlat_symm_smul`: `σ = θν ↦ ν` carries the action on
  `Sol_U(Γ)` to `ν ↦ ν ∘ μ_α⁻¹`; `groundSolutionsSplitEquiv_smul` and
  `residualVariantSolutionsEquiv_smul`: the action on the pairs.
* `groundClassResidual` and `groundClassesResidualEquiv`: the classes as orbits.
* `card_groundClasses_residual`: **Proposition 6.12(2), the count**;
  `card_groundClasses_residual_eq_pow_iff` and `card_groundClasses_residual_eq_card_iff`: **its two
  cases for `q ≥ 2`**.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`Item.rename_id` (`Configuration.lean`); `LabelledProgramme.Flat`, `IsFiniteUniverse` with
`IsFiniteUniverse.finite` and `IsFiniteUniverse.subset_groundTerms`, `admissible_univ`,
`inclusionSubsts`, `parametersEquivOfFlat`, `residualGroundSubstOfFlat`,
`groundSolutions_map_parametersEquivOfFlat` and `groundInteractions_residuals_of_flat`
(`FiniteUniverse.lean`); `PlacedLabelledList.valueVars`, `groundInstance`, `groundMap` and
`groundHom`, and `LabelledProgramme.grounding`, `groundSubsts`, `groundSolutions`,
`groundInteractions`, `forgetGround`, `isIsomorphic_groundInteractions_iff` and
`isIsomorphic_forgetGround_iff` (`Grounding.lean`); `LabelledProgramme.parameters`,
`hiddenParameters`, `mem_hiddenParameters`, `valueVars_residual_subset` and
`residualGroundSubst_map` (`HiddenParameters.lean`); `LabelledLists` and
`PlacedLabelledList.Hom.mk` (`LabelledLists.lean`); `LabelledProgramme` with `toProgramme`
(`LabelledProgrammes.lean`); `LabelledProgramme.parameterRenaming`, `parameterRenaming_comp`,
`parameterBijection`, `parameterBijection_comp`, `pairs_eq_image` and `hiddenParameters_eq_map`
(`ParameterPermutations.lean`); `Label` and `Item.Renaming.refl`
(`PlacedLabelledConfiguration.lean`); `LabelledProgramme.InteractionGroupoid`,
`finite_hom_interactionGroupoid`, `interactions`, `residualFunctor` and `solvable_of_mem`
(`ProgrammeExecutions.lean`); and `LabelledProgramme.residual` (`ProgrammeInteractions.lean`).
From `TranscendentalSyntaxMathlib/ContractionSystems/`: `GroupoidOver.FamPos`
(`PlacedFamilies.lean`); and the field `Programme.toGroupoidOver` (`WeightedStaging.lean`). From
`TranscendentalSyntaxMathlib/Algebra/`: `orbitPolynomial`, `orbitsEquivOfEquivariant`,
`card_orbits_maps_prod`, `card_orbits_maps_prod_eq_pow_iff` and
`card_orbits_maps_prod_eq_card_iff` (`BurnsideCounts.lean`); `autMulAction`
(`CategoriesOfElements.lean`); `IndexedFamily.MarkedPairs.pairs` (`FamilyComponents.lean`); and
`IndexedFamily` (`IndexedFamilies.lean`). The core declaration used is `Term`. The lists give the
declarations that the code writes; the module's terms also contain others, which are not listed:
instances, fields and constructors that Lean fills in, and declarations in the statements of those
listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open TranscendentalSyntax CategoryTheory MulAction

universe u v u' v'

namespace LabelledProgramme

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  {I : Type u'} [Groupoid.{v'} I] (X : LabelledProgramme k Symbol Pos I) {U : Set (Term Symbol)}

/-! ## The action of `Aut Γ` on the parameters, through `μ` -/

section Parameters

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

/-- **`μ` as a homomorphism** (Proposition 6.8(4)): `α ↦ μ_α`, from the automorphisms of an
accepted interaction `Γ` to the permutations of `Par(Γ)`, a homomorphism since
`μ_{h'h} = μ_{h'} μ_h` (`parameterBijection_comp`). -/
noncomputable def parameterPerm (Γ : X.InteractionGroupoid B R) :
    Aut Γ →* Equiv.Perm (X.parameters Γ.obj Γ.val.1.pairs) :=
  MonoidHom.mk'
    (fun α => X.parameterBijection (X.pairs_eq_image α.asIso.hom) (X.solvable_of_mem Γ))
    fun α β => X.parameterBijection_comp (X.pairs_eq_image β.asIso.hom)
      (X.pairs_eq_image α.asIso.hom) (X.solvable_of_mem Γ)

theorem parameterPerm_apply (Γ : X.InteractionGroupoid B R) (α : Aut Γ)
    (w : X.parameters Γ.obj Γ.val.1.pairs) :
    (X.parameterPerm Γ α w : ℕ) =
      X.parameterRenaming α.asIso.hom.hom Γ.val.1.pairs Γ.val.1.pairs w :=
  rfl

/-- `μ_α` maps the hidden parameters onto the hidden parameters (`hiddenParameters_eq_map`). -/
theorem parameterRenaming_mem_hiddenParameters_iff (Γ : X.InteractionGroupoid B R) (α : Aut Γ)
    (w : ℕ) :
    X.parameterRenaming α.asIso.hom.hom Γ.val.1.pairs Γ.val.1.pairs w ∈
        X.hiddenParameters Γ.obj Γ.val.1.pairs ↔
      w ∈ X.hiddenParameters Γ.obj Γ.val.1.pairs :=
  (Finset.ext_iff.1 (X.hiddenParameters_eq_map (X.pairs_eq_image α.asIso.hom)
    (X.solvable_of_mem Γ)) _).trans (Finset.mem_map' _)

/-- **`μ` on the hidden parameters**: `α ↦ μ_α`, restricted to `Par(Γ) ∖ Par_res(Γ)`, a
homomorphism from `Aut Γ` to the permutations of the hidden parameters. -/
noncomputable def hiddenPerm (Γ : X.InteractionGroupoid B R) :
    Aut Γ →* Equiv.Perm (X.hiddenParameters Γ.obj Γ.val.1.pairs) :=
  MonoidHom.mk'
    (fun α => (X.parameterRenaming α.asIso.hom.hom Γ.val.1.pairs Γ.val.1.pairs).subtypePerm
      (X.parameterRenaming_mem_hiddenParameters_iff Γ α))
    fun α β => Equiv.ext fun w => Subtype.ext
      (X.parameterRenaming_comp (X.pairs_eq_image β.asIso.hom) (X.pairs_eq_image α.asIso.hom)
        (X.solvable_of_mem Γ) (X.mem_hiddenParameters.1 w.2).1)

theorem hiddenPerm_apply (Γ : X.InteractionGroupoid B R) (α : Aut Γ)
    (w : X.hiddenParameters Γ.obj Γ.val.1.pairs) :
    (X.hiddenPerm Γ α w : ℕ) =
      X.parameterRenaming α.asIso.hom.hom Γ.val.1.pairs Γ.val.1.pairs w :=
  rfl

/-- The action of `Aut Γ` on `Par(Γ)` through `μ` (`parameterPerm`), used as a local instance. -/
noncomputable abbrev parametersMulAction (Γ : X.InteractionGroupoid B R) :
    MulAction (Aut Γ) (X.parameters Γ.obj Γ.val.1.pairs) :=
  MulAction.compHom _ (X.parameterPerm Γ)

/-- The action of `Aut Γ` on the hidden parameters through `μ`, used as a local instance. -/
noncomputable abbrev hiddenParametersMulAction (Γ : X.InteractionGroupoid B R) :
    MulAction (Aut Γ) (X.hiddenParameters Γ.obj Γ.val.1.pairs) :=
  MulAction.compHom _ (X.hiddenPerm Γ)

/-- The automorphism group of an accepted interaction is finite when the hom-sets of `X` are. -/
theorem finite_aut [∀ x x' : I, Finite (x ⟶ x')] (Γ : X.InteractionGroupoid B R) :
    Finite (Aut Γ) := by
  have := X.finite_hom_interactionGroupoid B R Γ Γ
  exact Finite.of_injective (fun α : Aut Γ => α.asIso.hom) fun _ _ h => Aut.ext (Iso.ext h)

end Parameters

/-! ## The natural transformation `ε` over a finite universe -/

section Epsilon

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

/-- **`ε` is natural over a finite universe**: `ε_{Γ'}(Sol_U(h)(σ)) = Gr_U(res(h))(ε_Γ(σ))`, the
clause over `Herb` (`residualGroundSubst_map`) read on the ground solutions with values in `U`. -/
theorem residualGroundSubstOfFlat_map (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    {Γ Γ' : X.InteractionGroupoid B R} (h : Γ ⟶ Γ') (σ : (X.groundSolutions U B R).obj Γ) :
    residualGroundSubstOfFlat hX hU Γ'.val.2.1 (admissible_univ Γ') (X.solvable_of_mem Γ')
        ((X.groundSolutions U B R).map h σ) =
      PlacedLabelledList.groundMap U ((X.residualFunctor B R).map h)
        (residualGroundSubstOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ) σ) :=
  funext fun w => Subtype.ext (by
    have e := congrArg Subtype.val (congrFun (X.residualGroundSubst_map h
      ⟨X.inclusionSubsts U hU.subset_groundTerms σ.1, σ.2⟩) w)
    exact e)

variable (B R) in
/-- **The natural transformation `ε : Sol_U ⇒ Gr_U ∘ res`** over a finite universe, with the
components `ε_Γ` (`residualGroundSubstOfFlat`). -/
noncomputable def residualGroundSubstsOfFlat (hX : X.Flat) (hU : X.IsFiniteUniverse U) :
    X.groundSolutions U B R ⟶ (X.interactions B R).groundSubsts U where
  app Γ := ↾(residualGroundSubstOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ))
  naturality _ _ h :=
    ConcreteCategory.hom_ext _ _ fun σ => X.residualGroundSubstOfFlat_map hX hU h σ

attribute [local instance] autMulAction

/-- `ε_Γ` commutes with the actions of `Aut Γ` on `Sol_U(Γ)` and on `Gr_U(res(Γ))`. -/
theorem residualGroundSubstsOfFlat_smul (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) (α : Aut Γ) (σ : (X.groundSolutions U B R).obj Γ) :
    (X.residualGroundSubstsOfFlat B R hX hU).app Γ (α • σ) =
      α • (X.residualGroundSubstsOfFlat B R hX hU).app Γ σ :=
  X.residualGroundSubstOfFlat_map hX hU α.asIso.hom σ

end Epsilon

/-! ## The ground substitutions with a given residual -/

section Variants

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

attribute [local instance] autMulAction

variable (U) in
/-- **`Gr_K(Γ)`** (Proposition 6.12(2)): the ground substitutions `ν'` of `res(Γ)` with values in
`U` for which `res(Γ)[ν']` is a variant of `K`, an isomorphism of labelled lists; a set kept by the
action of `Aut Γ` through `Gr_U(res(h))`, since `res(h)` is a morphism
`res(Γ)[ν'] → res(Γ)[Gr_U(res(h))(ν')]` (`PlacedLabelledList.groundHom`). -/
noncomputable def residualVariants (Γ : X.InteractionGroupoid B R) (K : LabelledLists Symbol Pos) :
    SubMulAction (Aut Γ) (((X.interactions B R).groundSubsts U).obj Γ) where
  carrier := {ν' | IsIsomorphic (C := LabelledLists Symbol Pos)
    ((X.residual Γ.obj Γ.val.1.pairs).groundInstance U ν') K}
  smul_mem' := fun α {ν'} hν' => by
    obtain ⟨e⟩ := hν'
    let f : Quiver.Hom (V := LabelledLists Symbol Pos)
        ((X.residual Γ.obj Γ.val.1.pairs).groundInstance U ν')
        ((X.residual Γ.obj Γ.val.1.pairs).groundInstance U (α • ν')) :=
      PlacedLabelledList.groundHom U ((X.residualFunctor B R).map α.asIso.hom) rfl
    exact ⟨((Groupoid.isoEquivHom (C := LabelledLists Symbol Pos) _ _).symm f).symm ≪≫ e⟩

/-- **The residual of `Γ^σ` is a variant of `res(Γ)[ε_Γ(σ)]`**, over a finite universe: they have
the same positions, values and labels (`groundInteractions_residuals_of_flat`). -/
theorem isIsomorphic_residual_groundInteractions (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) (σ : (X.groundSolutions U B R).obj Γ) :
    IsIsomorphic (C := LabelledLists Symbol Pos) (((X.grounding U).residualFunctor B R).obj
        ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ)))
      ((X.residual Γ.obj Γ.val.1.pairs).groundInstance U
        ((X.residualGroundSubstsOfFlat B R hX hU).app Γ σ)) := by
  let f : Quiver.Hom (V := LabelledLists Symbol Pos) (((X.grounding U).residualFunctor B R).obj
        ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ)))
      ((X.residual Γ.obj Γ.val.1.pairs).groundInstance U
        ((X.residualGroundSubstsOfFlat B R hX hU).app Γ σ)) :=
    ⟨Equiv.refl _, ⟨1, fun r => by
      rw [Equiv.Perm.coe_one, Item.rename_id]
      exact ((groundInteractions_residuals_of_flat hX hU Γ.val.2.1 (admissible_univ Γ)
        (X.solvable_of_mem Γ)).2.1 σ r r.2).symm⟩, fun _ => Item.Renaming.refl _⟩
  exact ⟨(Groupoid.isoEquivHom (C := LabelledLists Symbol Pos) _ _).symm f⟩

variable (U) in
/-- The ground solutions `σ ∈ Sol_U(Γ)` with `ε_Γ(σ) ∈ Gr_K(Γ)`, a set kept by `Aut Γ`. -/
noncomputable def residualVariantSolutions (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) (K : LabelledLists Symbol Pos) :
    SubMulAction (Aut Γ) ((X.groundSolutions U B R).obj Γ) where
  carrier := {σ | (X.residualGroundSubstsOfFlat B R hX hU).app Γ σ ∈ X.residualVariants U Γ K}
  smul_mem' := fun α {σ} hσ => by
    show (X.residualGroundSubstsOfFlat B R hX hU).app Γ (α • σ) ∈ X.residualVariants U Γ K
    rw [residualGroundSubstsOfFlat_smul]
    exact (X.residualVariants U Γ K).smul_mem α hσ

end Variants

/-! ## Ground solutions as pairs -/

section Pairs

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

variable (U) in
/-- A map `ν : Par(Γ) → U` is the pair of its restrictions to the hidden parameters and to
`Par_res(Γ)`. -/
noncomputable def parametersSplitEquiv (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) :
    (X.parameters F N → U) ≃ (X.hiddenParameters F N → U) × ((X.residual F N).valueVars → U) where
  toFun ν := (fun w => ν ⟨w, (X.mem_hiddenParameters.1 w.2).1⟩,
    fun w => ν ⟨w, X.valueVars_residual_subset w.2⟩)
  invFun p w := if h : (w : ℕ) ∈ (X.residual F N).valueVars then p.2 ⟨w, h⟩
    else p.1 ⟨w, X.mem_hiddenParameters.2 ⟨w.2, h⟩⟩
  left_inv ν := funext fun w => by
    by_cases h : (w : ℕ) ∈ (X.residual F N).valueVars
    · exact dite_eq_left h
    · exact dite_eq_right h
  right_inv p := Prod.ext (funext fun w => dite_eq_right (X.mem_hiddenParameters.1 w.2).2)
    (funext fun w => dite_eq_left w.2)

/-- **`Sol_U(Γ)` as pairs** (the proof of Proposition 6.12(2)): `σ = θν ↦ (ν|_Y, ε_Γ(σ))`, with
`Y = Par(Γ) ∖ Par_res(Γ)` the hidden parameters, a bijection onto `U^Y × Gr_U(res(Γ))`. -/
noncomputable def groundSolutionsSplitEquiv (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) :
    (X.groundSolutions U B R).obj Γ ≃
      (X.hiddenParameters Γ.obj Γ.val.1.pairs → U) × ((X.interactions B R).groundSubsts U).obj Γ :=
  (parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ)).symm.trans
    (X.parametersSplitEquiv U Γ.obj Γ.val.1.pairs)

theorem groundSolutionsSplitEquiv_snd (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) (σ : (X.groundSolutions U B R).obj Γ) :
    (X.groundSolutionsSplitEquiv hX hU Γ σ).2 = (X.residualGroundSubstsOfFlat B R hX hU).app Γ σ :=
  rfl

attribute [local instance] autMulAction arrowAction parametersMulAction
  hiddenParametersMulAction

/-- **`σ = θν ↦ ν` carries the action of `α` on `Sol_U(Γ)` to `ν ↦ ν ∘ μ_α⁻¹`** (Proposition
6.8(4) with `U`): `Sol_U(α)(θν) = θ(ν ∘ μ_α⁻¹)` (`groundSolutions_map_parametersEquivOfFlat`). -/
theorem parametersEquivOfFlat_symm_smul (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) (α : Aut Γ) (σ : (X.groundSolutions U B R).obj Γ) :
    (parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ)).symm
        (α • σ) =
      α • (parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ)
        (X.solvable_of_mem Γ)).symm σ := by
  let pe := parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ)
  obtain ⟨ν, hν⟩ := pe.surjective σ
  have e₁ : pe.symm (α • σ) = ν ∘ (X.parameterPerm Γ α).symm := by
    have := congrArg pe.symm (groundSolutions_map_parametersEquivOfFlat hX hU α.asIso.hom ν)
    rw [Equiv.symm_apply_apply, hν] at this
    exact this
  have e₂ : pe.symm σ = ν := by
    rw [← hν, Equiv.symm_apply_apply]
  have hinv : (X.parameterPerm Γ α).symm = X.parameterPerm Γ α⁻¹ := by
    rw [map_inv, Equiv.Perm.inv_def]
  refine e₁.trans ?_
  rw [e₂, hinv]
  rfl

/-- **The bijection carries the action of `h` to `(a, ν') ↦ (a ∘ μ_h⁻¹, Gr_U(res(h))(ν'))`**
(the proof of Proposition 6.12(2)): by `parametersEquivOfFlat_symm_smul` on the first component,
and by the naturality of `ε` on the second. -/
theorem groundSolutionsSplitEquiv_smul (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) (α : Aut Γ) (σ : (X.groundSolutions U B R).obj Γ) :
    X.groundSolutionsSplitEquiv hX hU Γ (α • σ) = α • X.groundSolutionsSplitEquiv hX hU Γ σ := by
  refine Prod.ext ?_ (X.residualGroundSubstsOfFlat_smul hX hU Γ α σ)
  refine (congrArg (fun ν => (X.parametersSplitEquiv U Γ.obj Γ.val.1.pairs ν).1)
    (X.parametersEquivOfFlat_symm_smul hX hU Γ α σ)).trans ?_
  funext w
  exact congrArg ((parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ)
    (X.solvable_of_mem Γ)).symm σ) (Subtype.ext rfl)

variable (U) in
/-- **`Sol_U(Γ)` over `Gr_K(Γ)` as pairs**: the bijection of `groundSolutionsSplitEquiv`, restricted
to the ground solutions `σ` with `ε_Γ(σ) ∈ Gr_K(Γ)`, onto `U^Y × Gr_K(Γ)`. -/
noncomputable def residualVariantSolutionsEquiv (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) (K : LabelledLists Symbol Pos) :
    X.residualVariantSolutions U hX hU Γ K ≃
      (X.hiddenParameters Γ.obj Γ.val.1.pairs → U) × X.residualVariants U Γ K where
  toFun σ := ((X.groundSolutionsSplitEquiv hX hU Γ σ).1,
    ⟨(X.groundSolutionsSplitEquiv hX hU Γ σ).2, σ.2⟩)
  invFun p := ⟨(X.groundSolutionsSplitEquiv hX hU Γ).symm (p.1, p.2.1), by
    show (X.groundSolutionsSplitEquiv hX hU Γ ((X.groundSolutionsSplitEquiv hX hU Γ).symm
      (p.1, p.2.1))).2 ∈ X.residualVariants U Γ K
    rw [Equiv.apply_symm_apply]
    exact p.2.2⟩
  left_inv σ := Subtype.ext ((X.groundSolutionsSplitEquiv hX hU Γ).symm_apply_apply σ.1)
  right_inv p := by
    have h := (X.groundSolutionsSplitEquiv hX hU Γ).apply_symm_apply (p.1, p.2.1)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (Subtype.ext h₂)

theorem residualVariantSolutionsEquiv_smul (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) (K : LabelledLists Symbol Pos) (α : Aut Γ)
    (σ : X.residualVariantSolutions U hX hU Γ K) :
    X.residualVariantSolutionsEquiv U hX hU Γ K (α • σ) =
      α • X.residualVariantSolutionsEquiv U hX hU Γ K σ := by
  have h := X.groundSolutionsSplitEquiv_smul hX hU Γ α σ.1
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ (Subtype.ext h₂)

end Pairs

/-! ## Proposition 6.12(2) -/

section Counts

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

attribute [local instance] autMulAction

variable (U) in
/-- The class of `Γ^σ`, for `σ ∈ Sol_U(Γ)` with `ε_Γ(σ) ∈ Gr_K(Γ)`, a function of the orbit of
`σ`: it lies over the class of `Γ`, and its residual is a variant of `K`. -/
noncomputable def groundClassResidual (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) (K : LabelledLists Symbol Pos) :
    orbitRel.Quotient (Aut Γ) (X.residualVariantSolutions U hX hU Γ K) →
      {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
        ∃ b, Quotient.mk _ b = c ∧
          IsIsomorphic ((X.forgetGround U B R hU.subset_groundTerms).obj b) Γ ∧
          IsIsomorphic (((X.grounding U).residualFunctor B R).obj b) K} :=
  Quotient.lift
    (fun σ => ⟨Quotient.mk _
        ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ.1)), _, rfl,
      (X.isIsomorphic_forgetGround_iff U hU.subset_groundTerms _).2 ⟨σ.1, ⟨Iso.refl _⟩⟩,
      (isIsomorphicSetoid _).iseqv.trans (X.isIsomorphic_residual_groundInteractions hX hU Γ σ.1)
        σ.2⟩)
    fun σ σ' h => Subtype.ext (Quotient.sound ((isIsomorphicSetoid _).iseqv.symm
      ((X.isIsomorphic_groundInteractions_iff U).2 (by
        obtain ⟨g, hg⟩ := orbitRel_apply.1 h
        exact ⟨g, congrArg Subtype.val hg⟩))))

variable (U) in
/-- **The classes over the class of `Γ` with residuals variants of `K` are the orbits of `Aut Γ`
on the ground solutions `σ` with `ε_Γ(σ) ∈ Gr_K(Γ)`** (the proof of Proposition 6.12(2)): the orbit
of `σ` goes to the class of `Γ^σ` (Theorem 6.7(2) with `U`, `groundClassesEquiv`), whose residual
is a variant of `res(Γ)[ε_Γ(σ)]` (`isIsomorphic_residual_groundInteractions`). -/
noncomputable def groundClassesResidualEquiv (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) (K : LabelledLists Symbol Pos) :
    orbitRel.Quotient (Aut Γ) (X.residualVariantSolutions U hX hU Γ K) ≃
      {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
        ∃ b, Quotient.mk _ b = c ∧
          IsIsomorphic ((X.forgetGround U B R hU.subset_groundTerms).obj b) Γ ∧
          IsIsomorphic (((X.grounding U).residualFunctor B R).obj b) K} :=
  Equiv.ofBijective (X.groundClassResidual U hX hU Γ K)
    ⟨fun q q' h => Quotient.inductionOn₂ q q' (fun σ σ' h => Quotient.sound (by
        obtain ⟨g, hg⟩ := (X.isIsomorphic_groundInteractions_iff U).1
          (Quotient.exact (congrArg Subtype.val h).symm)
        exact orbitRel_apply.2 ⟨g, Subtype.ext hg⟩)) h,
      fun ⟨_, b, hb, hΓ, hK⟩ => by
        obtain ⟨σ, ⟨e⟩⟩ := (X.isIsomorphic_forgetGround_iff U hU.subset_groundTerms b).1 hΓ
        obtain ⟨e₁⟩ := X.isIsomorphic_residual_groundInteractions hX hU Γ σ
        obtain ⟨e₂⟩ := hK
        refine ⟨Quotient.mk _ ⟨σ, ⟨e₁.symm ≪≫
          (((X.grounding U).residualFunctor B R).mapIso e).symm ≪≫ e₂⟩⟩, Subtype.ext ?_⟩
        exact hb ▸ Quotient.sound ((isIsomorphicSetoid _).iseqv.symm ⟨e⟩)⟩

attribute [local instance] arrowAction hiddenParametersMulAction

/-- **Proposition 6.12(2), the count**: for a flat programme `X` with finite hom-sets, a finite
universe `U`, an accepted interaction `Γ` and a labelled list `K`, the classes of
`Int_{B,R}(X^{gr,U})` over the class of `Γ` with residuals variants of `K` number
`N_K(Γ) = ∑_{[ν']} Pol_{Stab(ν'), Y}(q)`, the sum over the orbits of `Aut Γ` on `Gr_K(Γ)`, with
`Y = Par(Γ) ∖ Par_res(Γ)` the hidden parameters, on which `Stab(ν')` acts through `μ`
(`hiddenPerm`), and `q = |U|`: Burnside's lemma on `U^Y × Gr_K(Γ)` (`card_orbits_maps_prod`). -/
theorem card_groundClasses_residual [∀ x x' : I, Finite (x ⟶ x')] (hX : X.Flat)
    (hU : X.IsFiniteUniverse U) (Γ : X.InteractionGroupoid B R) (K : LabelledLists Symbol Pos) :
    (Nat.card {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
        ∃ b, Quotient.mk _ b = c ∧
          IsIsomorphic ((X.forgetGround U B R hU.subset_groundTerms).obj b) Γ ∧
          IsIsomorphic (((X.grounding U).residualFunctor B R).obj b) K} : ℚ) =
      ∑ᶠ ω : orbitRel.Quotient (Aut Γ) (X.residualVariants U Γ K),
        (orbitPolynomial (stabilizer (Aut Γ) ω.out)
          (X.hiddenParameters Γ.obj Γ.val.1.pairs)).eval (Nat.card U : ℚ) := by
  have := X.finite_aut Γ
  have := hU.finite.to_subtype
  have : Finite (((X.interactions B R).groundSubsts U).obj Γ) :=
    (inferInstance : Finite ((X.residual Γ.obj Γ.val.1.pairs).valueVars → U))
  rw [← Nat.card_congr (X.groundClassesResidualEquiv U hX hU Γ K),
    Nat.card_congr (orbitsEquivOfEquivariant (X.residualVariantSolutionsEquiv U hX hU Γ K)
      (X.residualVariantSolutionsEquiv_smul hX hU Γ K))]
  exact card_orbits_maps_prod U

/-- **Proposition 6.12(2), for `q ≥ 2`, its first case**: `N_K(Γ)` is `q^{hid(Γ)}` times the number
of orbits of `Aut Γ` on `Gr_K(Γ)` exactly when the stabiliser of every `ν' ∈ Gr_K(Γ)` fixes every
hidden parameter (`card_orbits_maps_prod_eq_pow_iff`). -/
theorem card_groundClasses_residual_eq_pow_iff [∀ x x' : I, Finite (x ⟶ x')] (hX : X.Flat)
    (hU : X.IsFiniteUniverse U) (Γ : X.InteractionGroupoid B R) (K : LabelledLists Symbol Pos)
    (hq : 2 ≤ Nat.card U) :
    (Nat.card {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
        ∃ b, Quotient.mk _ b = c ∧
          IsIsomorphic ((X.forgetGround U B R hU.subset_groundTerms).obj b) Γ ∧
          IsIsomorphic (((X.grounding U).residualFunctor B R).obj b) K} : ℚ) =
        Nat.card (orbitRel.Quotient (Aut Γ) (X.residualVariants U Γ K)) *
          (Nat.card U : ℚ) ^ (X.hiddenParameters Γ.obj Γ.val.1.pairs).card ↔
      ∀ ν' : X.residualVariants U Γ K, ∀ g ∈ stabilizer (Aut Γ) ν',
        ∀ y : X.hiddenParameters Γ.obj Γ.val.1.pairs, X.hiddenPerm Γ g y = y := by
  have := X.finite_aut Γ
  have := hU.finite.to_subtype
  have : Finite (((X.interactions B R).groundSubsts U).obj Γ) :=
    (inferInstance : Finite ((X.residual Γ.obj Γ.val.1.pairs).valueVars → U))
  rw [← Nat.card_congr (X.groundClassesResidualEquiv U hX hU Γ K),
    Nat.card_congr (orbitsEquivOfEquivariant (X.residualVariantSolutionsEquiv U hX hU Γ K)
      (X.residualVariantSolutionsEquiv_smul hX hU Γ K)), ← Nat.card_eq_finsetCard]
  exact card_orbits_maps_prod_eq_pow_iff U hq

/-- **Proposition 6.12(2), for `q ≥ 2`, its second case**: `N_K(Γ)` is the number of orbits of
`Aut Γ` on `Gr_K(Γ)` exactly when `Γ` has no hidden parameter or `Gr_K(Γ)` is empty
(`card_orbits_maps_prod_eq_card_iff`). -/
theorem card_groundClasses_residual_eq_card_iff [∀ x x' : I, Finite (x ⟶ x')] (hX : X.Flat)
    (hU : X.IsFiniteUniverse U) (Γ : X.InteractionGroupoid B R) (K : LabelledLists Symbol Pos)
    (hq : 2 ≤ Nat.card U) :
    (Nat.card {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
        ∃ b, Quotient.mk _ b = c ∧
          IsIsomorphic ((X.forgetGround U B R hU.subset_groundTerms).obj b) Γ ∧
          IsIsomorphic (((X.grounding U).residualFunctor B R).obj b) K} : ℚ) =
        Nat.card (orbitRel.Quotient (Aut Γ) (X.residualVariants U Γ K)) ↔
      (X.hiddenParameters Γ.obj Γ.val.1.pairs).card = 0 ∨ IsEmpty (X.residualVariants U Γ K) := by
  have := X.finite_aut Γ
  have := hU.finite.to_subtype
  have : Finite (((X.interactions B R).groundSubsts U).obj Γ) :=
    (inferInstance : Finite ((X.residual Γ.obj Γ.val.1.pairs).valueVars → U))
  rw [← Nat.card_congr (X.groundClassesResidualEquiv U hX hU Γ K),
    Nat.card_congr (orbitsEquivOfEquivariant (X.residualVariantSolutionsEquiv U hX hU Γ K)
      (X.residualVariantSolutionsEquiv_smul hX hU Γ K)), Finset.card_eq_zero,
    ← Finset.isEmpty_coe_sort]
  exact card_orbits_maps_prod_eq_card_iff U hq

end Counts

end LabelledProgramme

end Contraction
