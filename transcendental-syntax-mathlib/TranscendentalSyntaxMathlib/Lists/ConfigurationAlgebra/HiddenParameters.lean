import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Grounding

/-!
# Hidden parameters

Paper II (Algebra) at main 53df42cb, Section 6.2, *Grounding*: the parameters and the hidden
parameters of an interaction, defined before Theorem 6.7; Proposition 6.8 (ALG-079), *Hidden
parameters*, its items (1) and (2) and the first half of (3); and Theorem 6.7 (ALG-078),
*Grounding*, its items (3) and (4), the last sentence of (4) in a stronger form, for the paper's
programmes (`LabelledProgramme`, `LabelledProgrammes.lean`), the groupoids `Int_{B,R}(X)` of
`ProgrammeExecutions.lean` and the grounding of `Grounding.lean`. The sentence of Theorem 6.7 on
ground labels, the second half of Proposition 6.8(3) and its items (4) and (5) are not proved
here.

**How `θ` is read.** The paper reads `res(Γ)`, `Par(Γ)` and `Par_res(Γ)` with a chosen principal
unifier `θ` of `E(Γ)`. Lean builds `res(Γ)` with the principal unifier that it chooses
(`LabelledProgramme.unifier`, `ProgrammeInteractions.lean`), and this module reads `θ` as that
unifier throughout, as the paper reads it with a chosen one. The hidden parameters are the
elements of `Par(Γ) \ Par_res(Γ)` for that unifier (`hiddenParameters`), and their number does
not depend on the choice: for every principal unifier `θ'`, the variables of the values `e_o[θ']`
that occur in no value at an unlinked occurrence are as many (`card_hiddenParameters_of_principal`,
the first half of Proposition 6.8(3)).

**Hypotheses.** Weights lie in any field, as in `Grounding.lean`. Positions are drawn from an
infinite type `Pos`, which every statement that reads `res(Γ)` assumes, as in
`ProgrammeInteractions.lean`; Proposition 6.8(1) does not need it. Ground solutions take their
values in `Herb` (`groundTerms`). Paper II fixes a designated symbol `nil` (Section 2) and states
that `Herb` is infinite (Section 6.2). Lean's `Symbol` is any type, so the statements that need a
ground term assume a symbol (`Nonempty Symbol`), which makes `Herb` infinite
(`groundTerms_infinite`): that `ε_Γ` is onto (Proposition 6.8(2)), that every ground instance of
`res(Γ)` is a residual `res(Γ^σ)` (the word "exactly" of Theorem 6.7(3)), that `∫ε` is an
equivalence only when no interaction has a hidden parameter, and the last sentence of
Theorem 6.7(4). That last sentence also asks, as the paper does, that `X` be finite in each degree
and that some interaction have a hidden parameter, and that `X` have finite hom-sets, as the
paper's programmes have by definition. The statements on one interaction hold for every family
with links `(F, N)` such that `X.Solvable F N`, as every object of
`Int_{B,R}(X)` is.

**Equality kinds.** `res(Γ^σ)` has the positions and the labels of `res(Γ)` by definition
(`residual_groundFamily_positions`, `residual_groundFamily_label`), and Theorem 6.7(3) compares
the values at those positions: a placed list also carries items off its positions, where the two
lists may differ, so `res(Γ^σ) = res(Γ)[κ]` and `res(Γ^σ) = res(Γ)[ε_Γ(σ)]` are read position by
position. For the same reason, `∫ε` lies over `Rcat` up to `residualTransportIso`: a natural
isomorphism `res ∘ ∫ε ≅ res`, whose components are the transports `res(Γ)[ε_Γ(σ)] → res(Γ^σ)`,
the identities of the positions with the identity renaming, and not an equality of functors.
Weights and degrees are kept by definition. "Then an isomorphism" is an isomorphism of
categories, Mathlib's `Functor.IsIso` and `IsoCat`. The fibres of `∫ε` are Mathlib's
`Functor.Fiber`, and `Herb^{hid(Γ)}` is read as the maps `Fin hid(Γ) → Herb`, through an
enumeration of the hidden parameters (`Finset.equivFin`). In the last sentence of Theorem 6.7(4),
a list represents the configuration of `res(Γ)[ν']` when it is isomorphic to `res(Γ)[ν']` in
`Rcat`, whose isomorphisms are the variants, and the classes are those of `IsoClasses`.

**Departures in proof and in form.**
* The naturality of `ε` (`residualGroundSubst_map`): the paper's proof goes through `μ_h` and
  Proposition 6.8(4); this one compares the two ground substitutions of `res(Γ')` through their
  instances. Both give, at the position of `h(o)`, the ground value of `σ` at `o`
  (`groundValue_posMap`), and a ground substitution is determined by its instance
  (`PlacedLabelledList.eq_of_groundInstance_item_eq`). `μ_h` and Proposition 6.8(4) are not used.
* A ground solution is kept by its components, as in `Grounding.lean`: `θν` is the family
  `(θν)_v(y) := y_v[θ][ν]` (`solutionOfParameters`), with `ν : Par(Γ) → Herb` read as the
  substitution that fixes every other variable (`substOn`).
* Theorem 6.7(3) gives `σ = θκ` on all the variables, so on `Var_Γ`.
* Lean builds no residual with another principal unifier `θ'`, so `Par(Γ)` and `Par_res(Γ)` read
  with `θ'` are the variables of the values `e_o[θ']` at all the occurrences and at the unlinked
  ones (`parametersOf`, `residualParametersOf`); for Lean's `θ` the latter are the variables of
  the values of `res(Γ)` (`valueVars_residual`).
* The paper's discrete fibrations of groupoids are read as `IsDiscreteOpfibration`
  (`Algebra/CategoriesOfElements.lean`): exactly one lift of each morphism out of `p(a)`, read with
  Mathlib's `Functor.IsHomLift`, as in the paper's definition. On arbitrary categories that is a
  discrete opfibration; on groupoids it agrees with the lifts into `p(a)`, and it is Mathlib's
  covering, `Prefunctor.IsCovering` (`isDiscreteOpfibration_iff_isCovering`).
* `∫ε` is one as the composite of the isomorphism of Theorem 6.7(1) with the functor that `ε`
  induces on the groupoids of elements (`isDiscreteOpfibration_mapElements`), and its fibres come
  from those of that functor (`fibreMapElementsEquiv`, `fibreCompEquiv`); the paper's proof goes
  through Proposition 6.8(5) and `μ_h`, which are not used.
* The last sentence of Theorem 6.7(4) is proved in a stronger form. The paper excludes an
  equivalence over `Rcat` that keeps degrees; `not_full_of_hiddenParameter` excludes every full
  functor from `Int_{B,R}(X^gr)` to `Int_{B,R}(X)^gr` that keeps degrees with an isomorphism of
  lists in `Rcat` at each object, natural or not, and `groundings_not_equivalent` adds the
  equivalences in either direction. Between groupoids a full functor reflects isomorphism, so it
  is injective on classes; no bijection of classes is needed.
* In its proof, the classes of `Int_{B,R}(X)^gr` over a class `Γ_1` are covered by the objects
  `(Γ_1, ν_1)` with `ν_1 ∈ S_1` (`exists_isIsomorphic_elementsMk`), and `S_1` is finite
  (`PlacedLabelledList.finite_groundInstance_hom`); the orbits of `Aut Γ_1` on `S_1` are not used.
  On the side of `Int_{B,R}(X^gr)`, Proposition 6.8(5) is replaced by the fibre of `∫ε` over
  `(Γ, ν')`, infinite by Proposition 6.8(2), and by the orbits of the finite group `Aut Γ` on the
  ground solutions (`isIsomorphic_elementsMk_iff`), which meet each class in finitely many objects
  of the fibre.

* `Term.eqOn_vars_of_subst_eq`, `Item.eqOn_vars_of_subst_eq`, `Term.vars_eq_nil_of_subst`,
  `Term.subst_vars_eq_nil`, `Term.mem_vars_rename` and `Item.mem_vars_subst_of_rename`:
  substitutions that agree on an expression, ground instances, and the variables of an instance
  under a renaming.
* `symbolTower`, `symbolTower_injective`, `symbolTower_mem` and `groundTerms_infinite`, with the
  instances `Infinite (groundTerms Symbol)` and `Nonempty (groundTerms Symbol)`: with a symbol,
  `Herb` is infinite.
* `PlacedLabelledList.eq_of_groundInstance_item_eq`, `vars_groundInstance_item` and
  `finite_groundInstance_hom`: a ground substitution of a labelled list is determined by its
  instance, whose values are ground, and only finitely many give an instance isomorphic to a given
  list.
* `occurrenceVars`, `parametersOf`, `residualParametersOf`, `parameters`, `valueVars_residual` and
  `hiddenParameters`, with `mem_parametersOf`, `mem_residualParametersOf`, `mem_parameters` and
  `mem_hiddenParameters`: `Var_Γ`, `Par(Γ)`, `Par_res(Γ)` and the hidden parameters.
* `valueVars_residual_subset`: **Proposition 6.8(2), its first clause**, `Par_res(Γ) ⊆ Par(Γ)`.
* `card_hiddenParameters_of_principal`: **Proposition 6.8(3), its first half**.
* `parametersSubst`, `solutionOfParameters`, `exists_solutionSubst_eq_subst`,
  `parametersOfSolution`, `parametersEquiv` and `parametersEquiv_apply_val`:
  **Proposition 6.8(1)**, the bijection `ν ↦ θν` onto the ground solutions.
* `residualGroundSubst`, `residualGroundSubst_parametersEquiv`, `residualGroundSubst_item`,
  `residualGroundSubst_surjective`, `extensionsEquiv` and `residualGroundSubstFibreEquiv`: the map
  `ε_Γ : θν ↦ ν|Par_res(Γ)`, **Proposition 6.8(2)**: onto, with fibres in bijection with
  `Herb^{hid(Γ)}`.
* `groundResidual_item`, `groundResidual_item_eq_subst`, `groundResidual_item_eq_groundInstance`,
  `exists_groundResidual` and `groundInteractions_residuals`: **Theorem 6.7(3)**.
* `bijective_residualGroundSubst`: with no hidden parameter, `ε_Γ` is a bijection.
* `residualGroundSubst_map` and `residualGroundSubsts`: the natural transformation
  `ε : Sol ⇒ Gr ∘ res`.
* `residualGrounding`, `weight_residualGrounding`, `degree_residualGrounding`,
  `residualTransport`, `residualTransportIso`, `groundInteractionsIsoCat`,
  `isDiscreteOpfibration_residualGrounding` and `residualGroundingFibreEquiv`: the functor `∫ε`, a
  discrete fibration of the paper (`IsDiscreteOpfibration`) over `Rcat` up to the transports that
  keeps weights and degrees, with fibres in bijection with `Herb^{hid(Γ)}`.
* `isIso_residualGroundSubsts`, `residualGroundingIsoCat`, `residualGroundingIsoCat_functor`,
  `residualGrounding_isIso` and `residualGrounding_isEquivalence_iff`: `∫ε` is an equivalence
  exactly when no interaction has a hidden parameter, and then an isomorphism of categories.
* `residualGrounding_discreteOpfibration`: **Theorem 6.7(4), without its last sentence**.
* `finite_classes_groundingInteractions`, `infinite_classes_groundInteractions`,
  `not_full_of_hiddenParameter` and `groundings_not_equivalent`: **the last sentence of
  Theorem 6.7(4)**, in a stronger form.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`Item.mem_vars_rename` and `Item.rename_id` (`Configuration.lean`); `Item.rename_of_vars_eq_nil`
and `Item.subst_of_vars_eq_nil` (`GroundConfigurations.lean`); `groundTerms`, `substOn`,
`substOn_of_mem`, `PlacedLabelledList.valueVars`, `mem_valueVars`, `mem_valueVars_of_mem`,
`substOf`, `substOf_of_mem`, `groundInstance`, `groundMap` and `item_groundInstance_toEquiv`, and
`LabelledProgramme.grounding`, `groundSubsts`, `solutionSubst`, `solutionSubst_pair`,
`groundValue`, `groundValue_posMap`, `groundValue_vars`, `value_subst_solutionSubst`,
`IsGroundSolution`, `isGroundSolution_iff`, `groundSolutions`, `groundFamily`,
`groundInteractions` and `groundInteractionsInverse` (`Grounding.lean`);
`PlacedLabelledList.Hom`, `Hom.mk`, `Hom.toEquiv`, `Hom.exists_rename` and `Hom.ext`
(`LabelledLists.lean`); `LabelledProgramme` with `toGroupoidOver` and `toProgramme`, and
`LabelledProgramme.FiniteInEachDegree` (`LabelledProgrammes.lean`);
`Item.arg_subst` (`Matching.lean`); `PlacedList.positions` and `PlacedList.item`
(`PlacedConfiguration.lean`); `PlacedList.principal_unifier` and `PlacedList.solves_equations_iff`
(`PlacedContraction.lean`); `Label`, `PlacedLabelledList` with `values` and `label`, and
`Item.Renaming.refl` (`PlacedLabelledConfiguration.lean`); `LabelledProgramme.InteractionGroupoid`,
`interactions`, `residualFunctor`, `residualFunctor_map_apply`, `solvable_of_mem`,
`finite_hom_interactionGroupoid` and `finiteInEachDegree_interactions`
(`ProgrammeExecutions.lean`); `IndexedFamily.instanceCode`, `LabelledProgramme.list`, `value`,
`equations`, `Solvable`, `unifier`, `place`, `place_injective`, `residual`, `residual_item` and
`mem_residual_positions` (`ProgrammeInteractions.lean`); and `exists_perm_of_principal`
(`Unifier.lean`). From `TranscendentalSyntaxMathlib/ContractionSystems/`: `pairSupport`
(`ContractionSystem.lean`); `GroupoidOver.FamPos` and `posMap` (`PlacedFamilies.lean`); and the
field `Programme.toGroupoidOver` (`WeightedStaging.lean`). From
`TranscendentalSyntaxMathlib/Algebra/`: `IsDiscreteOpfibration`, `IsDiscreteOpfibration.comp`,
`isDiscreteOpfibration_isoCat`, `isDiscreteOpfibration_mapElements`, `fibreCompEquiv`,
`fibreMapElementsEquiv`, `autMulAction`, `isIsomorphic_elementsMk_iff` and
`exists_isIsomorphic_elementsMk` (`CategoriesOfElements.lean`); `IndexedFamily.MarkedPairs.pairs`
(`FamilyComponents.lean`); `IsoClasses`, `isoClass`, `isoClass_eq_iff` and `nonempty_hom_out`
(`GroupoidSeries.lean`); `GroupoidOver.proj`, `weight`, `degree` and `degree_eq_of_hom`
(`GroupoidsOver.lean`); and `IndexedFamily` with `Index` and `member` (`IndexedFamilies.lean`).
The core declarations used are `FiniteUnification.Principal`, `Item`, `Item.literal`,
`Item.literal.inj`, `Item.mem_vars_subst`, `Item.rename`, `Item.subst`, `Item.subst_comp`,
`Item.subst_congr`, `Item.term`, `Item.term.inj`, `Item.vars`, `Literal.arg`, `Literal.subst`,
`Term`, `Term.mem_vars_subst`, `Term.pair`, `Term.pair.inj`, `Term.pair.injEq`, `Term.rename`,
`Term.subst`, `Term.subst_congr`, `Term.symbol`, `Term.var` and `Term.vars`. The lists give the
declarations that the code writes; the module's terms also contain others, which are not listed:
instances, fields and constructors that Lean fills in, and declarations in the statements of those
listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open TranscendentalSyntax CategoryTheory FiniteUnification

universe u v u' v'

/-! ## Substitutions that agree on an expression -/

section Substitutions

variable {Symbol : Type u}

/-- Two substitutions that agree on a term agree on its variables. -/
theorem Term.eqOn_vars_of_subst_eq {κ κ' : ℕ → Term Symbol} :
    ∀ {t : Term Symbol}, t.subst κ = t.subst κ' → ∀ w ∈ t.vars, κ w = κ' w
  | .var x, h, w, hw => by
    simp only [Term.vars, List.mem_singleton] at hw
    subst hw
    exact h
  | .symbol _, _, w, hw => by simp [Term.vars] at hw
  | .pair a b, h, w, hw => by
    have h' : Term.pair (a.subst κ) (b.subst κ) = Term.pair (a.subst κ') (b.subst κ') := h
    simp only [Term.vars, List.mem_append] at hw
    rcases hw with hw | hw
    · exact Term.eqOn_vars_of_subst_eq (Term.pair.inj h').1 w hw
    · exact Term.eqOn_vars_of_subst_eq (Term.pair.inj h').2 w hw

/-- Two substitutions that agree on an expression agree on its variables. -/
theorem Item.eqOn_vars_of_subst_eq {κ κ' : ℕ → Term Symbol} {e : Item Symbol}
    (h : e.subst κ = e.subst κ') : ∀ w ∈ e.vars, κ w = κ' w := by
  cases e with
  | term t =>
    have h' : Item.term (t.subst κ) = Item.term (t.subst κ') := h
    exact Term.eqOn_vars_of_subst_eq (Item.term.inj h')
  | literal a =>
    have h' : Item.literal (a.subst κ) = Item.literal (a.subst κ') := h
    exact Term.eqOn_vars_of_subst_eq (congrArg Literal.arg (Item.literal.inj h'))

/-- A substitution that makes a term ground makes each of its variables ground. -/
theorem Term.vars_eq_nil_of_subst {κ : ℕ → Term Symbol} {t : Term Symbol}
    (h : (t.subst κ).vars = []) {w : ℕ} (hw : w ∈ t.vars) : (κ w).vars = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun y hy => by
    have hy' : y ∈ (t.subst κ).vars := Term.mem_vars_subst.2 ⟨w, hw, hy⟩
    rw [h] at hy'
    exact List.not_mem_nil hy'

/-- A substitution that sends each variable of a term to a ground term makes it ground. -/
theorem Term.subst_vars_eq_nil {κ : ℕ → Term Symbol} {t : Term Symbol}
    (h : ∀ w ∈ t.vars, (κ w).vars = []) : (t.subst κ).vars = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun y hy => by
    obtain ⟨w, hw, hyw⟩ := Term.mem_vars_subst.1 hy
    rw [h w hw] at hyw
    exact List.not_mem_nil hyw

/-- The variables of a renamed term are the images of its variables. The core's
`TranscendentalSyntax.Term.mem_vars_rename` states the same with `y = f x`, in
`Staging/Locations.lean`, outside the imports that `Lists/ConfigurationAlgebra` may reach. -/
theorem Term.mem_vars_rename {f : ℕ → ℕ} {t : Term Symbol} {y : ℕ} :
    y ∈ (t.rename f).vars ↔ ∃ x ∈ t.vars, f x = y := by
  simp only [TranscendentalSyntax.Term.rename, Term.mem_vars_subst, Term.vars,
    List.mem_singleton]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩

/-- When `θ'` is `θ` followed by a renaming `σ` on the variables of an expression `e`, the
variables of `e[θ']` are the images under `σ` of those of `e[θ]`. -/
theorem Item.mem_vars_subst_of_rename {θ θ' : ℕ → Term Symbol} {σ : ℕ → ℕ} {e : Item Symbol}
    (h : ∀ x ∈ e.vars, θ' x = (θ x).rename σ) {y : ℕ} :
    y ∈ (e.subst θ').vars ↔ ∃ z ∈ (e.subst θ).vars, σ z = y := by
  simp only [Item.mem_vars_subst]
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [h x hx, Term.mem_vars_rename] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, ⟨x, hx, hz⟩, rfl⟩
  · rintro ⟨z, ⟨x, hx, hz⟩, rfl⟩
    exact ⟨x, hx, by rw [h x hx, Term.mem_vars_rename]; exact ⟨z, hz, rfl⟩⟩

end Substitutions

/-! ## The ground terms -/

section GroundTerms

variable {Symbol : Type u}

/-- The ground terms `c`, `(c, c)`, `(c, (c, c))`, … of a symbol `c`. -/
def symbolTower (c : Symbol) : ℕ → Term Symbol
  | 0 => .symbol c
  | n + 1 => .pair (.symbol c) (symbolTower c n)

theorem symbolTower_injective (c : Symbol) : Function.Injective (symbolTower c) := by
  intro m n h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => simp [symbolTower] at h
  | succ m ih =>
    cases n with
    | zero => simp [symbolTower] at h
    | succ n =>
      simp only [symbolTower, Term.pair.injEq, true_and] at h
      exact congrArg Nat.succ (ih h)

theorem symbolTower_mem (c : Symbol) (n : ℕ) : symbolTower c n ∈ groundTerms Symbol := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Term.pair (.symbol c) (symbolTower c n)).vars = []
    simp only [Term.vars, List.nil_append]
    exact ih

/-- **`Herb` is infinite** when there is a symbol (Section 6.2, after Definition 6.6: "The set
`Herb` is infinite"; Paper II fixes a set of symbols with a designated symbol `nil`). -/
theorem groundTerms_infinite [Nonempty Symbol] : (groundTerms Symbol).Infinite :=
  Set.infinite_of_injective_forall_mem (symbolTower_injective (Classical.arbitrary Symbol))
    (symbolTower_mem _)

instance [Nonempty Symbol] : Infinite (groundTerms Symbol) :=
  groundTerms_infinite.to_subtype

instance [Nonempty Symbol] : Nonempty (groundTerms Symbol) :=
  ⟨⟨_, symbolTower_mem (Classical.arbitrary Symbol) 0⟩⟩

end GroundTerms

/-! ## Ground substitutions are determined by their instances -/

namespace PlacedLabelledList

variable {Symbol : Type u} {Pos : Type v} {U : Set (Term Symbol)}

/-- A ground substitution of a labelled list is determined by the ground instance that it gives
(the proof of Theorem 6.7(4): "a ground substitution of `res(Γ)` is determined by the instance
that it gives"). -/
theorem eq_of_groundInstance_item_eq {L : PlacedLabelledList Symbol Pos} {ν ν' : L.valueVars → U}
    (h : ∀ p ∈ L.values.positions,
      (L.groundInstance U ν).values.item p = (L.groundInstance U ν').values.item p) :
    ν = ν' := by
  funext w
  obtain ⟨p, hp, hw⟩ := mem_valueVars.1 w.2
  have hw' := Item.eqOn_vars_of_subst_eq (h p hp) w hw
  rw [L.substOf_of_mem U ν w.2, L.substOf_of_mem U ν' w.2] at hw'
  exact Subtype.ext hw'

/-- At each position, the value of a ground instance `L[ν]`, with `ν` in `Herb`, has no
variable. -/
theorem vars_groundInstance_item (L : PlacedLabelledList Symbol Pos)
    (ν : L.valueVars → groundTerms Symbol) {q : Pos} (hq : q ∈ L.values.positions) :
    ((L.groundInstance _ ν).values.item q).vars = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_
  have hy' : y ∈ ((L.values.item q).subst (L.substOf _ ν)).vars := hy
  obtain ⟨z, hz, hyz⟩ := Item.mem_vars_subst.1 hy'
  have hz' : z ∈ L.valueVars := mem_valueVars_of_mem hq hz
  have hg : ((ν ⟨z, hz'⟩ : groundTerms Symbol) : Term Symbol).vars = [] := (ν ⟨z, hz'⟩).2
  rw [L.substOf_of_mem _ ν hz', hg] at hyz
  exact List.not_mem_nil hyz

/-- **Only finitely many ground substitutions `ν` of a labelled list `L` give an instance `L[ν]`
with a morphism to a given list `K`**, an isomorphism of `Rcat` (the proof of Theorem 6.7(4), its
last sentence: the set `S_1` of the `ν_1 ∈ Gr(res(Γ_1))` with `res(Γ_1)[ν_1]` representing `K` is
finite). A morphism `L[ν] → K` is a bijection `e` of the positions under which the value of `K` at
`e(q)` is a renaming of the value of `L[ν]` at `q`; a ground value is its own renaming
(`vars_groundInstance_item`), so `L[ν]` has at each position `q` the value of `K` at `e(q)`, for
one of the finitely many bijections `e`; and a ground substitution is determined by its instance
(`eq_of_groundInstance_item_eq`). -/
theorem finite_groundInstance_hom (L K : PlacedLabelledList Symbol Pos) :
    {ν : L.valueVars → groundTerms Symbol | Nonempty (Hom (L.groundInstance _ ν) K)}.Finite := by
  let Φ : (L.valueVars → groundTerms Symbol) → L.values.positions → Item Symbol :=
    fun ν q => (L.groundInstance _ ν).values.item q
  have hΦ : Function.Injective Φ := fun ν ν' h =>
    eq_of_groundInstance_item_eq fun p hp => congrFun h ⟨p, hp⟩
  refine ((Set.finite_range fun e : L.values.positions ≃ K.values.positions =>
    fun q => K.values.item (e q)).preimage hΦ.injOn).subset ?_
  rintro ν ⟨f⟩
  obtain ⟨ρ, hρ⟩ := f.exists_rename
  exact ⟨f.toEquiv, funext fun q =>
    (hρ q).trans (Item.rename_of_vars_eq_nil (L.vars_groundInstance_item ν q.2) _)⟩

end PlacedLabelledList

namespace LabelledProgramme

variable {Symbol : Type u} {Pos : Type v} {k : Type*} [Field k] [DecidableEq Pos] {I : Type u'}
  [Groupoid.{v'} I] (X : LabelledProgramme k Symbol Pos I)

/-! ## Parameters (Section 6.2, before Theorem 6.7) -/

section Parameters

variable {F : IndexedFamily.{u', 0} I}

/-- **The variables `Var_Γ`** of a family: the variables `y_v` of its values. -/
noncomputable def occurrenceVars (F : IndexedFamily.{u', 0} I) : Finset ℕ :=
  Finset.univ.biUnion fun o => (X.value F o).vars.toFinset

/-- The variables of the values `e_o[θ]` under a substitution `θ`, over all occurrences `o`. -/
noncomputable def parametersOf (θ : ℕ → Term Symbol) (F : IndexedFamily.{u', 0} I) :
    Finset ℕ :=
  Finset.univ.biUnion fun o => ((X.value F o).subst θ).vars.toFinset

/-- The variables of the values `e_o[θ]` under a substitution `θ`, over the occurrences `o` that
no link of `N` holds. -/
noncomputable def residualParametersOf (θ : ℕ → Term Symbol) (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) : Finset ℕ :=
  (Finset.univ.filter fun o => o ∉ pairSupport N).biUnion fun o =>
    ((X.value F o).subst θ).vars.toFinset

theorem mem_parametersOf {θ : ℕ → Term Symbol} {w : ℕ} :
    w ∈ X.parametersOf θ F ↔ ∃ o, w ∈ ((X.value F o).subst θ).vars := by
  simp only [parametersOf, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]

theorem mem_residualParametersOf {θ : ℕ → Term Symbol}
    {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))} {w : ℕ} :
    w ∈ X.residualParametersOf θ F N ↔
      ∃ o, o ∉ pairSupport N ∧ w ∈ ((X.value F o).subst θ).vars := by
  simp only [residualParametersOf, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, List.mem_toFinset]

/-- **The parameters** `Par(Γ)` of an interaction (Section 6.2): the variables of the terms
`y[θ]`, `y ∈ Var_Γ` (`mem_parameters`), for the principal unifier `θ` with which Lean reads
`res(Γ)` (`LabelledProgramme.unifier`); they are the variables of the values `e_o[θ]`. -/
noncomputable def parameters (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) : Finset ℕ :=
  X.parametersOf (X.unifier F N) F

theorem mem_parameters {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))} {w : ℕ} :
    w ∈ X.parameters F N ↔ ∃ y ∈ X.occurrenceVars F, w ∈ (X.unifier F N y).vars := by
  simp only [parameters, mem_parametersOf, occurrenceVars, Finset.mem_biUnion, Finset.mem_univ,
    true_and, List.mem_toFinset, Item.mem_vars_subst]
  constructor
  · rintro ⟨o, y, hy, hw⟩
    exact ⟨y, ⟨o, hy⟩, hw⟩
  · rintro ⟨y, ⟨o, hy⟩, hw⟩
    exact ⟨o, y, hy, hw⟩

variable [Infinite Pos]

/-- The variables of the values of `res(Γ)`, `Par_res(Γ)`, are those of the values `e_o[θ]` at the
unlinked occurrences. -/
theorem valueVars_residual {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))} :
    (X.residual F N).valueVars = X.residualParametersOf (X.unifier F N) F N := by
  ext w
  rw [PlacedLabelledList.mem_valueVars, mem_residualParametersOf]
  constructor
  · rintro ⟨q, hq, hw⟩
    obtain ⟨o, ho, rfl⟩ := mem_residual_positions.1 hq
    rw [residual_item] at hw
    exact ⟨o, ho, hw⟩
  · rintro ⟨o, ho, hw⟩
    exact ⟨X.place F o, mem_residual_positions.2 ⟨o, ho, rfl⟩, by rw [residual_item]; exact hw⟩

/-- **The hidden parameters** of an interaction (Section 6.2): the parameters that are not
variables of the values of `res(Γ)`, `Par(Γ) \ Par_res(Γ)`; `hid(Γ)` is their number. -/
noncomputable def hiddenParameters (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) : Finset ℕ :=
  X.parameters F N \ (X.residual F N).valueVars

theorem mem_hiddenParameters {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))} {w : ℕ} :
    w ∈ X.hiddenParameters F N ↔ w ∈ X.parameters F N ∧ w ∉ (X.residual F N).valueVars :=
  Finset.mem_sdiff

/-- **Proposition 6.8(2), its first clause**: `Par_res(Γ) ⊆ Par(Γ)`. -/
theorem valueVars_residual_subset {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))} :
    (X.residual F N).valueVars ⊆ X.parameters F N := by
  intro w hw
  rw [valueVars_residual, mem_residualParametersOf] at hw
  obtain ⟨o, -, hw⟩ := hw
  exact X.mem_parametersOf.2 ⟨o, hw⟩

/-- **Proposition 6.8(3), its first half**: the number of hidden parameters does not depend on the
principal unifier. For every principal unifier `θ'` of `E(Γ)`, the variables of the values
`e_o[θ']` at all occurrences, less those at the unlinked occurrences, are as many as the hidden
parameters read with Lean's `θ`: by Paper I's Lemma "Principal unifiers"
(`exists_perm_of_principal`), `θ'` is `θ` followed by a permutation on `Var_Γ`, which carries the
one set onto the other. -/
theorem card_hiddenParameters_of_principal
    {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))} (hN : X.Solvable F N)
    {θ' : ℕ → Term Symbol} (hθ' : Principal (X.equations F N) θ') :
    (X.parametersOf θ' F \ X.residualParametersOf θ' F N).card =
      (X.hiddenParameters F N).card := by
  obtain ⟨σ, hσ⟩ :=
    exists_perm_of_principal (PlacedList.principal_unifier hN) hθ' (X.occurrenceVars F)
  have hv : ∀ o, ∀ x ∈ (X.value F o).vars, θ' x = (X.unifier F N x).rename σ := fun o x hx =>
    hσ x (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, List.mem_toFinset.2 hx⟩)
  have hP : X.parametersOf θ' F = (X.parameters F N).map σ.toEmbedding := by
    ext y
    simp only [Finset.mem_map, parameters, mem_parametersOf, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨o, hy⟩
      obtain ⟨z, hz, rfl⟩ := (Item.mem_vars_subst_of_rename (hv o)).1 hy
      exact ⟨z, ⟨o, hz⟩, rfl⟩
    · rintro ⟨z, ⟨o, hz⟩, rfl⟩
      exact ⟨o, (Item.mem_vars_subst_of_rename (hv o)).2 ⟨z, hz, rfl⟩⟩
  have hR : X.residualParametersOf θ' F N = (X.residual F N).valueVars.map σ.toEmbedding := by
    ext y
    simp only [Finset.mem_map, valueVars_residual, mem_residualParametersOf,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨o, ho, hy⟩
      obtain ⟨z, hz, rfl⟩ := (Item.mem_vars_subst_of_rename (hv o)).1 hy
      exact ⟨z, ⟨o, ho, hz⟩, rfl⟩
    · rintro ⟨z, ⟨o, ho, hz⟩, rfl⟩
      exact ⟨o, ho, (Item.mem_vars_subst_of_rename (hv o)).2 ⟨z, hz, rfl⟩⟩
  rw [hP, hR, hiddenParameters, ← Finset.map_sdiff, Finset.card_map]

end Parameters

/-! ## Ground solutions through the parameters (Proposition 6.8(1) and (2)) -/

section Solutions

variable {F : IndexedFamily.{u', 0} I} {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))}

theorem mem_occurrenceVars_of_mem (o : X.toProgramme.toGroupoidOver.FamPos F) {y : ℕ}
    (hy : y ∈ (X.value F o).vars) : y ∈ X.occurrenceVars F :=
  Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, List.mem_toFinset.2 hy⟩

/-- The variables `y_v` of `Var_Γ` are the codes `Nat.pair (code v) y` of the variables `y` of the
values of the lists `p(x_v)`. -/
theorem mem_occurrenceVars {y : ℕ} :
    y ∈ X.occurrenceVars F ↔ ∃ v, ∃ y' ∈ PlacedLabelledList.valueVars (X.list (F.member v)),
      Nat.pair (F.instanceCode v) y' = y := by
  simp only [occurrenceVars, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨o, hy⟩
    obtain ⟨y', hy', rfl⟩ := Item.mem_vars_rename.1 hy
    exact ⟨o.1, y', PlacedLabelledList.mem_valueVars_of_mem o.2.2 hy', rfl⟩
  · rintro ⟨v, y', hy', rfl⟩
    obtain ⟨p, hp, hy'⟩ := PlacedLabelledList.mem_valueVars.1 hy'
    exact ⟨⟨v, ⟨p, hp⟩⟩, Item.mem_vars_rename.2 ⟨y', hy', rfl⟩⟩

theorem pair_mem_occurrenceVars (v : F.Index) {y : ℕ}
    (hy : y ∈ PlacedLabelledList.valueVars (X.list (F.member v))) :
    Nat.pair (F.instanceCode v) y ∈ X.occurrenceVars F :=
  X.mem_occurrenceVars.2 ⟨v, y, hy, rfl⟩

/-- The variables of the terms `y[θ]`, `y ∈ Var_Γ`, are parameters. -/
theorem mem_parameters_of_mem {y : ℕ} (hy : y ∈ X.occurrenceVars F) {w : ℕ}
    (hw : w ∈ (X.unifier F N y).vars) : w ∈ X.parameters F N :=
  X.mem_parameters.2 ⟨y, hy, hw⟩

/-- The substitution `θν` of a map `ν : Par(Γ) → Herb`, read as a substitution. -/
noncomputable def parametersSubst (ν : X.parameters F N → groundTerms Symbol) :
    ℕ → Term Symbol :=
  fun x => (X.unifier F N x).subst (substOn (X.parameters F N) ν)

theorem parametersSubst_vars (ν : X.parameters F N → groundTerms Symbol) {y : ℕ}
    (hy : y ∈ X.occurrenceVars F) : (X.parametersSubst ν y).vars = [] :=
  Term.subst_vars_eq_nil fun w hw => by
    rw [substOn_of_mem _ ν (X.mem_parameters_of_mem hy hw)]
    exact (ν _).2

/-- **The ground solution `θν`** of a map `ν : Par(Γ) → Herb` (Proposition 6.8(1)), kept by its
components `(θν)_v(y) := y_v[θ][ν]`. -/
noncomputable def solutionOfParameters (ν : X.parameters F N → groundTerms Symbol) :
    ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) :=
  fun v y => ⟨X.parametersSubst ν (Nat.pair (F.instanceCode v) y),
    X.parametersSubst_vars ν (X.pair_mem_occurrenceVars v y.2)⟩

theorem solutionSubst_solutionOfParameters (ν : X.parameters F N → groundTerms Symbol) {y : ℕ}
    (hy : y ∈ X.occurrenceVars F) :
    X.solutionSubst (groundTerms Symbol) F (X.solutionOfParameters ν) y =
      X.parametersSubst ν y := by
  obtain ⟨v, y', hy', rfl⟩ := X.mem_occurrenceVars.1 hy
  rw [X.solutionSubst_pair _ F _ v hy']
  rfl

/-- The ground value at an occurrence `o` under `θν` is `e_o[θ][ν]`. -/
theorem groundValue_solutionOfParameters (ν : X.parameters F N → groundTerms Symbol)
    (o : X.toProgramme.toGroupoidOver.FamPos F) :
    X.groundValue (groundTerms Symbol) F (X.solutionOfParameters ν) o =
      ((X.value F o).subst (X.unifier F N)).subst (substOn (X.parameters F N) ν) := by
  rw [← X.value_subst_solutionSubst, Item.subst_comp]
  exact Item.subst_congr fun y hy =>
    X.solutionSubst_solutionOfParameters ν (X.mem_occurrenceVars_of_mem o hy)

/-- `θν` is a ground solution, since `θ` unifies `E(Γ)`. -/
theorem isGroundSolution_solutionOfParameters (hN : X.Solvable F N)
    (ν : X.parameters F N → groundTerms Symbol) :
    X.IsGroundSolution (groundTerms Symbol) F N (X.solutionOfParameters ν) := by
  refine (X.isGroundSolution_iff _).2 fun P hP o ho o' ho' => ?_
  have h := PlacedList.solves_equations_iff.1 (PlacedList.principal_unifier hN).1 P hP o ho o' ho'
  rw [X.groundValue_solutionOfParameters, X.groundValue_solutionOfParameters, Item.arg_subst,
    Item.arg_subst, Item.arg_subst, Item.arg_subst]
  exact congrArg (fun t => Term.subst (substOn (X.parameters F N) ν) t) h

/-- **Every ground solution factors through `θ`** (Theorem 6.7(3), its first statement): its
substitution `σ` unifies `E(Γ)`, so `σ = θκ` for a substitution `κ`, since `θ` is principal. -/
theorem exists_solutionSubst_eq_subst (hN : X.Solvable F N)
    {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v)}
    (hs : X.IsGroundSolution (groundTerms Symbol) F N s) :
    ∃ κ : ℕ → Term Symbol, ∀ x,
      X.solutionSubst (groundTerms Symbol) F s x = (X.unifier F N x).subst κ :=
  (PlacedList.principal_unifier hN).2 _ hs

/-- A factor `κ` of a ground solution through `θ` sends each parameter to a ground term: the
parameter is a variable of some `y[θ]`, and `y[θ][κ] = σ(y)` is ground. -/
theorem vars_eq_nil_of_factor {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v)}
    {κ : ℕ → Term Symbol}
    (hκ : ∀ x, X.solutionSubst (groundTerms Symbol) F s x = (X.unifier F N x).subst κ) {w : ℕ}
    (hw : w ∈ X.parameters F N) : (κ w).vars = [] := by
  obtain ⟨y, hy, hwy⟩ := X.mem_parameters.1 hw
  obtain ⟨v, y', hy', rfl⟩ := X.mem_occurrenceVars.1 hy
  have hg : (X.solutionSubst (groundTerms Symbol) F s (Nat.pair (F.instanceCode v) y')).vars =
      [] := by
    rw [X.solutionSubst_pair _ F s v hy']
    exact (s v ⟨y', hy'⟩).2
  rw [hκ] at hg
  exact Term.vars_eq_nil_of_subst hg hwy

/-- The map `ν : Par(Γ) → Herb` of a ground solution `σ = θν`: the values of a factor of `σ`
through `θ` at the parameters. -/
noncomputable def parametersOfSolution (hN : X.Solvable F N)
    (s : {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) //
      X.IsGroundSolution (groundTerms Symbol) F N s}) :
    X.parameters F N → groundTerms Symbol :=
  fun w => ⟨Classical.choose (X.exists_solutionSubst_eq_subst hN s.2) w,
    X.vars_eq_nil_of_factor (Classical.choose_spec (X.exists_solutionSubst_eq_subst hN s.2)) w.2⟩

/-- **Proposition 6.8(1)**: `ν ↦ θν`, restricted to `Var_Γ`, is a bijection from the maps
`Par(Γ) → Herb` onto the ground solutions `Sol(Γ)`, kept by their components. -/
noncomputable def parametersEquiv (hN : X.Solvable F N) :
    (X.parameters F N → groundTerms Symbol) ≃
      {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) //
        X.IsGroundSolution (groundTerms Symbol) F N s} where
  toFun ν := ⟨X.solutionOfParameters ν, X.isGroundSolution_solutionOfParameters hN ν⟩
  invFun s := X.parametersOfSolution hN s
  left_inv ν := by
    funext w
    apply Subtype.ext
    obtain ⟨y, hy, hwy⟩ := X.mem_parameters.1 w.2
    have h1 := Classical.choose_spec
      (X.exists_solutionSubst_eq_subst hN (X.isGroundSolution_solutionOfParameters hN ν)) y
    rw [X.solutionSubst_solutionOfParameters ν hy] at h1
    have h2 := Term.eqOn_vars_of_subst_eq h1 w hwy
    rw [substOn_of_mem _ ν w.2] at h2
    exact h2.symm
  right_inv s := by
    apply Subtype.ext
    funext v y
    apply Subtype.ext
    have hκ := Classical.choose_spec (X.exists_solutionSubst_eq_subst hN s.2)
    have hy := X.pair_mem_occurrenceVars v y.2
    show (X.unifier F N (Nat.pair (F.instanceCode v) y)).subst
        (substOn (X.parameters F N) (X.parametersOfSolution hN s)) = _
    calc (X.unifier F N (Nat.pair (F.instanceCode v) y)).subst
          (substOn (X.parameters F N) (X.parametersOfSolution hN s))
        = (X.unifier F N (Nat.pair (F.instanceCode v) y)).subst
            (Classical.choose (X.exists_solutionSubst_eq_subst hN s.2)) :=
          Term.subst_congr fun w hw => by
            rw [substOn_of_mem _ _ (X.mem_parameters_of_mem hy hw)]
            rfl
      _ = X.solutionSubst (groundTerms Symbol) F s.1 (Nat.pair (F.instanceCode v) y) :=
          (hκ _).symm
      _ = s.1 v y := X.solutionSubst_pair _ F s.1 v y.2

theorem parametersEquiv_apply_val (hN : X.Solvable F N)
    (ν : X.parameters F N → groundTerms Symbol) :
    (X.parametersEquiv hN ν).1 = X.solutionOfParameters ν :=
  rfl

variable [Infinite Pos]

/-- **The ground substitution `ε_Γ(σ)`** of `res(Γ)` (Theorem 6.7(4) and Proposition 6.8(2)): the
restriction to `Par_res(Γ)` of the map `ν : Par(Γ) → Herb` with `σ = θν`. -/
noncomputable def residualGroundSubst (hN : X.Solvable F N)
    (s : {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) //
      X.IsGroundSolution (groundTerms Symbol) F N s}) :
    (X.residual F N).valueVars → groundTerms Symbol :=
  fun w => (X.parametersEquiv hN).symm s ⟨w, X.valueVars_residual_subset w.2⟩

theorem residualGroundSubst_parametersEquiv (hN : X.Solvable F N)
    (ν : X.parameters F N → groundTerms Symbol) (w : (X.residual F N).valueVars) :
    X.residualGroundSubst hN (X.parametersEquiv hN ν) w =
      ν ⟨w, X.valueVars_residual_subset w.2⟩ := by
  show (X.parametersEquiv hN).symm (X.parametersEquiv hN ν) _ = _
  rw [Equiv.symm_apply_apply]

/-- **`res(Γ)[ε_Γ(σ)]` has the ground values of `σ`** at the positions of the unlinked
occurrences: `e_o[θ][ν] = e_o[σ]`. -/
theorem residualGroundSubst_item (hN : X.Solvable F N)
    (s : {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) //
      X.IsGroundSolution (groundTerms Symbol) F N s})
    {o : X.toProgramme.toGroupoidOver.FamPos F} (ho : o ∉ pairSupport N) :
    ((X.residual F N).groundInstance (groundTerms Symbol)
        (X.residualGroundSubst hN s)).values.item (X.place F o) =
      X.groundValue (groundTerms Symbol) F s.1 o := by
  obtain ⟨ν, rfl⟩ := (X.parametersEquiv hN).surjective s
  show ((X.residual F N).values.item (X.place F o)).subst
      ((X.residual F N).substOf _ (X.residualGroundSubst hN (X.parametersEquiv hN ν))) =
    X.groundValue (groundTerms Symbol) F (X.solutionOfParameters ν) o
  rw [residual_item, X.groundValue_solutionOfParameters]
  refine Item.subst_congr fun w hw => ?_
  have hw' : w ∈ (X.residual F N).valueVars := by
    rw [valueVars_residual]
    exact X.mem_residualParametersOf.2 ⟨o, ho, hw⟩
  rw [PlacedLabelledList.substOf_of_mem _ _ _ hw', X.residualGroundSubst_parametersEquiv,
    substOn_of_mem _ ν (X.valueVars_residual_subset hw')]

/-- **Proposition 6.8(2), its second clause**: `ε_Γ` is onto, when there is a symbol. -/
theorem residualGroundSubst_surjective [Nonempty Symbol] (hN : X.Solvable F N) :
    Function.Surjective (X.residualGroundSubst hN) := by
  intro ν'
  classical
  refine ⟨X.parametersEquiv hN fun w =>
    if h : (w : ℕ) ∈ (X.residual F N).valueVars then ν' ⟨w, h⟩ else Classical.arbitrary _, ?_⟩
  funext w
  rw [X.residualGroundSubst_parametersEquiv]
  exact dite_eq_left w.2

/-- The maps `Par(Γ) → Herb` that extend a ground substitution `ν'` of `res(Γ)` are the maps on
the hidden parameters. -/
noncomputable def extensionsEquiv (ν' : (X.residual F N).valueVars → groundTerms Symbol) :
    {ν : X.parameters F N → groundTerms Symbol //
      ∀ w : (X.residual F N).valueVars, ν ⟨w, X.valueVars_residual_subset w.2⟩ = ν' w} ≃
      (X.hiddenParameters F N → groundTerms Symbol) := by
  classical
  exact
  { toFun := fun ν w => ν.1 ⟨w, (X.mem_hiddenParameters.1 w.2).1⟩
    invFun := fun μ => ⟨fun w => if h : (w : ℕ) ∈ (X.residual F N).valueVars then ν' ⟨w, h⟩
        else μ ⟨w, X.mem_hiddenParameters.2 ⟨w.2, h⟩⟩, fun w => dite_eq_left w.2⟩
    left_inv := fun ν => by
      apply Subtype.ext
      funext w
      dsimp only
      by_cases h : (w : ℕ) ∈ (X.residual F N).valueVars
      · rw [dite_eq_left h]
        exact (ν.2 ⟨w, h⟩).symm
      · rw [dite_eq_right h]
    right_inv := fun μ => by
      funext w
      exact dite_eq_right (X.mem_hiddenParameters.1 w.2).2 }

/-- **Proposition 6.8(2), its fibres**: the ground solutions `σ` with `ε_Γ(σ) = ν'` are in
bijection with the maps from the hidden parameters to `Herb`, so with `Herb^{hid(Γ)}`. -/
noncomputable def residualGroundSubstFibreEquiv (hN : X.Solvable F N)
    (ν' : (X.residual F N).valueVars → groundTerms Symbol) :
    {s // X.residualGroundSubst hN s = ν'} ≃
      (Fin (X.hiddenParameters F N).card → groundTerms Symbol) :=
  ((X.parametersEquiv hN).symm.subtypeEquiv fun _ => funext_iff).trans
    ((X.extensionsEquiv ν').trans
      (Equiv.arrowCongr (X.hiddenParameters F N).equivFin (Equiv.refl _)))

end Solutions

/-! ## The residuals of the ground interactions (Theorem 6.7(3)) -/

section Residuals

variable [Infinite Pos] {F : IndexedFamily.{u', 0} I}
  {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))}

/-- The residual of `Γ^σ` has, at the position of each occurrence `o`, the ground value of `σ` at
`o`: the value of `p(x_v)[σ_v]` there, ground, so kept by the renaming `y ↦ y_v` and by the
unifier. -/
theorem groundResidual_item (s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v))
    (o : X.toProgramme.toGroupoidOver.FamPos F) :
    ((X.grounding (groundTerms Symbol)).residual (X.groundFamily _ F s) N).values.item
        (X.place F o) =
      X.groundValue (groundTerms Symbol) F s o := by
  refine (residual_item (X := X.grounding (groundTerms Symbol)) (F := X.groundFamily _ F s)
    (N := N) o).trans ?_
  show ((X.groundValue (groundTerms Symbol) F s o).rename
      (Nat.pair (F.instanceCode o.1))).subst _ = _
  rw [Item.rename_of_vars_eq_nil (X.groundValue_vars _ Set.Subset.rfl F s o),
    Item.subst_of_vars_eq_nil (X.groundValue_vars _ Set.Subset.rfl F s o)]

/-- **`res(Γ^σ) = res(Γ)[κ]`, for `σ = θκ`** (Theorem 6.7(3), its first statement): at each
position of `res(Γ)`, the value of `res(Γ^σ)` is the value of `res(Γ)` under `κ`. -/
theorem groundResidual_item_eq_subst
    {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v)} {κ : ℕ → Term Symbol}
    (hκ : ∀ x, X.solutionSubst (groundTerms Symbol) F s x = (X.unifier F N x).subst κ)
    {q : Pos} (hq : q ∈ (X.residual F N).values.positions) :
    ((X.grounding (groundTerms Symbol)).residual (X.groundFamily _ F s) N).values.item q =
      ((X.residual F N).values.item q).subst κ := by
  obtain ⟨o, -, rfl⟩ := mem_residual_positions.1 hq
  rw [X.groundResidual_item, residual_item, Item.subst_comp,
    ← X.value_subst_solutionSubst (groundTerms Symbol) F s o]
  exact Item.subst_congr fun x _ => hκ x

/-- **`res(Γ^σ) = res(Γ)[ε_Γ(σ)]`** (Theorem 6.7(3) and (4)): at each position of `res(Γ)`, the
value of `res(Γ^σ)` is that of the ground instance `res(Γ)[ε_Γ(σ)]`. -/
theorem groundResidual_item_eq_groundInstance (hN : X.Solvable F N)
    (s : {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) //
      X.IsGroundSolution (groundTerms Symbol) F N s})
    {q : Pos} (hq : q ∈ (X.residual F N).values.positions) :
    ((X.grounding (groundTerms Symbol)).residual (X.groundFamily _ F s.1) N).values.item q =
      ((X.residual F N).groundInstance (groundTerms Symbol)
        (X.residualGroundSubst hN s)).values.item q := by
  obtain ⟨o, ho, rfl⟩ := mem_residual_positions.1 hq
  rw [X.groundResidual_item, X.residualGroundSubst_item hN s ho]

/-- **The residuals of the `Γ^σ` are exactly the ground instances of `res(Γ)`** (Theorem 6.7(3),
its last statement), when there is a symbol: every ground instance `res(Γ)[ν']` has at each
position the value of `res(Γ^σ)` there, for a ground solution `σ`
(`residualGroundSubst_surjective`). -/
theorem exists_groundResidual [Nonempty Symbol] (hN : X.Solvable F N)
    (ν' : (X.residual F N).valueVars → groundTerms Symbol) :
    ∃ s : {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) //
        X.IsGroundSolution (groundTerms Symbol) F N s},
      ∀ q ∈ (X.residual F N).values.positions,
        ((X.grounding (groundTerms Symbol)).residual (X.groundFamily _ F s.1) N).values.item q =
          ((X.residual F N).groundInstance (groundTerms Symbol) ν').values.item q := by
  obtain ⟨s, rfl⟩ := X.residualGroundSubst_surjective hN ν'
  exact ⟨s, fun q hq => X.groundResidual_item_eq_groundInstance hN s hq⟩

/-- **Theorem 6.7(3)**, for every solvable interaction `Γ`, read with Lean's principal unifier `θ`
of `E(Γ)` (`LabelledProgramme.unifier`), as the paper reads `res(Γ)` with a chosen one. Every
ground solution `σ` is `θκ` for a substitution `κ`, on all variables, so on `Var_Γ`; and
`res(Γ^σ) = res(Γ)[κ]` with the labels kept: `res(Γ^σ)` has the positions and the labels of
`res(Γ)`, by definition (`residual_groundFamily_positions`, `residual_groundFamily_label`), and at
each position the value of `res(Γ)` there under `κ`. The residuals of the `Γ^σ` are exactly the
ground instances of `res(Γ)`: `res(Γ^σ)` is `res(Γ)[ε_Γ(σ)]`, and, when there is a symbol, every
ground instance `res(Γ)[ν']` is `res(Γ^σ)` for a ground solution `σ`. The equalities of residuals
compare the values at the positions: a placed list also carries items off its positions, where
the two may differ. -/
theorem groundInteractions_residuals (hN : X.Solvable F N) :
    (∀ s : {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) //
        X.IsGroundSolution (groundTerms Symbol) F N s},
      ∃ κ : ℕ → Term Symbol,
        (∀ x, X.solutionSubst (groundTerms Symbol) F s.1 x = (X.unifier F N x).subst κ) ∧
        ((X.grounding (groundTerms Symbol)).residual (X.groundFamily _ F s.1) N).values.positions =
          (X.residual F N).values.positions ∧
        ((X.grounding (groundTerms Symbol)).residual (X.groundFamily _ F s.1) N).label =
          (X.residual F N).label ∧
        ∀ q ∈ (X.residual F N).values.positions,
          ((X.grounding (groundTerms Symbol)).residual (X.groundFamily _ F s.1) N).values.item q =
            ((X.residual F N).values.item q).subst κ) ∧
    (∀ s : {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) //
        X.IsGroundSolution (groundTerms Symbol) F N s},
      ∀ q ∈ (X.residual F N).values.positions,
        ((X.grounding (groundTerms Symbol)).residual (X.groundFamily _ F s.1) N).values.item q =
          ((X.residual F N).groundInstance (groundTerms Symbol)
            (X.residualGroundSubst hN s)).values.item q) ∧
    (Nonempty Symbol → ∀ ν' : (X.residual F N).valueVars → groundTerms Symbol,
      ∃ s : {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) //
          X.IsGroundSolution (groundTerms Symbol) F N s},
        ∀ q ∈ (X.residual F N).values.positions,
          ((X.grounding (groundTerms Symbol)).residual (X.groundFamily _ F s.1) N).values.item q =
            ((X.residual F N).groundInstance (groundTerms Symbol) ν').values.item q) := by
  refine ⟨fun s => ?_, fun s q hq => X.groundResidual_item_eq_groundInstance hN s hq,
    fun _ ν' => X.exists_groundResidual hN ν'⟩
  obtain ⟨κ, hκ⟩ := X.exists_solutionSubst_eq_subst hN s.2
  exact ⟨κ, hκ, rfl, rfl, fun q hq => X.groundResidual_item_eq_subst hκ hq⟩

/-- When `Γ` has no hidden parameter, `ε_Γ` is a bijection: its fibres are in bijection with
`Herb^0`. -/
theorem bijective_residualGroundSubst (hN : X.Solvable F N) (h : X.hiddenParameters F N = ∅) :
    Function.Bijective (X.residualGroundSubst hN) := by
  have hc : (X.hiddenParameters F N).card = 0 := by rw [h, Finset.card_empty]
  have : IsEmpty (Fin (X.hiddenParameters F N).card) := by rw [hc]; infer_instance
  refine ⟨fun s s' hs => ?_, fun ν' => ?_⟩
  · exact congrArg Subtype.val
      ((X.residualGroundSubstFibreEquiv hN (X.residualGroundSubst hN s')).injective
        (a₁ := ⟨s, hs⟩) (a₂ := ⟨s', rfl⟩) (Subsingleton.elim _ _))
  · exact ⟨((X.residualGroundSubstFibreEquiv hN ν').symm isEmptyElim).1,
      ((X.residualGroundSubstFibreEquiv hN ν').symm isEmptyElim).2⟩

end Residuals

/-! ## The natural transformation `ε` and the functor `∫ε` (Theorem 6.7(4)) -/

section Epsilon

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

/-- **`ε` is natural** (Theorem 6.7(4)): for an isomorphism `h : Γ → Γ'`,
`ε_{Γ'}(Sol(h)(σ)) = Gr(res(h))(ε_Γ(σ))`. Both ground instances of `res(Γ')` have, at the image
under `res(h)` of the position of an unlinked occurrence `o`, the ground value of `σ` at `o`
(`groundValue_posMap`), and a ground substitution of `res(Γ')` is determined by its instance
(`PlacedLabelledList.eq_of_groundInstance_item_eq`). The paper's proof goes through `μ_h` and
Proposition 6.8(4), which this one does not use. -/
theorem residualGroundSubst_map {Γ Γ' : X.InteractionGroupoid B R} (h : Γ ⟶ Γ')
    (σ : (X.groundSolutions (groundTerms Symbol) B R).obj Γ) :
    X.residualGroundSubst (X.solvable_of_mem Γ')
        ((X.groundSolutions (groundTerms Symbol) B R).map h σ) =
      PlacedLabelledList.groundMap (groundTerms Symbol) ((X.residualFunctor B R).map h)
        (X.residualGroundSubst (X.solvable_of_mem Γ) σ) := by
  refine PlacedLabelledList.eq_of_groundInstance_item_eq fun p hp => ?_
  obtain ⟨o', ho', rfl⟩ := mem_residual_positions.1 hp
  obtain ⟨o, ho, hro⟩ := mem_residual_positions.1
    ((PlacedLabelledList.Hom.toEquiv ((X.residualFunctor B R).map h)).symm ⟨_, hp⟩).2
  have hr : (⟨X.place Γ.obj o, mem_residual_positions.2 ⟨o, ho, rfl⟩⟩ :
      ((X.residualFunctor B R).obj Γ).values.positions) =
        (PlacedLabelledList.Hom.toEquiv ((X.residualFunctor B R).map h)).symm ⟨_, hp⟩ :=
    Subtype.ext hro
  have hs : (PlacedLabelledList.Hom.toEquiv ((X.residualFunctor B R).map h)
      ⟨X.place Γ.obj o, mem_residual_positions.2 ⟨o, ho, rfl⟩⟩ : Pos) = X.place Γ'.obj o' := by
    rw [hr, Equiv.apply_symm_apply]
  have hpo : X.toProgramme.toGroupoidOver.posMap h.hom o = o' :=
    X.place_injective Γ'.obj ((X.residualFunctor_map_apply h o ho).symm.trans hs)
  have h3 := PlacedLabelledList.item_groundInstance_toEquiv (groundTerms Symbol)
    ((X.residualFunctor B R).map h) (X.residualGroundSubst (X.solvable_of_mem Γ) σ)
    ⟨X.place Γ.obj o, mem_residual_positions.2 ⟨o, ho, rfl⟩⟩
  rw [hs] at h3
  refine (X.residualGroundSubst_item _ _ ho').trans (Eq.trans ?_ h3.symm)
  rw [← hpo]
  exact (X.groundValue_posMap _ h.hom σ.1 o).trans (X.residualGroundSubst_item _ σ ho).symm

variable (B R) in
/-- **The natural transformation `ε : Sol ⇒ Gr ∘ res`** (Theorem 6.7(4)), with the components
`ε_Γ` (`residualGroundSubst`, natural by `residualGroundSubst_map`); `Gr ∘ res` is the functor
`(X.interactions B R).groundSubsts Herb`, whose groupoid of elements carries the grounding of the
programme `Int_{B,R}(X)`. -/
noncomputable def residualGroundSubsts :
    X.groundSolutions (groundTerms Symbol) B R ⟶
      (X.interactions B R).groundSubsts (groundTerms Symbol) where
  app Γ := ↾(X.residualGroundSubst (X.solvable_of_mem Γ))
  naturality _ _ h := ConcreteCategory.hom_ext _ _ fun σ => X.residualGroundSubst_map h σ

variable (B R) in
/-- **The functor `∫ε : Int_{B,R}(X^gr) ≅ ∫Sol → Int_{B,R}(X)^gr`** (Theorem 6.7(4)):
`Γ^σ ↦ (Γ, ε_Γ(σ))`, into the groupoid of the grounding of the programme `Int_{B,R}(X)`: the
inverse of the isomorphism of Theorem 6.7(1), followed by the functor that `ε` induces on the
groupoids of elements. -/
noncomputable def residualGrounding :
    (X.grounding (groundTerms Symbol)).InteractionGroupoid B R ⥤
      ((X.interactions B R).groundSubsts (groundTerms Symbol)).Elements :=
  X.groundInteractionsInverse (groundTerms Symbol) B R Set.Subset.rfl ⋙
    (X.residualGroundSubsts B R).mapElements

/-- `∫ε` keeps weights. -/
theorem weight_residualGrounding (b : (X.grounding (groundTerms Symbol)).InteractionGroupoid B R) :
    ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.weight
        ((X.residualGrounding B R).obj b) =
      ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.weight b :=
  rfl

/-- `∫ε` keeps degrees. -/
theorem degree_residualGrounding (b : (X.grounding (groundTerms Symbol)).InteractionGroupoid B R) :
    ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.degree
        ((X.residualGrounding B R).obj b) =
      ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.degree b :=
  rfl

variable (B R) in
/-- **The transport** `res(Γ)[ε_Γ(σ)] → res(Γ^σ)` at an object `Γ^σ` of `Int_{B,R}(X^gr)`: the
identity of the positions, with the identity renaming. Both lists have the positions and the
labels of `res(Γ)`, by definition, and the same value at each position
(`groundResidual_item_eq_groundInstance`). -/
noncomputable def residualTransport
    (b : (X.grounding (groundTerms Symbol)).InteractionGroupoid B R) :
    ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.proj.obj
        ((X.residualGrounding B R).obj b) ⟶
      ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.proj.obj b :=
  ⟨Equiv.refl _, ⟨1, fun r => by
      simp only [Equiv.Perm.coe_one, Item.rename_id]
      exact X.groundResidual_item_eq_groundInstance
        (X.solvable_of_mem ((X.groundInteractionsInverse (groundTerms Symbol) B R
          Set.Subset.rfl).obj b).obj)
        ((X.groundInteractionsInverse (groundTerms Symbol) B R Set.Subset.rfl).obj b).val r.2⟩,
    fun _ => Item.Renaming.refl _⟩

variable (B R) in
/-- **`∫ε` lies over `Rcat` up to the transports** (Theorem 6.7(4)): the natural isomorphism
`res ∘ ∫ε ≅ res`, whose component at `Γ^σ` is the transport `res(Γ)[ε_Γ(σ)] → res(Γ^σ)`
(`residualTransport`); the two functors to `Rcat` are not equal. -/
noncomputable def residualTransportIso :
    X.residualGrounding B R ⋙
        ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.proj ≅
      ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.proj :=
  NatIso.ofComponents (fun b => asIso (X.residualTransport B R b)) fun {b _} h => by
    refine PlacedLabelledList.Hom.ext (Equiv.ext fun r => Subtype.ext ?_)
    obtain ⟨o, ho, hr⟩ := mem_residual_positions.1 r.2
    obtain rfl : r = ⟨X.place _ o, mem_residual_positions.2 ⟨o, ho, rfl⟩⟩ := Subtype.ext hr.symm
    exact (X.residualFunctor_map_apply
        ((X.groundInteractionsInverse (groundTerms Symbol) B R Set.Subset.rfl).map h).hom o
        ho).trans ((X.grounding (groundTerms Symbol)).residualFunctor_map_apply h o ho).symm

variable (B R) in
/-- The isomorphism of groupoids of Theorem 6.7(1), read from `Int_{B,R}(X^gr)` to `∫Sol`, as
Mathlib's `IsoCat`. -/
noncomputable def groundInteractionsIsoCat :
    IsoCat ((X.grounding (groundTerms Symbol)).InteractionGroupoid B R)
      (X.groundSolutions (groundTerms Symbol) B R).Elements where
  functor := X.groundInteractionsInverse (groundTerms Symbol) B R Set.Subset.rfl
  inverse := X.groundInteractions (groundTerms Symbol) B R
  unit_eq := rfl
  counit_eq := rfl

variable (B R) in
/-- **`∫ε` is a discrete fibration** of the paper, a discrete opfibration (Theorem 6.7(4)): the
isomorphism of Theorem 6.7(1), followed by the functor that `ε` induces on the groupoids of
elements, both discrete opfibrations. -/
theorem isDiscreteOpfibration_residualGrounding : IsDiscreteOpfibration (X.residualGrounding B R) :=
  (isDiscreteOpfibration_isoCat (X.groundInteractionsIsoCat B R)).comp
    (isDiscreteOpfibration_mapElements (X.residualGroundSubsts B R))

variable (B R) in
/-- **The fibres of `∫ε`** (Theorem 6.7(4)): the fibre over `(Γ, ν')` is in bijection with
`Herb^{hid(Γ)}`, through the ground solutions `σ` of `Γ` with `ε_Γ(σ) = ν'`
(`residualGroundSubstFibreEquiv`). -/
noncomputable def residualGroundingFibreEquiv
    (y : ((X.interactions B R).groundSubsts (groundTerms Symbol)).Elements) :
    (X.residualGrounding B R).Fiber y ≃
      (Fin (X.hiddenParameters y.obj.obj y.obj.val.1.pairs).card → groundTerms Symbol) :=
  (fibreCompEquiv (X.groundInteractionsIsoCat B R) (X.residualGroundSubsts B R).mapElements
    y).trans ((fibreMapElementsEquiv (X.residualGroundSubsts B R) y).symm.trans
      (X.residualGroundSubstFibreEquiv (X.solvable_of_mem y.obj) y.val))

variable (B R) in
/-- When no interaction of `Int_{B,R}(X)` has a hidden parameter, `ε` is a natural isomorphism. -/
theorem isIso_residualGroundSubsts
    (h : ∀ Γ : X.InteractionGroupoid B R, X.hiddenParameters Γ.obj Γ.val.1.pairs = ∅) :
    IsIso (X.residualGroundSubsts B R) := by
  have : ∀ Γ, IsIso ((X.residualGroundSubsts B R).app Γ) := fun Γ =>
    (isIso_iff_bijective _).2 (X.bijective_residualGroundSubst (X.solvable_of_mem Γ) (h Γ))
  exact NatIso.isIso_of_isIso_app _

variable (B R) in
/-- **When no interaction has a hidden parameter, `∫ε` is an isomorphism of categories**
(Theorem 6.7(4)): the isomorphism of Theorem 6.7(1), followed by the isomorphism of the groupoids
of elements that the natural isomorphism `ε` induces. -/
noncomputable def residualGroundingIsoCat
    (h : ∀ Γ : X.InteractionGroupoid B R, X.hiddenParameters Γ.obj Γ.val.1.pairs = ∅) :
    IsoCat ((X.grounding (groundTerms Symbol)).InteractionGroupoid B R)
      ((X.interactions B R).groundSubsts (groundTerms Symbol)).Elements :=
  haveI := X.isIso_residualGroundSubsts B R h
  (X.groundInteractionsIsoCat B R).trans
    (Functor.Elements.isoCatOfIso (asIso (X.residualGroundSubsts B R)))

/-- The isomorphism of categories `residualGroundingIsoCat` has the functor `∫ε`. -/
theorem residualGroundingIsoCat_functor
    (h : ∀ Γ : X.InteractionGroupoid B R, X.hiddenParameters Γ.obj Γ.val.1.pairs = ∅) :
    (X.residualGroundingIsoCat B R h).functor = X.residualGrounding B R :=
  rfl

variable (B R) in
/-- **When no interaction has a hidden parameter, `∫ε` is an isomorphism of categories**
(Theorem 6.7(4)), Mathlib's `Functor.IsIso`: fully faithful and bijective on objects. -/
theorem residualGrounding_isIso
    (h : ∀ Γ : X.InteractionGroupoid B R, X.hiddenParameters Γ.obj Γ.val.1.pairs = ∅) :
    (X.residualGrounding B R).IsIso :=
  (X.residualGroundingIsoCat B R h).isIso_functor

variable (B R) in
/-- **`∫ε` is an equivalence exactly when no interaction has a hidden parameter** (Theorem 6.7(4)),
when there is a symbol. If `Γ` has one, two ground solutions `σ₁ ≠ σ₂` of `Γ` with one image under
`ε_Γ` give two objects `Γ^σ₁` and `Γ^σ₂` with one image under `∫ε`, and the identity of that
image is the image of no morphism `Γ^σ₁ → Γ^σ₂`: `∫ε` is not full. -/
theorem residualGrounding_isEquivalence_iff [Nonempty Symbol] :
    (X.residualGrounding B R).IsEquivalence ↔
      ∀ Γ : X.InteractionGroupoid B R, X.hiddenParameters Γ.obj Γ.val.1.pairs = ∅ := by
  refine ⟨fun hE Γ => ?_, fun h => ?_⟩
  · by_contra hne
    obtain ⟨w, hw⟩ := Finset.ne_empty_iff_nonempty.1 hne
    obtain ⟨c⟩ := ‹Nonempty Symbol›
    have hN := X.solvable_of_mem Γ
    let t : ℕ → groundTerms Symbol := fun n => ⟨symbolTower c n, symbolTower_mem c n⟩
    let e := X.residualGroundSubstFibreEquiv hN
      (X.residualGroundSubst hN (X.parametersEquiv hN fun _ => t 0))
    let i : Fin (X.hiddenParameters Γ.obj Γ.val.1.pairs).card :=
      ⟨0, Finset.card_pos.2 ⟨w, hw⟩⟩
    have ht : (fun _ => t 0 : Fin (X.hiddenParameters Γ.obj Γ.val.1.pairs).card →
        groundTerms Symbol) ≠ fun _ => t 1 := fun h' =>
      absurd (symbolTower_injective c (congrArg Subtype.val (congrFun h' i))) (by decide)
    have hσ : (e.symm fun _ => t 0).1 ≠ (e.symm fun _ => t 1).1 := fun h' =>
      ht (e.symm.injective (Subtype.ext h'))
    let m : (X.residualGrounding B R).obj
          ((X.groundInteractions (groundTerms Symbol) B R).obj
            (Functor.elementsMk _ Γ (e.symm fun _ => t 0).1)) ⟶
        (X.residualGrounding B R).obj
          ((X.groundInteractions (groundTerms Symbol) B R).obj
            (Functor.elementsMk _ Γ (e.symm fun _ => t 1).1)) :=
      Functor.Elements.homMk (𝟙 Γ) ((Functor.map_id_apply _ _ _).trans
        ((e.symm fun _ => t 0).2.trans (e.symm fun _ => t 1).2.symm))
    let k : Functor.elementsMk (X.groundSolutions (groundTerms Symbol) B R) Γ
          (e.symm fun _ => t 0).1 ⟶
        Functor.elementsMk (X.groundSolutions (groundTerms Symbol) B R) Γ
          (e.symm fun _ => t 1).1 :=
      (X.groundInteractionsInverse (groundTerms Symbol) B R Set.Subset.rfl).map
        ((X.residualGrounding B R).preimage m)
    have hk : k.hom = 𝟙 Γ :=
      congrArg Functor.Elements.Hom.hom ((X.residualGrounding B R).map_preimage m)
    have hm := k.map_val
    rw [hk, Functor.map_id_apply] at hm
    exact hσ hm
  · have := X.residualGrounding_isIso B R h
    infer_instance

variable (B R) in
/-- **Theorem 6.7(4), without its last sentence** (with infinitely many positions, read with
Lean's principal unifiers, `LabelledProgramme.unifier`). `ε` is natural; the functor
`∫ε : Int_{B,R}(X^gr) → Int_{B,R}(X)^gr` is a discrete fibration of the paper, a discrete
opfibration (`IsDiscreteOpfibration`, which on groupoids agrees with the lifts into `p(a)`); it
lies over `Rcat` up to the
natural isomorphism `residualTransportIso`, whose components are the transports
`res(Γ)[ε_Γ(σ)] → res(Γ^σ)`, the identities of the positions; it keeps weights and degrees; its
fibre over `(Γ, ν')` is in bijection with `Herb^{hid(Γ)}`; when there is a symbol, it is an
equivalence exactly when no interaction has a hidden parameter; and then it is an isomorphism of
categories (Mathlib's `Functor.IsIso`). -/
theorem residualGrounding_discreteOpfibration :
    (∀ {Γ Γ' : X.InteractionGroupoid B R} (h : Γ ⟶ Γ')
        (σ : (X.groundSolutions (groundTerms Symbol) B R).obj Γ),
      X.residualGroundSubst (X.solvable_of_mem Γ')
          ((X.groundSolutions (groundTerms Symbol) B R).map h σ) =
        PlacedLabelledList.groundMap (groundTerms Symbol) ((X.residualFunctor B R).map h)
          (X.residualGroundSubst (X.solvable_of_mem Γ) σ)) ∧
    IsDiscreteOpfibration (X.residualGrounding B R) ∧
    (∀ b, PlacedLabelledList.Hom.toEquiv ((X.residualTransportIso B R).hom.app b) =
      Equiv.refl _) ∧
    (∀ b, ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.weight
        ((X.residualGrounding B R).obj b) =
      ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.weight b) ∧
    (∀ b, ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.degree
        ((X.residualGrounding B R).obj b) =
      ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.degree b) ∧
    (∀ y : ((X.interactions B R).groundSubsts (groundTerms Symbol)).Elements,
      Nonempty ((X.residualGrounding B R).Fiber y ≃
        (Fin (X.hiddenParameters y.obj.obj y.obj.val.1.pairs).card → groundTerms Symbol))) ∧
    (Nonempty Symbol → ((X.residualGrounding B R).IsEquivalence ↔
      ∀ Γ : X.InteractionGroupoid B R, X.hiddenParameters Γ.obj Γ.val.1.pairs = ∅)) ∧
    ((∀ Γ : X.InteractionGroupoid B R, X.hiddenParameters Γ.obj Γ.val.1.pairs = ∅) →
      (X.residualGrounding B R).IsIso) :=
  ⟨fun h σ => X.residualGroundSubst_map h σ, X.isDiscreteOpfibration_residualGrounding B R,
    fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun y => ⟨X.residualGroundingFibreEquiv B R y⟩,
    fun _ => X.residualGrounding_isEquivalence_iff B R, X.residualGrounding_isIso B R⟩

end Epsilon

/-! ## No equivalence over `Rcat` (Theorem 6.7(4), its last sentence) -/

section NoEquivalence

attribute [local instance] autMulAction

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

variable (B R) in
/-- **The classes of `Int_{B,R}(X)^gr` of one degree whose lists are isomorphic to a list `K` are
finitely many**, when `X` is finite in each degree (the proof of Theorem 6.7(4), its last
sentence; a morphism of `Rcat` is an isomorphism). The interactions of that degree have finitely
many classes (`finiteInEachDegree_interactions`, Lemma 4.8(3)); an object `(Γ', ν)` whose
interaction `Γ'` lies in the class of `Γ₁` is isomorphic to an object `(Γ₁, ν₁)`
(`exists_isIsomorphic_elementsMk`); and the `ν₁` with `res(Γ₁)[ν₁] ≅ K` are finitely many
(`PlacedLabelledList.finite_groundInstance_hom`). -/
theorem finite_classes_groundingInteractions (hX : X.FiniteInEachDegree) (d : ℕ)
    (K : PlacedLabelledList Symbol Pos) :
    (isoClass '' {y : ((X.interactions B R).groundSubsts (groundTerms Symbol)).Elements |
      ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.degree y = d ∧
        Nonempty (((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.proj.obj y ⟶
          K)}).Finite := by
  refine ((X.finiteInEachDegree_interactions B R hX d).biUnion fun κ _ =>
    ((PlacedLabelledList.finite_groundInstance_hom ((X.interactions B R).list κ.out) K).image
      fun ν => isoClass (Functor.elementsMk _ κ.out ν))).subset ?_
  rintro _ ⟨y, ⟨hy, ⟨f⟩⟩, rfl⟩
  obtain ⟨g⟩ := nonempty_hom_out y.obj
  obtain ⟨ν, ⟨e⟩⟩ := exists_isIsomorphic_elementsMk
    ((X.interactions B R).groundSubsts (groundTerms Symbol)) y ⟨(asIso g).symm⟩
  refine Set.mem_biUnion (x := isoClass y.obj) ?_ ⟨ν, ⟨?_⟩, isoClass_eq_iff.2 ⟨e.inv⟩⟩
  · exact ((X.interactions B R).toGroupoidOver.degree_eq_of_hom g).symm.trans hy
  · exact ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.proj.map e.inv ≫ f

/-- **Over an interaction `Γ` with a hidden parameter, `Int_{B,R}(X^gr)` has infinitely many
classes of the degree of `Γ` whose residuals are isomorphic to a ground instance `res(Γ)[ν']`**,
when there is a symbol and `X` has finite hom-sets (the proof of Theorem 6.7(4), its last
sentence, through the fibre of `∫ε` in place of Proposition 6.8(5)). The ground solutions `σ` of
`Γ` with `ε_Γ(σ) = ν'` are in bijection with the maps `Fin hid(Γ) → Herb`
(`residualGroundSubstFibreEquiv`), so they are infinitely many; each `Γ^σ` has the degree of `Γ`
and a residual isomorphic to `res(Γ)[ν']` (`degree_residualGrounding`, `residualTransportIso`);
and `Γ^σ ≅ Γ^τ` only if `τ` lies in the orbit of `σ` under the group `Aut Γ`
(`isIsomorphic_elementsMk_iff`), which is finite, so each class holds finitely many of them. -/
theorem infinite_classes_groundInteractions [Nonempty Symbol] [∀ x x' : I, Finite (x ⟶ x')]
    (Γ : X.InteractionGroupoid B R) (hΓ : (X.hiddenParameters Γ.obj Γ.val.1.pairs).Nonempty)
    (ν' : ((X.interactions B R).groundSubsts (groundTerms Symbol)).obj Γ) :
    (isoClass '' {b : (X.grounding (groundTerms Symbol)).InteractionGroupoid B R |
      ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.degree b =
          (X.interactions B R).toGroupoidOver.degree Γ ∧
        Nonempty (((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.proj.obj b ⟶
          ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.proj.obj
            (Functor.elementsMk _ Γ ν'))}).Infinite := by
  intro hfin
  have hN := X.solvable_of_mem Γ
  have : Nonempty (Fin (X.hiddenParameters Γ.obj Γ.val.1.pairs).card) :=
    ⟨⟨0, Finset.card_pos.2 hΓ⟩⟩
  have : Infinite {σ : (X.groundSolutions (groundTerms Symbol) B R).obj Γ //
      X.residualGroundSubst hN σ = ν'} :=
    Infinite.of_injective (X.residualGroundSubstFibreEquiv hN ν').symm
      (X.residualGroundSubstFibreEquiv hN ν').symm.injective
  have : Finite (Aut Γ) := by
    have := X.finite_hom_interactionGroupoid B R Γ Γ
    exact Finite.of_injective (fun α : Aut Γ => α.asIso.hom) fun α α' h => Aut.ext (Iso.ext h)
  let β : {σ : (X.groundSolutions (groundTerms Symbol) B R).obj Γ //
      X.residualGroundSubst hN σ = ν'} →
      IsoClasses ((X.grounding (groundTerms Symbol)).InteractionGroupoid B R) := fun σ =>
    isoClass ((X.groundInteractions (groundTerms Symbol) B R).obj (Functor.elementsMk _ Γ σ.1))
  refine Set.infinite_univ (α := {σ : (X.groundSolutions (groundTerms Symbol) B R).obj Γ //
      X.residualGroundSubst hN σ = ν'}) ((((hfin.subset
    (Set.range_subset_iff.2 fun σ => ?_)).preimage' (f := β) fun κ hκ => ?_)).subset
      fun σ _ => ⟨σ, rfl⟩)
  · let b := (X.groundInteractions (groundTerms Symbol) B R).obj (Functor.elementsMk _ Γ σ.1)
    have e : (X.residualGrounding B R).obj b = Functor.elementsMk _ Γ ν' :=
      congrArg (Functor.elementsMk _ Γ) σ.2
    exact ⟨b, ⟨(X.degree_residualGrounding b).symm, ⟨(X.residualTransportIso B R).inv.app b ≫
      eqToHom (congrArg ((X.interactions B R).grounding
        (groundTerms Symbol)).toGroupoidOver.proj.obj e)⟩⟩, rfl⟩
  · obtain ⟨σ, rfl⟩ := hκ
    refine ((Set.finite_range fun α : Aut Γ => α • σ.1).preimage
      Subtype.val_injective.injOn).subset fun τ hτ => ?_
    obtain ⟨m⟩ := isoClass_eq_iff.1 hτ
    exact (isIsomorphic_elementsMk_iff (X.groundSolutions (groundTerms Symbol) B R)).1
      ⟨(asIso ((X.groundInteractionsInverse (groundTerms Symbol) B R Set.Subset.rfl).map m)).symm⟩

variable (B R) in
/-- **No full functor from `Int_{B,R}(X^gr)` to `Int_{B,R}(X)^gr` keeps degrees and, up to
isomorphism, lists** (Theorem 6.7(4), its last sentence, widened), when there is a symbol, `X` has
finite hom-sets and is finite in each degree, and some interaction `Γ` has a hidden parameter.

This is a widening of the paper's statement, which excludes an equivalence over `Rcat` that keeps
degrees. It excludes every full functor `G`, in place of an equivalence, that keeps degrees with an
isomorphism `p(G(b)) ≅ p(b)` in `Rcat` at each object `b`, in place of a natural one. Fullness is
all that the argument needs. Between groupoids a full functor reflects isomorphism: the preimage
of an isomorphism `G(b) ≅ G(b')` is a morphism `b ⟶ b'` of a groupoid, hence invertible. So `G` is
injective on classes, and it would carry the infinitely many classes of `Int_{B,R}(X^gr)` of the
degree of `Γ` with residuals isomorphic to `res(Γ)[ν']` (`infinite_classes_groundInteractions`)
into the finitely many of `Int_{B,R}(X)^gr` with lists isomorphic to it
(`finite_classes_groundingInteractions`). -/
theorem not_full_of_hiddenParameter [Nonempty Symbol] [∀ x x' : I, Finite (x ⟶ x')]
    (hX : X.FiniteInEachDegree)
    (hΓ : ∃ Γ : X.InteractionGroupoid B R, (X.hiddenParameters Γ.obj Γ.val.1.pairs).Nonempty)
    (G : (X.grounding (groundTerms Symbol)).InteractionGroupoid B R ⥤
      ((X.interactions B R).groundSubsts (groundTerms Symbol)).Elements)
    (hdeg : ∀ b, ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.degree
        (G.obj b) = ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.degree b)
    (hP : ∀ b, Nonempty
      (((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.proj.obj (G.obj b) ≅
        ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.proj.obj b)) :
    ¬ G.Full := by
  intro hF
  obtain ⟨Γ, hΓ⟩ := hΓ
  obtain ⟨c⟩ := ‹Nonempty Symbol›
  let ν' : ((X.interactions B R).groundSubsts (groundTerms Symbol)).obj Γ :=
    fun _ => ⟨symbolTower c 0, symbolTower_mem c 0⟩
  let g : IsoClasses ((X.grounding (groundTerms Symbol)).InteractionGroupoid B R) →
      IsoClasses ((X.interactions B R).groundSubsts (groundTerms Symbol)).Elements :=
    Quotient.lift (fun b => isoClass (G.obj b)) fun _ _ ⟨e⟩ => isoClass_eq_iff.2 ⟨G.map e.hom⟩
  have hg : Function.Injective g := by
    rintro ⟨b⟩ ⟨b'⟩ h
    have h' : isoClass (G.obj b) = isoClass (G.obj b') := h
    obtain ⟨f⟩ := isoClass_eq_iff.1 h'
    exact isoClass_eq_iff.2 ⟨G.preimage f⟩
  refine X.infinite_classes_groundInteractions Γ hΓ ν' (Set.Finite.of_finite_image
    ((X.finite_classes_groundingInteractions B R hX ((X.interactions B R).toGroupoidOver.degree Γ)
      (((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.proj.obj
        (Functor.elementsMk _ Γ ν'))).subset ?_) hg.injOn)
  rintro _ ⟨_, ⟨b, ⟨hb, ⟨f⟩⟩, rfl⟩, rfl⟩
  obtain ⟨e⟩ := hP b
  exact ⟨G.obj b, ⟨(hdeg b).trans hb, ⟨e.hom ≫ f⟩⟩, rfl⟩

variable (B R) in
/-- **Theorem 6.7(4), its last sentence**, widened (with infinitely many positions, read with Lean's
principal unifier): when there is a symbol, `X` has finite hom-sets and is finite in each degree,
and some interaction of `Int_{B,R}(X)` has a hidden parameter, no full functor from
`Int_{B,R}(X^gr)` to `Int_{B,R}(X)^gr` keeps degrees and has an isomorphism of lists in `Rcat` at
each object, and no equivalence in either direction does that.

This is a widening of the paper's statement in two ways: full functors in place of equivalences,
and an isomorphism of lists at each object in place of an equivalence over `Rcat`. An equivalence
over `Rcat` that keeps degrees, as in the paper, is excluded, whether "over `Rcat`" is read as an
equality of the functors to `Rcat` or as a natural isomorphism, whose components are such
isomorphisms. -/
theorem groundings_not_equivalent [Nonempty Symbol] [∀ x x' : I, Finite (x ⟶ x')]
    (hX : X.FiniteInEachDegree)
    (hΓ : ∃ Γ : X.InteractionGroupoid B R, (X.hiddenParameters Γ.obj Γ.val.1.pairs).Nonempty) :
    (∀ G : (X.grounding (groundTerms Symbol)).InteractionGroupoid B R ⥤
        ((X.interactions B R).groundSubsts (groundTerms Symbol)).Elements,
      (∀ b, ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.degree (G.obj b) =
        ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.degree b) →
      (∀ b, Nonempty
        (((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.proj.obj (G.obj b) ≅
          ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.proj.obj b)) →
      ¬ G.Full ∧ ¬ G.IsEquivalence) ∧
    (∀ H : ((X.interactions B R).groundSubsts (groundTerms Symbol)).Elements ⥤
        (X.grounding (groundTerms Symbol)).InteractionGroupoid B R,
      (∀ y, ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.degree (H.obj y) =
        ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.degree y) →
      (∀ y, Nonempty
        (((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.proj.obj (H.obj y) ≅
          ((X.interactions B R).grounding (groundTerms Symbol)).toGroupoidOver.proj.obj y)) →
      ¬ H.IsEquivalence) := by
  refine ⟨fun G hdeg hP => ⟨X.not_full_of_hiddenParameter B R hX hΓ G hdeg hP,
    fun hE => X.not_full_of_hiddenParameter B R hX hΓ G hdeg hP hE.full⟩,
    fun H hdeg hP hE => ?_⟩
  refine X.not_full_of_hiddenParameter B R hX hΓ H.inv (fun b => ?_) (fun b => ?_) inferInstance
  · exact (hdeg _).symm.trans
      (((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.degree_eq_of_hom
        (H.objObjPreimageIso b).inv)
  · obtain ⟨e⟩ := hP (H.inv.obj b)
    exact ⟨e.symm ≪≫
      ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.proj.mapIso
        (H.objObjPreimageIso b)⟩

end NoEquivalence

end LabelledProgramme

end Contraction
