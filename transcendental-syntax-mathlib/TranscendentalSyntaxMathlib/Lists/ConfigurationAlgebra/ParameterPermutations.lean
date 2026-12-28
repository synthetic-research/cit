import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.HiddenParameters

/-!
# Isomorphisms permute the parameters

Paper II (Algebra) at main 53df42cb, Section 6.2, *Grounding*: Proposition 6.8 (ALG-079), *Hidden
parameters*, the second half of its item (3) and its item (4), *Isomorphisms permute the
parameters*, for the paper's programmes (`LabelledProgramme`, `LabelledProgrammes.lean`), the
groupoids `Int_{B,R}(X)` of `ProgrammeExecutions.lean` and the parameters of
`HiddenParameters.lean`. Item (5) is not proved here.

**How `θ` and `θ'` are read.** As in `HiddenParameters.lean`, with the principal unifiers that Lean
chooses (`LabelledProgramme.unifier`): `θ` of `E(Γ)` and `θ'` of `E(Γ')`, as the paper reads
`res(Γ)` and `res(Γ')` with chosen ones.

**The renaming `ρ_h`.** An isomorphism `h = (φ, g)` renames `Var_Γ` by
`ρ_h : y_v ↦ (y[ρ_{p(g_v)}])_{φ(v)}` (Section 6.2), with `ρ_{p(g_v)}` the renaming of `p(g_v)` in
`Rcat`, chosen by Lean and unique on the variables of the values
(`PlacedLabelledList.Hom.valueRenaming`). Lean's `ρ_h` (`variableMap`) fixes the numbers outside
`Var_Γ`; the statements read it on `Var_Γ`, which it maps onto `Var_{Γ'}`, carrying the value at
each occurrence `o` to the value at `h(o)` (`value_posMap`).

**Hypotheses.** Weights lie in any field. The paper states Proposition 6.8 for every solvable
interaction and its isomorphisms. Here an isomorphism of solvable interactions is a morphism of
families `f : F → F'` that carries a set `N` of links onto `N'`,
`N' = N.image (Sym2.map (posMap f))`, with `X.Solvable F N`, as every isomorphism of `Int_{B,R}(X)`
is (`pairs_eq_image`, `solvable_of_mem`); the lemmas that read `res(Γ)`, `Par_res(Γ)` or the hidden
parameters assume infinitely many positions, as in `HiddenParameters.lean`. The second half of (3)
(`card_hiddenParameters_eq_of_image`) and (4) but its clause on `res(h)` are proved for every such
isomorphism. The clause on `res(h)` is proved for the isomorphisms of `Int_{B,R}(X)`, where the
functor `res` is defined, and `card_hiddenParameters_eq` and `parameterBijection_spec` state the two
results there.

**Equality kinds.** "Onto" in (4), for `Par_res` and for the hidden parameters, is an equality of
finite sets (`valueVars_residual_eq_map`, `hiddenParameters_eq_map`); "`μ_{h'h} = μ_{h'} μ_h` as
maps" is an equality of bijections, so of functions on `Par(Γ)` (`parameterBijection_comp`); the
clause on `res(h)` is an equality of functions on `Par_res(Γ)`; and `Sol(h)(θν) = θ'(ν ∘ μ_h⁻¹)` is
an equality of ground solutions, kept by their components.

**Departures in form.**
* `μ_h` is a bijection of the finite sets `Par(Γ)` and `Par(Γ')` (`parameterBijection`), read on
  terms as `μ_h` on `Par(Γ)`, extended by the identity (`renameOn`), as `HiddenParameters.lean`
  reads a map `ν : Par(Γ) → Herb` as a substitution (`substOn`). This map of all the variables need
  not be injective, but the statements apply it only to the variables of the terms `y[θ]`, which
  lie in `Par(Γ)`. It is the restriction to `Par(Γ)` of the renaming `π` of the paper's proof, a
  permutation of all the variables, chosen (`parameterRenaming`, `parameterBijection_apply`); the
  images of `Par_res(Γ)` and of the hidden parameters are taken under `π`, which agrees with `μ_h`
  there.

* `renameOn` and `renameOn_of_mem`: a bijection of finite sets of variables, read on all the
  variables, extended by the identity.
* `variableMap`, `variableMap_pair`, `value_posMap`, `variableMap_mem`, `variableMap_injOn`,
  `exists_variableMap_eq`, `exists_perm_variableMap` and `variableMap_comp`: the renaming `ρ_h`.
* `arg_value_posMap_subst`, `solves_equations_image_iff`, `solvable_image`, `principal_comp`,
  `exists_unifier_variableMap` and `posMap_mem_pairSupport_iff`: `ρ_h` carries `E(Γ)` onto
  `E(Γ')`, and `ρ_h θ'` is a principal unifier of `E(Γ)`.
* `solvable_of_hom`, `eq_image_comp`, `parameterRenaming`, `unifier_variableMap`,
  `parameters_eq_map`, `parameterBijection` and `parameterBijection_apply`: the renaming `π` of the
  paper's proof and the bijection `μ_h`, which is `π` on `Par(Γ)`.
* `unifier_variableMap_iff`: **the first statement of Proposition 6.8(4)**: a bijection
  `μ : Par(Γ) → Par(Γ')` has `y[ρ_h][θ'] = y[θ][μ]` on `Var_Γ` exactly when it is
  `parameterBijection`.
* `value_posMap_subst`, `parameterRenaming_comp`, `parameterBijection_comp`,
  `valuesMap_solutionOfParameters`, `valueVars_residual_eq_map` and `hiddenParameters_eq_map`: the
  other clauses of Proposition 6.8(4) but the one on `res(h)`, for every isomorphism of solvable
  interactions.
* `card_hiddenParameters_eq_of_image`: **Proposition 6.8(3), its second half**, for every
  isomorphism of solvable interactions.
* `pairs_eq_image`, `parameterRenaming_eq_valueRenaming` and `groundSolutions_map_parametersEquiv`:
  an isomorphism of `Int_{B,R}(X)` carries the links onto the links, and the clauses on `res(h)` and
  on `Sol(h)`.
* `card_hiddenParameters_eq`: Proposition 6.8(3), its second half, for the isomorphisms of
  `Int_{B,R}(X)`.
* `parameterBijection_spec`: **Proposition 6.8(4)**, with its clause on `res(h)`, for the
  isomorphisms of `Int_{B,R}(X)`.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`Item.rename_rename`, `Item.rename_congr`, `Item.mem_vars_rename` and `exists_perm_extend`
(`Configuration.lean`); `groundTerms`, `substOn_of_mem`, `PlacedLabelledList.valueVars`,
`mem_valueVars_of_mem`, `Hom.valueRenaming`, `item_toEquiv`, `eq_valueRenaming_of_forall`,
`valueRenaming_mem`, `valueRenaming_symm_mem`, `valueRenaming_comp` and
`Term.eqOn_vars_of_rename_eq`, and `LabelledProgramme.groundSubsts` and `groundSolutions`
(`Grounding.lean`); `LabelledProgramme.occurrenceVars`,
`mem_occurrenceVars`, `mem_occurrenceVars_of_mem`, `pair_mem_occurrenceVars`, `parameters`,
`mem_parameters`, `mem_parameters_of_mem`, `valueVars_residual`, `mem_residualParametersOf`,
`hiddenParameters`, `parametersSubst`, `solutionOfParameters` and `parametersEquiv`
(`HiddenParameters.lean`); `PlacedLabelledList.Hom.toEquiv` and `Hom.comp` (`LabelledLists.lean`);
`LabelledProgramme` with `toGroupoidOver` and `toProgramme` (`LabelledProgrammes.lean`); `Item.arg`,
`Item.arg_subst` and `Item.vars_eq_arg_vars` (`Matching.lean`); `PlacedList.item` and
`Term.mem_vars_rename` (`PlacedConfiguration.lean`); `PlacedList.principal_unifier` and
`PlacedList.solves_equations_iff` (`PlacedContraction.lean`); `Label` and the field
`PlacedLabelledList.values` (`PlacedLabelledConfiguration.lean`);
`LabelledProgramme.InteractionGroupoid`, `residualFunctor`,
`residualFunctor_map_apply` and `solvable_of_mem` (`ProgrammeExecutions.lean`);
`IndexedFamily.instanceCode`, `instanceCode_injective`, `LabelledProgramme.list`, `value`,
`equations`, `Solvable`, `unifier`, `place`, `residual`, `residual_item` and
`mem_residual_positions` (`ProgrammeInteractions.lean`); and `exists_perm_of_principal`
(`Unifier.lean`). From `TranscendentalSyntaxMathlib/ContractionSystems/`: `pairSupport` and
`mem_pairSupport` (`ContractionSystem.lean`); `GroupoidOver.FamPos` and `posMap`
(`PlacedFamilies.lean`); and the field `Programme.toGroupoidOver` (`WeightedStaging.lean`). From
`TranscendentalSyntaxMathlib/Algebra/`: `IndexedFamily.posMap_injective`, `posEquiv`,
`image_posMap_comp`, `IndexedFamily.MarkedPairs.pairs` and
`IndexedFamily.PairProperty.val_eq_map_of_hom` (`FamilyComponents.lean`); `GroupoidOver.proj`
(`GroupoidsOver.lean`); and `IndexedFamily` with `Index`, `member`, `Hom.perm` and `Hom.map`;
`IndexedFamily.valuesMap` and `valuesMap_eq_iff` (`IndexedFamilies.lean`).
The core declarations used are `FiniteUnification.Principal`, `FiniteUnification.Solves`,
`Item.rename`, `Item.subst`, `Item.subst_comp`, `Item.subst_congr`, `Item.vars`, `Term`,
`Term.rename`, `Term.subst`, `Term.subst_comp`, `Term.subst_congr`, `Term.subst_var` and `Term.var`.
The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open TranscendentalSyntax CategoryTheory FiniteUnification

universe u v u' v'

/-! ## Bijections of finite sets of variables, read as renamings -/

/-- A bijection `μ : S → S'` of finite sets of variables, read on all the variables: `μ` on `S`,
extended by the identity. This map need not be injective, as a variable of `S'` outside `S` is
fixed and may also be an image; the statements apply it only to variables of `S`. -/
def renameOn {S S' : Finset ℕ} (μ : S ≃ S') : ℕ → ℕ :=
  fun y => if h : y ∈ S then μ ⟨y, h⟩ else y

/-- `renameOn μ` is `μ` on `S`. -/
theorem renameOn_of_mem {S S' : Finset ℕ} (μ : S ≃ S') {y : ℕ} (hy : y ∈ S) :
    renameOn μ y = μ ⟨y, hy⟩ :=
  dite_eq_left hy

namespace LabelledProgramme

variable {Symbol : Type u} {Pos : Type v} {k : Type*} [Field k] [DecidableEq Pos] {I : Type u'}
  [Groupoid.{v'} I] (X : LabelledProgramme k Symbol Pos I)

/-! ## The renaming `ρ_h` of the variables (Section 6.2) -/

section VariableMap

variable {F F' F'' : IndexedFamily.{u', 0} I}

/-- **The renaming `ρ_h`** of a morphism of families `h = (φ, g) : F → F'` (Section 6.2):
`ρ_h(y_v) := (y[ρ_{p(g_v)}])_{φ(v)}` at the variable `y_v` of each instance `v`, here
`Nat.pair (code v) y`, for each variable `y` of the values of `p(x_v)`, with `ρ_{p(g_v)}` the
renaming of the morphism `p(g_v)` of `Rcat` (`PlacedLabelledList.Hom.valueRenaming`); `ρ_h` fixes
every other number. -/
noncomputable def variableMap (f : F ⟶ F') : ℕ → ℕ := fun n =>
  if h : ∃ v, F.instanceCode v = n.unpair.1 ∧
      n.unpair.2 ∈ PlacedLabelledList.valueVars (X.list (F.member v)) then
    Nat.pair (F'.instanceCode (f.perm h.choose))
      (PlacedLabelledList.Hom.valueRenaming (X.toGroupoidOver.proj.map (f.map h.choose))
        n.unpair.2)
  else n

/-- `ρ_h` at the variable `y_v` of an instance `v`, for each variable `y` of the values of
`p(x_v)`: `ρ_h(y_v) = (y[ρ_{p(g_v)}])_{φ(v)}`. -/
theorem variableMap_pair (f : F ⟶ F') (v : F.Index) {y : ℕ}
    (hy : y ∈ PlacedLabelledList.valueVars (X.list (F.member v))) :
    X.variableMap f (Nat.pair (F.instanceCode v) y) =
      Nat.pair (F'.instanceCode (f.perm v))
        (PlacedLabelledList.Hom.valueRenaming (X.toGroupoidOver.proj.map (f.map v)) y) := by
  have hex : ∃ w, F.instanceCode w = (Nat.pair (F.instanceCode v) y).unpair.1 ∧
      (Nat.pair (F.instanceCode v) y).unpair.2 ∈
        PlacedLabelledList.valueVars (X.list (F.member w)) :=
    ⟨v, by rw [Nat.unpair_pair], by rw [Nat.unpair_pair]; exact hy⟩
  rw [variableMap, dite_eq_left hex]
  have hw : hex.choose = v :=
    F.instanceCode_injective (hex.choose_spec.1.trans (by rw [Nat.unpair_pair]))
  rw [hw, Nat.unpair_pair]

/-- `ρ_h` carries the value at each occurrence `o` to the value at its image `h(o)`
(Section 6.2). -/
theorem value_posMap (f : F ⟶ F') (o : X.toProgramme.toGroupoidOver.FamPos F) :
    X.value F' (X.toProgramme.toGroupoidOver.posMap f o) =
      (X.value F o).rename (X.variableMap f) := by
  calc X.value F' (X.toProgramme.toGroupoidOver.posMap f o)
      = (((X.list (F.member o.1)).values.item o.2).rename
          (PlacedLabelledList.Hom.valueRenaming (X.toGroupoidOver.proj.map (f.map o.1)))).rename
            (Nat.pair (F'.instanceCode (f.perm o.1))) :=
        congrArg (Item.rename (Nat.pair (F'.instanceCode (f.perm o.1))))
          (PlacedLabelledList.Hom.item_toEquiv (X.toGroupoidOver.proj.map (f.map o.1)) o.2)
    _ = (((X.list (F.member o.1)).values.item o.2).rename (Nat.pair (F.instanceCode o.1))).rename
          (X.variableMap f) := by
        rw [Item.rename_rename, Item.rename_rename]
        exact Item.rename_congr fun y hy =>
          (X.variableMap_pair f o.1 (PlacedLabelledList.mem_valueVars_of_mem o.2.2 hy)).symm

/-- `ρ_h` maps `Var_Γ` into `Var_{Γ'}`. -/
theorem variableMap_mem (f : F ⟶ F') {y : ℕ} (hy : y ∈ X.occurrenceVars F) :
    X.variableMap f y ∈ X.occurrenceVars F' := by
  obtain ⟨v, z, hz, rfl⟩ := X.mem_occurrenceVars.1 hy
  rw [X.variableMap_pair f v hz]
  exact X.pair_mem_occurrenceVars (f.perm v) (PlacedLabelledList.Hom.valueRenaming_mem _ hz)

/-- `ρ_h` is injective on `Var_Γ`. -/
theorem variableMap_injOn (f : F ⟶ F') : Set.InjOn (X.variableMap f) (X.occurrenceVars F) := by
  intro y hy y' hy' h
  obtain ⟨v, z, hz, rfl⟩ := X.mem_occurrenceVars.1 hy
  obtain ⟨v', z', hz', rfl⟩ := X.mem_occurrenceVars.1 hy'
  rw [X.variableMap_pair f v hz, X.variableMap_pair f v' hz'] at h
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  obtain rfl := f.perm.injective (F'.instanceCode_injective h1)
  rw [(PlacedLabelledList.Hom.valueRenaming _).injective h2]

/-- `ρ_h` maps `Var_Γ` onto `Var_{Γ'}`: every variable of `Var_{Γ'}` is the image of one of
`Var_Γ`. -/
theorem exists_variableMap_eq (f : F ⟶ F') {y' : ℕ} (hy' : y' ∈ X.occurrenceVars F') :
    ∃ y ∈ X.occurrenceVars F, X.variableMap f y = y' := by
  obtain ⟨v', z', hz', rfl⟩ := X.mem_occurrenceVars.1 hy'
  obtain ⟨v, rfl⟩ := f.perm.surjective v'
  have hz := PlacedLabelledList.Hom.valueRenaming_symm_mem
    (X.toGroupoidOver.proj.map (f.map v)) hz'
  exact ⟨_, X.pair_mem_occurrenceVars v hz,
    by rw [X.variableMap_pair f v hz, Equiv.apply_symm_apply]⟩

/-- `ρ_h`, read on `Var_Γ`, extends to a permutation of all the variables (the proof of
Proposition 6.8(4): "Extend `ρ_h` to a permutation of all the variables"). -/
theorem exists_perm_variableMap (f : F ⟶ F') :
    ∃ σ : Equiv.Perm ℕ, ∀ y ∈ X.occurrenceVars F, σ y = X.variableMap f y := by
  obtain ⟨σ, hσ, -⟩ := exists_perm_extend (S := X.occurrenceVars F)
    (V := X.occurrenceVars F ∪ X.occurrenceVars F') (f := X.variableMap f)
    Finset.subset_union_left (fun y hy => Finset.mem_union_right _ (X.variableMap_mem f hy))
    (X.variableMap_injOn f)
  exact ⟨σ, hσ⟩

/-- `ρ_{h'h} = ρ_{h'} ρ_h` as maps on `Var_Γ`, with `ρ_h` applied first; the paper writes it
`ρ_{h'h} = ρ_h ρ_{h'}`, in the order of substitutions (the proof that `Sol` is a functor). -/
theorem variableMap_comp (f : F ⟶ F') (f' : F' ⟶ F'') {y : ℕ} (hy : y ∈ X.occurrenceVars F) :
    X.variableMap (f ≫ f') y = X.variableMap f' (X.variableMap f y) := by
  obtain ⟨v, z, hz, rfl⟩ := X.mem_occurrenceVars.1 hy
  rw [X.variableMap_pair (f ≫ f') v hz, X.variableMap_pair f v hz,
    X.variableMap_pair f' (f.perm v) (PlacedLabelledList.Hom.valueRenaming_mem _ hz),
    show X.toGroupoidOver.proj.map ((f ≫ f').map v) =
        (X.toGroupoidOver.proj.map (f.map v)).comp (X.toGroupoidOver.proj.map (f'.map (f.perm v)))
      from X.toGroupoidOver.proj.map_comp (f.map v) (f'.map (f.perm v))]
  exact congrArg (Nat.pair _) (PlacedLabelledList.Hom.valueRenaming_comp _ _ hz)

end VariableMap

/-! ## Equations and principal unifiers along a morphism of families -/

section Unifiers

variable {F F' : IndexedFamily.{u', 0} I}

/-- The argument of the value at `h(o)` under `τ` is that of the value at `o` under `ρ_h τ`, for
every map `σ` that agrees with `ρ_h` on `Var_Γ`. -/
theorem arg_value_posMap_subst (f : F ⟶ F') {σ : ℕ → ℕ}
    (hσ : ∀ y ∈ X.occurrenceVars F, σ y = X.variableMap f y) (τ : ℕ → Term Symbol)
    (o : X.toProgramme.toGroupoidOver.FamPos F) :
    (Item.arg (X.value F' (X.toProgramme.toGroupoidOver.posMap f o))).subst τ =
      (Item.arg (X.value F o)).subst fun y => τ (σ y) := by
  rw [X.value_posMap, Item.rename, Item.arg_subst, Term.subst_comp]
  refine Term.subst_congr fun y hy => ?_
  have hy' : y ∈ (X.value F o).vars := by
    rw [Item.vars_eq_arg_vars]
    exact hy
  exact congrArg τ (hσ y (X.mem_occurrenceVars_of_mem o hy')).symm

/-- **`ρ_h` carries `E(Γ)` onto `E(Γ')`** (Section 6.2): `τ` unifies the equations of the links
moved by `h` exactly when `ρ_h τ` unifies `E(Γ)`. -/
theorem solves_equations_image_iff (f : F ⟶ F') {σ : ℕ → ℕ}
    (hσ : ∀ y ∈ X.occurrenceVars F, σ y = X.variableMap f y)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) (τ : ℕ → Term Symbol) :
    Solves (X.equations F' (N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))) τ ↔
      Solves (X.equations F N) fun y => τ (σ y) := by
  rw [equations, equations, PlacedList.solves_equations_iff, PlacedList.solves_equations_iff]
  constructor
  · intro h P hP o ho o' ho'
    exact (X.arg_value_posMap_subst f hσ τ o).symm.trans
      ((h _ (Finset.mem_image_of_mem _ hP) _ (Sym2.mem_map.2 ⟨o, ho, rfl⟩) _
        (Sym2.mem_map.2 ⟨o', ho', rfl⟩)).trans (X.arg_value_posMap_subst f hσ τ o'))
  · intro h P' hP' p hp q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨o, ho, rfl⟩ := Sym2.mem_map.1 hp
    obtain ⟨o', ho', rfl⟩ := Sym2.mem_map.1 hq
    exact (X.arg_value_posMap_subst f hσ τ o).trans
      ((h P hP o ho o' ho').trans (X.arg_value_posMap_subst f hσ τ o').symm)

/-- A morphism of families carries a solvable set of links to a solvable set of links. -/
theorem solvable_image (f : F ⟶ F') {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))}
    (hN : X.Solvable F N) :
    X.Solvable F' (N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f))) := by
  obtain ⟨σ, hσ⟩ := X.exists_perm_variableMap f
  obtain ⟨ρ, hρ⟩ := hN
  refine ⟨fun x => ρ (σ.symm x), (X.solves_equations_image_iff f hσ N _).2 ?_⟩
  simpa only [Equiv.symm_apply_apply] using hρ

/-- **`ρ_h θ'` is a principal unifier of `E(Γ)`** (the proof of Proposition 6.8(4)), with `ρ_h`
extended to a permutation `σ` of all the variables: a unifier `τ` of `E(Γ)` gives the unifier
`ρ_h⁻¹ τ` of `E(Γ')`, which is `θ' κ` for some `κ`, so that `τ = ρ_h θ' κ`. -/
theorem principal_comp (f : F ⟶ F') {σ : Equiv.Perm ℕ}
    (hσ : ∀ y ∈ X.occurrenceVars F, σ y = X.variableMap f y)
    {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))} {θ' : ℕ → Term Symbol}
    (hθ' : Principal
      (X.equations F' (N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))) θ') :
    Principal (X.equations F N) fun y => θ' (σ y) := by
  refine ⟨(X.solves_equations_image_iff f hσ N θ').1 hθ'.1, fun τ hτ => ?_⟩
  obtain ⟨κ, hκ⟩ := hθ'.2 (fun x => τ (σ.symm x))
    ((X.solves_equations_image_iff f hσ N _).2 (by simpa only [Equiv.symm_apply_apply] using hτ))
  exact ⟨κ, fun x => by simpa only [Equiv.symm_apply_apply] using hκ (σ x)⟩

/-- **`y[ρ_h][θ'] = y[θ][π]` for a permutation `π`** (the proof of Proposition 6.8(4)): by Paper I's
Lemma "Principal unifiers" (`exists_perm_of_principal`), applied to `θ` and `ρ_h θ'`. -/
theorem exists_unifier_variableMap (f : F ⟶ F')
    {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))}
    {N' : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F'))}
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) :
    ∃ π : Equiv.Perm ℕ, ∀ y ∈ X.occurrenceVars F,
      X.unifier F' N' (X.variableMap f y) = (X.unifier F N y).rename π := by
  subst hf
  obtain ⟨σ, hσ⟩ := X.exists_perm_variableMap f
  obtain ⟨π, hπ⟩ := exists_perm_of_principal (PlacedList.principal_unifier hN)
    (X.principal_comp f hσ (PlacedList.principal_unifier (X.solvable_image f hN)))
    (X.occurrenceVars F)
  exact ⟨π, fun y hy => (congrArg (X.unifier F' _) (hσ y hy)).symm.trans (hπ y hy)⟩

/-- A morphism of families keeps the occurrences that no link holds, for the links it moves. -/
theorem posMap_mem_pairSupport_iff (f : F ⟶ F')
    {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))}
    {o : X.toProgramme.toGroupoidOver.FamPos F} :
    X.toProgramme.toGroupoidOver.posMap f o ∈
        pairSupport (N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f))) ↔
      o ∈ pairSupport N := by
  rw [mem_pairSupport, mem_pairSupport]
  constructor
  · rintro ⟨P', hP', ho⟩
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨o₁, ho₁, h₁⟩ := Sym2.mem_map.1 ho
    obtain rfl := IndexedFamily.posMap_injective f h₁
    exact ⟨P, hP, ho₁⟩
  · rintro ⟨P, hP, ho⟩
    exact ⟨_, Finset.mem_image_of_mem _ hP, Sym2.mem_map.2 ⟨o, ho, rfl⟩⟩

end Unifiers

/-! ## The bijection `μ_h` of the parameters (Proposition 6.8(4)) -/

section ParameterBijection

variable {F F' F'' : IndexedFamily.{u', 0} I}
  {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))}
  {N' : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F'))}
  {N'' : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F''))} {f : F ⟶ F'} {f' : F' ⟶ F''}

/-- The target of an isomorphism of a solvable interaction is solvable. -/
theorem solvable_of_hom (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) : X.Solvable F' N' :=
  hf ▸ X.solvable_image f hN

/-- The links moved by `h'h` are those moved by `h` and then by `h'`. -/
theorem eq_image_comp (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hf' : N'' = N'.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f'))) :
    N'' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap (f ≫ f'))) :=
  hf'.trans (hf ▸ (IndexedFamily.image_posMap_comp f f' N).symm)

open Classical in
/-- **The renaming `π`** of the proof of Proposition 6.8(4): a permutation of the variables with
`y[ρ_h][θ'] = y[θ][π]` for every `y ∈ Var_Γ`, chosen; one exists for an isomorphism of a solvable
interaction (`exists_unifier_variableMap`), and `μ_h` is its restriction to `Par(Γ)`
(`parameterBijection`). -/
noncomputable def parameterRenaming (f : F ⟶ F')
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F)))
    (N' : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F'))) : Equiv.Perm ℕ :=
  if h : ∃ π : Equiv.Perm ℕ, ∀ y ∈ X.occurrenceVars F,
      X.unifier F' N' (X.variableMap f y) = (X.unifier F N y).rename π then h.choose else 1

/-- **The defining property of `π`**: `y[ρ_h][θ'] = y[θ][π]` for every `y ∈ Var_Γ`, for an
isomorphism of a solvable interaction; the later proofs on `π` and `μ_h` start from it. -/
theorem unifier_variableMap
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) {y : ℕ} (hy : y ∈ X.occurrenceVars F) :
    X.unifier F' N' (X.variableMap f y) =
      (X.unifier F N y).rename (X.parameterRenaming f N N') := by
  have h := X.exists_unifier_variableMap f hf hN
  rw [parameterRenaming, dite_eq_left h]
  exact h.choose_spec y hy

/-- `π` maps `Par(Γ)` onto `Par(Γ')`: these are the variables of the terms `y[θ]`, `y ∈ Var_Γ`,
and of the terms `y[ρ_h][θ'] = y[θ][π]`, as `y[ρ_h]` runs over `Var_{Γ'}`. -/
theorem parameters_eq_map
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) :
    X.parameters F' N' = (X.parameters F N).map (X.parameterRenaming f N N').toEmbedding := by
  ext w'
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_parameters]
  constructor
  · rintro ⟨y', hy', hw'⟩
    obtain ⟨y, hy, rfl⟩ := X.exists_variableMap_eq f hy'
    rw [X.unifier_variableMap hf hN hy, Term.mem_vars_rename] at hw'
    obtain ⟨w, hw, rfl⟩ := hw'
    exact ⟨w, ⟨y, hy, hw⟩, rfl⟩
  · rintro ⟨w, ⟨y, hy, hw⟩, rfl⟩
    refine ⟨X.variableMap f y, X.variableMap_mem f hy, ?_⟩
    rw [X.unifier_variableMap hf hN hy]
    exact Term.mem_vars_rename.2 ⟨w, hw, rfl⟩

/-- **The bijection `μ_h : Par(Γ) → Par(Γ')`** of an isomorphism `h` (Proposition 6.8(4)): the
restriction of the renaming `π` (`parameterRenaming`) to `Par(Γ)`. -/
noncomputable def parameterBijection
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) : X.parameters F N ≃ X.parameters F' N' :=
  (X.parameterRenaming f N N').subtypeEquiv fun w => by
    rw [X.parameters_eq_map hf hN]
    exact (Finset.mem_map' _).symm

/-- `μ_h` is `π` on `Par(Γ)`. -/
theorem parameterBijection_apply
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) (w : X.parameters F N) :
    (X.parameterBijection hf hN w : ℕ) = X.parameterRenaming f N N' w :=
  rfl

/-- **Proposition 6.8(4), its first statement**: for an isomorphism `h : Γ → Γ'` of a solvable
interaction, there is exactly one bijection `μ_h : Par(Γ) → Par(Γ')` with
`y[ρ_h][θ'] = y[θ][μ_h]` for every `y ∈ Var_Γ`, `μ_h` read on terms as `μ_h` on `Par(Γ)`, extended
by the identity (`renameOn`), and it is `parameterBijection`: a bijection `μ` has the property
exactly when it is `parameterBijection`, since any such `μ` agrees with `π` on the variables of
each `y[θ]`. -/
theorem unifier_variableMap_iff
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) (μ : X.parameters F N ≃ X.parameters F' N') :
    (∀ y ∈ X.occurrenceVars F,
      X.unifier F' N' (X.variableMap f y) = (X.unifier F N y).rename (renameOn μ)) ↔
      μ = X.parameterBijection hf hN := by
  constructor
  · intro hμ
    refine Equiv.ext fun w => Subtype.ext ?_
    obtain ⟨y, hy, hw⟩ := X.mem_parameters.1 w.2
    have h := Term.eqOn_vars_of_rename_eq
      ((hμ y hy).symm.trans (X.unifier_variableMap hf hN hy)) w hw
    rw [renameOn_of_mem μ w.2] at h
    exact h
  · rintro rfl y hy
    rw [X.unifier_variableMap hf hN hy]
    exact Term.subst_congr fun w hw => congrArg Term.var
      (renameOn_of_mem (X.parameterBijection hf hN) (X.mem_parameters_of_mem hy hw)).symm

/-- The value at `h(o)` under `θ'` is the value at `o` under `θ`, renamed by `π`:
`e[ρ_h][θ'] = e[θ][π]`. -/
theorem value_posMap_subst
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) (o : X.toProgramme.toGroupoidOver.FamPos F) :
    (X.value F' (X.toProgramme.toGroupoidOver.posMap f o)).subst (X.unifier F' N') =
      ((X.value F o).subst (X.unifier F N)).rename (X.parameterRenaming f N N') := by
  simp only [X.value_posMap, TranscendentalSyntax.Item.rename,
    TranscendentalSyntax.Item.subst_comp, Term.subst_var]
  exact Item.subst_congr fun y hy =>
    X.unifier_variableMap hf hN (X.mem_occurrenceVars_of_mem o hy)

/-- `π_{h'h} = π_{h'} π_h` on `Par(Γ)`: both satisfy the defining property of `μ_{h'h}`. -/
theorem parameterRenaming_comp
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hf' : N'' = N'.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f')))
    (hN : X.Solvable F N) {w : ℕ} (hw : w ∈ X.parameters F N) :
    X.parameterRenaming (f ≫ f') N N'' w =
      X.parameterRenaming f' N' N'' (X.parameterRenaming f N N' w) := by
  obtain ⟨y, hy, hwy⟩ := X.mem_parameters.1 hw
  refine Term.eqOn_vars_of_rename_eq
    (g := fun w => X.parameterRenaming f' N' N'' (X.parameterRenaming f N N' w)) ?_ w hwy
  rw [← X.unifier_variableMap (X.eq_image_comp hf hf') hN hy, X.variableMap_comp f f' hy,
    X.unifier_variableMap hf' (X.solvable_of_hom hf hN) (X.variableMap_mem f hy),
    X.unifier_variableMap hf hN hy]
  simp only [TranscendentalSyntax.Term.rename, Term.subst_comp, Term.subst_var]

/-- **`μ_{h'h} = μ_{h'} μ_h` as maps** (Proposition 6.8(4)): an equality of bijections
`Par(Γ) → Par(Γ'')`. -/
theorem parameterBijection_comp
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hf' : N'' = N'.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f')))
    (hN : X.Solvable F N) :
    X.parameterBijection (X.eq_image_comp hf hf') hN =
      (X.parameterBijection hf hN).trans (X.parameterBijection hf' (X.solvable_of_hom hf hN)) :=
  Equiv.ext fun w => Subtype.ext (X.parameterRenaming_comp hf hf' hN w.2)

/-- **`Sol(h)(θν) = θ'(ν ∘ μ_h⁻¹)`** (Proposition 6.8(4)), for a morphism of families, on the
components: `Sol(h)` moves the ground solution `θν` of `Γ` to the ground solution of `Γ'` of the map
`ν ∘ μ_h⁻¹ : Par(Γ') → Herb`. -/
theorem valuesMap_solutionOfParameters
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) (ν : X.parameters F N → groundTerms Symbol) :
    IndexedFamily.valuesMap (X.groundSubsts (groundTerms Symbol)) f (X.solutionOfParameters ν) =
      X.solutionOfParameters (ν ∘ (X.parameterBijection hf hN).symm) := by
  refine (IndexedFamily.valuesMap_eq_iff _).2 fun v => funext fun z' => Subtype.ext ?_
  have hz := PlacedLabelledList.Hom.valueRenaming_symm_mem
    (X.toGroupoidOver.proj.map (f.map v)) z'.2
  have hy := X.pair_mem_occurrenceVars v hz
  have hρ : X.variableMap f (Nat.pair (F.instanceCode v)
      ((PlacedLabelledList.Hom.valueRenaming (X.toGroupoidOver.proj.map (f.map v))).symm z')) =
        Nat.pair (F'.instanceCode (f.perm v)) z' := by
    rw [X.variableMap_pair f v hz, Equiv.apply_symm_apply]
  show X.parametersSubst ν (Nat.pair (F.instanceCode v)
      ((PlacedLabelledList.Hom.valueRenaming (X.toGroupoidOver.proj.map (f.map v))).symm z')) =
    X.parametersSubst (ν ∘ (X.parameterBijection hf hN).symm)
      (Nat.pair (F'.instanceCode (f.perm v)) z')
  rw [← hρ]
  simp only [parametersSubst]
  rw [X.unifier_variableMap hf hN hy]
  simp only [TranscendentalSyntax.Term.rename, Term.subst_comp, Term.subst_var]
  refine Term.subst_congr fun w hw => ?_
  have hw' := X.mem_parameters_of_mem hy hw
  rw [substOn_of_mem _ ν hw', substOn_of_mem _ _
    (show X.parameterRenaming f N N' w ∈ X.parameters F' N' from
      (X.parameterBijection hf hN ⟨w, hw'⟩).2)]
  exact congrArg (fun z => (ν z : Term Symbol))
    ((X.parameterBijection hf hN).symm_apply_eq.2 (Subtype.ext rfl)).symm

variable [Infinite Pos]

/-- **`μ_h` maps `Par_res(Γ)` onto `Par_res(Γ')`** (Proposition 6.8(4)), an equality of finite sets:
an unlinked occurrence `o` goes to the unlinked occurrence `h(o)`, and the residual values there
are `e[θ]` and `e[ρ_h][θ'] = e[θ][π]`. -/
theorem valueVars_residual_eq_map
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) :
    (X.residual F' N').valueVars =
      (X.residual F N).valueVars.map (X.parameterRenaming f N N').toEmbedding := by
  subst hf
  ext w'
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, valueVars_residual, mem_residualParametersOf]
  constructor
  · rintro ⟨o', ho', hw'⟩
    obtain ⟨o, rfl⟩ : ∃ o, X.toProgramme.toGroupoidOver.posMap f o = o' :=
      (IndexedFamily.posEquiv _ f).surjective o'
    rw [X.value_posMap_subst rfl hN, Item.mem_vars_rename] at hw'
    obtain ⟨w, hw, rfl⟩ := hw'
    exact ⟨w, ⟨o, (X.posMap_mem_pairSupport_iff f).not.1 ho', hw⟩, rfl⟩
  · rintro ⟨w, ⟨o, ho, hw⟩, rfl⟩
    refine ⟨X.toProgramme.toGroupoidOver.posMap f o,
      (X.posMap_mem_pairSupport_iff f).not.2 ho, ?_⟩
    rw [X.value_posMap_subst rfl hN]
    exact Item.mem_vars_rename.2 ⟨w, hw, rfl⟩

/-- **`μ_h` maps the hidden parameters onto the hidden parameters** (Proposition 6.8(4)), an
equality of finite sets, being a bijection that maps `Par_res(Γ)` onto `Par_res(Γ')`. -/
theorem hiddenParameters_eq_map
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) :
    X.hiddenParameters F' N' =
      (X.hiddenParameters F N).map (X.parameterRenaming f N N').toEmbedding := by
  simp only [hiddenParameters]
  rw [X.parameters_eq_map hf hN, X.valueVars_residual_eq_map hf hN, Finset.map_sdiff]

/-- **Proposition 6.8(3), its second half**, for every isomorphism of solvable interactions:
isomorphic interactions have the same number of hidden parameters, an equality of natural numbers
(the paper's proof: "For isomorphic interactions, apply (4)"). -/
theorem card_hiddenParameters_eq_of_image
    (hf : N' = N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
    (hN : X.Solvable F N) :
    (X.hiddenParameters F' N').card = (X.hiddenParameters F N).card := by
  rw [X.hiddenParameters_eq_map hf hN, Finset.card_map]

end ParameterBijection

/-! ## The isomorphisms of `Int_{B,R}(X)` -/

section InteractionGroupoid

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}
  {Γ Γ' : X.InteractionGroupoid B R}

/-- The links of the target of an isomorphism of `Int_{B,R}(X)` are the images of those of its
source. -/
theorem pairs_eq_image (h : Γ ⟶ Γ') :
    Γ'.val.1.pairs =
      Γ.val.1.pairs.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap h.hom)) :=
  congrArg IndexedFamily.MarkedPairs.pairs (IndexedFamily.PairProperty.val_eq_map_of_hom h)

/-- **`μ_h` is, on `Par_res(Γ)`, the renaming of the values that comes with `res(h)`**
(Proposition 6.8(4)), an equality of functions on `Par_res(Γ)`: `π` carries the value of `res(Γ)` at
each position to the value of `res(Γ')` at its image under `res(h)`, and the renaming of `res(h)` is
unique on the variables of the values (`PlacedLabelledList.Hom.eq_valueRenaming_of_forall`). -/
theorem parameterRenaming_eq_valueRenaming (h : Γ ⟶ Γ') {w : ℕ}
    (hw : w ∈ (X.residual Γ.obj Γ.val.1.pairs).valueVars) :
    X.parameterRenaming h.hom Γ.val.1.pairs Γ'.val.1.pairs w =
      PlacedLabelledList.Hom.valueRenaming ((X.residualFunctor B R).map h) w := by
  refine PlacedLabelledList.Hom.eq_valueRenaming_of_forall _ (fun r => ?_) hw
  obtain ⟨o, ho, hr⟩ := mem_residual_positions.1 r.2
  obtain rfl : r = ⟨X.place Γ.obj o, mem_residual_positions.2 ⟨o, ho, rfl⟩⟩ :=
    Subtype.ext hr.symm
  show (X.residual Γ'.obj Γ'.val.1.pairs).values.item
      (PlacedLabelledList.Hom.toEquiv ((X.residualFunctor B R).map h)
        ⟨X.place Γ.obj o, mem_residual_positions.2 ⟨o, ho, rfl⟩⟩ : Pos) =
    ((X.residual Γ.obj Γ.val.1.pairs).values.item (X.place Γ.obj o)).rename
      (X.parameterRenaming h.hom Γ.val.1.pairs Γ'.val.1.pairs)
  rw [X.residualFunctor_map_apply h o ho, residual_item, residual_item]
  exact X.value_posMap_subst (X.pairs_eq_image h) (X.solvable_of_mem Γ) o

/-- **`Sol(h)(θν) = θ'(ν ∘ μ_h⁻¹)`** (Proposition 6.8(4)) for an isomorphism `h : Γ → Γ'` of
`Int_{B,R}(X)`, an equality of ground solutions, kept by their components. -/
theorem groundSolutions_map_parametersEquiv (h : Γ ⟶ Γ')
    (ν : X.parameters Γ.obj Γ.val.1.pairs → groundTerms Symbol) :
    (X.groundSolutions (groundTerms Symbol) B R).map h
        (X.parametersEquiv (X.solvable_of_mem Γ) ν) =
      X.parametersEquiv (X.solvable_of_mem Γ')
        (ν ∘ (X.parameterBijection (X.pairs_eq_image h) (X.solvable_of_mem Γ)).symm) :=
  Subtype.ext (X.valuesMap_solutionOfParameters (X.pairs_eq_image h) (X.solvable_of_mem Γ) ν)

/-- Proposition 6.8(3), its second half, for an isomorphism of `Int_{B,R}(X)`
(`card_hiddenParameters_eq_of_image` holds for every isomorphism of solvable interactions). -/
theorem card_hiddenParameters_eq (h : Γ ⟶ Γ') :
    (X.hiddenParameters Γ'.obj Γ'.val.1.pairs).card =
      (X.hiddenParameters Γ.obj Γ.val.1.pairs).card :=
  X.card_hiddenParameters_eq_of_image (X.pairs_eq_image h) (X.solvable_of_mem Γ)

/-- **Proposition 6.8(4)**, *isomorphisms permute the parameters*, for an isomorphism
`h : Γ → Γ'` of `Int_{B,R}(X)`, read with Lean's unifiers `θ` and `θ'`: exactly one bijection
`μ_h : Par(Γ) → Par(Γ')` has `y[ρ_h][θ'] = y[θ][μ_h]` on `Var_Γ`, `parameterBijection`, which is `π`
on `Par(Γ)`; through `π`, it maps `Par_res(Γ)` onto `Par_res(Γ')`, where it is the renaming of
`res(h)`, and the hidden parameters onto the hidden parameters; `μ_{h'h} = μ_{h'} μ_h`; and
`Sol(h)(θν) = θ'(ν ∘ μ_h⁻¹)`. The clauses other than the one on `res(h)` hold for every isomorphism
of solvable interactions, by the lemmas that the proof cites. -/
theorem parameterBijection_spec (h : Γ ⟶ Γ') :
    (∀ μ : X.parameters Γ.obj Γ.val.1.pairs ≃ X.parameters Γ'.obj Γ'.val.1.pairs,
      (∀ y ∈ X.occurrenceVars Γ.obj, X.unifier Γ'.obj Γ'.val.1.pairs (X.variableMap h.hom y) =
        (X.unifier Γ.obj Γ.val.1.pairs y).rename (renameOn μ)) ↔
        μ = X.parameterBijection (X.pairs_eq_image h) (X.solvable_of_mem Γ)) ∧
    (∀ w : X.parameters Γ.obj Γ.val.1.pairs,
      (X.parameterBijection (X.pairs_eq_image h) (X.solvable_of_mem Γ) w : ℕ) =
        X.parameterRenaming h.hom Γ.val.1.pairs Γ'.val.1.pairs w) ∧
    (X.residual Γ'.obj Γ'.val.1.pairs).valueVars =
      (X.residual Γ.obj Γ.val.1.pairs).valueVars.map
        (X.parameterRenaming h.hom Γ.val.1.pairs Γ'.val.1.pairs).toEmbedding ∧
    (∀ w ∈ (X.residual Γ.obj Γ.val.1.pairs).valueVars,
      X.parameterRenaming h.hom Γ.val.1.pairs Γ'.val.1.pairs w =
        PlacedLabelledList.Hom.valueRenaming ((X.residualFunctor B R).map h) w) ∧
    X.hiddenParameters Γ'.obj Γ'.val.1.pairs =
      (X.hiddenParameters Γ.obj Γ.val.1.pairs).map
        (X.parameterRenaming h.hom Γ.val.1.pairs Γ'.val.1.pairs).toEmbedding ∧
    (∀ {Γ'' : X.InteractionGroupoid B R} (h' : Γ' ⟶ Γ''),
      X.parameterBijection (X.pairs_eq_image (h ≫ h')) (X.solvable_of_mem Γ) =
        (X.parameterBijection (X.pairs_eq_image h) (X.solvable_of_mem Γ)).trans
          (X.parameterBijection (X.pairs_eq_image h') (X.solvable_of_mem Γ'))) ∧
    ∀ ν : X.parameters Γ.obj Γ.val.1.pairs → groundTerms Symbol,
      (X.groundSolutions (groundTerms Symbol) B R).map h
          (X.parametersEquiv (X.solvable_of_mem Γ) ν) =
        X.parametersEquiv (X.solvable_of_mem Γ')
          (ν ∘ (X.parameterBijection (X.pairs_eq_image h) (X.solvable_of_mem Γ)).symm) :=
  ⟨X.unifier_variableMap_iff (X.pairs_eq_image h) (X.solvable_of_mem Γ),
    X.parameterBijection_apply (X.pairs_eq_image h) (X.solvable_of_mem Γ),
    X.valueVars_residual_eq_map (X.pairs_eq_image h) (X.solvable_of_mem Γ),
    fun _ hw => X.parameterRenaming_eq_valueRenaming h hw,
    X.hiddenParameters_eq_map (X.pairs_eq_image h) (X.solvable_of_mem Γ),
    fun h' => X.parameterBijection_comp (X.pairs_eq_image h) (X.pairs_eq_image h')
      (X.solvable_of_mem Γ),
    X.groundSolutions_map_parametersEquiv h⟩

end InteractionGroupoid

end LabelledProgramme

end Contraction
