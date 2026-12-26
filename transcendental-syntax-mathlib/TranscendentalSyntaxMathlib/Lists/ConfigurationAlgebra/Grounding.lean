import Mathlib.CategoryTheory.Endomorphism
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.GroundConfigurations
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ProgrammeExecutions

/-!
# Grounding

Paper II (Algebra) at main 53df42cb, Section 6.2, *Grounding*: Definition 6.6(1) (ALG-077), the
grounding `X^gr` of a programme; the ground solutions, the functor `Sol` and the interactions
`Γ^σ`, defined before Theorem 6.7; and Theorem 6.7 (ALG-078), *Grounding*, its items (1) and (2),
for the paper's programmes (`LabelledProgramme`, Definition 4.6, `LabelledProgrammes.lean`) and
the groupoids `Int_{B,R}(X)` of `ProgrammeExecutions.lean`. Items (3) and (4) and the sentence on
ground labels are not proved here.

**The paper's case and an extension.** The ground substitutions take their values in a set `U`
of terms. The paper's set `Herb` of ground terms is `groundTerms`, and the main theorems,
`groundInteractions_isomorphism` and `groundInteractions_classes`, are stated at `U = Herb`. The
same statements for every set `U` of ground terms, `groundInteractions_isomorphism_of_subset` and
`groundInteractions_classes_of_subset`, are an extension: they give items (1) and (2) in the form
of Proposition 6.12(1) (ALG-083), with `Gr_U`, `X^{gr,U}` and `Sol_U` in place of `Gr`, `X^gr`
and `Sol`, without its hypotheses that `X` is flat and finite in each degree. The functor
`(Γ, σ) ↦ Γ^σ` is defined, and is full and faithful, for every set `U` of terms; its inverse
needs `U ⊆ Herb`, since only then do the ground values have a unifier exactly when they are equal.

**Hypotheses.** Weights lie in any field `k`, while Paper II fixes a field of characteristic 0
(Section 2, *The algebras*): this widens the statements, as do hom-sets that may be infinite.
Positions are drawn from an infinite type `Pos` with decidable equality. The paper has no type of
positions: each labelled list sits on finite positions of its own. `Infinite Pos` is a hypothesis
of the encoding, inherited from `InteractionGroupoid` and `interactions`, which place every family
in `Pos`; it costs nothing, since every programme has a copy on infinitely many positions. Items
(1) and (2) need neither a nonempty set of symbols, nor an infinite `Herb`, nor finiteness in each
degree; these enter only items (3) and (4).

**Equality kinds.** Item (1) is an isomorphism of groupoids that keeps weights and degrees, not a
map over `Rcat`: the paper gives `∫Sol` no functor to `Rcat`. It holds on the nose: the functor
`groundInteractions` and the functor `groundInteractionsInverse` compose to the identity functors,
as equalities of functors, and weights and degrees agree by definition. Item (2) is about
isomorphism classes (`IsIsomorphic`), the orbits and the stabilisers of the action
`α • σ := Sol(α)(σ)` of `Aut Γ` on `Sol(Γ)` (`autMulAction`, read with Mathlib's
`MulAction.orbit` and `MulAction.stabilizer`), and an isomorphism of groups `Aut(Γ^σ) ≃* Stab(σ)`.
Lean puts the residual of each family on the positions that a placement chosen for the family
gives it (`ProgrammeInteractions.lean`). The family of `Γ^σ` has the instances of `Γ`, and each
of its members sits on the positions of the corresponding member of `Γ`, since substitution keeps
positions; so the placement chosen for `Γ^σ` is the one chosen for `Γ`, by definition
(`placement_groundFamily`, proved by `rfl`), and `res(Γ^σ)` has the positions and the labels of
`res(Γ)`, by definition (`residual_groundFamily_positions` and `residual_groundFamily_label`).
Items (3) and (4), not proved here, compare their values; items (1) and (2) read no residual.

**Departures in form.** A ground solution is kept by its components: the paper's
`σ : Var_Γ → Herb` is the family `(σ_v)_v` of the ground substitutions `σ_v(y) := σ(y_v)` of the
lists `p(x_v)`, which determines `σ`, since the variables `y_v` of distinct instances are distinct
(`y_v` is `Nat.pair (code v) y`, as in `ProgrammeInteractions.lean`); `solutionSubst` gives `σ`
back as a substitution, and `IsGroundSolution` asks it to solve `E(Γ)`. The renaming `ρ_s` of a
morphism `s` of labelled lists is chosen (`valueRenaming`); it is unique on the variables of the
values (`eq_valueRenaming_of_forall`), which are all that `Gr(s)(ν) := ρ_s⁻¹ ν` reads.

* `groundTerms`: the set `Herb` of the terms with no variable.
* `PlacedLabelledList.valueVars`, `substOf` and `groundInstance`: the ground substitutions
  `ν ∈ Gr_U(L)` and the ground instances `L[ν]` (Definition 6.6).
* `PlacedLabelledList.Hom.valueRenaming`, `groundMap`, `item_groundInstance_toEquiv`, `groundHom`
  and `LabelledLists.groundSubsts`: the functor `Gr_U : Rcat → Set`, `Gr(s)(ν) := ρ_s⁻¹ ν`, and
  `s` as a morphism `L[ν] → L'[Gr(s)(ν)]`, since `e_r[ρ_s][ρ_s⁻¹ ν] = e_r[ν]`.
* `LabelledProgramme.grounding`: **Definition 6.6(1)**, the grounding `X^{gr,U}`, a programme on
  the groupoid of elements of `Gr_U ∘ p` (`groundSubsts`), with the lists `p(x)[ν]`
  (`groundingProj`), the weights `w(x)`, the degrees `n(x)` and the requirement `Req(X)`.
* `solutionSubst`, `groundValue`, `IsGroundSolution`, `isGroundSolution_iff` and
  `groundSolutions`: the ground solutions and the functor `Sol_U : Int_{B,R}(X) → Set`,
  `Sol(h)(σ) := ρ_h⁻¹ σ`, componentwise through `IndexedFamily.valuesMap`.
* `groundFamily`, `acceptedOn_groundFamily` and `acceptedOn_groundFamily_iff`: the interaction
  `Γ^σ` and its acceptance, the first statement of Theorem 6.7(1).
* `placement_groundFamily`, `place_groundFamily`, `residual_groundFamily_positions` and
  `residual_groundFamily_label`: `Γ^σ` has the placement of `Γ`, so `res(Γ^σ)` has the positions
  and the labels of `res(Γ)`, by definition.
* `groundInteractions`, `groundInteractionsFullyFaithful` and `groundInteractionsInverse`: the
  functor `∫Sol_U → Int_{B,R}(X^{gr,U})`, which sends a morphism to the same isomorphism, is full
  and faithful, and has an inverse when `U ⊆ Herb`.
* `groundInteractions_isomorphism`: **Theorem 6.7(1)**, at `U = Herb`;
  `groundInteractions_isomorphism_of_subset`: the same for every `U ⊆ Herb`, an extension.
* `autMulAction`, `isIsomorphic_elementsMk_iff`, `exists_isIsomorphic_elementsMk` and
  `autElementsMkMulEquiv`: in the category of elements of a functor `G` to sets, two elements over
  an object `c` are isomorphic exactly when one orbit of `Aut c` on `G(c)` holds both, and the
  automorphisms of `(c, s)` form the stabiliser of `s`.
* `forgetGround`, `isIsomorphic_forgetGround_iff`, `isIsomorphic_groundInteractions_iff`,
  `groundClass`, `groundClassesEquiv` and `autGroundInteractionsMulEquiv`: the classes of
  `Int_{B,R}(X^{gr,U})` over the class of `Γ`, in bijection with the orbits of `Aut Γ` on
  `Sol_U(Γ)`, and the automorphism groups `Stab(σ)`.
* `groundInteractions_classes`: **Theorem 6.7(2)**, at `U = Herb`;
  `groundInteractions_classes_of_subset`: the same for every `U ⊆ Herb`, an extension.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`Item.mem_vars_rename`, `Item.rename_id` and `Item.rename_rename` (`Configuration.lean`);
`Item.rename_of_vars_eq_nil` and `Item.subst_of_vars_eq_nil` (`GroundConfigurations.lean`);
`LabelledLists`, `PlacedLabelledList.Hom` with its fields, `PlacedLabelledList.Hom.id`,
`Hom.comp` and `Hom.ext` (`LabelledLists.lean`); `GroupoidOver.listLabels`, `LabelledProgramme`
with its fields and `LabelledProgramme.toProgramme` (`LabelledProgrammes.lean`); `Item.arg` and
`Item.arg_subst` (`Matching.lean`); `PlacedList.positions`, `PlacedList.item` and
`PlacedList.subst` (`PlacedConfiguration.lean`); `PlacedList.solves_equations_iff`
(`PlacedContraction.lean`); `Item.isInstance_subst`, `Item.IsInstance.trans`, `Label` and
`PlacedLabelledList` with its fields (`PlacedLabelledConfiguration.lean`);
`LabelledProgramme.InteractionGroupoid` and `interactions` (`ProgrammeExecutions.lean`); and
`IndexedFamily.instanceCode`, `IndexedFamily.instanceCode_injective`, `LabelledProgramme.list`,
`value`, `equations`, `Solvable`, `AcceptedOn`, `place` and `residual`
(`ProgrammeInteractions.lean`). From `TranscendentalSyntaxMathlib/ContractionSystems/`:
`GroupoidOver.FamPos`, `posMap` and `placement` (`PlacedFamilies.lean`); and the field
`Programme.toGroupoidOver` and `presented_mono` (`WeightedStaging.lean`). From
`TranscendentalSyntaxMathlib/Algebra/`:
`IndexedFamily.MarkedPairs.mk`, `MarkedPairs.ext`, `MarkedPairs.pairs` and
`PairProperty.val_eq_map_of_hom` (`FamilyComponents.lean`); `GroupoidOver` with its fields
(`GroupoidsOver.lean`); and `IndexedFamily` with `mk` and its fields, and `IndexedFamily.Hom.mk`,
`Hom.perm` and `Hom.map` (`IndexedFamilies.lean`). The core declarations used are
`FiniteUnification.Solves`, `Item`, `Item.literal`, `Item.literal.inj`, `Item.mem_vars_subst`,
`Item.rename`, `Item.subst`, `Item.subst_comp`, `Item.subst_congr`, `Item.term`, `Item.term.inj`,
`Item.vars`, `Literal.arg`, `Literal.rename`, `Term`, `Term.pair`, `Term.pair.inj`, `Term.rename`,
`Term.subst_var`, `Term.symbol`, `Term.var`, `Term.var.inj` and `Term.vars`. The lists give the
declarations that the code writes; the module's terms also contain others, which are not listed:
instances, fields and constructors that Lean fills in, and declarations in the statements of those
listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open TranscendentalSyntax CategoryTheory FiniteUnification

universe u v u' v' w t

/-! ## Renamings and ground terms -/

section Renaming

variable {Symbol : Type u}

/-- **The ground terms** `Herb` (Paper II, Definition 6.6): the terms with no variable, as a set;
`GroundTerm` (`GroundConfigurations.lean`) is the same set as a subtype. -/
def groundTerms (Symbol : Type u) : Set (Term Symbol) := {t | t.vars = []}

/-- Two renamings that agree on a term agree on its variables. -/
theorem Term.eqOn_vars_of_rename_eq {f g : ℕ → ℕ} :
    ∀ {t : Term Symbol}, t.rename f = t.rename g → ∀ y ∈ t.vars, f y = g y
  | .var x, h, y, hy => by
    have h' : Term.var (f x) = Term.var (g x) := h
    simp only [Term.vars, List.mem_singleton] at hy
    subst hy
    exact Term.var.inj h'
  | .symbol _, _, y, hy => by simp [Term.vars] at hy
  | .pair a b, h, y, hy => by
    have h' : Term.pair (a.rename f) (b.rename f) = Term.pair (a.rename g) (b.rename g) := h
    simp only [Term.vars, List.mem_append] at hy
    rcases hy with hy | hy
    · exact Term.eqOn_vars_of_rename_eq (Term.pair.inj h').1 y hy
    · exact Term.eqOn_vars_of_rename_eq (Term.pair.inj h').2 y hy

/-- Two renamings that agree on an expression agree on its variables. -/
theorem Item.eqOn_vars_of_rename_eq {f g : ℕ → ℕ} {e : Item Symbol} (h : e.rename f = e.rename g) :
    ∀ y ∈ e.vars, f y = g y := by
  cases e with
  | term t =>
    have h' : Item.term (t.rename f) = Item.term (t.rename g) := h
    exact Term.eqOn_vars_of_rename_eq (Item.term.inj h')
  | literal a =>
    have h' : Item.literal (a.rename f) = Item.literal (a.rename g) := h
    exact Term.eqOn_vars_of_rename_eq (congrArg Literal.arg (Item.literal.inj h'))

/-- Renaming the variables `y` of an expression by `y ↦ Nat.pair c y` and reading them back by
`Nat.unpair` gives the expression again. -/
theorem Item.subst_unpair_rename_pair (c : ℕ) (e : Item Symbol) :
    (e.rename (Nat.pair c)).subst (fun n => .var n.unpair.2) = e := by
  rw [Item.rename, Item.subst_comp]
  refine (Item.subst_congr (σ := Term.var) fun y _ => ?_).trans (Item.rename_id e)
  simp only [Term.subst_var, Nat.unpair_pair]

end Renaming

/-! ## Ground substitutions of a labelled list (Definition 6.6) -/

namespace PlacedLabelledList

variable {Symbol : Type u} {Pos : Type v}

/-- The variables of the values of a labelled list. -/
def valueVars (L : PlacedLabelledList Symbol Pos) : Finset ℕ :=
  L.values.positions.biUnion fun p => (L.values.item p).vars.toFinset

theorem mem_valueVars {L : PlacedLabelledList Symbol Pos} {y : ℕ} :
    y ∈ L.valueVars ↔ ∃ p ∈ L.values.positions, y ∈ (L.values.item p).vars := by
  simp only [valueVars, Finset.mem_biUnion, List.mem_toFinset]

theorem mem_valueVars_of_mem {L : PlacedLabelledList Symbol Pos} {p : Pos}
    (hp : p ∈ L.values.positions) {y : ℕ} (hy : y ∈ (L.values.item p).vars) : y ∈ L.valueVars :=
  mem_valueVars.2 ⟨p, hp, hy⟩

variable (U : Set (Term Symbol))

/-- A ground substitution `ν ∈ Gr_U(L)`, a map from the variables of the values of `L` to `U`,
read as a substitution that fixes every other variable. -/
noncomputable def substOf (L : PlacedLabelledList Symbol Pos) (ν : L.valueVars → U) :
    ℕ → Term Symbol :=
  fun y => if h : y ∈ L.valueVars then (ν ⟨y, h⟩ : Term Symbol) else .var y

theorem substOf_of_mem (L : PlacedLabelledList Symbol Pos) (ν : L.valueVars → U) {y : ℕ}
    (hy : y ∈ L.valueVars) : L.substOf U ν y = ν ⟨y, hy⟩ :=
  dite_eq_left hy

/-- **The ground instance** `L[ν]` of a labelled list (Definition 6.6): the list `L` with `ν`
applied to its values and its labels kept. -/
noncomputable def groundInstance (L : PlacedLabelledList Symbol Pos) (ν : L.valueVars → U) :
    PlacedLabelledList Symbol Pos where
  values := L.values.subst (L.substOf U ν)
  label := L.label
  isInstance p hp := (Item.isInstance_subst _ _).trans (L.isInstance p hp)

variable {K K' K'' : PlacedLabelledList Symbol Pos}

namespace Hom

/-- **The renaming** `ρ_s` of a morphism `s` of labelled lists: one renaming that carries the value
at each position `r` to the value at `s(r)`, chosen; it is unique on the variables of the values
(`eq_valueRenaming_of_forall`). -/
noncomputable def valueRenaming (s : Hom K K') : Equiv.Perm ℕ :=
  Classical.choose s.exists_rename

theorem item_toEquiv (s : Hom K K') (r : K.values.positions) :
    K'.values.item (s.toEquiv r) = (K.values.item r).rename s.valueRenaming :=
  Classical.choose_spec s.exists_rename r

/-- Every renaming that carries the values of `K` to those of `K'` along `s` agrees with `ρ_s` on
the variables of the values of `K`. -/
theorem eq_valueRenaming_of_forall (s : Hom K K') {σ : Equiv.Perm ℕ}
    (hσ : ∀ r : K.values.positions, K'.values.item (s.toEquiv r) = (K.values.item r).rename σ)
    {y : ℕ} (hy : y ∈ K.valueVars) : σ y = s.valueRenaming y := by
  obtain ⟨p, hp, hy⟩ := mem_valueVars.1 hy
  exact Item.eqOn_vars_of_rename_eq ((hσ ⟨p, hp⟩).symm.trans (s.item_toEquiv ⟨p, hp⟩)) y hy

theorem valueRenaming_mem (s : Hom K K') {y : ℕ} (hy : y ∈ K.valueVars) :
    s.valueRenaming y ∈ K'.valueVars := by
  obtain ⟨p, hp, hy⟩ := mem_valueVars.1 hy
  refine mem_valueVars.2 ⟨s.toEquiv ⟨p, hp⟩, (s.toEquiv ⟨p, hp⟩).2, ?_⟩
  rw [s.item_toEquiv]
  exact Item.mem_vars_rename.2 ⟨y, hy, rfl⟩

theorem valueRenaming_symm_mem (s : Hom K K') {y' : ℕ} (hy' : y' ∈ K'.valueVars) :
    s.valueRenaming.symm y' ∈ K.valueVars := by
  obtain ⟨p', hp', hy'⟩ := mem_valueVars.1 hy'
  have hr : (s.toEquiv (s.toEquiv.symm ⟨p', hp'⟩) : Pos) = p' := by
    rw [Equiv.apply_symm_apply]
  rw [← hr, s.item_toEquiv] at hy'
  obtain ⟨y, hy, rfl⟩ := Item.mem_vars_rename.1 hy'
  rw [Equiv.symm_apply_apply]
  exact mem_valueVars.2 ⟨_, (s.toEquiv.symm ⟨p', hp'⟩).2, hy⟩

theorem valueRenaming_id (K : PlacedLabelledList Symbol Pos) {y : ℕ} (hy : y ∈ K.valueVars) :
    (Hom.id K).valueRenaming y = y :=
  ((Hom.id K).eq_valueRenaming_of_forall (σ := 1) (fun r => by
    rw [Equiv.Perm.coe_one, Item.rename_id]
    rfl) hy).symm

theorem valueRenaming_comp (s : Hom K K') (t : Hom K' K'') {y : ℕ} (hy : y ∈ K.valueVars) :
    (s.comp t).valueRenaming y = t.valueRenaming (s.valueRenaming y) := by
  refine ((s.comp t).eq_valueRenaming_of_forall (σ := t.valueRenaming * s.valueRenaming)
    (fun r => ?_) hy).symm
  show K''.values.item (t.toEquiv (s.toEquiv r)) = _
  rw [t.item_toEquiv, s.item_toEquiv, Item.rename_rename, Equiv.Perm.coe_mul]

end Hom

/-- **The map `Gr(s)`** of a morphism `s : K → K'` (Definition 6.6): `Gr(s)(ν) := ρ_s⁻¹ ν`, the
ground substitution `y' ↦ ν(ρ_s⁻¹(y'))` of `K'`. -/
noncomputable def groundMap (s : Hom K K') (ν : K.valueVars → U) : K'.valueVars → U :=
  fun y' => ν ⟨s.valueRenaming.symm y', s.valueRenaming_symm_mem y'.2⟩

theorem substOf_groundMap_valueRenaming (s : Hom K K') (ν : K.valueVars → U) {y : ℕ}
    (hy : y ∈ K.valueVars) :
    K'.substOf U (groundMap U s ν) (s.valueRenaming y) = K.substOf U ν y := by
  rw [substOf_of_mem U _ _ (s.valueRenaming_mem hy), substOf_of_mem U _ _ hy]
  exact congrArg (fun z => ((ν z : U) : Term Symbol))
    (Subtype.ext (s.valueRenaming.symm_apply_apply y))

/-- The value of `K'[Gr(s)(ν)]` at `s(r)` is that of `K[ν]` at `r`: `e_r[ρ_s][ρ_s⁻¹ν] = e_r[ν]`. -/
theorem item_groundInstance_toEquiv (s : Hom K K') (ν : K.valueVars → U)
    (r : K.values.positions) :
    (K'.groundInstance U (groundMap U s ν)).values.item (s.toEquiv r) =
      (K.groundInstance U ν).values.item r := by
  show (K'.values.item (s.toEquiv r)).subst (K'.substOf U (groundMap U s ν)) =
    (K.values.item r).subst (K.substOf U ν)
  rw [s.item_toEquiv, Item.rename, Item.subst_comp]
  refine Item.subst_congr fun y hy => ?_
  rw [Term.subst_var]
  exact substOf_groundMap_valueRenaming U s ν (mem_valueVars_of_mem r.2 hy)

theorem groundMap_id (ν : K.valueVars → U) : groundMap U (Hom.id K) ν = ν := by
  funext y'
  refine congrArg ν (Subtype.ext ?_)
  show (Hom.id K).valueRenaming.symm y' = y'
  rw [Equiv.symm_apply_eq]
  exact (Hom.valueRenaming_id K y'.2).symm

theorem groundMap_comp (s : Hom K K') (t : Hom K' K'') (ν : K.valueVars → U) :
    groundMap U (s.comp t) ν = groundMap U t (groundMap U s ν) := by
  funext y''
  refine congrArg ν (Subtype.ext ?_)
  show (s.comp t).valueRenaming.symm y'' = s.valueRenaming.symm (t.valueRenaming.symm y'')
  rw [Equiv.symm_apply_eq,
    Hom.valueRenaming_comp s t (s.valueRenaming_symm_mem (t.valueRenaming_symm_mem y''.2)),
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A morphism `s : K → K'` is a morphism `K[ν] → K'[ν']` when `Gr(s)(ν) = ν'`, with the
identity renaming of the values (Definition 6.6). -/
noncomputable def groundHom (s : Hom K K') {ν : K.valueVars → U} {ν' : K'.valueVars → U}
    (h : groundMap U s ν = ν') : Hom (K.groundInstance U ν) (K'.groundInstance U ν') where
  toEquiv := s.toEquiv
  exists_rename := ⟨1, fun r => by
    subst h
    rw [Equiv.Perm.coe_one, Item.rename_id]
    exact item_groundInstance_toEquiv U s ν r⟩
  label_renaming := s.label_renaming

end PlacedLabelledList

variable {Symbol : Type u} {Pos : Type v}

/-- **The functor `Gr_U : Rcat → Set`** (Definition 6.6, with the values of the ground
substitutions in a set `U` of terms; the paper's `Gr` is `Gr_U` for `U = Herb`,
`groundTerms`): a labelled list `L` goes to its ground substitutions with values in `U`, the maps
from the variables of its values to `U`, and a morphism `s` to `Gr(s)(ν) := ρ_s⁻¹ ν`. -/
noncomputable def LabelledLists.groundSubsts (U : Set (Term Symbol)) :
    LabelledLists Symbol Pos ⥤ Type u where
  obj L := PlacedLabelledList.valueVars L → U
  map s := ↾(PlacedLabelledList.groundMap U s)
  map_id _ := ConcreteCategory.hom_ext _ _ fun ν => PlacedLabelledList.groundMap_id U ν
  map_comp s t := ConcreteCategory.hom_ext _ _ fun ν => PlacedLabelledList.groundMap_comp U s t ν

/-! ## Families of values -/

namespace IndexedFamily

variable {Y : Type u'} [Groupoid.{v'} Y] (G : Y ⥤ Type w) {F F' F'' : IndexedFamily.{u', t} Y}

/-- The family of values `(G(g_{φ⁻¹(v')})(s_{φ⁻¹(v')}))_{v'}` that a morphism `(φ, g)` of families
carries a family of values `(s_v)_v` to. -/
noncomputable def valuesMap (f : F ⟶ F') (s : ∀ v, G.obj (F.member v)) :
    ∀ v', G.obj (F'.member v') :=
  fun v' => G.map (f.map (f.perm.symm v') ≫
    eqToHom (congrArg F'.member (f.perm.apply_symm_apply v'))) (s (f.perm.symm v'))

/-- A morphism `(φ, g)` carries the value at `v` to `G(g_v)` of it, at `φ(v)`. -/
theorem valuesMap_perm (f : F ⟶ F') (s : ∀ v, G.obj (F.member v)) (v : F.Index) :
    valuesMap G f s (f.perm v) = G.map (f.map v) (s v) := by
  have key : ∀ w (hw : w = v), G.map (f.map w ≫ eqToHom (congrArg F'.member (congrArg f.perm hw)))
      (s w) = G.map (f.map v) (s v) := by
    rintro w rfl
    simp
  exact key _ (f.perm.symm_apply_apply v)

theorem valuesMap_eq_iff {f : F ⟶ F'} {s : ∀ v, G.obj (F.member v)}
    {s' : ∀ v', G.obj (F'.member v')} :
    valuesMap G f s = s' ↔ ∀ v, G.map (f.map v) (s v) = s' (f.perm v) := by
  constructor
  · rintro rfl v
    exact (valuesMap_perm G f s v).symm
  · intro h
    funext v'
    obtain ⟨v, rfl⟩ := f.perm.surjective v'
    rw [valuesMap_perm, h]

theorem valuesMap_id (s : ∀ v, G.obj (F.member v)) : valuesMap G (𝟙 F) s = s :=
  (valuesMap_eq_iff G).2 fun v => Functor.map_id_apply G (F.member v) (s v)

theorem valuesMap_comp (f : F ⟶ F') (g : F' ⟶ F'') (s : ∀ v, G.obj (F.member v)) :
    valuesMap G (f ≫ g) s = valuesMap G g (valuesMap G f s) :=
  (valuesMap_eq_iff G).2 fun v => by
    show G.map (f.map v ≫ g.map (f.perm v)) (s v) =
      valuesMap G g (valuesMap G f s) (g.perm (f.perm v))
    rw [valuesMap_perm, valuesMap_perm, Functor.map_comp_apply]

end IndexedFamily

/-! ## Automorphisms of the objects of a category of elements -/

section ElementsAut

variable {C : Type u'} [Category.{v'} C] (G : C ⥤ Type w)

/-- **The action of the automorphisms of an object `c` on `G(c)`**, for a functor `G` to sets:
`α • s := G(α)(s)`. Used as a local instance. Mathlib's
`CategoryTheory.PreGaloisCategory.autMulFiber` has the same formula for functors to `FintypeCat`.
-/
abbrev autMulAction (c : C) : MulAction (Aut c) (G.obj c) where
  smul α s := G.map α.asIso.hom s
  one_smul s := by
    show G.map (Aut.asIso 1).hom s = s
    rw [Aut.one_asIso, Iso.refl_hom, Functor.map_id_apply]
  mul_smul α β s := by
    show G.map (α * β).asIso.hom s = G.map α.asIso.hom (G.map β.asIso.hom s)
    rw [Aut.mul_asIso, Iso.trans_hom, Functor.map_comp_apply]

attribute [local instance] autMulAction

theorem autMulAction_smul {c : C} (α : Aut c) (s : G.obj c) : α • s = G.map α.asIso.hom s :=
  rfl

/-- Two elements over the same object `c` are isomorphic exactly when an automorphism of `c`
carries one to the other: they lie in one orbit of `Aut c`. -/
theorem isIsomorphic_elementsMk_iff {c : C} {s s' : G.obj c} :
    IsIsomorphic (G.elementsMk c s) (G.elementsMk c s') ↔ s' ∈ MulAction.orbit (Aut c) s := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨Aut.of ((Functor.Elements.π G).mapIso e), e.hom.map_val⟩
  · rintro ⟨α, h⟩
    exact ⟨Functor.Elements.isoMk α.asIso h⟩

/-- An element over an object isomorphic to `c` is isomorphic to an element over `c`. -/
theorem exists_isIsomorphic_elementsMk {c : C} (b : G.Elements) (h : IsIsomorphic b.obj c) :
    ∃ s : G.obj c, IsIsomorphic b (G.elementsMk c s) := by
  obtain ⟨e⟩ := h
  exact ⟨G.map e.hom b.val, ⟨Functor.Elements.isoMk e rfl⟩⟩

/-- **The automorphisms of an element `(c, s)` are the stabiliser of `s` in `Aut c`.** This
generalises Mathlib's `CategoryTheory.ActionCategory.stabilizerIsoEnd` from action categories to
categories of elements. -/
def autElementsMkMulEquiv (c : C) (s : G.obj c) :
    Aut (G.elementsMk c s) ≃* MulAction.stabilizer (Aut c) s where
  toFun β := ⟨Aut.of ((Functor.Elements.π G).mapIso β.asIso), β.asIso.hom.map_val⟩
  invFun α := Aut.of (Functor.Elements.isoMk α.1.asIso α.2)
  left_inv _ := Aut.ext (Iso.ext (Functor.Elements.hom_ext rfl))
  right_inv _ := Subtype.ext (Aut.ext (Iso.ext rfl))
  map_mul' β γ := Subtype.ext (Aut.ext (Iso.ext (by
    rw [Subgroup.coe_mul, Aut.mul_asIso, Aut.mul_asIso]
    rfl)))

end ElementsAut

/-! ## The grounding of a programme (Definition 6.6(1)) -/

namespace LabelledProgramme

variable {k : Type*} [Field k] [DecidableEq Pos] {I : Type u'} [Groupoid.{v'} I]
  (X : LabelledProgramme k Symbol Pos I) (U : Set (Term Symbol))

/-- The functor `Gr_U ∘ p : X → Set`, whose groupoid of elements has the objects `(x, ν)` of the
grounding. -/
noncomputable abbrev groundSubsts : I ⥤ Type u :=
  X.toGroupoidOver.proj ⋙ LabelledLists.groundSubsts U

/-- The labelled lists `p(x)[ν]` of the grounding, and the bijections `p(g)`. -/
noncomputable def groundingProj : (X.groundSubsts U).Elements ⥤ LabelledLists Symbol Pos where
  obj y := PlacedLabelledList.groundInstance U (X.list y.obj) y.val
  map g := PlacedLabelledList.groundHom U (X.toGroupoidOver.proj.map g.hom) g.map_val
  map_id y := PlacedLabelledList.Hom.ext
    (by
      have h := congrArg PlacedLabelledList.Hom.toEquiv (X.toGroupoidOver.proj.map_id y.obj)
      exact h)
  map_comp f g := PlacedLabelledList.Hom.ext
    (by
      have h := congrArg PlacedLabelledList.Hom.toEquiv (X.toGroupoidOver.proj.map_comp f.hom g.hom)
      exact h)

/-- The grounding over `Rcat`, with the weights and degrees of `X`. -/
noncomputable def groundingOver :
    GroupoidOver (LabelledLists Symbol Pos) k (X.groundSubsts U).Elements where
  proj := X.groundingProj U
  weight y := X.toGroupoidOver.weight y.obj
  degree y := X.toGroupoidOver.degree y.obj
  weight_eq_of_hom g := X.toGroupoidOver.weight_eq_of_hom g.hom
  degree_eq_of_hom g := X.toGroupoidOver.degree_eq_of_hom g.hom

/-- The labels of the grounding are labels of `X`. -/
theorem listLabels_groundingOver_subset :
    (X.groundingOver U).listLabels ⊆ X.toGroupoidOver.listLabels := by
  rintro _ ⟨y, r, hr, rfl⟩
  exact ⟨y.obj, r, hr, rfl⟩

/-- **The grounding** `X^{gr,U}` of a programme (Definition 6.6(1), with the values of the ground
substitutions in a set `U` of terms; the paper's `X^gr` is `X^{gr,U}` for `U = Herb`,
`groundTerms`): the groupoid of elements of `Gr_U ∘ p`, whose objects are the pairs `(x, ν)` of an
object `x` of `X` and `ν ∈ Gr_U(p(x))` and whose morphisms `g : (x, ν) → (x', ν')` are the
morphisms `g : x → x'` of `X` with `Gr_U(p(g))(ν) = ν'`, with the list `p(x)[ν]`, the bijection
`p(g)`, the weight `w(x)`, the degree `n(x)` and the requirement `Req(X)`. -/
noncomputable def grounding : LabelledProgramme k Symbol Pos (X.groundSubsts U).Elements where
  toGroupoidOver := X.groundingOver U
  requirement := X.requirement
  one_le_degree y := X.one_le_degree y.obj
  presented_labels_subset :=
    (LinearContractionSystem.presented_mono (X.listLabels_groundingOver_subset U)).trans
      X.presented_labels_subset

/-! ## Ground solutions (Section 6.2, before Theorem 6.7) -/

section Solutions

variable {F F' : IndexedFamily.{u', 0} I}

/-- **The substitution `σ` of a family of ground substitutions** `(s_v)_v`, `s_v ∈ Gr_U(p(x_v))`:
`σ(y_v) := s_v(y)` at the variable `y_v` of each instance `v`, here `Nat.pair (code v) y`, for each
variable `y` of the values of `p(x_v)`; `σ` fixes every other variable. The paper's ground
solutions are maps `σ : Var_Γ → U`, read as substitutions; they are the substitutions of the
families `(σ_v)_v`, `σ_v(y) := σ(y_v)`, since distinct instances have distinct variables. -/
noncomputable def solutionSubst (F : IndexedFamily.{u', 0} I)
    (s : ∀ v, (X.groundSubsts U).obj (F.member v)) : ℕ → Term Symbol := fun n =>
  if h : ∃ v, F.instanceCode v = n.unpair.1 ∧
      n.unpair.2 ∈ PlacedLabelledList.valueVars (X.list (F.member v)) then
    (s h.choose ⟨n.unpair.2, h.choose_spec.2⟩ : Term Symbol)
  else .var n

theorem solutionSubst_pair (F : IndexedFamily.{u', 0} I)
    (s : ∀ v, (X.groundSubsts U).obj (F.member v)) (v : F.Index) {y : ℕ}
    (hy : y ∈ PlacedLabelledList.valueVars (X.list (F.member v))) :
    X.solutionSubst U F s (Nat.pair (F.instanceCode v) y) = s v ⟨y, hy⟩ := by
  have hex : ∃ w, F.instanceCode w = (Nat.pair (F.instanceCode v) y).unpair.1 ∧
      (Nat.pair (F.instanceCode v) y).unpair.2 ∈
        PlacedLabelledList.valueVars (X.list (F.member w)) :=
    ⟨v, by rw [Nat.unpair_pair], by rw [Nat.unpair_pair]; exact hy⟩
  rw [solutionSubst, dite_eq_left hex]
  have hw : hex.choose = v :=
    F.instanceCode_injective (hex.choose_spec.1.trans (by rw [Nat.unpair_pair]))
  have key : ∀ (w : F.Index), w = v → ∀ (z : ℕ), z = y →
      ∀ (hz : z ∈ PlacedLabelledList.valueVars (X.list (F.member w))),
        (s w ⟨z, hz⟩ : Term Symbol) = s v ⟨y, hy⟩ := by
    rintro w rfl z rfl hz
    rfl
  exact key _ hw _ (by rw [Nat.unpair_pair]) _

/-- **The ground value** at an occurrence `o = (v, r)` of a family under a family of ground
substitutions: the value of `p(x_v)[s_v]` at `r`. -/
noncomputable def groundValue (F : IndexedFamily.{u', 0} I)
    (s : ∀ v, (X.groundSubsts U).obj (F.member v)) (o : X.toProgramme.toGroupoidOver.FamPos F) :
    Item Symbol :=
  (PlacedLabelledList.groundInstance U (X.list (F.member o.1)) (s o.1)).values.item o.2

/-- The substitution of a family of ground substitutions turns the value `e_o` at each occurrence
into its ground value. -/
theorem value_subst_solutionSubst (F : IndexedFamily.{u', 0} I)
    (s : ∀ v, (X.groundSubsts U).obj (F.member v)) (o : X.toProgramme.toGroupoidOver.FamPos F) :
    (X.value F o).subst (X.solutionSubst U F s) = X.groundValue U F s o := by
  show (((X.list (F.member o.1)).values.item o.2).rename (Nat.pair (F.instanceCode o.1))).subst
      (X.solutionSubst U F s) =
    ((X.list (F.member o.1)).values.item o.2).subst
      (PlacedLabelledList.substOf U (X.list (F.member o.1)) (s o.1))
  rw [Item.rename, Item.subst_comp]
  refine Item.subst_congr fun y hy => ?_
  have hy' : y ∈ PlacedLabelledList.valueVars (X.list (F.member o.1)) :=
    PlacedLabelledList.mem_valueVars_of_mem o.2.2 hy
  rw [Term.subst_var, X.solutionSubst_pair U F s o.1 hy']
  exact (PlacedLabelledList.substOf_of_mem U _ _ hy').symm

/-- **A ground solution** of an interaction with the family `F` and the links `N`: a family of
ground substitutions whose substitution `σ` solves `E(Γ)`, `t[σ] = u[σ]` for the equation
`t ≐ u` of each link. -/
def IsGroundSolution (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F)))
    (s : ∀ v, (X.groundSubsts U).obj (F.member v)) : Prop :=
  Solves (X.equations F N) (X.solutionSubst U F s)

/-- A family of ground substitutions is a ground solution exactly when the ground values at the
two occurrences of each link have the same argument. -/
theorem isGroundSolution_iff {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))}
    {s : ∀ v, (X.groundSubsts U).obj (F.member v)} :
    X.IsGroundSolution U F N s ↔ ∀ P ∈ N, ∀ o ∈ P, ∀ o' ∈ P,
      Item.arg (X.groundValue U F s o) = Item.arg (X.groundValue U F s o') := by
  rw [IsGroundSolution, equations, PlacedList.solves_equations_iff]
  refine forall₂_congr fun P _ => forall₂_congr fun o _ => forall₂_congr fun o' _ => ?_
  rw [← Item.arg_subst, ← Item.arg_subst]
  exact iff_of_eq (congrArg₂ _ (congrArg Item.arg (X.value_subst_solutionSubst U F s o))
    (congrArg Item.arg (X.value_subst_solutionSubst U F s o')))

/-- A morphism of families carries the ground value at an occurrence to the ground value at its
image, for the family of ground substitutions it carries the family to. -/
theorem groundValue_posMap (f : F ⟶ F') (s : ∀ v, (X.groundSubsts U).obj (F.member v))
    (o : X.toProgramme.toGroupoidOver.FamPos F) :
    X.groundValue U F' (IndexedFamily.valuesMap (X.groundSubsts U) f s)
        (X.toProgramme.toGroupoidOver.posMap f o) =
      X.groundValue U F s o := by
  show (PlacedLabelledList.groundInstance U (X.list (F'.member (f.perm o.1)))
      (IndexedFamily.valuesMap (X.groundSubsts U) f s (f.perm o.1))).values.item
        (PlacedLabelledList.Hom.toEquiv (X.toGroupoidOver.proj.map (f.map o.1)) o.2) = _
  rw [IndexedFamily.valuesMap_perm]
  exact PlacedLabelledList.item_groundInstance_toEquiv U (X.toGroupoidOver.proj.map (f.map o.1))
    (s o.1) o.2

/-- A morphism of families carries the ground solutions of a set of links to the ground solutions
of its image. -/
theorem IsGroundSolution.image (f : F ⟶ F')
    {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))}
    {s : ∀ v, (X.groundSubsts U).obj (F.member v)} (h : X.IsGroundSolution U F N s) :
    X.IsGroundSolution U F' (N.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap f)))
      (IndexedFamily.valuesMap (X.groundSubsts U) f s) := by
  rw [isGroundSolution_iff] at h ⊢
  intro P' hP' o₁' ho₁' o₂' ho₂'
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
  obtain ⟨o₁, ho₁, rfl⟩ := Sym2.mem_map.1 ho₁'
  obtain ⟨o₂, ho₂, rfl⟩ := Sym2.mem_map.1 ho₂'
  rw [X.groundValue_posMap U f s o₁, X.groundValue_posMap U f s o₂]
  exact h P hP o₁ ho₁ o₂ ho₂

/-- Under ground substitutions with values in ground terms, the ground values are ground. -/
theorem groundValue_vars (hU : U ⊆ groundTerms Symbol) (F : IndexedFamily.{u', 0} I)
    (s : ∀ v, (X.groundSubsts U).obj (F.member v)) (o : X.toProgramme.toGroupoidOver.FamPos F) :
    (X.groundValue U F s o).vars = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_
  have hy' : y ∈ (((X.list (F.member o.1)).values.item o.2).subst
      (PlacedLabelledList.substOf U (X.list (F.member o.1)) (s o.1))).vars := hy
  obtain ⟨z, hz, hyz⟩ := Item.mem_vars_subst.1 hy'
  have hz' : z ∈ PlacedLabelledList.valueVars (X.list (F.member o.1)) :=
    PlacedLabelledList.mem_valueVars_of_mem o.2.2 hz
  have hg : ((s o.1 ⟨z, hz'⟩ : U) : Term Symbol).vars = [] := hU (s o.1 ⟨z, hz'⟩).2
  have hθ : PlacedLabelledList.substOf U (X.list (F.member o.1)) (s o.1) z = s o.1 ⟨z, hz'⟩ :=
    PlacedLabelledList.substOf_of_mem U _ _ hz'
  rw [hθ, hg] at hyz
  exact List.not_mem_nil hyz

end Solutions

/-! ## Ground interactions (Theorem 6.7(1)) -/

section GroundInteractions

/-- **The family of `Γ^σ`** (Section 6.2): the object `(x_v, σ_v)` of `X^{gr,U}` at each instance
`v` of a family `F`, for a family of ground substitutions `σ_v ∈ Gr_U(p(x_v))`. -/
noncomputable def groundFamily (F : IndexedFamily.{u', 0} I)
    (s : ∀ v, (X.groundSubsts U).obj (F.member v)) :
    IndexedFamily.{max u' u, 0} (X.groundSubsts U).Elements :=
  ⟨F.Index, fun v => Functor.elementsMk _ (F.member v) (s v)⟩

/-- The family of the objects `x_v` of a family of objects `(x_v, σ_v)` of `X^{gr,U}`. -/
def forgetFamily (G : IndexedFamily.{max u' u, 0} (X.groundSubsts U).Elements) :
    IndexedFamily.{u', 0} I :=
  ⟨G.Index, fun v => (G.member v).obj⟩

variable {F : IndexedFamily.{u', 0} I} {s : ∀ v, (X.groundSubsts U).obj (F.member v)}
  {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))}

/-- The interaction `Γ^σ` over `X^{gr,U}` is solvable when `σ` is a ground solution of `Γ`: the
substitution `y_v ↦ y` reads its values back as the ground values, whose arguments agree at each
link. -/
theorem solvable_groundFamily (hs : X.IsGroundSolution U F N s) :
    (X.grounding U).Solvable (X.groundFamily U F s) N := by
  refine ⟨fun n => .var n.unpair.2, PlacedList.solves_equations_iff.2 fun P hP o ho o' ho' => ?_⟩
  rw [← Item.arg_subst, ← Item.arg_subst]
  show Item.arg (((X.groundValue U F s o).rename (Nat.pair (F.instanceCode o.1))).subst _) =
    Item.arg (((X.groundValue U F s o').rename (Nat.pair (F.instanceCode o'.1))).subst _)
  rw [Item.subst_unpair_rename_pair, Item.subst_unpair_rename_pair]
  exact (X.isGroundSolution_iff U).1 hs P hP o ho o' ho'

/-- Over ground terms, the interaction `Γ^σ` is solvable only when `σ` is a ground solution of
`Γ`: ground terms have a unifier only when they are equal. -/
theorem isGroundSolution_of_solvable_groundFamily (hU : U ⊆ groundTerms Symbol)
    (h : (X.grounding U).Solvable (X.groundFamily U F s) N) : X.IsGroundSolution U F N s := by
  obtain ⟨ρ, hρ⟩ := h
  refine (X.isGroundSolution_iff U).2 fun P hP o ho o' ho' => ?_
  have h' := PlacedList.solves_equations_iff.1 hρ P hP o ho o' ho'
  rw [← Item.arg_subst, ← Item.arg_subst] at h'
  have hg : ∀ o : X.toProgramme.toGroupoidOver.FamPos F,
      (((X.groundValue U F s o).rename (Nat.pair (F.instanceCode o.1))).subst ρ) =
        X.groundValue U F s o := fun o => by
    rw [Item.rename_of_vars_eq_nil (X.groundValue_vars U hU F s o),
      Item.subst_of_vars_eq_nil (X.groundValue_vars U hU F s o)]
  have h'' : Item.arg (((X.groundValue U F s o).rename (Nat.pair (F.instanceCode o.1))).subst ρ) =
      Item.arg (((X.groundValue U F s o').rename (Nat.pair (F.instanceCode o'.1))).subst ρ) := h'
  rw [hg, hg] at h''
  exact h''

variable {B : Set Symbol} {R : Set (Label Symbol)}

/-- **`Γ^σ` is accepted** (Theorem 6.7(1), its first statement): for an interaction `Γ` accepted
on `B` relative to `R` and a ground solution `σ` of `Γ`, the interaction `Γ^σ` over `X^{gr,U}`,
with the objects `(x_v, σ_v)` and the links of `Γ`, is accepted on `B` relative to `R`. Its labels,
links and instances are those of `Γ`, and its values are the ground values. -/
theorem acceptedOn_groundFamily (h : X.AcceptedOn B R F N)
    (hs : X.IsGroundSolution U F N s) : (X.grounding U).AcceptedOn B R (X.groundFamily U F s) N :=
  ⟨h.1, h.2.1, h.2.2.1, X.solvable_groundFamily U hs, h.2.2.2.2⟩

/-- Over ground terms, an interaction over `X^{gr,U}` with the family `(x_v, σ_v)_v` is accepted
exactly when the interaction over `X` with the family `(x_v)_v` and the same links is accepted and
`σ` is a ground solution of it. -/
theorem acceptedOn_groundFamily_iff (hU : U ⊆ groundTerms Symbol) :
    (X.grounding U).AcceptedOn B R (X.groundFamily U F s) N ↔
      X.AcceptedOn B R F N ∧ X.IsGroundSolution U F N s := by
  refine ⟨fun h => ?_, fun h => X.acceptedOn_groundFamily U h.1 h.2⟩
  have hs := X.isGroundSolution_of_solvable_groundFamily U hU h.2.2.2.1
  exact ⟨⟨h.1, h.2.1, h.2.2.1, ⟨_, hs⟩, h.2.2.2.2⟩, hs⟩

end GroundInteractions

/-! ## The placement of `Γ^σ` -/

section Placement

variable [Infinite Pos] {F : IndexedFamily.{u', 0} I}

/-- **`Γ^σ` has the placement of `Γ`**, by definition: the family of `Γ^σ` has the instances of
`Γ`, each of its members sits on the positions of the corresponding member of `Γ`, since
substitution keeps positions, and a placement reads only these positions. -/
theorem placement_groundFamily (s : ∀ v, (X.groundSubsts U).obj (F.member v)) :
    (X.grounding U).toProgramme.toGroupoidOver.placement (X.groundFamily U F s) =
      X.toProgramme.toGroupoidOver.placement F :=
  rfl

/-- Each occurrence of `Γ^σ` has the position of the same occurrence of `Γ`. -/
theorem place_groundFamily (s : ∀ v, (X.groundSubsts U).obj (F.member v))
    (o : X.toProgramme.toGroupoidOver.FamPos F) :
    (X.grounding U).place (X.groundFamily U F s) o = X.place F o :=
  rfl

/-- `res(Γ^σ)` has the positions of `res(Γ)`, by definition. -/
theorem residual_groundFamily_positions (s : ∀ v, (X.groundSubsts U).obj (F.member v))
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) :
    ((X.grounding U).residual (X.groundFamily U F s) N).values.positions =
      (X.residual F N).values.positions :=
  rfl

/-- `res(Γ^σ)` has the labels of `res(Γ)`, by definition. -/
theorem residual_groundFamily_label (s : ∀ v, (X.groundSubsts U).obj (F.member v))
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) :
    ((X.grounding U).residual (X.groundFamily U F s) N).label = (X.residual F N).label :=
  rfl

end Placement

section Isomorphism

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

variable (B R) in
/-- **The functor `Sol_U : Int_{B,R}(X) → Set` of ground solutions** (Section 6.2, before Theorem
6.7, with values in `U`): an accepted interaction `Γ` goes to its ground solutions, kept as the
families `(σ_v)_v` of their components `σ_v ∈ Gr_U(p(x_v))`, `σ_v(y) = σ(y_v)`, whose substitution
solves `E(Γ)` (`IsGroundSolution`), and an isomorphism `h = (φ, g)` to
`Sol(h)(σ) := ρ_h⁻¹ σ`, whose component at `φ(v)` is `Gr(p(g_v))(σ_v)`
(`IndexedFamily.valuesMap_perm`). -/
noncomputable def groundSolutions : X.InteractionGroupoid B R ⥤ Type u where
  obj e := {s : ∀ v, (X.groundSubsts U).obj (e.obj.member v) //
    X.IsGroundSolution U e.obj e.val.1.pairs s}
  map {e e'} h := ↾fun s => ⟨IndexedFamily.valuesMap (X.groundSubsts U) h.hom s.1, by
    have h' : e'.val.1.pairs =
        e.val.1.pairs.image (Sym2.map (X.toProgramme.toGroupoidOver.posMap h.hom)) :=
      congrArg IndexedFamily.MarkedPairs.pairs (IndexedFamily.PairProperty.val_eq_map_of_hom h)
    rw [h']
    exact IsGroundSolution.image X U h.hom s.2⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (IndexedFamily.valuesMap_id _ s.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s =>
    Subtype.ext (IndexedFamily.valuesMap_comp _ f.hom g.hom s.1)

theorem groundSolutions_map_val {e e' : X.InteractionGroupoid B R} (h : e ⟶ e')
    (s : (X.groundSolutions U B R).obj e) :
    ((X.groundSolutions U B R).map h s).1 = IndexedFamily.valuesMap (X.groundSubsts U) h.hom s.1 :=
  rfl

variable (B R) in
/-- **The functor `∫Sol_U → Int_{B,R}(X^{gr,U})`** (Theorem 6.7(1)): `(Γ, σ)` goes to `Γ^σ`, with
the instances of `Γ`, the object `(x_v, σ_v)` at each instance `v` and the links of `Γ`, and a
morphism `h = (φ, g)` to the same isomorphism, read over `X^{gr,U}`. -/
noncomputable def groundInteractions :
    (X.groundSolutions U B R).Elements ⥤ (X.grounding U).InteractionGroupoid B R where
  obj a := Functor.elementsMk _ (X.groundFamily U a.obj.obj a.val.1)
    ⟨⟨a.obj.val.1.pairs, fun _ => ()⟩, X.acceptedOn_groundFamily U a.obj.val.2 a.val.2⟩
  map {a b} h := Functor.Elements.homMk
    ⟨h.hom.hom.perm, fun v => Functor.Elements.homMk (h.hom.hom.map v)
      ((IndexedFamily.valuesMap_perm (X.groundSubsts U) h.hom.hom a.val.1 v).symm.trans
        (congrFun (congrArg Subtype.val h.map_val) _))⟩
    (Subtype.ext (IndexedFamily.MarkedPairs.ext (by
      have hp := congrArg (fun A => A.1.pairs) h.hom.map_val
      exact hp) (funext fun _ => rfl)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor of Theorem 6.7(1) sends a morphism `(φ, g)` to the same bijection of instances. -/
theorem groundInteractions_map_perm {a b : (X.groundSolutions U B R).Elements} (h : a ⟶ b) :
    ((X.groundInteractions U B R).map h).hom.perm = h.hom.hom.perm :=
  rfl

/-- The functor of Theorem 6.7(1) sends a morphism `(φ, g)` to the same morphisms `g_v` of `X`. -/
theorem groundInteractions_map_map {a b : (X.groundSolutions U B R).Elements} (h : a ⟶ b)
    (v : a.obj.obj.Index) :
    (((X.groundInteractions U B R).map h).hom.map v).hom = h.hom.hom.map v :=
  rfl

variable (B R) in
/-- **The functor of Theorem 6.7(1) is full and faithful**: an isomorphism `(φ, g)` of the
interactions `Γ^σ → Γ'^{σ'}` over `X^{gr,U}` is an isomorphism `Γ → Γ'` over `X` with
`Sol(φ, g)(σ) = σ'`, the only one sent to it. -/
noncomputable def groundInteractionsFullyFaithful : (X.groundInteractions U B R).FullyFaithful where
  preimage {a b} g := Functor.Elements.homMk
    (Functor.Elements.homMk ⟨g.hom.perm, fun v => (g.hom.map v).hom⟩
      (Subtype.ext (IndexedFamily.MarkedPairs.ext (by
        have hp := congrArg (fun A => A.1.pairs) g.map_val
        exact hp) (funext fun _ => rfl))))
    (Subtype.ext ((IndexedFamily.valuesMap_eq_iff _).2 fun v => (g.hom.map v).map_val))
  map_preimage _ := rfl
  preimage_map _ := rfl

variable (B R) in
/-- **The inverse of the functor of Theorem 6.7(1)**, for ground substitutions with values in
ground terms: an accepted interaction over `X^{gr,U}`, with the objects `(x_v, σ_v)`, goes to the
interaction over `X` with the objects `x_v` and the same links, which is accepted, with its ground
solution `(σ_v)_v` (`acceptedOn_groundFamily_iff`), and a morphism to the same isomorphism. -/
noncomputable def groundInteractionsInverse (hU : U ⊆ groundTerms Symbol) :
    (X.grounding U).InteractionGroupoid B R ⥤ (X.groundSolutions U B R).Elements where
  obj b :=
    have h := (X.acceptedOn_groundFamily_iff U (F := X.forgetFamily U b.obj)
      (s := fun v => (b.obj.member v).val) (N := b.val.1.pairs) hU).1 b.val.2
    Functor.elementsMk _ (Functor.elementsMk _ (X.forgetFamily U b.obj)
      ⟨⟨b.val.1.pairs, fun _ => ()⟩, h.1⟩) ⟨fun v => (b.obj.member v).val, h.2⟩
  map g := (X.groundInteractionsFullyFaithful U B R).preimage g
  map_id _ := rfl
  map_comp _ _ := rfl

variable (B R) in
/-- **Theorem 6.7(1), for ground substitutions with values in a set `U` of ground terms**: an
extension, since the paper takes `U = Herb` (`groundInteractions_isomorphism`). For every accepted
interaction `Γ` and ground solution `σ`, the interaction `Γ^σ` is accepted; the functor
`(Γ, σ) ↦ Γ^σ`, which sends a morphism to the same isomorphism, and the functor
`groundInteractionsInverse` are inverse to each other, as equalities of functors, so the first is an
isomorphism of groupoids `∫Sol_U ≅ Int_{B,R}(X^{gr,U})`; and it keeps weights and degrees. -/
theorem groundInteractions_isomorphism_of_subset (hU : U ⊆ groundTerms Symbol) :
    (∀ (Γ : X.InteractionGroupoid B R) (σ : (X.groundSolutions U B R).obj Γ),
      (X.grounding U).AcceptedOn B R (X.groundFamily U Γ.obj σ.1) Γ.val.1.pairs) ∧
    X.groundInteractions U B R ⋙ X.groundInteractionsInverse U B R hU = 𝟭 _ ∧
    X.groundInteractionsInverse U B R hU ⋙ X.groundInteractions U B R = 𝟭 _ ∧
    (∀ a : (X.groundSolutions U B R).Elements,
      ((X.grounding U).interactions B R).toGroupoidOver.weight
          ((X.groundInteractions U B R).obj a) =
        (X.interactions B R).toGroupoidOver.weight a.obj) ∧
    ∀ a : (X.groundSolutions U B R).Elements,
      ((X.grounding U).interactions B R).toGroupoidOver.degree
          ((X.groundInteractions U B R).obj a) =
        (X.interactions B R).toGroupoidOver.degree a.obj :=
  ⟨fun Γ σ => X.acceptedOn_groundFamily U Γ.val.2 σ.2, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

variable (B R) in
/-- **Theorem 6.7(1)** (Paper II, ground solutions with values in the set `Herb` of ground
terms). For every accepted interaction `Γ` and ground solution `σ`, the interaction `Γ^σ` is
accepted; the functor `(Γ, σ) ↦ Γ^σ` from `∫Sol` to `Int_{B,R}(X^gr)`, which sends a morphism to
the same isomorphism, read over `X^gr`, and the functor `groundInteractionsInverse` are inverse to
each other, as equalities of functors, so the first is an isomorphism of groupoids; and it keeps
weights and degrees. -/
theorem groundInteractions_isomorphism :
    (∀ (Γ : X.InteractionGroupoid B R) (σ : (X.groundSolutions (groundTerms Symbol) B R).obj Γ),
      (X.grounding (groundTerms Symbol)).AcceptedOn B R
        (X.groundFamily (groundTerms Symbol) Γ.obj σ.1) Γ.val.1.pairs) ∧
    X.groundInteractions (groundTerms Symbol) B R ⋙
        X.groundInteractionsInverse (groundTerms Symbol) B R Set.Subset.rfl = 𝟭 _ ∧
    X.groundInteractionsInverse (groundTerms Symbol) B R Set.Subset.rfl ⋙
        X.groundInteractions (groundTerms Symbol) B R = 𝟭 _ ∧
    (∀ a : (X.groundSolutions (groundTerms Symbol) B R).Elements,
      ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.weight
          ((X.groundInteractions (groundTerms Symbol) B R).obj a) =
        (X.interactions B R).toGroupoidOver.weight a.obj) ∧
    ∀ a : (X.groundSolutions (groundTerms Symbol) B R).Elements,
      ((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.degree
          ((X.groundInteractions (groundTerms Symbol) B R).obj a) =
        (X.interactions B R).toGroupoidOver.degree a.obj :=
  X.groundInteractions_isomorphism_of_subset (groundTerms Symbol) B R Set.Subset.rfl

end Isomorphism

/-! ## Classes and automorphism groups (Theorem 6.7(2)) -/

section Classes

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

attribute [local instance] autMulAction

variable (B R) in
/-- **The interaction over `X` under an interaction over `X^{gr,U}`**, for ground substitutions
with values in ground terms: the composite of `groundInteractionsInverse` with the projection
`∫Sol_U → Int_{B,R}(X)`, which forgets the ground solution. -/
noncomputable def forgetGround (hU : U ⊆ groundTerms Symbol) :
    (X.grounding U).InteractionGroupoid B R ⥤ X.InteractionGroupoid B R :=
  X.groundInteractionsInverse U B R hU ⋙ Functor.Elements.π _

/-- **The automorphism group of `Γ^σ` is the stabiliser of `σ` in `Aut Γ`**: the functor of
Theorem 6.7(1) is full and faithful, and the automorphisms of `(Γ, σ)` in `∫Sol_U` form the
stabiliser. -/
noncomputable def autGroundInteractionsMulEquiv (Γ : X.InteractionGroupoid B R)
    (σ : (X.groundSolutions U B R).obj Γ) :
    Aut ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ)) ≃*
      MulAction.stabilizer (Aut Γ) σ :=
  ((X.groundInteractionsFullyFaithful U B R).autMulEquivOfFullyFaithful _).symm.trans
    (autElementsMkMulEquiv _ Γ σ)

/-- The interactions `Γ^σ` and `Γ^{σ'}` are isomorphic exactly when `σ` and `σ'` lie in one orbit
of `Aut Γ`. -/
theorem isIsomorphic_groundInteractions_iff {Γ : X.InteractionGroupoid B R}
    {σ σ' : (X.groundSolutions U B R).obj Γ} :
    IsIsomorphic ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ))
        ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ')) ↔
      σ' ∈ MulAction.orbit (Aut Γ) σ := by
  refine Iff.trans ?_ (isIsomorphic_elementsMk_iff (X.groundSolutions U B R))
  constructor
  · rintro ⟨e⟩
    exact ⟨(X.groundInteractionsFullyFaithful U B R).preimageIso e⟩
  · rintro ⟨e⟩
    exact ⟨(X.groundInteractions U B R).mapIso e⟩

/-- An interaction over `X^{gr,U}` lies over the class of `Γ` exactly when it is isomorphic to an
interaction `Γ^σ`. -/
theorem isIsomorphic_forgetGround_iff (hU : U ⊆ groundTerms Symbol)
    {Γ : X.InteractionGroupoid B R}
    (b : (X.grounding U).InteractionGroupoid B R) :
    IsIsomorphic ((X.forgetGround U B R hU).obj b) Γ ↔
      ∃ σ : (X.groundSolutions U B R).obj Γ,
        IsIsomorphic b
          ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ)) := by
  constructor
  · intro h
    obtain ⟨σ, ⟨e⟩⟩ :=
      exists_isIsomorphic_elementsMk _ ((X.groundInteractionsInverse U B R hU).obj b) h
    exact ⟨σ, ⟨(X.groundInteractions U B R).mapIso e⟩⟩
  · rintro ⟨σ, ⟨e⟩⟩
    exact ⟨(X.forgetGround U B R hU).mapIso e⟩

/-- The class of `Γ^σ` in `Int_{B,R}(X^{gr,U})`, a function of the orbit of `σ`. -/
noncomputable def groundClass (Γ : X.InteractionGroupoid B R) :
    MulAction.orbitRel.Quotient (Aut Γ) ((X.groundSolutions U B R).obj Γ) →
      Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) :=
  Quotient.lift
    (fun σ => Quotient.mk _
      ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ)))
    fun _ _ h => Quotient.sound ((isIsomorphicSetoid _).iseqv.symm
      ((X.isIsomorphic_groundInteractions_iff U).2 (MulAction.orbitRel_apply.1 h)))

theorem groundClass_mk (Γ : X.InteractionGroupoid B R) (σ : (X.groundSolutions U B R).obj Γ) :
    X.groundClass U Γ (Quotient.mk _ σ) =
      Quotient.mk _ ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ)) :=
  rfl

/-- **The classes over the class of `Γ` are the orbits of `Aut Γ` on `Sol_U(Γ)`**, for ground
substitutions with values in ground terms: the orbit of `σ` goes to the class of `Γ^σ`
(`groundClass_mk`). -/
noncomputable def groundClassesEquiv (hU : U ⊆ groundTerms Symbol)
    (Γ : X.InteractionGroupoid B R) :
    MulAction.orbitRel.Quotient (Aut Γ) ((X.groundSolutions U B R).obj Γ) ≃
      {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
        ∃ b, Quotient.mk _ b = c ∧ IsIsomorphic ((X.forgetGround U B R hU).obj b) Γ} :=
  Equiv.ofBijective
    (fun q => ⟨X.groundClass U Γ q, Quotient.inductionOn q fun σ =>
      ⟨_, rfl, (X.isIsomorphic_forgetGround_iff U hU _).2 ⟨σ, ⟨Iso.refl _⟩⟩⟩⟩)
    ⟨fun q q' h => Quotient.inductionOn₂ q q' (fun σ σ' h => Quotient.sound
        (MulAction.orbitRel_apply.2 ((X.isIsomorphic_groundInteractions_iff U).1
          (Quotient.exact (congrArg Subtype.val h).symm)))) h,
      fun ⟨_, b, hb, hΓ⟩ => by
        obtain ⟨σ, hσ⟩ := (X.isIsomorphic_forgetGround_iff U hU b).1 hΓ
        exact ⟨Quotient.mk _ σ,
          Subtype.ext (hb ▸ Quotient.sound ((isIsomorphicSetoid _).iseqv.symm hσ))⟩⟩

theorem groundClassesEquiv_mk (hU : U ⊆ groundTerms Symbol) (Γ : X.InteractionGroupoid B R)
    (σ : (X.groundSolutions U B R).obj Γ) :
    (X.groundClassesEquiv U hU Γ (Quotient.mk _ σ)).1 =
      Quotient.mk _ ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ)) :=
  rfl

/-- **Theorem 6.7(2), for ground substitutions with values in a set `U` of ground terms**: an
extension, since the paper takes `U = Herb` (`groundInteractions_classes`). Let `Γ` be an accepted
interaction. An interaction over `X^{gr,U}` lies over the class of `Γ` exactly when it is
isomorphic to an interaction `Γ^σ`, and `Γ^σ`, `Γ^{σ'}` are isomorphic exactly when `σ'` lies in
the orbit of `σ` under `Aut Γ`: so the classes over the class of `Γ` are the orbits
(`groundClassesEquiv`). The automorphism group of `Γ^σ` is the stabiliser of `σ`
(`autGroundInteractionsMulEquiv`). -/
theorem groundInteractions_classes_of_subset (hU : U ⊆ groundTerms Symbol)
    (Γ : X.InteractionGroupoid B R) :
    (∀ b : (X.grounding U).InteractionGroupoid B R,
      IsIsomorphic ((X.forgetGround U B R hU).obj b) Γ ↔
        ∃ σ : (X.groundSolutions U B R).obj Γ,
          IsIsomorphic b
            ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ))) ∧
    (∀ σ σ' : (X.groundSolutions U B R).obj Γ,
      IsIsomorphic ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ))
          ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ')) ↔
        σ' ∈ MulAction.orbit (Aut Γ) σ) ∧
    ∀ σ : (X.groundSolutions U B R).obj Γ,
      Nonempty (Aut ((X.groundInteractions U B R).obj
          ((X.groundSolutions U B R).elementsMk Γ σ)) ≃*
        MulAction.stabilizer (Aut Γ) σ) :=
  ⟨X.isIsomorphic_forgetGround_iff U hU, fun _ _ => X.isIsomorphic_groundInteractions_iff U,
    fun σ => ⟨X.autGroundInteractionsMulEquiv U Γ σ⟩⟩

/-- **Theorem 6.7(2)** (Paper II, ground solutions with values in the set `Herb` of ground terms).
Let `Γ` be an accepted interaction. An interaction over `X^gr` lies over the class of `Γ` exactly
when it is isomorphic to an interaction `Γ^σ`, and `Γ^σ`, `Γ^{σ'}` are isomorphic exactly when `σ'`
lies in the orbit of `σ` under `Aut Γ`: so the classes over the class of `Γ` are the orbits of
`Aut Γ` on `Sol(Γ)` (`groundClassesEquiv`). The class of `Γ^σ` has the automorphism group
`Stab(σ)` (`autGroundInteractionsMulEquiv`). -/
theorem groundInteractions_classes (Γ : X.InteractionGroupoid B R) :
    (∀ b : (X.grounding (groundTerms Symbol)).InteractionGroupoid B R,
      IsIsomorphic ((X.forgetGround (groundTerms Symbol) B R Set.Subset.rfl).obj b) Γ ↔
        ∃ σ : (X.groundSolutions (groundTerms Symbol) B R).obj Γ,
          IsIsomorphic b ((X.groundInteractions (groundTerms Symbol) B R).obj
            ((X.groundSolutions (groundTerms Symbol) B R).elementsMk Γ σ))) ∧
    (∀ σ σ' : (X.groundSolutions (groundTerms Symbol) B R).obj Γ,
      IsIsomorphic ((X.groundInteractions (groundTerms Symbol) B R).obj
            ((X.groundSolutions (groundTerms Symbol) B R).elementsMk Γ σ))
          ((X.groundInteractions (groundTerms Symbol) B R).obj
            ((X.groundSolutions (groundTerms Symbol) B R).elementsMk Γ σ')) ↔
        σ' ∈ MulAction.orbit (Aut Γ) σ) ∧
    ∀ σ : (X.groundSolutions (groundTerms Symbol) B R).obj Γ,
      Nonempty (Aut ((X.groundInteractions (groundTerms Symbol) B R).obj
          ((X.groundSolutions (groundTerms Symbol) B R).elementsMk Γ σ)) ≃*
        MulAction.stabilizer (Aut Γ) σ) :=
  X.groundInteractions_classes_of_subset (groundTerms Symbol) Set.Subset.rfl Γ

end Classes

end LabelledProgramme

end Contraction
