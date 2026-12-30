import TranscendentalSyntaxMathlib.ContractionSystems.Families
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ProgrammeInteractions
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.StellarGroupoids

/-!
# Interactions over a groupoid over `R_c`, Transport and the residual functor

Paper I (Structure) at main 34894def, Sections 3.3 and 3.4, for the groupoids over `R_c` on
finite types of positions of `Lists/ConfigurationAlgebra/StellarGroupoids.lean`. The instances of
an interaction are a family of objects, `ContractionSystem.Family` of the groupoid read over
`R_k`, and its occurrences are the positions of that family, `ContractionSystem.Family.Pos`.

* **Interactions over programmes** (Definition 3.7, STR-024): the value `e_o` at an occurrence,
  with the variables renamed apart (`value`), and its label `ℓ_o` (`label`); the links that give
  an equation, those between literals `f^s(t)` and `f^{s̄}(u)` (`GivesEquation`), and the
  equations `E(Γ)` (`equations`); interactions (`IsInteraction`), admissible on `A`
  (`Admissible`), connected (`Connected`), solvable (`Solvable`), complete on `A` relative to `R`
  (`Required`, `CompleteOn`) and accepted (`AcceptedOn`).
* **Residuals** (Definition 3.8, STR-025): the residual `res(Γ)` (`residual`), a labelled list on
  the unlinked occurrences, with the principal unifier `θ_Γ` of `E(Γ)` (`unifier`,
  `principal_unifier`), and the plain residual `r(Γ)` (`plainResidual`).
* **Transport** (Lemma 3.13, STR-030), for a bijection `φ` of the instances and morphisms
  `s_v : p(x_v) → p'(x'_{φ(v)})` of `R_c` whose occurrence map `ŝ` (`occurrenceMap`) carries the
  links of `Γ` onto those of `Γ'`: (1) `Γ` is an interaction, admissible, connected, solvable,
  complete or accepted exactly when `Γ'` is (`isInteraction_occurrenceMap_iff`,
  `admissible_occurrenceMap_iff`, `connected_occurrenceMap_iff`, `solvable_occurrenceMap_iff`,
  `completeOn_occurrenceMap_iff`, `acceptedOn_occurrenceMap_iff`); (2) when `Γ` is solvable,
  `ŝ` restricted to the unlinked occurrences is a morphism `res(Γ) → res(Γ')` of `R_c`
  (`residualHom`, `residualHom_toEquiv_apply`). The renamings of the instances combine into one
  renaming of the variables (`exists_perm_value_occurrenceMap`), which carries the equations of
  `Γ` onto those of `Γ'` (`solves_equations_occurrenceMap_iff`) and a principal unifier of the
  second to one of the first (`principal_occurrenceMap`); two principal unifiers differ by a
  renaming on the variables of the values, as in the paper.
* **Isomorphisms and the interaction groupoid** (Definitions 3.11 and 3.12, STR-028, STR-029):
  `InteractionGroupoid A R`, the accepted interactions with the isomorphisms of families that
  carry links onto links; `Programme.InteractionGroupoid A`, `Int_A(X) := Int_{A, Req(X)}(X)`.
* **The residual functor** (Proposition 3.14, STR-031): (1) a groupoid
  (`isIso_interactionGroupoid`) with finite hom-sets (`finite_hom_interactionGroupoid`), and an
  interaction isomorphic to an accepted one is accepted (`acceptedOn_image_iff`); (2) the
  residual functor `res : Int_{A,R}(X) → R_c` (`residualFunctor`, `residualFunctor_map_apply`);
  (3) the weight and the degree of an interaction (`interactionWeight`, `interactionDegree`),
  constant on classes (`interactionWeight_eq_of_hom`, `interactionDegree_eq_of_hom`), and the
  residuals and the plain residuals of isomorphic interactions are variants
  (`nonempty_iso_residual`, `exists_perm_plainResidual`).

Lemma 3.13 and Proposition 3.14 hold here for every groupoid over `R_c`, of which a programme is
one; the paper states them for programmes.

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`:
`IndexedFamily.FamConnected`, `IndexedFamily.MarkedPairs`, `IndexedFamily.MarkedPairs.map`,
`IndexedFamily.MarkedPairs.pairs`, `IndexedFamily.Meets`, `IndexedFamily.PairProperty`,
`IndexedFamily.PairProperty.Elements`, `IndexedFamily.PairProperty.holds`,
`IndexedFamily.PairProperty.mk`, `IndexedFamily.PairProperty.pairSets`,
`IndexedFamily.PairProperty.val_eq_map_of_hom`, `IndexedFamily.Pos`, `IndexedFamily.posMap`,
`IndexedFamily.posMap_comp` and `IndexedFamily.posMap_id` (`FamilyComponents.lean`); the instance
that the hom-sets of a category of elements are finite (`GroupoidSeries.lean`);
`GroupoidOver.Bundled.Obj`, `GroupoidOver.Bundled.finiteHom`, `GroupoidOver.Bundled.groupoid`,
`GroupoidOver.Bundled.over`, `GroupoidOver.degree`, `GroupoidOver.degree_eq_of_hom`,
`GroupoidOver.proj`, `GroupoidOver.weight` and `GroupoidOver.weight_eq_of_hom`
(`GroupoidsOver.lean`); and `IndexedFamily`, `IndexedFamily.Hom.map`, `IndexedFamily.Hom.perm`,
`IndexedFamily.Index`, `IndexedFamily.decEq`, `IndexedFamily.fintype`, `IndexedFamily.groupoid`,
`IndexedFamily.instFiniteHom` and `IndexedFamily.member` (`IndexedFamilies.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`: `ContractionSystem.Family`,
`ContractionSystem.Family.Pos` and `ContractionSystem.GroupoidOver.positionsFunctor`
(`Families.lean`); and `ContractionSystem.Configurations`,
`ContractionSystem.Configurations.finite`, `ContractionSystem.instGroupoidConfigurations` and
`Unmatched` (`PartialSystems.lean`). From `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`Item.mem_vars_rename`, `Item.rename_congr`, `Item.rename_rename` and `exists_perm_extend`
(`Configuration.lean`); `Item.arg`, `Item.arg_subst`, `Item.head` and `Item.head_rename`
(`Matching.lean`); `PlacedList`, `PlacedList.item`, `PlacedList.itemVars`,
`PlacedList.mem_itemVars`, `PlacedList.mk` and `PlacedList.positions` (`PlacedConfiguration.lean`);
`Complementary`, `PlacedList.equations`, `PlacedList.principal_unifier`,
`PlacedList.solves_equations_iff` and `PlacedList.unifier` (`PlacedContraction.lean`);
`Item.IsInstance`, `Item.IsInstance.trans`, `Item.Renaming`, `Item.isInstance_rename`,
`Item.isInstance_subst`, `Label`, `Label.Complementary`, `Label.mk`, `Label.mk_eq_mk`, `Label.sym`,
`PlacedLabelledList.isInstance`, `PlacedLabelledList.label`, `PlacedLabelledList.mk` and
`PlacedLabelledList.values` (`PlacedLabelledConfiguration.lean`); `IndexedFamily.instanceCode` and
`IndexedFamily.instanceCode_injective` (`ProgrammeInteractions.lean`); `StellarList.GroupoidOver`,
`StellarList.GroupoidOver.list`, `StellarList.GroupoidOver.overConfigurations`,
`StellarList.Programme`, `StellarList.Programme.requirement` and
`StellarList.Programme.toGroupoidOver` (`StellarGroupoids.lean`); `StellarConfiguration` and
`stellarSystem` (`StellarSystem.lean`); `StellarList`, `StellarList.Hom`,
`StellarList.Hom.exists_rename`, `StellarList.Hom.ext`, `StellarList.Hom.label_renaming`,
`StellarList.Hom.mk`, `StellarList.Hom.toEquiv`, `StellarList.S`, `StellarList.instGroupoid`,
`StellarList.list`, `StellarList.mem_positions` and `StellarList.mk` (`StellarSystemAxioms.lean`);
and `exists_perm_of_principal` (`Unifier.lean`). The core declarations used are
`FiniteUnification.Equation`, `FiniteUnification.FactorsThrough`, `FiniteUnification.Principal`,
`FiniteUnification.Solves`, `Item`, `Item.rename`, `Item.subst`, `Item.subst_comp`,
`Item.subst_congr`, `Item.vars`, `Sign`, `Term`, `Term.rename`, `Term.subst`, `Term.subst_rename`
and `Term.var`.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification CategoryTheory

open scoped Classical

universe u v x x'

namespace StellarList.GroupoidOver

variable {Symbol : Type u} (X : StellarList.GroupoidOver.{u, v, x, x'} Symbol)

/-! ## Interactions over a groupoid over `R_c` -/

/-- The value `e_o` at an occurrence `o = (v, r)` of a family (Paper I at main 34894def,
Definition 3.7, STR-024): the value of `p(x_v)` at `r`, with its variables `y` renamed apart,
`y ↦ y_v`, here the code of the pair of `y` and the code of `v`. -/
noncomputable def value (F : ContractionSystem.Family X.overConfigurations) (o : F.Pos) :
    Item Symbol :=
  ((X.list (F.member o.1)).list.values.item o.2).rename
    (Nat.pair (IndexedFamily.instanceCode F o.1))

/-- The label `ℓ_o` at an occurrence `o = (v, r)` (Definition 3.7): the label of `p(x_v)` at `r`,
up to renaming. -/
def label (F : ContractionSystem.Family X.overConfigurations) (o : F.Pos) : Label Symbol :=
  Label.mk ((X.list (F.member o.1)).list.label o.2)

/-- The values at the occurrences of a family, a list on its occurrences. -/
noncomputable def occurrenceValues (F : ContractionSystem.Family X.overConfigurations) :
    PlacedList Symbol F.Pos :=
  ⟨@Finset.univ _ (Fintype.ofFinite _), X.value F⟩

/-- Every occurrence of a family is a position of its list of values. -/
theorem mem_occurrenceValues_positions (F : ContractionSystem.Family X.overConfigurations)
    (o : F.Pos) : o ∈ (X.occurrenceValues F).positions :=
  @Finset.mem_univ _ (Fintype.ofFinite _) o

/-- A link `{o, o'}` *gives an equation* (Definitions 2.10 and 3.7, STR-014, STR-024) when its
two values are literals `f^s(t)` and `f^{s̄}(u)` of one symbol with opposite signs; the equation
is `t ≐ u`, between their arguments. -/
def GivesEquation (F : ContractionSystem.Family X.overConfigurations) (P : Sym2 F.Pos) : Prop :=
  ∀ o ∈ P, ∀ o' ∈ P, o ≠ o' →
    Contraction.Complementary (Item.head (X.value F o)) (Item.head (X.value F o'))

/-- **The equations** `E(Γ)` of a set of links (Definition 3.7): the equations `t ≐ u` of the
links between literals `f^s(t)` and `f^{s̄}(u)`. -/
noncomputable def equations (F : ContractionSystem.Family X.overConfigurations)
    (N : Finset (Sym2 F.Pos)) : List (Equation Symbol) :=
  (X.occurrenceValues F).equations (N.filter (X.GivesEquation F))

/-- **An interaction** `Γ` over `X` (Definition 3.7, STR-024): a family `F`, with a finite
nonempty set of instances `F.Index` and an object `x_v = F.member v` at each instance `v`, and a
set `N` of links, sets of two distinct occurrences, distinct links being disjoint. -/
def IsInteraction (F : ContractionSystem.Family X.overConfigurations)
    (N : Finset (Sym2 F.Pos)) : Prop :=
  Nonempty F.Index ∧ (∀ P ∈ N, ¬ P.IsDiag) ∧ ∀ P ∈ N, ∀ Q ∈ N, P ≠ Q → ∀ o ∈ P, o ∉ Q

/-- An interaction is *admissible on `A`* (Definition 3.7) when `ℓ_o ⊥ ℓ_{o'}` and
`sym(ℓ_o) ∈ A` for every link `{o, o'}`. -/
def Admissible (A : Set Symbol) (F : ContractionSystem.Family X.overConfigurations)
    (N : Finset (Sym2 F.Pos)) : Prop :=
  ∀ P ∈ N, ∀ o ∈ P, ∀ o' ∈ P, o ≠ o' →
    (X.label F o).Complementary (X.label F o') ∧ ∃ f ∈ A, (X.label F o).sym = some f

/-- An interaction is *connected* (Definitions 2.10 and 3.7) when every two instances are joined
by a path of links. -/
def Connected (F : ContractionSystem.Family X.overConfigurations)
    (N : Finset (Sym2 F.Pos)) : Prop :=
  IndexedFamily.FamConnected X.overConfigurations.positionsFunctor F N

/-- An interaction is *solvable* (Definitions 2.10 and 3.7) when `E(Γ)` has a unifier. -/
def Solvable (F : ContractionSystem.Family X.overConfigurations)
    (N : Finset (Sym2 F.Pos)) : Prop :=
  ∃ θ, Solves (X.equations F N) θ

/-- An occurrence is *required on `A` relative to `R`* (Definition 3.7) when `ℓ_o ∈ R` and
`sym(ℓ_o) ∈ A`. -/
def Required (A : Set Symbol) (R : Set (Label Symbol))
    (F : ContractionSystem.Family X.overConfigurations) (o : F.Pos) : Prop :=
  X.label F o ∈ R ∧ ∃ f ∈ A, (X.label F o).sym = some f

/-- An interaction is *complete on `A` relative to `R`* (Definition 3.7) when every occurrence
required on `A` relative to `R` is linked. -/
def CompleteOn (A : Set Symbol) (R : Set (Label Symbol))
    (F : ContractionSystem.Family X.overConfigurations) (N : Finset (Sym2 F.Pos)) : Prop :=
  ∀ o, X.Required A R F o → ∃ P ∈ N, o ∈ P

/-- An interaction is *accepted on `A` relative to `R`* (Definition 3.7) when it is admissible on
`A`, connected, solvable, and complete on `A` relative to `R`. -/
def AcceptedOn (A : Set Symbol) (R : Set (Label Symbol))
    (F : ContractionSystem.Family X.overConfigurations) (N : Finset (Sym2 F.Pos)) : Prop :=
  X.IsInteraction F N ∧ X.Admissible A F N ∧ X.Connected F N ∧ X.Solvable F N ∧
    X.CompleteOn A R F N

/-- The equations of a set of links are solved by `θ` exactly when `θ` makes equal the arguments
of the two values of every link that gives an equation. -/
theorem solves_equations_iff {F : ContractionSystem.Family X.overConfigurations}
    {N : Finset (Sym2 F.Pos)} {θ : ℕ → Term Symbol} :
    Solves (X.equations F N) θ ↔ ∀ P ∈ N, X.GivesEquation F P → ∀ o ∈ P, ∀ o' ∈ P,
      (Item.arg (X.value F o)).subst θ = (Item.arg (X.value F o')).subst θ := by
  rw [equations, PlacedList.solves_equations_iff]
  exact ⟨fun h P hP hg => h P (Finset.mem_filter.2 ⟨hP, hg⟩),
    fun h P hP => h P (Finset.mem_filter.1 hP).1 (Finset.mem_filter.1 hP).2⟩

/-! ## Residuals -/

/-- The principal unifier `θ_Γ` of `E(Γ)` (Definition 3.8, STR-025): the chosen principal unifier
of the equations, when they have one. -/
noncomputable def unifier (F : ContractionSystem.Family X.overConfigurations)
    (N : Finset (Sym2 F.Pos)) : ℕ → Term Symbol :=
  (X.occurrenceValues F).unifier (N.filter (X.GivesEquation F))

/-- On a solvable interaction, `θ_Γ` is a principal unifier of `E(Γ)`. -/
theorem principal_unifier {F : ContractionSystem.Family X.overConfigurations}
    {N : Finset (Sym2 F.Pos)} (h : X.Solvable F N) : Principal (X.equations F N) (X.unifier F N) :=
  PlacedList.principal_unifier h

/-- **The residual** `res(Γ)` of an interaction (Definition 3.8, STR-025): the labelled list of
its unlinked occurrences `o`, the positions outside the links, each with its value `e_o[θ_Γ]`
under the principal unifier `θ_Γ` of `E(Γ)` and its label `ℓ_o` unchanged. The paper defines it
on solvable interactions; on the others `θ_Γ` is the identity substitution. -/
noncomputable def residual (F : ContractionSystem.Family X.overConfigurations)
    (N : Finset (Sym2 F.Pos)) : StellarList.{u, v} Symbol where
  S := Unmatched N
  list :=
    { values := ⟨@Finset.univ _ (Fintype.ofFinite _),
        fun o => (X.value F o.1).subst (X.unifier F N)⟩
      label := fun o => (X.list (F.member o.1.1)).list.label o.1.2
      isInstance := fun o _ =>
        (Item.isInstance_subst _ _).trans ((Item.isInstance_rename _ _).trans
          ((X.list (F.member o.1.1)).list.isInstance o.1.2
            ((X.list (F.member o.1.1)).mem_positions o.1.2))) }
  mem_positions o := @Finset.mem_univ _ (Fintype.ofFinite _) o

/-- The plain residual `r(Γ)` of an interaction (Definition 3.8): the list of the values
`e_o[θ_Γ]` of its residual. -/
noncomputable def plainResidual (F : ContractionSystem.Family X.overConfigurations)
    (N : Finset (Sym2 F.Pos)) : PlacedList Symbol (Unmatched N) :=
  (X.residual F N).list.values

/-! ## Transport -/

section Transport

variable {X} {X' : StellarList.GroupoidOver.{u, v, x, x'} Symbol}
  {F : ContractionSystem.Family X.overConfigurations}
  {F' : ContractionSystem.Family X'.overConfigurations}

/-- **The occurrence map** `ŝ : (v, r) ↦ (φ(v), s_v(r))` (Lemma 3.13, STR-030) of a bijection
`φ` of the instances and morphisms `s_v : p(x_v) → p'(x'_{φ(v)})` of `R_c`. -/
def occurrenceMap (φ : F.Index ≃ F'.Index)
    (s : ∀ v, X.list (F.member v) ⟶ X'.list (F'.member (φ v))) : F.Pos ≃ F'.Pos :=
  Equiv.sigmaCongr φ fun v => StellarList.Hom.toEquiv (s v)

variable (φ : F.Index ≃ F'.Index) (s : ∀ v, X.list (F.member v) ⟶ X'.list (F'.member (φ v)))

/-- The occurrence map sends `(v, r)` to `(φ(v), s_v(r))`. -/
theorem occurrenceMap_apply (o : F.Pos) :
    occurrenceMap φ s o = ⟨φ o.1, StellarList.Hom.toEquiv (s o.1) o.2⟩ :=
  rfl

/-- The occurrence map keeps labels: `ℓ_{ŝ(o)} = ℓ_o`. -/
theorem label_occurrenceMap (o : F.Pos) : X'.label F' (occurrenceMap φ s o) = X.label F o :=
  (Label.mk_eq_mk.2 (StellarList.Hom.label_renaming (s o.1) o.2)).symm

/-- An occurrence lies in the image of a link exactly when it lies in the link. -/
theorem mem_map_occurrenceMap_iff {o : F.Pos} {P : Sym2 F.Pos} :
    occurrenceMap φ s o ∈ Sym2.map (occurrenceMap φ s) P ↔ o ∈ P := by
  refine ⟨fun h => ?_, fun h => Sym2.mem_map.2 ⟨o, h, rfl⟩⟩
  obtain ⟨a, ha, he⟩ := Sym2.mem_map.1 h
  rwa [← (occurrenceMap φ s).injective he]

/-- **The renamings of the instances combine into one renaming** `ρ` of the variables
(Lemma 3.13): the value of `Γ'` at `ŝ(o)` is the value of `Γ` at `o` renamed by `ρ`. -/
theorem exists_perm_value_occurrenceMap :
    ∃ ρ : Equiv.Perm ℕ, ∀ o, X'.value F' (occurrenceMap φ s o) = (X.value F o).rename ρ := by
  choose σ hσ using fun v => StellarList.Hom.exists_rename (s v)
  have hinj : Function.Injective fun p : F.Index × ℕ =>
      Nat.pair (IndexedFamily.instanceCode F p.1) p.2 := by
    rintro ⟨v, y⟩ ⟨w, z⟩ h
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
    have hv : v = w := IndexedFamily.instanceCode_injective F h1
    have hy : y = z := h2
    rw [hv, hy]
  let g : ℕ → ℕ := Function.extend
    (fun p : F.Index × ℕ => Nat.pair (IndexedFamily.instanceCode F p.1) p.2)
    (fun p => Nat.pair (IndexedFamily.instanceCode F' (φ p.1)) (σ p.1 p.2)) id
  have hg : ∀ v y, g (Nat.pair (IndexedFamily.instanceCode F v) y) =
      Nat.pair (IndexedFamily.instanceCode F' (φ v)) (σ v y) :=
    fun v y => hinj.extend_apply _ _ (v, y)
  have hD : ∀ y ∈ (X.occurrenceValues F).itemVars,
      ∃ v z, y = Nat.pair (IndexedFamily.instanceCode F v) z := by
    intro y hy
    obtain ⟨⟨v, r⟩, -, hy⟩ := PlacedList.mem_itemVars.1 hy
    obtain ⟨z, -, rfl⟩ := Item.mem_vars_rename.1 hy
    exact ⟨v, z, rfl⟩
  have hinjOn : Set.InjOn g ((X.occurrenceValues F).itemVars : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ he
    obtain ⟨v₁, z₁, rfl⟩ := hD y₁ hy₁
    obtain ⟨v₂, z₂, rfl⟩ := hD y₂ hy₂
    rw [hg, hg] at he
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 he
    obtain rfl : v₁ = v₂ := φ.injective (IndexedFamily.instanceCode_injective F' h1)
    rw [(σ _).injective h2]
  obtain ⟨ρ, hρ, -⟩ := exists_perm_extend (S := (X.occurrenceValues F).itemVars)
    (V := (X.occurrenceValues F).itemVars ∪ (X.occurrenceValues F).itemVars.image g) (f := g)
    Finset.subset_union_left
    (fun y hy => Finset.mem_union_right _ (Finset.mem_image_of_mem g hy)) hinjOn
  refine ⟨ρ, fun o => ?_⟩
  obtain ⟨v, r⟩ := o
  show ((X'.list (F'.member (φ v))).list.values.item (StellarList.Hom.toEquiv (s v) r)).rename
      (Nat.pair (IndexedFamily.instanceCode F' (φ v))) =
    (((X.list (F.member v)).list.values.item r).rename
      (Nat.pair (IndexedFamily.instanceCode F v))).rename ρ
  rw [hσ v r, Item.rename_rename, Item.rename_rename]
  refine Item.rename_congr fun y hy => ?_
  have hmem : Nat.pair (IndexedFamily.instanceCode F v) y ∈ (X.occurrenceValues F).itemVars :=
    PlacedList.mem_itemVars.2 ⟨⟨v, r⟩, X.mem_occurrenceValues_positions F _,
      Item.mem_vars_rename.2 ⟨y, hy, rfl⟩⟩
  simp only [Function.comp_apply]
  rw [hρ _ hmem, hg]

variable {φ s}

/-- The occurrence map keeps the links that give equations. -/
theorem givesEquation_occurrenceMap_iff {ρ : Equiv.Perm ℕ}
    (hρ : ∀ o, X'.value F' (occurrenceMap φ s o) = (X.value F o).rename ρ) (P : Sym2 F.Pos) :
    X'.GivesEquation F' (Sym2.map (occurrenceMap φ s) P) ↔ X.GivesEquation F P := by
  have hh : ∀ o, Item.head (X'.value F' (occurrenceMap φ s o)) = Item.head (X.value F o) :=
    fun o => by rw [hρ o, Item.head_rename]
  constructor
  · intro h o ho o' ho' hne
    have := h _ (Sym2.mem_map.2 ⟨o, ho, rfl⟩) _ (Sym2.mem_map.2 ⟨o', ho', rfl⟩)
      ((occurrenceMap φ s).injective.ne hne)
    rwa [hh, hh] at this
  · intro h a ha b hb hne
    obtain ⟨o, ho, rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨o', ho', rfl⟩ := Sym2.mem_map.1 hb
    rw [hh, hh]
    exact h o ho o' ho' fun he => hne (congrArg _ he)

/-- **The renaming carries the equations of `Γ` onto those of `Γ'`** (Lemma 3.13): `θ` solves
`E(Γ')` exactly when `θ` after the renaming solves `E(Γ)`. -/
theorem solves_equations_occurrenceMap_iff {ρ : Equiv.Perm ℕ}
    (hρ : ∀ o, X'.value F' (occurrenceMap φ s o) = (X.value F o).rename ρ)
    {N : Finset (Sym2 F.Pos)} {N' : Finset (Sym2 F'.Pos)}
    (hN : N.image (Sym2.map (occurrenceMap φ s)) = N') (θ : ℕ → Term Symbol) :
    Solves (X'.equations F' N') θ ↔ Solves (X.equations F N) fun y => θ (ρ y) := by
  have harg : ∀ o, (Item.arg (X'.value F' (occurrenceMap φ s o))).subst θ =
      (Item.arg (X.value F o)).subst fun y => θ (ρ y) := fun o => by
    have h1 : Item.arg ((X.value F o).rename ρ) = (Item.arg (X.value F o)).rename ρ :=
      Item.arg_subst _ _
    rw [hρ o, h1, Term.subst_rename]
  rw [solves_equations_iff, solves_equations_iff, ← hN]
  constructor
  · intro h P hP hG o ho o' ho'
    have := h (Sym2.map (occurrenceMap φ s) P) (Finset.mem_image_of_mem _ hP)
      ((givesEquation_occurrenceMap_iff hρ P).2 hG) _ (Sym2.mem_map.2 ⟨o, ho, rfl⟩) _
      (Sym2.mem_map.2 ⟨o', ho', rfl⟩)
    rwa [harg, harg] at this
  · intro h P' hP' hG' a ha b hb
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨o, ho, rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨o', ho', rfl⟩ := Sym2.mem_map.1 hb
    rw [harg, harg]
    exact h P hP ((givesEquation_occurrenceMap_iff hρ P).1 hG') o ho o' ho'

/-- The renaming carries a principal unifier of `E(Γ')` to one of `E(Γ)` (Lemma 3.13). -/
theorem principal_occurrenceMap {ρ : Equiv.Perm ℕ}
    (hρ : ∀ o, X'.value F' (occurrenceMap φ s o) = (X.value F o).rename ρ)
    {N : Finset (Sym2 F.Pos)} {N' : Finset (Sym2 F'.Pos)}
    (hN : N.image (Sym2.map (occurrenceMap φ s)) = N') {θ : ℕ → Term Symbol}
    (h : Principal (X'.equations F' N') θ) :
    Principal (X.equations F N) fun y => θ (ρ y) := by
  refine ⟨(solves_equations_occurrenceMap_iff hρ hN θ).1 h.1, fun μ hμ => ?_⟩
  obtain ⟨κ, hκ⟩ := h.2 (fun y => μ (ρ.symm y))
    ((solves_equations_occurrenceMap_iff hρ hN _).2 (by simpa only [Equiv.symm_apply_apply]))
  exact ⟨κ, fun y => by simpa only [Equiv.symm_apply_apply] using hκ (ρ y)⟩

variable {N : Finset (Sym2 F.Pos)} {N' : Finset (Sym2 F'.Pos)}
  (hN : N.image (Sym2.map (occurrenceMap φ s)) = N')
include hN

/-- **Transport, (1)** (Paper I at main 34894def, Lemma 3.13, STR-030): `Γ` is an interaction
exactly when `Γ'` is. -/
theorem isInteraction_occurrenceMap_iff : X'.IsInteraction F' N' ↔ X.IsInteraction F N := by
  subst hN
  have hinj : Function.Injective (Sym2.map (occurrenceMap φ s)) :=
    Sym2.map.injective (occurrenceMap φ s).injective
  constructor
  · rintro ⟨⟨v'⟩, hd, hdisj⟩
    refine ⟨⟨φ.symm v'⟩, fun P hP => ?_, fun P hP Q hQ hPQ o hoP hoQ => ?_⟩
    · have := hd _ (Finset.mem_image_of_mem _ hP)
      rwa [Sym2.isDiag_map (occurrenceMap φ s).injective] at this
    · exact hdisj _ (Finset.mem_image_of_mem _ hP) _ (Finset.mem_image_of_mem _ hQ) (hinj.ne hPQ)
        _ (Sym2.mem_map.2 ⟨o, hoP, rfl⟩) ((mem_map_occurrenceMap_iff φ s).2 hoQ)
  · rintro ⟨⟨v⟩, hd, hdisj⟩
    refine ⟨⟨φ v⟩, fun P' hP' => ?_, fun P' hP' Q' hQ' hPQ o' hoP hoQ => ?_⟩
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
      rw [Sym2.isDiag_map (occurrenceMap φ s).injective]
      exact hd P hP
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
      obtain ⟨o, ho, rfl⟩ := Sym2.mem_map.1 hoP
      exact hdisj P hP Q hQ (fun h => hPQ (congrArg _ h)) o ho
        ((mem_map_occurrenceMap_iff φ s).1 hoQ)

/-- **Transport, (1)** (Lemma 3.13): `Γ` is admissible on `A` exactly when `Γ'` is. -/
theorem admissible_occurrenceMap_iff (A : Set Symbol) :
    X'.Admissible A F' N' ↔ X.Admissible A F N := by
  subst hN
  constructor
  · intro h P hP o ho o' ho' hne
    have := h _ (Finset.mem_image_of_mem _ hP) _ (Sym2.mem_map.2 ⟨o, ho, rfl⟩) _
      (Sym2.mem_map.2 ⟨o', ho', rfl⟩) ((occurrenceMap φ s).injective.ne hne)
    rwa [label_occurrenceMap, label_occurrenceMap] at this
  · intro h P' hP' a ha b hb hne
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨o, ho, rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨o', ho', rfl⟩ := Sym2.mem_map.1 hb
    rw [label_occurrenceMap, label_occurrenceMap]
    exact h P hP o ho o' ho' fun he => hne (congrArg _ he)

omit hN in
/-- Two instances meet in the image of a set of links exactly when their preimages meet in it. -/
theorem meets_occurrenceMap_iff (N : Finset (Sym2 F.Pos)) (v w : F.Index) :
    IndexedFamily.Meets X'.overConfigurations.positionsFunctor F'
        (N.image (Sym2.map (occurrenceMap φ s))) (φ v) (φ w) ↔
      IndexedFamily.Meets X.overConfigurations.positionsFunctor F N v w := by
  constructor
  · rintro ⟨_, hP', _, ha, _, hb, hav, hbw⟩
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨a, ha', rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := Sym2.mem_map.1 hb
    exact ⟨P, hP, a, ha', b, hb', φ.injective hav, φ.injective hbw⟩
  · rintro ⟨P, hP, a, ha, b, hb, rfl, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ hP, _, Sym2.mem_map.2 ⟨a, ha, rfl⟩, _,
      Sym2.mem_map.2 ⟨b, hb, rfl⟩, rfl, rfl⟩

/-- **Transport, (1)** (Lemma 3.13): `Γ` is connected exactly when `Γ'` is. -/
theorem connected_occurrenceMap_iff : X'.Connected F' N' ↔ X.Connected F N := by
  subst hN
  have hfwd : ∀ v w,
      Relation.EqvGen (IndexedFamily.Meets X.overConfigurations.positionsFunctor F N) v w →
      Relation.EqvGen (IndexedFamily.Meets X'.overConfigurations.positionsFunctor F'
        (N.image (Sym2.map (occurrenceMap φ s)))) (φ v) (φ w) := fun v w h => by
    induction h with
    | rel a b hab => exact Relation.EqvGen.rel _ _ ((meets_occurrenceMap_iff N a b).2 hab)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hbwd : ∀ v' w', Relation.EqvGen (IndexedFamily.Meets X'.overConfigurations.positionsFunctor
        F' (N.image (Sym2.map (occurrenceMap φ s)))) v' w' →
      Relation.EqvGen (IndexedFamily.Meets X.overConfigurations.positionsFunctor F N)
        (φ.symm v') (φ.symm w') := fun v' w' h => by
    induction h with
    | rel a b hab =>
      refine Relation.EqvGen.rel _ _ ((meets_occurrenceMap_iff (φ := φ) (s := s) N _ _).1 ?_)
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
      exact hab
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  constructor
  · rintro ⟨⟨v'⟩, h⟩
    refine ⟨⟨φ.symm v'⟩, fun v w => ?_⟩
    have := hbwd _ _ (h (φ v) (φ w))
    rwa [φ.symm_apply_apply, φ.symm_apply_apply] at this
  · rintro ⟨⟨v⟩, h⟩
    refine ⟨⟨φ v⟩, fun v' w' => ?_⟩
    have := hfwd _ _ (h (φ.symm v') (φ.symm w'))
    rwa [φ.apply_symm_apply, φ.apply_symm_apply] at this

/-- **Transport, (1)** (Lemma 3.13): `Γ` is solvable exactly when `Γ'` is. -/
theorem solvable_occurrenceMap_iff : X'.Solvable F' N' ↔ X.Solvable F N := by
  obtain ⟨ρ, hρ⟩ := exists_perm_value_occurrenceMap φ s
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨_, (solves_equations_occurrenceMap_iff hρ hN θ).1 hθ⟩
  · rintro ⟨θ, hθ⟩
    refine ⟨fun y => θ (ρ.symm y), (solves_equations_occurrenceMap_iff hρ hN _).2 ?_⟩
    simpa only [Equiv.symm_apply_apply] using hθ

/-- **Transport, (1)** (Lemma 3.13): `Γ` is complete on `A` relative to `R` exactly when `Γ'`
is. -/
theorem completeOn_occurrenceMap_iff (A : Set Symbol) (R : Set (Label Symbol)) :
    X'.CompleteOn A R F' N' ↔ X.CompleteOn A R F N := by
  subst hN
  have hreq : ∀ o, X'.Required A R F' (occurrenceMap φ s o) ↔ X.Required A R F o := fun o => by
    rw [Required, Required, label_occurrenceMap]
  have hlink : ∀ o, (∃ P' ∈ N.image (Sym2.map (occurrenceMap φ s)), occurrenceMap φ s o ∈ P') ↔
      ∃ P ∈ N, o ∈ P := fun o => by
    constructor
    · rintro ⟨_, hP', ho⟩
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
      exact ⟨P, hP, (mem_map_occurrenceMap_iff φ s).1 ho⟩
    · rintro ⟨P, hP, ho⟩
      exact ⟨_, Finset.mem_image_of_mem _ hP, (mem_map_occurrenceMap_iff φ s).2 ho⟩
  constructor
  · intro h o ho
    exact (hlink o).1 (h _ ((hreq o).2 ho))
  · intro h o' ho'
    obtain ⟨o, rfl⟩ := (occurrenceMap φ s).surjective o'
    exact (hlink o).2 (h o ((hreq o).1 ho'))

/-- **Transport, (1)** (Lemma 3.13): `Γ` is accepted on `A` relative to `R` exactly when `Γ'`
is. -/
theorem acceptedOn_occurrenceMap_iff (A : Set Symbol) (R : Set (Label Symbol)) :
    X'.AcceptedOn A R F' N' ↔ X.AcceptedOn A R F N := by
  rw [AcceptedOn, AcceptedOn, isInteraction_occurrenceMap_iff hN, admissible_occurrenceMap_iff hN,
    connected_occurrenceMap_iff hN, solvable_occurrenceMap_iff hN,
    completeOn_occurrenceMap_iff hN]

/-- The occurrence map carries the unlinked occurrences of `Γ` onto those of `Γ'`. -/
theorem unlinked_occurrenceMap_iff (o : F.Pos) :
    (∀ t ∈ N, o ∉ t) ↔ ∀ t ∈ N', occurrenceMap φ s o ∉ t := by
  subst hN
  constructor
  · intro h t ht hot
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 ht
    exact h P hP ((mem_map_occurrenceMap_iff φ s).1 hot)
  · intro h t ht hot
    exact h _ (Finset.mem_image_of_mem _ ht) ((mem_map_occurrenceMap_iff φ s).2 hot)

/-- **Transport, (2)** (Paper I at main 34894def, Lemma 3.13, STR-030): when `Γ` is solvable,
the occurrence map `ŝ` restricted to the unlinked occurrences is a morphism `res(Γ) → res(Γ')` of
`R_c`. -/
noncomputable def residualHom (hs : X.Solvable F N) :
    StellarList.Hom (X.residual F N) (X'.residual F' N') where
  toEquiv := (occurrenceMap φ s).subtypeEquiv (unlinked_occurrenceMap_iff hN)
  exists_rename := by
    obtain ⟨ρ, hρ⟩ := exists_perm_value_occurrenceMap φ s
    have hs' : X'.Solvable F' N' := (solvable_occurrenceMap_iff hN).2 hs
    obtain ⟨σ, hσ⟩ := exists_perm_of_principal (X.principal_unifier hs)
      (principal_occurrenceMap hρ hN (X'.principal_unifier hs')) (X.occurrenceValues F).itemVars
    refine ⟨σ, fun o => ?_⟩
    show (X'.value F' (occurrenceMap φ s o.1)).subst (X'.unifier F' N') =
      ((X.value F o.1).subst (X.unifier F N)).rename σ
    rw [hρ o.1]
    show ((X.value F o.1).subst fun y => Term.var (ρ y)).subst (X'.unifier F' N') =
      ((X.value F o.1).subst (X.unifier F N)).subst fun y => Term.var (σ y)
    rw [TranscendentalSyntax.Item.subst_comp, TranscendentalSyntax.Item.subst_comp]
    exact TranscendentalSyntax.Item.subst_congr fun y hy =>
      hσ y (PlacedList.mem_itemVars.2 ⟨o.1, X.mem_occurrenceValues_positions F _, hy⟩)
  label_renaming o := StellarList.Hom.label_renaming (s o.1.1) o.1.2

/-- The morphism of residuals is the occurrence map, on the unlinked occurrences. -/
theorem residualHom_toEquiv_apply (hs : X.Solvable F N) (o : Unmatched N) :
    ((residualHom hN hs).toEquiv o).1 = occurrenceMap φ s o.1 :=
  rfl

end Transport

/-! ## The interaction groupoid and the residual functor -/

section Groupoid

variable (A : Set Symbol) (R : Set (Label Symbol))

/-- The occurrence map of an isomorphism of families `(φ, g)` is its map of positions,
`(v, r) ↦ (φ(v), p(g_v)(r))`. -/
theorem posMap_eq_occurrenceMap {F F' : ContractionSystem.Family X.overConfigurations}
    (f : F ⟶ F') :
    IndexedFamily.posMap X.overConfigurations.positionsFunctor f =
      ⇑(occurrenceMap f.perm fun v => X.over.proj.map (f.map v)) :=
  rfl

/-- **An interaction isomorphic to an accepted one is accepted** (Paper I at main 34894def,
Proposition 3.14(1), STR-031): an isomorphism of families carries the links of an accepted
interaction to those of an accepted interaction, and back. -/
theorem acceptedOn_image_iff {F F' : ContractionSystem.Family X.overConfigurations} (f : F ⟶ F')
    (N : Finset (Sym2 F.Pos)) :
    X.AcceptedOn A R F'
        (N.image (Sym2.map (IndexedFamily.posMap X.overConfigurations.positionsFunctor f))) ↔
      X.AcceptedOn A R F N :=
  acceptedOn_occurrenceMap_iff (φ := f.perm) (s := fun v => X.over.proj.map (f.map v)) rfl A R

/-- Being accepted on `A` relative to `R`, a property of sets of links kept by the isomorphisms of
families. -/
def acceptedProperty :
    IndexedFamily.PairProperty.{x, x', v, 0, v} X.overConfigurations.positionsFunctor Unit where
  holds F L := X.AcceptedOn A R F L.pairs
  holds_map f L := X.acceptedOn_image_iff A R f L.pairs

/-- **The interaction groupoid** `Int_{A,R}(X)` (Paper I at main 34894def, Definitions 3.11 and
3.12, STR-028, STR-029): the interactions over `X` accepted on `A` relative to `R`, and as
morphisms `Γ → Γ'` their isomorphisms `(φ, g)`: a bijection `φ` of the instances with a morphism
`g_v : x_v → x'_{φ(v)}` of `X` at each instance, whose occurrence map `(v, r) ↦ (φ(v), p(g_v)(r))`
carries the links of `Γ` onto those of `Γ'`. They compose by
`(φ', g') ∘ (φ, g) := (φ' φ, (g'_{φ(v)} g_v)_v)`. -/
abbrev InteractionGroupoid : Type _ :=
  (X.acceptedProperty A R).Elements

/-- **The interaction groupoid has finite hom-sets** (Proposition 3.14(1), STR-031). -/
theorem finite_hom_interactionGroupoid (e e' : X.InteractionGroupoid A R) : Finite (e ⟶ e') :=
  inferInstance

/-- An object of the interaction groupoid is solvable. -/
theorem solvable_of_mem (e : X.InteractionGroupoid A R) : X.Solvable e.obj e.val.1.pairs :=
  e.val.2.2.2.2.1

/-- **The residual functor** `res : Int_{A,R}(X) → R_c` (Paper I at main 34894def,
Proposition 3.14(2), STR-031): an accepted interaction goes to its residual, whose positions are
its unlinked occurrences, and an isomorphism to the restriction of its occurrence map, a morphism
of `R_c` by Transport. -/
noncomputable def residualFunctor : X.InteractionGroupoid A R ⥤ StellarList.{u, v} Symbol where
  obj e := X.residual e.obj e.val.1.pairs
  map {e _} g := residualHom (φ := g.hom.perm) (s := fun v => X.over.proj.map (g.hom.map v))
    (congrArg IndexedFamily.MarkedPairs.pairs (IndexedFamily.PairProperty.val_eq_map_of_hom g)).symm
    (X.solvable_of_mem A R e)
  map_id e := StellarList.Hom.ext (Equiv.ext fun o => Subtype.ext
    (show IndexedFamily.posMap X.overConfigurations.positionsFunctor (𝟙 e.obj) o.1 = o.1 from
      IndexedFamily.posMap_id o.1))
  map_comp g h := StellarList.Hom.ext (Equiv.ext fun o => Subtype.ext
    (show IndexedFamily.posMap X.overConfigurations.positionsFunctor (g.hom ≫ h.hom) o.1 =
        IndexedFamily.posMap X.overConfigurations.positionsFunctor h.hom
          (IndexedFamily.posMap X.overConfigurations.positionsFunctor g.hom o.1) from
      IndexedFamily.posMap_comp g.hom h.hom o.1))

/-- The residual functor sends an isomorphism to its map of positions, on the unlinked
occurrences. -/
theorem residualFunctor_map_apply {e e' : X.InteractionGroupoid A R} (g : e ⟶ e')
    (o : Unmatched e.val.1.pairs) :
    (StellarList.Hom.toEquiv ((X.residualFunctor A R).map g) o).1 =
      IndexedFamily.posMap X.overConfigurations.positionsFunctor g.hom o.1 :=
  rfl

/-- **The interaction groupoid is a groupoid** (Proposition 3.14(1), STR-031): every isomorphism
of accepted interactions has an inverse. -/
theorem isIso_interactionGroupoid {e e' : X.InteractionGroupoid A R} (g : e ⟶ e') : IsIso g :=
  inferInstance

/-- **The residuals of isomorphic interactions are variants** (Proposition 3.14(3), STR-031):
isomorphic in `R_c`, by the residual functor. -/
theorem nonempty_iso_residual {e e' : X.InteractionGroupoid A R} (g : e ⟶ e') :
    Nonempty (X.residual e.obj e.val.1.pairs ≅ X.residual e'.obj e'.val.1.pairs) :=
  ⟨(X.residualFunctor A R).mapIso (asIso g)⟩

/-- **The plain residuals of isomorphic interactions are variants** (Proposition 3.14(3),
STR-031): one renaming carries the values of the residual of `Γ` at its unlinked occurrences to
those of the residual of `Γ'` at their images. -/
theorem exists_perm_plainResidual {e e' : X.InteractionGroupoid A R} (g : e ⟶ e') :
    ∃ σ : Equiv.Perm ℕ, ∀ o, (X.plainResidual e'.obj e'.val.1.pairs).item
        (StellarList.Hom.toEquiv ((X.residualFunctor A R).map g) o) =
      ((X.plainResidual e.obj e.val.1.pairs).item o).rename σ :=
  StellarList.Hom.exists_rename ((X.residualFunctor A R).map g)

end Groupoid

/-! ## Weights and degrees -/

/-- **The weight** `w(Γ) := ∏_v w(x_v)` of an interaction with the family `F` (Paper I at main
34894def, Proposition 3.14(3), STR-031): the product of the weights of its instances, in `[0, ∞]`,
where `0 · ∞ = 0`. -/
noncomputable def interactionWeight (F : ContractionSystem.Family X.overConfigurations) :
    ENNReal :=
  ∏ v, X.over.weight (F.member v)

/-- **The degree** `n(Γ) := ∑_v n(x_v)` of an interaction with the family `F` (Proposition
3.14(3)): the sum of the degrees of its instances. -/
def interactionDegree (F : ContractionSystem.Family X.overConfigurations) : ℕ :=
  ∑ v, X.over.degree (F.member v)

/-- **The weight is constant on classes** (Proposition 3.14(3)). -/
theorem interactionWeight_eq_of_hom {F F' : ContractionSystem.Family X.overConfigurations}
    (f : F ⟶ F') : X.interactionWeight F' = X.interactionWeight F :=
  (Fintype.prod_equiv f.perm (fun v => X.over.weight (F.member v))
    (fun v => X.over.weight (F'.member v)) fun v => (X.over.weight_eq_of_hom (f.map v)).symm).symm

/-- **The degree is constant on classes** (Proposition 3.14(3)). -/
theorem interactionDegree_eq_of_hom {F F' : ContractionSystem.Family X.overConfigurations}
    (f : F ⟶ F') : X.interactionDegree F' = X.interactionDegree F :=
  (Fintype.sum_equiv f.perm (fun v => X.over.degree (F.member v))
    (fun v => X.over.degree (F'.member v)) fun v => (X.over.degree_eq_of_hom (f.map v)).symm).symm

end StellarList.GroupoidOver

namespace StellarList.Programme

variable {Symbol : Type u} (X : StellarList.Programme.{u, v, x, x'} Symbol) (A : Set Symbol)

/-- `Int_A(X) := Int_{A, Req(X)}(X)` (Paper I at main 34894def, Definition 3.12, STR-029): the
interactions over a programme accepted on `A` relative to its requirement. -/
abbrev InteractionGroupoid : Type _ :=
  X.toGroupoidOver.InteractionGroupoid A X.requirement

end StellarList.Programme

end Contraction
