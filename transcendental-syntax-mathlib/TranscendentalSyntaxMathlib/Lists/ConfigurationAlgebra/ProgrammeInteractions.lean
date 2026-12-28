import TranscendentalSyntaxMathlib.ContractionSystems.Executions
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledProgrammes

/-!
# The interactions of a programme over the groupoid of labelled lists

Paper II (Algebra) at main 67ceca11, Definition 4.7 (ALG-031), *Interactions and execution*, its
items (1) to (3), for the paper's programmes (`LabelledProgramme`, Definition 4.6,
`LabelledProgrammes.lean`); and Paper I's Lemma 4.12, *The stellar reading* (Paper I at main
67ceca11, STR-055), for one interaction. Read over `R_k` of stellar resolution
(`LabelledProgramme.toProgramme`), an interaction is accepted on `B` relative to `R` exactly when
its links are a connected interaction matching of the selection `(B, R)` whose contraction is not
`0`, and then the functor `E : Rcat → R_k` carries its residual to the residual of that
contraction.

An interaction over `X` (Definition 4.7(1)) is a family `F` of objects of `X`, whose indices are
the instances, with a finite set `N` of links, pairs of occurrences `o = (v, r)`. The value `e_o`
is the value of `p(x_v)` at `r` with its variables renamed by the instance (`Nat.pair` with the
code of `v`), and the label `ℓ_o` is the label there. The residual `res(Γ)` of a solvable
interaction lies on the positions that the placement of the family gives its unlinked occurrences.

* `value`, `label`, `equations`, `IsInteraction`, `Admissible`, `Connected`, `Solvable`,
  `CompleteOn` and `AcceptedOn`: **Definition 4.7(1) and (2)**.
* `unifier`, `residual`, `interactionWeight` and `interactionDegree`: **Definition 4.7(3)**, the
  residual `res(Γ)`, with the values `e_o[θ_Γ]` under a principal unifier `θ_Γ` of `E(Γ)` and the
  labels `ℓ_o`, and the weight `w(Γ) = ∏_v w(x_v)` and the degree `n(Γ) = ∑_v n(x_v)`.
* `values_placedConf`, `contract_placedConf`, `famContract_ne_zero_iff`, `famResidual_eq` and
  `acceptedOn_iff`: the stellar reading of one interaction (Paper I, Lemma 4.12). The values of the
  product of a placed family are those of its members, renamed apart; a solvable interaction
  contracts to the labelled configuration of its residual; solvable means a contraction other than
  `0`; and accepted means a connected interaction matching of the selection `(B, R)` whose
  contraction is not `0`.

On the way: `PlacedList.glueList`, lists on positions side by side, with `mk_glueList`, the product
of their configurations, and `PlacedConfiguration.mk_rename_of_injective`, an injective renaming of
the variables keeps the configuration; and `IndexedFamily.instanceCode`, the code of an instance.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`PlacedList` with the fields `positions` and `item`, and `glue`, `Apart`, `Apart.glue_right`,
`transport`, `Variant.of_eqOn`, `itemVars` and `mem_itemVars`, and `PlacedConfiguration` with
`mk`, `mk_eq_mk` and `mk_mul_mk_of_apart` (`PlacedConfiguration.lean`);
`PlacedList.equations`, `solves_equations_iff`, `unifier`, `principal_unifier`, `contractWith`,
`contractRep_of_principal` and `contractRep_of_not_solvable`, `PlacedConfiguration.contract`,
`contract_mk` and `principal_congr_solves` (`PlacedContraction.lean`); `Item.rename_congr` and
`Item.mem_vars_rename` (`Configuration.lean`); `Label` with `mk`, `sym`, `Complementary` and
`Complementary.sym_eq`, `Item.isInstance_subst`, `Item.isInstance_rename`, `Item.IsInstance.trans`,
`PlacedLabelledList` with its fields and `toConfiguration`, and `PlacedLabelledConfiguration` with
the fields `values` and `label_eq_off`, and `ext`, `mul_values`, `contract`,
`contract_of_values_eq_some`, `contract_of_values_eq_none` and `label_of_contract_eq_some`
(`PlacedLabelledConfiguration.lean`); `labelledSystem`, `labelledSystem_contract` and
`labelledSystem_mul` (`LabelledContractionSystem.lean`); `optionSingle_none` and
`optionSingle_some` (`ListContractionSystem.lean`);
`PlacedLabelledList.label_toConfiguration_of_mem` (`LabelledLists.lean`); and `LabelledProgramme`
with `toProgramme` and the field `toGroupoidOver` (`LabelledProgrammes.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`: `exists_perm_eqOn` (`ClassAlgebra.lean`);
`pairSupport` and `mem_pairSupport` (`ContractionSystem.lean`); `edgeSymbol` and `EdgeOn`
(`SelectedContractions.lean`); `selectionOn` (`SelectionLaw.lean`);
`GroupoidOver.isInteraction_selectionOn_iff` (`ContractionCorrespondence.lean`);
`GroupoidOver.FamPos`, `famTyp`, `positionsFunctor`, `placedPos`, `IsPlacement`, `placedList`,
`placedConf`, `typ_placedConf`, `placement`, `isPlacement_placement`,
`LinearContractionSystem.listProd` and `listProd_cons` (`PlacedFamilies.lean`);
`GroupoidOver.IsInteraction` (`Interactions.lean`); `residual_eq`, `GroupoidOver.famContract` and
`GroupoidOver.famResidual` (`Executions.lean`); and the field `Programme.toGroupoidOver`
(`WeightedStaging.lean`). From
`TranscendentalSyntaxMathlib/Algebra/`: the fields `GroupoidOver.proj`, `weight` and `degree`
(`GroupoidsOver.lean`); `IndexedFamily` with the fields `Index` and `member`
(`IndexedFamilies.lean`); and `IndexedFamily.FamConnected` (`FamilyComponents.lean`). The core
declarations used are `Term`, `Term.var`, `Item` with `term`, `subst` and `rename`, and
`FiniteUnification.Equation`, `Solves` and `Principal`.
-/

namespace Contraction

open TranscendentalSyntax CategoryTheory FiniteUnification PowerSeries

universe u v u' v'

/-! ## Lists on positions side by side -/

section Glue

variable {Symbol : Type u} {Pos : Type v} [DecidableEq Pos] {α : Type*}

namespace PlacedList

/-- Lists on positions side by side, in the order of a list of indices: the lists `M a`, each at
its positions, the first of them in the list winning on a shared position. -/
def glueList (M : α → PlacedList Symbol Pos) : List α → PlacedList Symbol Pos
  | [] => ⟨∅, fun _ => .term (.var 0)⟩
  | a :: l => (M a).glue (glueList M l)

theorem mem_glueList_positions (M : α → PlacedList Symbol Pos) {l : List α} {p : Pos} :
    p ∈ (glueList M l).positions ↔ ∃ a ∈ l, p ∈ (M a).positions := by
  induction l with
  | nil => simp [glueList]
  | cons a l ih => simp [glueList, glue, ih]

/-- Side by side, lists on disjoint positions keep their items. -/
theorem item_glueList (M : α → PlacedList Symbol Pos) {l : List α}
    (hl : l.Pairwise fun a b => Disjoint (M a).positions (M b).positions) {a : α} (ha : a ∈ l)
    {p : Pos} (hp : p ∈ (M a).positions) : (glueList M l).item p = (M a).item p := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.pairwise_cons] at hl
    simp only [glueList, glue]
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ite_eq_left hp
    · rw [ite_eq_right fun hpb => Finset.disjoint_left.1 (hl.1 a ha) hpb hp]
      exact ih hl.2 ha

theorem apart_glueList (M : α → PlacedList Symbol Pos) {L : PlacedList Symbol Pos} {l : List α}
    (h : ∀ a ∈ l, L.Apart (M a)) : L.Apart (glueList M l) := by
  induction l with
  | nil =>
    intro _ _ q hq
    simp [glueList] at hq
  | cons a l ih =>
    exact Apart.glue_right (h a (List.mem_cons.2 (Or.inl rfl)))
      (ih fun b hb => h b (List.mem_cons.2 (Or.inr hb)))

end PlacedList

namespace PlacedConfiguration

/-- Lists on positions apart from each other, side by side, have the product of their
configurations as configuration. -/
theorem mk_glueList (M : α → PlacedList Symbol Pos) {l : List α}
    (hl : l.Pairwise fun a b => (M a).Apart (M b)) :
    mk (PlacedList.glueList M l) = (l.map fun a => mk (M a)).foldr (· * ·) 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, PlacedList.glueList,
      mk_mul_mk_of_apart (PlacedList.apart_glueList M hl.1)]

omit [DecidableEq Pos] in
/-- Renaming the variables of a list on positions by an injective map keeps its configuration. -/
theorem mk_rename_of_injective (L : PlacedList Symbol Pos) {f : ℕ → ℕ}
    (hf : Function.Injective f) : mk ⟨L.positions, fun p => (L.item p).rename f⟩ = mk L := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_eqOn L.itemVars (f := f) fun _ _ _ _ h => hf h
  refine Eq.symm (mk_eq_mk.2 ⟨rfl, σ, fun p hp => ?_⟩)
  exact Item.rename_congr fun x hx => (hσ x (PlacedList.mem_itemVars.2 ⟨p, hp, hx⟩)).symm

end PlacedConfiguration

end Glue

/-! ## Codes of instances -/

namespace IndexedFamily

variable {Y : Type u}

/-- The code of an instance of a family: its place in an enumeration of the instances. -/
noncomputable def instanceCode (F : IndexedFamily Y) (v : F.Index) : ℕ :=
  (Fintype.equivFin F.Index v : ℕ)

theorem instanceCode_injective (F : IndexedFamily Y) : Function.Injective F.instanceCode :=
  fun _ _ h => (Fintype.equivFin F.Index).injective (Fin.ext h)

end IndexedFamily

namespace LabelledProgramme

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  {I : Type u'} [Groupoid.{v'} I] (X : LabelledProgramme k Symbol Pos I)

/-! ## Interactions (Definition 4.7(1) and (2)) -/

/-- The labelled list `p(x)` of an object. -/
abbrev list (x : I) : PlacedLabelledList Symbol Pos := X.toGroupoidOver.proj.obj x

/-- The *value* `e_o` at an occurrence `o = (v, r)` of a family, `r` a position of `p(x_v)`
(Definition 4.7(1)): the value of `p(x_v)` at `r`, with its variables `y` renamed `y_v`, here the
code of the pair of `y` and the code of `v`. -/
noncomputable def value (F : IndexedFamily.{u', 0} I)
    (o : X.toProgramme.toGroupoidOver.FamPos F) : Item Symbol :=
  ((X.list (F.member o.1)).values.item o.2).rename (Nat.pair (F.instanceCode o.1))

/-- The *label* `ℓ_o` at an occurrence `o = (v, r)` (Definition 4.7(1)): the label of `p(x_v)` at
`r`, up to renaming. -/
def label (F : IndexedFamily.{u', 0} I) (o : X.toProgramme.toGroupoidOver.FamPos F) :
    Label Symbol :=
  Label.mk ((X.list (F.member o.1)).label o.2)

/-- The values at the occurrences of a family, a list on its occurrences. -/
noncomputable def occurrenceList (F : IndexedFamily.{u', 0} I) :
    PlacedList Symbol (X.toProgramme.toGroupoidOver.FamPos F) :=
  ⟨Finset.univ, X.value F⟩

/-- **The equations** `E(Γ)` of a set of links (Definition 4.7(1)): a link between the values
`f^s(t)` and `f^{s̄}(u)` gives the equation `t ≐ u`. Every link gives the equation of the arguments
of its two values; on admissible interactions these are the paper's equations. -/
noncomputable def equations (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) : List (Equation Symbol) :=
  (X.occurrenceList F).equations N

/-- **An interaction** `Γ` over `X` (Definition 4.7(1)): a family `F`, with a finite nonempty set
of instances `V_Γ = F.Index` and an object `x_v = F.member v` at each instance `v`, and a set `N`
of links, disjoint sets of two occurrences. -/
def IsInteraction (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) : Prop :=
  Nonempty F.Index ∧ (∀ P ∈ N, ¬ P.IsDiag) ∧
    ∀ P ∈ N, ∀ Q ∈ N, P ≠ Q → Disjoint P.toFinset Q.toFinset

/-- An interaction is *admissible on `B`* (Definition 4.7(2)) when `ℓ_o ⊥ ℓ_{o'}` and
`sym(ℓ_o) ∈ B` for every link `{o, o'}`. -/
def Admissible (B : Set Symbol) (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) : Prop :=
  ∀ P ∈ N, ∀ o ∈ P, ∀ o' ∈ P, o ≠ o' →
    (X.label F o).Complementary (X.label F o') ∧ ∃ f ∈ B, (X.label F o).sym = some f

/-- An interaction is *connected* (Definition 4.7(2)) when every two instances are joined by a
path of links. -/
def Connected (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) : Prop :=
  IndexedFamily.FamConnected X.toProgramme.toGroupoidOver.positionsFunctor F N

/-- An interaction is *solvable* (Definition 4.7(2)) when `E(Γ)` has a unifier. Every link gives
the equation of the arguments of its two values (`equations`); on admissible interactions these
are the paper's equations. -/
def Solvable (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) : Prop :=
  ∃ ρ, Solves (X.equations F N) ρ

/-- An interaction is *complete on `B` relative to `R`* (Definition 4.7(2)) when every occurrence
whose label is a literal on `B` in `R` is linked. -/
def CompleteOn (B : Set Symbol) (R : Set (Label Symbol)) (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) : Prop :=
  ∀ o, X.label F o ∈ R → (∃ f ∈ B, (X.label F o).sym = some f) → ∃ P ∈ N, o ∈ P

/-- An interaction is *accepted on `B` relative to `R`* (Definition 4.7(2)) when it is
admissible, connected, solvable and complete. -/
def AcceptedOn (B : Set Symbol) (R : Set (Label Symbol)) (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) : Prop :=
  X.IsInteraction F N ∧ X.Admissible B F N ∧ X.Connected F N ∧ X.Solvable F N ∧
    X.CompleteOn B R F N

/-! ## The values of a placed family -/

section Placed

variable {X} {F : IndexedFamily.{u', 0} I}

/-- The type of the groupoid over `R_k` at an occurrence is its label. -/
theorem famTyp_eq (o : X.toProgramme.toGroupoidOver.FamPos F) :
    X.toProgramme.toGroupoidOver.famTyp F o = X.label F o :=
  PlacedLabelledList.label_toConfiguration_of_mem (X.list (F.member o.1)) o.2.2

variable (X F) in
/-- The values of a member `v` of a family under permutations `π` of `Pos`: at `π_v(r)`, the
value `e_{(v,r)}`. -/
noncomputable def memberValues (π : F.Index → Equiv.Perm Pos) (v : F.Index) :
    PlacedList Symbol Pos :=
  ⟨(X.list (F.member v)).values.positions.map (π v).toEmbedding, fun q =>
    ((X.list (F.member v)).values.item ((π v).symm q)).rename (Nat.pair (F.instanceCode v))⟩

variable (X F) in
/-- The values of a family under permutations `π` of `Pos`, side by side. -/
noncomputable def placedValues (π : F.Index → Equiv.Perm Pos) : PlacedList Symbol Pos :=
  PlacedList.glueList (X.memberValues F π) (Finset.univ : Finset F.Index).toList

theorem disjoint_memberValues {π : F.Index → Equiv.Perm Pos}
    (hπ : X.toProgramme.toGroupoidOver.IsPlacement F π) {v w : F.Index} (h : v ≠ w) :
    Disjoint (X.memberValues F π v).positions (X.memberValues F π w).positions := by
  refine Finset.disjoint_left.2 fun q hq hq' => h ?_
  obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hq
  obtain ⟨s, hs, hsr⟩ := Finset.mem_map.1 hq'
  exact congrArg Sigma.fst (hπ (show X.toProgramme.toGroupoidOver.placedPos F π ⟨v, ⟨r, hr⟩⟩ =
    X.toProgramme.toGroupoidOver.placedPos F π ⟨w, ⟨s, hs⟩⟩ from hsr.symm))

/-- The renamings by distinct instances put the values of two members apart. -/
theorem apart_memberValues (π : F.Index → Equiv.Perm Pos) {v w : F.Index} (h : v ≠ w) :
    (X.memberValues F π v).Apart (X.memberValues F π w) := by
  intro _ _ _ _ x hx hx'
  obtain ⟨y, -, rfl⟩ := Item.mem_vars_rename.1 hx
  obtain ⟨y', -, hy'⟩ := Item.mem_vars_rename.1 hx'
  exact h (F.instanceCode_injective (Nat.pair_eq_pair.1 hy').1).symm

theorem mem_placedValues_positions (π : F.Index → Equiv.Perm Pos) {q : Pos} :
    q ∈ (X.placedValues F π).positions ↔ ∃ o, X.toProgramme.toGroupoidOver.placedPos F π o = q := by
  rw [placedValues, PlacedList.mem_glueList_positions]
  constructor
  · rintro ⟨v, -, hq⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hq
    exact ⟨⟨v, ⟨r, hr⟩⟩, rfl⟩
  · rintro ⟨⟨v, r⟩, rfl⟩
    exact ⟨v, Finset.mem_toList.2 (Finset.mem_univ v), Finset.mem_map_of_mem _ r.2⟩

/-- Under a placement, the value at the position of an occurrence is its value. -/
theorem placedValues_item {π : F.Index → Equiv.Perm Pos}
    (hπ : X.toProgramme.toGroupoidOver.IsPlacement F π)
    (o : X.toProgramme.toGroupoidOver.FamPos F) :
    (X.placedValues F π).item (X.toProgramme.toGroupoidOver.placedPos F π o) = X.value F o := by
  obtain ⟨v, r⟩ := o
  rw [placedValues, PlacedList.item_glueList (X.memberValues F π)
    ((Finset.nodup_toList _).imp fun h => X.disjoint_memberValues hπ h)
    (Finset.mem_toList.2 (Finset.mem_univ v))
    (show X.toProgramme.toGroupoidOver.placedPos F π ⟨v, r⟩ ∈ (X.memberValues F π v).positions from
      Finset.mem_map_of_mem _ r.2)]
  show ((X.list (F.member v)).values.item ((π v).symm (π v r))).rename _ = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- **The values of a placed family** (Paper I, Lemma "The stellar reading"): the product of the
labelled configurations of the members of a placed family has as values the configuration of
their values side by side, each member with its variables renamed by its instance. -/
theorem values_placedConf (π : F.Index → Equiv.Perm Pos) :
    (X.toProgramme.toGroupoidOver.placedConf F π).values =
      PlacedConfiguration.mk (X.placedValues F π) := by
  have hprod : ∀ l : List (PlacedLabelledConfiguration Symbol Pos),
      ((labelledSystem k Symbol Pos).listProd l).values =
        (l.map PlacedLabelledConfiguration.values).foldr (· * ·) 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons C l ih =>
      rw [LinearContractionSystem.listProd_cons, labelledSystem_mul,
        PlacedLabelledConfiguration.mul_values, ih]
      rfl
  rw [LinearContractionSystem.GroupoidOver.placedConf, hprod, placedValues,
    PlacedConfiguration.mk_glueList _ ((Finset.nodup_toList _).imp fun h =>
      X.apart_memberValues π h),
    LinearContractionSystem.GroupoidOver.placedList, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  exact (PlacedConfiguration.mk_rename_of_injective
    ((X.list (F.member v)).values.transport (π v))
    fun _ _ h => (Nat.pair_eq_pair.1 h).2).symm

theorem solves_placedValues_iff {π : F.Index → Equiv.Perm Pos}
    (hπ : X.toProgramme.toGroupoidOver.IsPlacement F π)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) (ρ : ℕ → Term Symbol) :
    Solves ((X.placedValues F π).equations
        (N.image (Sym2.map (X.toProgramme.toGroupoidOver.placedPos F π)))) ρ ↔
      Solves (X.equations F N) ρ := by
  rw [PlacedList.solves_equations_iff, equations, PlacedList.solves_equations_iff]
  constructor
  · intro h P hP o ho o' ho'
    have h' := h _ (Finset.mem_image_of_mem _ hP) _ (Sym2.mem_map.2 ⟨o, ho, rfl⟩) _
      (Sym2.mem_map.2 ⟨o', ho', rfl⟩)
    rw [placedValues_item hπ, placedValues_item hπ] at h'
    exact h'
  · intro h P' hP' p hp q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨o, ho, rfl⟩ := Sym2.mem_map.1 hp
    obtain ⟨o', ho', rfl⟩ := Sym2.mem_map.1 hq
    rw [placedValues_item hπ, placedValues_item hπ]
    exact h P hP o ho o' ho'

theorem pairSupport_subset_placedValues (π : F.Index → Equiv.Perm Pos)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) :
    pairSupport (N.image (Sym2.map (X.toProgramme.toGroupoidOver.placedPos F π))) ⊆
      (X.placedValues F π).positions := by
  intro q hq
  obtain ⟨P', hP', hqP'⟩ := mem_pairSupport.1 hq
  obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hP'
  obtain ⟨o, -, rfl⟩ := Sym2.mem_map.1 hqP'
  exact (X.mem_placedValues_positions π).2 ⟨o, rfl⟩

end Placed

/-! ## Residuals (Definition 4.7(3)) -/

variable [Infinite Pos]

/-- The position in `Pos` of an occurrence of a family, under the placement of the family. -/
noncomputable abbrev place (F : IndexedFamily.{u', 0} I)
    (o : X.toProgramme.toGroupoidOver.FamPos F) : Pos :=
  X.toProgramme.toGroupoidOver.placedPos F (X.toProgramme.toGroupoidOver.placement F) o

theorem place_injective (F : IndexedFamily.{u', 0} I) : Function.Injective (X.place F) :=
  X.toProgramme.toGroupoidOver.isPlacement_placement F

/-- **A principal unifier** `θ_Γ` of `E(Γ)`, when it has a unifier. -/
noncomputable def unifier (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) : ℕ → Term Symbol :=
  (X.occurrenceList F).unifier N

/-- **The residual** `res(Γ)` of an interaction (Definition 4.7(3)): the labelled list of its
unlinked occurrences `o`, each at its position under the placement of the family, with the values
`e_o[θ_Γ]` under the principal unifier `θ_Γ` of `E(Γ)` and the labels `ℓ_o`. -/
noncomputable def residual (F : IndexedFamily.{u', 0} I)
    (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))) :
    PlacedLabelledList Symbol Pos where
  values := ⟨(Finset.univ.filter fun o => o ∉ pairSupport N).image (X.place F),
    Function.extend (X.place F) (fun o => (X.value F o).subst (X.unifier F N))
      fun _ => .term (.var 0)⟩
  label := Function.extend (X.place F) (fun o => (X.list (F.member o.1)).label o.2)
    fun _ => .term (.var 0)
  isInstance := by
    intro q hq
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hq
    simp only [(X.place_injective F).extend_apply]
    exact (Item.isInstance_subst _ _).trans ((Item.isInstance_rename _ _).trans
      ((X.list (F.member o.1)).isInstance o.2 o.2.2))

omit [Infinite Pos] in
/-- **The weight** `w(Γ) := ∏_v w(x_v)` of an interaction `Γ` with the family `F`
(Definition 4.7(3)): the product of the weights of its instances. -/
def interactionWeight (F : IndexedFamily.{u', 0} I) : k :=
  ∏ v, X.toGroupoidOver.weight (F.member v)

omit [Infinite Pos] in
/-- **The degree** `n(Γ) := ∑_v n(x_v)` of an interaction `Γ` with the family `F`
(Definition 4.7(3)): the sum of the degrees of its instances. -/
def interactionDegree (F : IndexedFamily.{u', 0} I) : ℕ :=
  ∑ v, X.toGroupoidOver.degree (F.member v)

section Residual

variable {X} {F : IndexedFamily.{u', 0} I}
  {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))}

theorem mem_residual_positions {q : Pos} :
    q ∈ (X.residual F N).values.positions ↔ ∃ o, o ∉ pairSupport N ∧ X.place F o = q := by
  simp only [residual, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem residual_item (o : X.toProgramme.toGroupoidOver.FamPos F) :
    (X.residual F N).values.item (X.place F o) = (X.value F o).subst (X.unifier F N) := by
  simp only [residual]
  exact (X.place_injective F).extend_apply _ _ o

theorem residual_label (o : X.toProgramme.toGroupoidOver.FamPos F) :
    (X.residual F N).label (X.place F o) = (X.list (F.member o.1)).label o.2 := by
  simp only [residual]
  exact (X.place_injective F).extend_apply _ _ o

/-- **The contraction of a solvable interaction** (Paper I, Lemma "The stellar reading"): the
labelled configuration of the placed family contracts, along the links placed, to the labelled
configuration of the residual. -/
theorem contract_placedConf (h : X.Solvable F N) :
    (X.toProgramme.toGroupoidOver.placedConf F (X.toProgramme.toGroupoidOver.placement F)).contract
        (N.image (Sym2.map (X.place F))) =
      some (X.residual F N).toConfiguration := by
  have hπ := X.toProgramme.toGroupoidOver.isPlacement_placement F
  have hθ : Principal ((X.placedValues F (X.toProgramme.toGroupoidOver.placement F)).equations
      (N.image (Sym2.map (X.place F)))) (X.unifier F N) :=
    (principal_congr_solves (X.solves_placedValues_iff hπ N) _).2
      (PlacedList.principal_unifier h)
  have hv : (X.toProgramme.toGroupoidOver.placedConf F
      (X.toProgramme.toGroupoidOver.placement F)).values.contract
        (N.image (Sym2.map (X.place F))) =
      some (PlacedConfiguration.mk ((X.placedValues F
        (X.toProgramme.toGroupoidOver.placement F)).contractWith
          (N.image (Sym2.map (X.place F))) (X.unifier F N))) := by
    rw [X.values_placedConf _, PlacedConfiguration.contract_mk,
      PlacedList.contractRep_of_principal (X.pairSupport_subset_placedValues _ N) hθ]
  have hpos : ((X.placedValues F (X.toProgramme.toGroupoidOver.placement F)).contractWith
      (N.image (Sym2.map (X.place F))) (X.unifier F N)).positions =
      (X.residual F N).values.positions := by
    ext q
    rw [mem_residual_positions]
    simp only [PlacedList.contractWith, Finset.mem_sdiff]
    rw [X.mem_placedValues_positions]
    constructor
    · rintro ⟨⟨o, rfl⟩, hq⟩
      refine ⟨o, fun ho => hq ?_, rfl⟩
      obtain ⟨P, hP, hoP⟩ := mem_pairSupport.1 ho
      exact mem_pairSupport.2 ⟨_, Finset.mem_image_of_mem _ hP, Sym2.mem_map.2 ⟨o, hoP, rfl⟩⟩
    · rintro ⟨o, ho, rfl⟩
      refine ⟨⟨o, rfl⟩, fun hq => ho ?_⟩
      obtain ⟨P', hP', hoP'⟩ := mem_pairSupport.1 hq
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
      obtain ⟨o', ho', he⟩ := Sym2.mem_map.1 hoP'
      rw [X.place_injective F he] at ho'
      exact mem_pairSupport.2 ⟨P, hP, ho'⟩
  have hc := PlacedLabelledConfiguration.contract_of_values_eq_some hv
  rw [hc]
  refine congrArg some (PlacedLabelledConfiguration.ext ?_ (funext fun q => ?_))
  · refine PlacedConfiguration.mk_eq_mk.2 (PlacedList.Variant.of_eqOn hpos fun q hq => ?_)
    obtain ⟨o, -, rfl⟩ := mem_residual_positions.1 (hpos ▸ hq)
    rw [residual_item]
    show _ = ((X.placedValues F _).item (X.place F o)).subst _
    rw [placedValues_item hπ]
  · by_cases hq : q ∈ (X.residual F N).values.positions
    · have hq' : q ∈ ((X.placedValues F (X.toProgramme.toGroupoidOver.placement F)).contractWith
          (N.image (Sym2.map (X.place F))) (X.unifier F N)).positions := by
        rw [hpos]
        exact hq
      obtain ⟨o, -, rfl⟩ := mem_residual_positions.1 hq
      rw [PlacedLabelledConfiguration.label_of_contract_eq_some hc hq',
        PlacedLabelledList.label_toConfiguration_of_mem _ hq, residual_label]
      exact (LinearContractionSystem.GroupoidOver.typ_placedConf hπ o).trans (famTyp_eq o)
    · have hq' : q ∉ ((X.placedValues F (X.toProgramme.toGroupoidOver.placement F)).contractWith
          (N.image (Sym2.map (X.place F))) (X.unifier F N)).positions := by
        rw [hpos]
        exact hq
      rw [PlacedLabelledConfiguration.label_eq_off _ _ hq',
        PlacedLabelledConfiguration.label_eq_off _ _ hq]

/-- **Solvable means a contraction other than `0`** (Paper I, Lemma "The stellar reading"). -/
theorem famContract_ne_zero_iff :
    X.toProgramme.toGroupoidOver.famContract F N ≠ 0 ↔ X.Solvable F N := by
  have hπ := X.toProgramme.toGroupoidOver.isPlacement_placement F
  rw [LinearContractionSystem.GroupoidOver.famContract, labelledSystem_contract]
  constructor
  · intro h
    by_contra hs
    apply h
    rw [PlacedLabelledConfiguration.contract_of_values_eq_none, optionSingle_none]
    rw [X.values_placedConf _, PlacedConfiguration.contract_mk]
    refine PlacedList.contractRep_of_not_solvable fun ⟨ρ, hρ⟩ => hs ⟨ρ, ?_⟩
    exact (X.solves_placedValues_iff hπ N ρ).1 hρ
  · intro h
    rw [X.contract_placedConf h, optionSingle_some]
    exact Finsupp.single_ne_zero.2 one_ne_zero

/-- **The residual of a solvable interaction** (Paper I, Lemma "The stellar reading"): the residual
of the groupoid over `R_k` is the labelled configuration of `res(Γ)`. -/
theorem famResidual_eq (h : X.Solvable F N) :
    X.toProgramme.toGroupoidOver.famResidual F N = (X.residual F N).toConfiguration :=
  LinearContractionSystem.residual_eq (by
    rw [labelledSystem_contract, X.contract_placedConf h, optionSingle_some])

omit [Infinite Pos] in
/-- A link with complementary labels is on `B` exactly when the symbol of its labels is in `B`. -/
theorem edgeOn_iff {B : Set Symbol} {o o' : X.toProgramme.toGroupoidOver.FamPos F}
    (h : (X.label F o).Complementary (X.label F o')) :
    (labelledSystem k Symbol Pos).EdgeOn B (s(o, o').map (X.toProgramme.toGroupoidOver.famTyp F)) ↔
      ∃ f ∈ B, (X.label F o).sym = some f := by
  have he : (labelledSystem k Symbol Pos).edgeSymbol
      (s(o, o').map (X.toProgramme.toGroupoidOver.famTyp F)) = (X.label F o).sym := by
    rw [Sym2.map_mk, famTyp_eq, famTyp_eq, LinearContractionSystem.edgeSymbol, Sym2.lift_mk]
    exact ite_eq_left h.sym_eq
  rw [LinearContractionSystem.EdgeOn, he]

/-- **The stellar reading** (Paper I, Lemma "The stellar reading"): an interaction is accepted on
`B` relative to `R` exactly when its links are a connected interaction matching of the selection
`(B, R)` of the groupoid over `R_k`, with a contraction other than `0`. -/
theorem acceptedOn_iff {B : Set Symbol} {R : Set (Label Symbol)} :
    X.AcceptedOn B R F N ↔
      (X.toProgramme.toGroupoidOver.IsInteraction ((labelledSystem k Symbol Pos).selectionOn B R)
          F N ∧
        IndexedFamily.FamConnected X.toProgramme.toGroupoidOver.positionsFunctor F N) ∧
      X.toProgramme.toGroupoidOver.famContract F N ≠ 0 := by
  rw [LinearContractionSystem.GroupoidOver.isInteraction_selectionOn_iff, famContract_ne_zero_iff]
  constructor
  · rintro ⟨⟨-, hdiag, hdisj⟩, hadm, hconn, hsolv, hcomp⟩
    refine ⟨⟨⟨⟨fun P hP => ⟨hdiag P hP, fun _ _ => Finset.mem_univ _, fun o ho o' ho' h => ?_⟩,
      hdisj⟩, fun o ho => ?_, fun P hP => ?_⟩, hconn⟩, hsolv⟩
    · rw [famTyp_eq, famTyp_eq]
      exact (hadm P hP o ho o' ho' h).1
    · rw [famTyp_eq] at ho
      exact hcomp o ho.1 ho.2
    · induction P using Sym2.ind with
      | mk o o' =>
        have hne : o ≠ o' := fun h => hdiag _ hP (Sym2.mk_isDiag_iff.2 h)
        have ha := hadm _ hP o (Sym2.mem_mk_left o o') o' (Sym2.mem_mk_right o o') hne
        exact (edgeOn_iff ha.1).2 ha.2
  · rintro ⟨⟨⟨⟨hpair, hdisj⟩, hcomp, hedge⟩, hconn⟩, hsolv⟩
    refine ⟨⟨hconn.1, fun P hP => (hpair P hP).1, hdisj⟩, fun P hP o ho o' ho' h => ?_, hconn,
      hsolv, fun o hR hB => hcomp o ?_⟩
    · have hc : (X.label F o).Complementary (X.label F o') := by
        have := (hpair P hP).2.2 o ho o' ho' h
        rwa [famTyp_eq, famTyp_eq] at this
      refine ⟨hc, (edgeOn_iff hc).1 ?_⟩
      rw [← (Sym2.mem_and_mem_iff h).1 ⟨ho, ho'⟩]
      exact hedge P hP
    · rw [famTyp_eq]
      exact ⟨hR, hB⟩

end Residual

end LabelledProgramme

end Contraction
