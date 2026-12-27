import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Merging
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.RequiredLabels
import TranscendentalSyntax.Staging.Labelled.Adequacy

/-!
# Transport along renamings, and merging for unions

Paper I (Structure) at main 53df42cb, Lemma 3.13 (Transport, STR-030) for renamings of the labelled
clauses at each index, and Lemma A.11 (Merging, STR-401) for programmes without groups and sets of
classes of accepted interactions.

* **Renamings of labelled clauses** (`LabelledRenaming`): a renaming of the values (the core's
  `Clause.Renaming`) whose bijection of positions keeps the labels. Labelled clauses that are
  variants have one (`LabelledRenaming.ofVariant`): the positions follow the permutation of the
  items, and the values are renamed by a substitution injective on their variables, as in the
  core's `Clause.Variant.renaming`.
* **Transport** (`accepted_movePositions_iff`, `residual_variant_movePositions`). Let `s i` rename
  the clause of `X` at each index `i` into that of `X'`. Moving the links of an interaction along
  the bijections of positions (the core's `Interaction.movePositions`) keeps, each alone and both
  ways, admissibility on `A` read on the labels (`complementary_labels_movePositions_iff`),
  connectedness (`connected_movePositions_iff`, from the core's
  `Interaction.reaches_movePositions_iff`), solvability (`solvable_movePositions_iff`, from the
  core's `Interaction.solvable_of_movePositions`), and completeness on `A` relative to every
  requirement `r` (`completeRelative_movePositions_iff`, with the package's `RequiredRelative`),
  as the labels are kept. Read on the values, admissibility with connectedness is kept too
  (`admissible_movePositions_iff`, from the core's `Interaction.admissible_movePositions`), and,
  with requirements that agree, acceptance. The residuals of a solvable interaction and of the
  moved one are variants: the unlinked occurrences correspond by a permutation, the values are
  renamed by one substitution and the labels are kept (`residualWith_movePositions_perm`), and a
  principal unifier of one side factors through one of the other.
* **Classes** (`transportEquiv`). Moving the links is a bijection of the classes that keeps
  residuals up to variants, degrees and groupoid weights (`autCard_movePositions`), so the graded
  weighted executions agree (`gradedWeightedExecution_transport`).
* **Merging for unions** (`mergeClass`, `tsum_groupoidWeight_mergeClass_preimage`,
  `tsum_groupoidWeight_mergeClass_degree`, `gradedWeightedExecution_union_merge`). Let `k` map the
  indices of `Z` to those of `Q`, keeping degrees, with the weight of each index of `Q` the sum of
  the weights over it, and `s j` a renaming of the clause of `j` into that of `k j`, with
  requirements that agree. For an interaction `Γ` over `W + Z`, moving its links along the `s j` and
  giving each instance of `Z` of index `j` the index `k j` gives the interaction `Γ^s` over `W + Q`;
  on classes this is `mergeClass`, the transport followed by the core's `Programme.reindexClass`.
  For every set `S` of classes of `W + Q` on `B`, the classes of `W + Z` sent into `S` weigh what
  `S` weighs, degree by degree, by `tsum_groupoidWeight_reindexClass_preimage`; so the graded
  weighted executions agree.

Deviations from the paper's statements:
* Lemma 3.13 allows a bijection of the instances and a morphism `s_v` of `Rc` at each instance,
  which may rename labels. Here the instances stay, and `s_v` depends only on the index of `v` and
  keeps the labels. Item (2) is read as: the residuals are variants, with a permutation of the
  unlinked occurrences (`residualWith_movePositions_perm`); that the moved positions are
  themselves the morphism of `Rc` is not stated.
* Lemma A.11 allows any bijections `s_j` of positions, any set `𝒜'` of interactions over `Q + W`
  closed under isomorphism, and a programme `W` with groups. Here the `s_j` are renamings that keep
  labels, `𝒜'` is the set of accepted interactions on `B` whose classes lie in `S`, and no
  programme carries groups.

Core declarations used: `Clause.Renaming`, `Clause.renamed_of_perm`, `exists_positions_of_perm`,
`Interaction.movePositions`, `Interaction.movePositions_movePositions`,
`Interaction.Renamings.pos`, `Interaction.admissible_movePositions`,
`Interaction.reaches_movePositions_iff`,
`Interaction.solvable_of_movePositions`, `Interaction.equations_movePositions`,
`Interaction.unlinked_movePositions_perm`, `Interaction.moveOccurrence_symm`,
`Interaction.mem_endpoints_movePositions_iff`, `Interaction.instanceSubst_slot`,
`Interaction.unifier_principal`, `Programme.residualWith`, `Programme.residualWith_instantiate`,
`Programme.reindexClass`, `Programme.residual_reindexClass`, `ProgrammeExecution.residual_mk`.
Package declarations used: `RequiredRelative`,
`isomorphic_movePositions`, `autCard_movePositions`, `groupoidWeight_rep_mk`,
`interactionDegree_eq`, `gradedWeightedExecution_eq_of_equiv`,
`tsum_groupoidWeight_reindexClass_preimage`, `classDegree_reindexClass`,
`gradedWeightedExecution_reindex`.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u v

variable {Symbol : Type v}

/-! ## Renamings of labelled clauses -/

/-- A *renaming* of a labelled clause `c` into `c'`: a renaming of the values (the core's
`Clause.Renaming`) whose bijection of positions keeps the labels. It is a morphism of `Rc` that
renames no label. -/
structure LabelledRenaming (c c' : LabelledClause Symbol) where
  /-- The renaming of the values. -/
  toRenaming : Clause.Renaming c.values c'.values
  /-- The bijection of positions keeps the labels. -/
  labels_pos : ∀ k, c'.labels[toRenaming.pos k]? = c.labels[k]?

namespace LabelledRenaming

variable {c c' : LabelledClause Symbol}

/-- The identity renaming. -/
def refl (c : LabelledClause Symbol) : LabelledRenaming c c where
  toRenaming :=
    { pos := id
      posInv := id
      posInv_pos := fun _ => rfl
      pos_posInv := fun _ => rfl
      forward := Term.var
      backward := Term.var
      getElem?_pos := fun k => by
        have h : Item.subst (Symbol := Symbol) Term.var = id := funext Item.subst_var
        simp [h]
      backward_forward := fun x _ => by simp }
  labels_pos _ := rfl

/-- The inverse renaming. -/
def symm (s : LabelledRenaming c c') : LabelledRenaming c' c where
  toRenaming := s.toRenaming.symm
  labels_pos k := by
    have h := s.labels_pos (s.toRenaming.posInv k)
    rw [s.toRenaming.pos_posInv] at h
    exact h.symm

/-- A renaming carries each labelled item to its value renamed, with its label. -/
theorem getElem?_pos (s : LabelledRenaming c c') (k : ℕ) :
    c'[s.toRenaming.pos k]? = c[k]?.map (LabelledItem.instantiate s.toRenaming.forward) := by
  have hv := s.toRenaming.getElem?_pos k
  have hl := s.labels_pos k
  simp only [LabelledClause.values, LabelledClause.labels, List.getElem?_map] at hv hl
  cases hk : c[k]? with
  | none =>
    rw [hk, Option.map_none, Option.map_none] at hv
    rw [Option.map_none]
    exact Option.map_eq_none_iff.mp hv
  | some l =>
    rw [hk, Option.map_some, Option.map_some] at hv
    rw [hk, Option.map_some] at hl
    obtain ⟨l', hl', hv'⟩ := Option.map_eq_some_iff.mp hv
    rw [hl', Option.map_some, Option.some.injEq] at hl
    rw [hl', Option.map_some]
    exact congrArg some (LabelledItem.ext hv' hl)

/-- **Labelled clauses that are variants have a renaming** of one into the other: the positions
follow the permutation of the items, which keeps the labels, and the values are renamed by a
substitution injective on their variables. -/
theorem ofVariant (h : LabelledClause.Variant c c') : Nonempty (LabelledRenaming c c') := by
  classical
  obtain ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩ := h
  have hρv : (c.values.subst ρ).Perm c'.values := by
    rw [← LabelledClause.values_instantiate]
    exact hρ.map LabelledItem.value
  have hσv : (c'.values.subst σ).Perm c.values := by
    rw [← LabelledClause.values_instantiate]
    exact hσ.map LabelledItem.value
  have hθ : (c.values.subst fun x => (ρ x).subst σ).Perm c.values := by
    rw [← Clause.subst_subst]
    exact (hρv.map (Item.subst σ)).trans hσv
  obtain ⟨hvar, hinj⟩ := Clause.renamed_of_perm hθ
  have hρvar : ∀ x ∈ c.values.vars, ∃ y, ρ x = .var y := by
    intro x hx
    obtain ⟨y, hy⟩ := hvar x hx
    cases hρx : ρ x with
    | var z => exact ⟨z, rfl⟩
    | symbol t => simp [hρx] at hy
    | pair a b => simp [hρx] at hy
  have hρinj : ∀ x ∈ c.values.vars, ∀ x' ∈ c.values.vars, ρ x = ρ x' → x = x' :=
    fun x hx x' hx' he => hinj x hx x' hx' (by simp only [he])
  let back : ℕ → Term Symbol := fun z =>
    if hz : ∃ x ∈ c.values.vars, ρ x = .var z then .var (Classical.choose hz) else .var z
  have hback : ∀ x ∈ c.values.vars, (ρ x).subst back = .var x := by
    intro x hx
    obtain ⟨z, hz⟩ := hρvar x hx
    have hex : ∃ x ∈ c.values.vars, ρ x = .var z := ⟨x, hx, hz⟩
    rw [hz, Term.subst_var]
    simp only [back]
    split
    · rename_i hex'
      obtain ⟨hm, hc⟩ := Classical.choose_spec hex'
      rw [hρinj _ hm x hx (hc.trans hz.symm)]
    · contradiction
  obtain ⟨f, g, hgf, hfg, hget⟩ := exists_positions_of_perm hρ
  refine ⟨{
      toRenaming :=
        { pos := f
          posInv := g
          posInv_pos := hgf
          pos_posInv := hfg
          forward := ρ
          backward := back
          getElem?_pos := fun k => ?_
          backward_forward := fun x hx => ?_ }
      labels_pos := fun k => ?_ }⟩
  · simp only [LabelledClause.values, List.getElem?_map, hget k, LabelledClause.instantiate,
      Option.map_map]
    rfl
  · rw [Item.subst_comp]
    refine (Item.subst_congr fun y hy => ?_).trans (Item.subst_var x)
    exact hback y (Clause.mem_vars.2 ⟨x, hx, hy⟩)
  · simp only [LabelledClause.labels, List.getElem?_map, hget k, LabelledClause.instantiate,
      Option.map_map]
    rfl

end LabelledRenaming

/-! ## Transport along renamings of the labelled clauses -/

section Transport

variable {ι : Type u} {X X' : Programme ι Symbol}

/-- The renamings of the values of the clauses. -/
def valueRenamings (s : ∀ i, LabelledRenaming (X.clauses i) (X'.clauses i)) :
    ∀ i, Clause.Renaming (X.values i) (X'.values i) :=
  fun i => (s i).toRenaming

variable (s : ∀ i, LabelledRenaming (X.clauses i) (X'.clauses i))

/-- Moving the links along the renamings and back gives the interaction. -/
theorem movePositions_symm_valueRenamings (δ : Interaction ι) :
    (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).movePositions
      (Interaction.Renamings.pos (valueRenamings fun i => (s i).symm)) = δ :=
  Interaction.movePositions_movePositions (fun i => (s i).toRenaming.posInv_pos) δ

/-- Moving the links back along the renamings and then along them gives the interaction. -/
theorem movePositions_valueRenamings_symm (δ : Interaction ι) :
    (δ.movePositions (Interaction.Renamings.pos (valueRenamings fun i => (s i).symm))).movePositions
      (Interaction.Renamings.pos (valueRenamings s)) = δ :=
  Interaction.movePositions_movePositions (fun i => (s i).toRenaming.pos_posInv) δ

/-- Moving the links keeps the label at each occurrence. -/
theorem literal_labels_movePositions (δ : Interaction ι) (o : Occurrence) :
    (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).literal X'.labels
        (δ.moveOccurrence (Interaction.Renamings.pos (valueRenamings s)) o) =
      δ.literal X.labels o := by
  have h : (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).item X'.labels
      (δ.moveOccurrence (Interaction.Renamings.pos (valueRenamings s)) o) =
        δ.item X.labels o := by
    cases hn : δ.instances[o.inst]? with
    | none =>
      rw [Interaction.moveOccurrence_of_none hn]
      simp [Interaction.item_eq_bind, hn]
    | some i =>
      rw [Interaction.moveOccurrence_of_some hn]
      simp only [Interaction.item_eq_bind, Interaction.movePositions_instances, hn,
        Option.bind_some]
      exact (s i).labels_pos o.pos
  simp only [Interaction.literal, h]

/-- Moving the links renames the value at each occurrence and keeps its label. -/
theorem labelledAt_movePositions (δ : Interaction ι) (o : Occurrence) :
    X'.labelledAt (δ.movePositions (Interaction.Renamings.pos (valueRenamings s)))
        (δ.moveOccurrence (Interaction.Renamings.pos (valueRenamings s)) o) =
      match δ.instances[o.inst]? with
      | some i => (X.labelledAt δ o).map (LabelledItem.instantiate (s i).toRenaming.forward)
      | none => none := by
  cases hn : δ.instances[o.inst]? with
  | none =>
    rw [Interaction.moveOccurrence_of_none hn]
    simp [Programme.labelledAt, hn]
  | some i =>
    rw [Interaction.moveOccurrence_of_some hn]
    simp only [Programme.labelledAt, Interaction.movePositions_instances, hn, Option.bind_some]
    exact (s i).getElem?_pos o.pos

/-- The residual with a substitution of the moved interaction is a permutation of the residual of
the interaction with the renamings and the substitution. -/
theorem residualWith_movePositions_perm (δ : Interaction ι) (μ : ℕ → Term Symbol) :
    (X'.residualWith (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))) μ).Perm
      (X.residualWith δ fun v =>
        (δ.instanceSubst (fun i => (s i).toRenaming.forward) v).subst μ) := by
  unfold Programme.residualWith
  refine ((Interaction.unlinked_movePositions_perm (valueRenamings s) δ).filterMap _).trans
    (List.Perm.of_eq ?_)
  rw [List.filterMap_map]
  congr 1
  funext o
  simp only [Function.comp, Interaction.moveOccurrence_inst, labelledAt_movePositions s]
  cases hn : δ.instances[o.inst]? with
  | none =>
    have : X.labelledAt δ o = none := by simp [Programme.labelledAt, hn]
    simp [this]
  | some i =>
    cases X.labelledAt δ o with
    | none => rfl
    | some l =>
      simp only [Option.map_some, LabelledItem.instantiate_instantiate]
      refine congrArg (fun f => some (l.instantiate f)) (funext fun y => ?_)
      rw [Interaction.instanceSubst_slot _ δ hn, Term.subst_rename]

/-- **Transport, residuals** (Lemma 3.13(2)): the residual of the moved interaction is an
instance of the residual of the interaction. -/
theorem residual_instanceOf_movePositions [DecidableEq Symbol] {δ : Interaction ι}
    (hδ : δ.Solvable X.values)
    (hδ' : (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).Solvable X'.values) :
    LabelledClause.InstanceOf (X.residual δ)
      (X'.residual (δ.movePositions (Interaction.Renamings.pos (valueRenamings s)))) := by
  obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.1 hδ
  obtain ⟨μ', hμ'⟩ := Interaction.solvable_iff_unifier.1 hδ'
  have hs : FiniteUnification.Solves (δ.equations X.values)
      (fun v => (δ.instanceSubst (fun i => (s i).toRenaming.forward) v).subst μ') := by
    have h := (Interaction.unifier_principal hμ').1
    rw [Interaction.equations_movePositions (valueRenamings s) δ,
      FiniteUnification.solves_transform_iff] at h
    exact h
  obtain ⟨θ, hθ⟩ := (Interaction.unifier_principal hμ).2 _ hs
  refine ⟨θ, ?_⟩
  unfold Programme.residual
  rw [hμ, hμ', Option.getD_some, Option.getD_some, Programme.residualWith_instantiate]
  refine (List.Perm.of_eq ?_).trans (residualWith_movePositions_perm s δ μ').symm
  congr 1
  funext v
  exact (hθ v).symm

/-- **Transport, residuals** (Lemma 3.13(2)): the residuals of a solvable interaction and of the
moved interaction are variants. -/
theorem residual_variant_movePositions [DecidableEq Symbol] {δ : Interaction ι}
    (hδ : δ.Solvable X.values) :
    LabelledClause.Variant
      (X'.residual (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))))
      (X.residual δ) := by
  have hδ' : (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).Solvable
      X'.values := by
    have h := hδ
    rw [← movePositions_symm_valueRenamings s δ] at h
    exact Interaction.solvable_of_movePositions (valueRenamings fun i => (s i).symm) h
  refine ⟨?_, residual_instanceOf_movePositions s hδ hδ'⟩
  have h := residual_instanceOf_movePositions (fun i => (s i).symm) hδ'
    (by rw [movePositions_symm_valueRenamings s]; exact hδ)
  rwa [movePositions_symm_valueRenamings s] at h

variable {s}

/-- **Transport, completeness** (Lemma 3.13(1)): with requirements that agree, the moved
interaction is complete exactly when the interaction is, as the labels are kept. -/
theorem complete_movePositions_iff (hreq : ∀ a, X.requirement a ↔ X'.requirement a)
    {A : Symbol → Prop} {δ : Interaction ι} :
    X'.Complete A (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))) ↔
      X.Complete A δ := by
  constructor
  · intro h o a ha hr
    have h' := h (δ.moveOccurrence (Interaction.Renamings.pos (valueRenamings s)) o) a
      (by rw [literal_labels_movePositions s]; exact ha) ⟨hr.1, (hreq a).1 hr.2⟩
    exact (Interaction.mem_endpoints_movePositions_iff (valueRenamings s) δ o).1 h'
  · intro h o' a ha hr
    rw [← Interaction.moveOccurrence_symm (valueRenamings s) δ o'] at ha ⊢
    rw [literal_labels_movePositions s] at ha
    exact (Interaction.mem_endpoints_movePositions_iff (valueRenamings s) δ _).2
      (h _ a ha ⟨hr.1, (hreq a).2 hr.2⟩)

/-- **Transport, admissibility** (Lemma 3.13(1)): the moved interaction is admissible on `A`, and
connected, exactly when the interaction is. -/
theorem admissible_movePositions_iff {A : Symbol → Prop} {δ : Interaction ι} :
    (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).Admissible X'.values A ↔
      δ.Admissible X.values A := by
  refine ⟨fun h => ?_, Interaction.admissible_movePositions (valueRenamings s)⟩
  have h' := Interaction.admissible_movePositions (valueRenamings fun i => (s i).symm) h
  rwa [movePositions_symm_valueRenamings s] at h'

/-- **Transport, admissibility on the labels** (Lemma 3.13(1)): each link of the moved
interaction joins complementary labels with their symbol in `A` exactly when each link of the
interaction does. This is the paper's admissibility, which reads labels, without connectedness. -/
theorem complementary_labels_movePositions_iff {A : Symbol → Prop} {δ : Interaction ι} :
    (∀ l ∈ (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).links, ∃ a b,
      (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).literal X'.labels l.1 =
          some a ∧
        (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).literal X'.labels l.2 =
          some b ∧ A a.symbol ∧ a.Complementary b) ↔
      ∀ l ∈ δ.links, ∃ a b, δ.literal X.labels l.1 = some a ∧ δ.literal X.labels l.2 = some b ∧
        A a.symbol ∧ a.Complementary b := by
  simp only [Interaction.movePositions_links, List.forall_mem_map, literal_labels_movePositions s]

/-- **Transport, connectedness** (Lemma 3.13(1)): the moved interaction is connected exactly when
the interaction is. -/
theorem connected_movePositions_iff {δ : Interaction ι} :
    (∀ n < (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).instances.length,
        (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).Reaches 0 n) ↔
      ∀ n < δ.instances.length, δ.Reaches 0 n := by
  simp only [Interaction.movePositions_instances, Interaction.reaches_movePositions_iff]

/-- **Transport, completeness** (Lemma 3.13(1)): for every requirement `r`, the moved interaction
is complete on `A` relative to `r` exactly when the interaction is, as the labels are kept. -/
theorem completeRelative_movePositions_iff {r : Literal Symbol → Prop} {A : Symbol → Prop}
    {δ : Interaction ι} :
    (∀ o, RequiredRelative X' r A
        (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))) o →
      o ∈ (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).endpoints) ↔
      ∀ o, RequiredRelative X r A δ o → o ∈ δ.endpoints := by
  constructor
  · rintro h o ⟨a, ha, hA, hr⟩
    refine (Interaction.mem_endpoints_movePositions_iff (valueRenamings s) δ o).1
      (h _ ⟨a, ?_, hA, hr⟩)
    rw [literal_labels_movePositions s]
    exact ha
  · rintro h o' ⟨a, ha, hA, hr⟩
    rw [← Interaction.moveOccurrence_symm (valueRenamings s) δ o'] at ha ⊢
    rw [literal_labels_movePositions s] at ha
    exact (Interaction.mem_endpoints_movePositions_iff (valueRenamings s) δ _).2
      (h _ ⟨a, ha, hA, hr⟩)

/-- **Transport, solvability** (Lemma 3.13(1)): the moved interaction is solvable exactly when the
interaction is. -/
theorem solvable_movePositions_iff {δ : Interaction ι} :
    (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))).Solvable X'.values ↔
      δ.Solvable X.values := by
  refine ⟨Interaction.solvable_of_movePositions (valueRenamings s), fun h => ?_⟩
  rw [← movePositions_symm_valueRenamings s δ] at h
  exact Interaction.solvable_of_movePositions (valueRenamings fun i => (s i).symm) h

/-- **Transport, acceptance** (Lemma 3.13(1)): with requirements that agree, the moved
interaction is accepted exactly when the interaction is. -/
theorem accepted_movePositions_iff (hreq : ∀ a, X.requirement a ↔ X'.requirement a)
    {A : Symbol → Prop} {δ : Interaction ι} :
    X'.Accepted A (δ.movePositions (Interaction.Renamings.pos (valueRenamings s))) ↔
      X.Accepted A δ :=
  ⟨fun h => ⟨admissible_movePositions_iff.1 h.admissible, solvable_movePositions_iff.1 h.solvable,
      (complete_movePositions_iff hreq).1 h.complete⟩,
    fun h => ⟨admissible_movePositions_iff.2 h.admissible, solvable_movePositions_iff.2 h.solvable,
      (complete_movePositions_iff hreq).2 h.complete⟩⟩

variable (s)

/-- **The class map along the renamings**: the class of an accepted interaction goes to the class
of the interaction with its links moved. -/
def transportClass (hreq : ∀ a, X.requirement a ↔ X'.requirement a) (A : Symbol → Prop) :
    ProgrammeExecution X A → ProgrammeExecution X' A :=
  Quotient.lift (fun δ => ProgrammeExecution.mk X' A
      (δ.1.movePositions (Interaction.Renamings.pos (valueRenamings s)))
      ((accepted_movePositions_iff hreq).2 δ.2))
    fun δ δ' (h : Interaction.Isomorphic δ.1 δ'.1) => Quotient.sound
      (show Interaction.Isomorphic _ _ from
        isomorphic_movePositions (Interaction.Renamings.pos (valueRenamings s))
        (linksAtInstances_of_admissible δ.2.admissible)
        (linksAtInstances_of_admissible δ'.2.admissible) h)

/-- The class map sends the class of an accepted interaction to the class of the moved
interaction. -/
theorem transportClass_mk (hreq : ∀ a, X.requirement a ↔ X'.requirement a)
    {A : Symbol → Prop} (δ : Interaction ι) (h : X.Accepted A δ) :
    transportClass s hreq A (ProgrammeExecution.mk X A δ h) =
      ProgrammeExecution.mk X' A (δ.movePositions (Interaction.Renamings.pos (valueRenamings s)))
        ((accepted_movePositions_iff hreq).2 h) :=
  rfl

/-- **Moving the links is a bijection of the classes**, with the inverse renamings as inverse. -/
def transportEquiv (hreq : ∀ a, X.requirement a ↔ X'.requirement a) (A : Symbol → Prop) :
    ProgrammeExecution X A ≃ ProgrammeExecution X' A where
  toFun := transportClass s hreq A
  invFun := transportClass (fun i => (s i).symm) (fun a => (hreq a).symm) A
  left_inv c := by
    obtain ⟨δ, h, rfl⟩ := ProgrammeExecution.exists_mk X A c
    rw [transportClass_mk, transportClass_mk]
    refine (ProgrammeExecution.mk_eq_mk X A).2 ?_
    rw [movePositions_symm_valueRenamings s]
    exact Interaction.Isomorphic.refl δ
  right_inv c := by
    obtain ⟨δ, h, rfl⟩ := ProgrammeExecution.exists_mk X' A c
    rw [transportClass_mk, transportClass_mk]
    refine (ProgrammeExecution.mk_eq_mk X' A).2 ?_
    rw [movePositions_valueRenamings_symm s]
    exact Interaction.Isomorphic.refl δ

/-- The bijection applies the class map. -/
theorem transportEquiv_apply (hreq : ∀ a, X.requirement a ↔ X'.requirement a)
    (A : Symbol → Prop) (c : ProgrammeExecution X A) :
    transportEquiv s hreq A c = transportClass s hreq A c :=
  rfl

/-- The class map keeps residuals up to variants. -/
theorem residual_transportClass [DecidableEq Symbol]
    (hreq : ∀ a, X.requirement a ↔ X'.requirement a) {A : Symbol → Prop}
    (c : ProgrammeExecution X A) :
    LabelledClause.Variant (ProgrammeExecution.residual X' A (transportClass s hreq A c))
      (ProgrammeExecution.residual X A c) := by
  obtain ⟨δ, h, rfl⟩ := ProgrammeExecution.exists_mk X A c
  have h' := (accepted_movePositions_iff (s := s) hreq).2 h
  rw [transportClass_mk]
  exact (ProgrammeExecution.residual_mk X' A _ h').symm.trans
    ((residual_variant_movePositions s h.solvable).trans
      (ProgrammeExecution.residual_mk X A δ h))

/-- The class map keeps the groupoid weights of the representatives: the instances stay, and
moving the links keeps the number of automorphisms. -/
theorem groupoidWeight_rep_transportClass (hreq : ∀ a, X.requirement a ↔ X'.requirement a)
    {A : Symbol → Prop} (w : ι → ℝ≥0∞) (c : ProgrammeExecution X A) :
    groupoidWeight w (ProgrammeExecution.rep X' A (transportClass s hreq A c)) =
      groupoidWeight w (ProgrammeExecution.rep X A c) := by
  obtain ⟨δ, h, rfl⟩ := ProgrammeExecution.exists_mk X A c
  rw [transportClass_mk, groupoidWeight_rep_mk, groupoidWeight_rep_mk]
  unfold groupoidWeight
  rw [autCard_movePositions (π := Interaction.Renamings.pos (valueRenamings s))
    (π' := Interaction.Renamings.pos (valueRenamings fun i => (s i).symm))
    (fun i => (s i).toRenaming.posInv_pos) (linksAtInstances_of_admissible h.admissible)]
  rfl

/-- The class map keeps degrees: the instances stay. -/
theorem classDegree_transportClass (hreq : ∀ a, X.requirement a ↔ X'.requirement a)
    {A : Symbol → Prop} (deg : ι → ℕ) (c : ProgrammeExecution X A) :
    classDegree X' A deg (transportClass s hreq A c) = classDegree X A deg c := by
  obtain ⟨δ, h, rfl⟩ := ProgrammeExecution.exists_mk X A c
  obtain ⟨i₁⟩ := ProgrammeExecution.isomorphic_rep X A δ h
  obtain ⟨i₂⟩ := ProgrammeExecution.isomorphic_rep X' A _
    ((accepted_movePositions_iff (s := s) hreq).2 h)
  unfold classDegree
  rw [transportClass_mk, interactionDegree_eq (InstanceIso.ofIso i₂),
    interactionDegree_eq (InstanceIso.ofIso i₁)]
  rfl

include s in
/-- **Transport keeps the graded weighted execution**: with requirements that agree, the graded
weighted executions of `X` and `X'` agree at every degree and labelled clause. -/
theorem gradedWeightedExecution_transport [DecidableEq Symbol]
    (hreq : ∀ a, X.requirement a ↔ X'.requirement a) (w : ι → ℝ≥0∞) (deg : ι → ℕ)
    (A : Symbol → Prop) (n : ℕ) (R : LabelledClause Symbol) :
    gradedWeightedExecution X' w deg A n R = gradedWeightedExecution X w deg A n R :=
  (gradedWeightedExecution_eq_of_equiv (transportEquiv s hreq A) (residual_transportClass s hreq)
    (classDegree_transportClass s hreq deg) (groupoidWeight_rep_transportClass s hreq w) n R).symm

end Transport

/-! ## Merging for unions -/

section Union

variable {κ J K : Type u} {W : Programme κ Symbol} {Z : Programme J Symbol}
  {Q : Programme K Symbol} {k : J → K}

/-- The weights over the fibres of `id + k`: the weight of `W` at its own indices, and the sum
over the fibre of `k` at the indices of `Q`. -/
theorem tsum_fibre_sum_map {wW : κ → ℝ≥0∞} {wZ : J → ℝ≥0∞} {wQ : K → ℝ≥0∞}
    (hw : ∀ x, wQ x = ∑' j : {j // k j = x}, wZ j) (x : κ ⊕ K) :
    Sum.elim wW wQ x = ∑' y : {y // Sum.map id k y = x}, Sum.elim wW wZ y := by
  cases x with
  | inl a =>
    let b₀ : {y // Sum.map id k y = .inl a} := ⟨.inl a, rfl⟩
    have hb : ∀ b : {y // Sum.map id k y = .inl a}, b = b₀ := by
      rintro ⟨y | y, hy⟩
      · simp only [Sum.map_inl, id, Sum.inl.injEq] at hy
        subst hy
        rfl
      · simp at hy
    rw [tsum_eq_single b₀ fun b hb' => absurd (hb b) hb']
    rfl
  | inr x =>
    rw [Sum.elim_inr, hw]
    refine (Equiv.ofBijective (fun j : {j // k j = x} =>
      (⟨.inr j.1, by simp [j.2]⟩ : {y // Sum.map id k y = .inr x})) ⟨?_, ?_⟩).tsum_eq
        (fun y => Sum.elim wW wZ y.1)
    · intro a b hab
      exact Subtype.ext (Sum.inr_injective (congrArg Subtype.val hab))
    · rintro ⟨y | j, hy⟩
      · simp at hy
      · exact ⟨⟨j, Sum.inr.inj hy⟩, rfl⟩

/-- The renamings of the clauses of `W + Z` into those of `W + Q` read along `id + k`: the
identity on `W`, and `s j` on `Z`. -/
def unionRenamings (s : ∀ j, LabelledRenaming (Z.clauses j) (Q.clauses (k j))) :
    ∀ x, LabelledRenaming ((W.union Z).clauses x)
      (((W.union Q).reindex (Sum.map id k)).clauses x)
  | .inl a => LabelledRenaming.refl (W.clauses a)
  | .inr j => s j

/-- The requirements of `W + Z` and of `W + Q` read along `id + k` agree when those of `Z` and `Q`
do. -/
theorem requirement_union_reindex_iff (hreq : ∀ a, Z.requirement a ↔ Q.requirement a)
    (a : Literal Symbol) :
    (W.union Z).requirement a ↔ ((W.union Q).reindex (Sum.map id k)).requirement a :=
  or_congr_right (hreq a)

/-- **The class map of Lemma A.11**: the class of `Γ` goes to the class of `Γ^s`, the interaction
over `W + Q` with the links of each instance of `Z` moved along `s j` and its index `j` replaced
by `k j`. -/
def mergeClass (s : ∀ j, LabelledRenaming (Z.clauses j) (Q.clauses (k j)))
    (hreq : ∀ a, Z.requirement a ↔ Q.requirement a) (B : Symbol → Prop)
    (c : ProgrammeExecution (W.union Z) B) : ProgrammeExecution (W.union Q) B :=
  Programme.reindexClass B
    (transportClass (unionRenamings (W := W) s) (requirement_union_reindex_iff hreq) B c)

variable (s : ∀ j, LabelledRenaming (Z.clauses j) (Q.clauses (k j)))
  (hreq : ∀ a, Z.requirement a ↔ Q.requirement a) {B : Symbol → Prop}

/-- The class map of Lemma A.11 keeps residuals up to variants. -/
theorem residual_mergeClass [DecidableEq Symbol] (c : ProgrammeExecution (W.union Z) B) :
    LabelledClause.Variant (ProgrammeExecution.residual (W.union Q) B (mergeClass s hreq B c))
      (ProgrammeExecution.residual (W.union Z) B c) :=
  (Programme.residual_reindexClass (transportClass (unionRenamings (W := W) s)
    (requirement_union_reindex_iff hreq) B c)).symm.trans
      (residual_transportClass (unionRenamings (W := W) s) (requirement_union_reindex_iff hreq) c)

/-- The class map of Lemma A.11 keeps degrees, when `k` does. -/
theorem classDegree_mergeClass {nW : κ → ℕ} {nZ : J → ℕ} {nQ : K → ℕ}
    (hn : ∀ j, nQ (k j) = nZ j) (c : ProgrammeExecution (W.union Z) B) :
    classDegree (W.union Q) B (Sum.elim nW nQ) (mergeClass s hreq B c) =
      classDegree (W.union Z) B (Sum.elim nW nZ) c := by
  have hd : Sum.elim nW nQ ∘ Sum.map id k = Sum.elim nW nZ := by
    funext x
    cases x with
    | inl a => rfl
    | inr j => exact hn j
  rw [mergeClass, classDegree_reindexClass, hd, classDegree_transportClass]

/-- **Merging** (Paper I, Lemma A.11, for the classes of accepted interactions): with the weight of
each index of `Q` the sum of the weights over it, for every set `S` of classes of `W + Q` on `B`,
the classes of `W + Z` that `mergeClass` sends into `S` weigh what `S` weighs. -/
theorem tsum_groupoidWeight_mergeClass_preimage {wW : κ → ℝ≥0∞} {wZ : J → ℝ≥0∞}
    {wQ : K → ℝ≥0∞} (hw : ∀ x, wQ x = ∑' j : {j // k j = x}, wZ j)
    (S : Set (ProgrammeExecution (W.union Q) B)) :
    ∑' c : {c : ProgrammeExecution (W.union Z) B // mergeClass s hreq B c ∈ S},
      groupoidWeight (Sum.elim wW wZ) (ProgrammeExecution.rep _ B c.1) =
      ∑' d : S, groupoidWeight (Sum.elim wW wQ) (ProgrammeExecution.rep _ B d.1) := by
  have hT : ∀ c : ProgrammeExecution (W.union Z) B, mergeClass s hreq B c ∈ S ↔
      Programme.reindexClass B (transportEquiv (unionRenamings (W := W) s)
        (requirement_union_reindex_iff hreq) B c) ∈ S := fun c => by
    simp only [mergeClass, transportEquiv_apply]
  have key := (Equiv.subtypeEquiv (p := fun c => mergeClass s hreq B c ∈ S)
    (q := fun c => Programme.reindexClass B c ∈ S) (transportEquiv (unionRenamings (W := W) s)
      (requirement_union_reindex_iff hreq) B) hT).tsum_eq
    fun c => groupoidWeight (Sum.elim wW wZ) (ProgrammeExecution.rep _ B c.1)
  simp only [Equiv.subtypeEquiv_apply, transportEquiv_apply,
    groupoidWeight_rep_transportClass] at key
  rw [key]
  exact tsum_groupoidWeight_reindexClass_preimage (tsum_fibre_sum_map hw) S

/-- **Merging, degree by degree** (Paper I, Lemma A.11, for the classes of accepted interactions):
when `k` also keeps degrees, the classes of degree `m` that `mergeClass` sends into `S` weigh what
the classes of degree `m` in `S` weigh. -/
theorem tsum_groupoidWeight_mergeClass_degree {wW : κ → ℝ≥0∞} {wZ : J → ℝ≥0∞}
    {wQ : K → ℝ≥0∞} (hw : ∀ x, wQ x = ∑' j : {j // k j = x}, wZ j) {nW : κ → ℕ} {nZ : J → ℕ}
    {nQ : K → ℕ} (hn : ∀ j, nQ (k j) = nZ j) (S : Set (ProgrammeExecution (W.union Q) B))
    (m : ℕ) :
    ∑' c : {c : ProgrammeExecution (W.union Z) B //
        mergeClass s hreq B c ∈ S ∧ classDegree (W.union Z) B (Sum.elim nW nZ) c = m},
      groupoidWeight (Sum.elim wW wZ) (ProgrammeExecution.rep _ B c.1) =
      ∑' d : {d : ProgrammeExecution (W.union Q) B //
          d ∈ S ∧ classDegree (W.union Q) B (Sum.elim nW nQ) d = m},
        groupoidWeight (Sum.elim wW wQ) (ProgrammeExecution.rep _ B d.1) := by
  have e : ∀ c : ProgrammeExecution (W.union Z) B,
      (mergeClass s hreq B c ∈ S ∧ classDegree (W.union Z) B (Sum.elim nW nZ) c = m) ↔
        mergeClass s hreq B c ∈
          {d | d ∈ S ∧ classDegree (W.union Q) B (Sum.elim nW nQ) d = m} := fun c => by
    show _ ↔ _ ∧ _
    rw [classDegree_mergeClass s hreq hn]
  refine Eq.trans ?_ (tsum_groupoidWeight_mergeClass_preimage s hreq hw
    {d | d ∈ S ∧ classDegree (W.union Q) B (Sum.elim nW nQ) d = m})
  exact (Equiv.subtypeEquivRight e).tsum_eq
    fun c => groupoidWeight (Sum.elim wW wZ) (ProgrammeExecution.rep _ B c.1)

include s hreq in
/-- **Merging, graded** (Paper I, Lemma A.11, with `𝒜'` the accepted interactions on `B` with a
residual in a given class of variants): the graded weighted executions of `W + Z` and `W + Q` on
`B` agree at every degree and labelled clause. -/
theorem gradedWeightedExecution_union_merge [DecidableEq Symbol] {wW : κ → ℝ≥0∞}
    {wZ : J → ℝ≥0∞} {wQ : K → ℝ≥0∞} (hw : ∀ x, wQ x = ∑' j : {j // k j = x}, wZ j)
    {nW : κ → ℕ} {nZ : J → ℕ} {nQ : K → ℕ} (hn : ∀ j, nQ (k j) = nZ j) (B : Symbol → Prop)
    (n : ℕ) (R : LabelledClause Symbol) :
    gradedWeightedExecution (W.union Z) (Sum.elim wW wZ) (Sum.elim nW nZ) B n R =
      gradedWeightedExecution (W.union Q) (Sum.elim wW wQ) (Sum.elim nW nQ) B n R := by
  have hd : Sum.elim nW nZ = Sum.elim nW nQ ∘ Sum.map id k := by
    funext x
    cases x with
    | inl a => rfl
    | inr j => exact (hn j).symm
  rw [hd, ← gradedWeightedExecution_reindex (tsum_fibre_sum_map hw) (Sum.elim nW nQ) n R]
  exact (gradedWeightedExecution_transport (unionRenamings (W := W) s)
    (requirement_union_reindex_iff hreq) _ _ B n R).symm

include hreq in
/-- **Merging, graded**, with the renamings given by variants of the labelled clauses. -/
theorem gradedWeightedExecution_union_merge_of_variant [DecidableEq Symbol]
    (hv : ∀ j, LabelledClause.Variant (Z.clauses j) (Q.clauses (k j))) {wW : κ → ℝ≥0∞}
    {wZ : J → ℝ≥0∞} {wQ : K → ℝ≥0∞} (hw : ∀ x, wQ x = ∑' j : {j // k j = x}, wZ j)
    {nW : κ → ℕ} {nZ : J → ℕ} {nQ : K → ℕ} (hn : ∀ j, nQ (k j) = nZ j) (B : Symbol → Prop)
    (n : ℕ) (R : LabelledClause Symbol) :
    gradedWeightedExecution (W.union Z) (Sum.elim wW wZ) (Sum.elim nW nZ) B n R =
      gradedWeightedExecution (W.union Q) (Sum.elim wW wQ) (Sum.elim nW nQ) B n R :=
  gradedWeightedExecution_union_merge
    (fun j => Classical.choice (LabelledRenaming.ofVariant (hv j))) hreq hw hn B n R

end Union

end Contraction
