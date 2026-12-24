import TranscendentalSyntax.Execution.Invariance
import TranscendentalSyntax.Interactions.Renaming

/-!
# Executions do not depend on how a programme is presented

A programme is a family of clauses, and the same clauses can be presented by different index
types, in a different order, with the items of each clause permuted and its variables renamed.
This module proves that such presentations have the same execution.

* **Reindexing.** If `e : ι → ι'` has an inverse and `Q (e i) = P i`, relabelling the instances
  of an interaction by `e` carries the accepted interactions over `P` to those over `Q`,
  preserves isomorphism, and preserves resolvents exactly (`Interaction.reindex`,
  `Correspondence.reindex`).
* **Variants of clauses.** If `Q i` is a variant of `P i` for every `i` (`Clause.Variant`: each is,
  up to the order of its items, an instance of the other), then `Q i` is `P i` with its items
  permuted and its variables renamed (`Clause.Variant.renaming`, by a size argument: a clause
  instantiated to a permutation of itself is renamed). Moving each link to the permuted
  positions carries the accepted interactions over `P` to those over `Q`, and preserves
  resolvents up to variants (`Correspondence.ofRenaming`).
* **Correspondences.** Both constructions are `Correspondence`s: maps of interactions in both
  directions that preserve acceptance and isomorphism, are inverse up to isomorphism and preserve
  resolvents up to variants. A correspondence gives mutually inverse maps between the executions
  (`Correspondence.execution`, `Correspondence.executionInv`) that preserve the resolvent of each
  class up to variants (`Correspondence.resolvent_execution`), and carries the observations
  `Execution.FiniteClasses` and `Execution.OneClass` across. Both constructions combine
  (`Correspondence.reindexVariant`).

The purpose is to replace a first-stage execution, inside a staged programme, by an explicit list
of clauses.

Sources: an execution is a collection of classes of interactions, each with its resolvent (ES2022,
Definition 2.27; the paper's Definition 2.11, `def:execution`). That a constellation is a multiset of stars, each up
to renaming, is ES2022's convention (Section 2.1); this module proves that the execution respects
it. No source states these results.
-/

namespace TranscendentalSyntax

universe u u' u'' v

namespace Interaction

variable {ι : Type u} {ι' : Type u'} {ι'' : Type u''} {Symbol : Type v}

/-! ## Facts about interactions used below -/

theorem item_eq_bind (P : ι → Clause Symbol) (δ : Interaction ι) (o : Occurrence) :
    δ.item P o = δ.instances[o.inst]?.bind fun i => (P i)[o.pos]? := rfl

theorem reaches_iff_of_links {δ : Interaction ι} {δ' : Interaction ι'} (h : δ.links = δ'.links)
    {n m : Nat} :
    δ.Reaches n m ↔ δ'.Reaches n m := by
  constructor
  · intro hr
    induction hr with
    | refl => exact .refl _
    | tail _ ha ih => exact .tail ih (by simpa [Adjacent, h] using ha)
  · intro hr
    induction hr with
    | refl => exact .refl _
    | tail _ ha ih => exact .tail ih (by simpa [Adjacent, h] using ha)

/-- The principal unifier of a list of equations, computed by the certified unifier. -/
def solveEquations [DecidableEq Symbol] (eqs : List (FiniteUnification.Equation Symbol)) :
    Option (Nat → Term Symbol) :=
  match TotalExecutableUnifier.solve eqs with
  | .solved μ _ => some μ
  | .impossible _ => none

theorem unifier_eq_solveEquations [DecidableEq Symbol] (P : ι → Clause Symbol)
    (δ : Interaction ι) : δ.unifier P = solveEquations (δ.equations P) := by
  unfold unifier solveEquations
  split
  · rename_i h
    rw [h]
  · rename_i h
    rw [h]

/-- The unifier depends only on the equations. -/
theorem unifier_congr [DecidableEq Symbol] {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
    {δ : Interaction ι} {δ' : Interaction ι'} (h : δ.equations P = δ'.equations Q) :
    δ.unifier P = δ'.unifier Q := by
  rw [unifier_eq_solveEquations, unifier_eq_solveEquations, h]

/-! ## Reindexing -/

/-- Relabel the instances of an interaction by a map of indices; the links do not change. -/
def reindex (e : ι → ι') (δ : Interaction ι) : Interaction ι' where
  instances := δ.instances.map e
  links := δ.links

@[simp] theorem reindex_instances (e : ι → ι') (δ : Interaction ι) :
    (δ.reindex e).instances = δ.instances.map e := rfl

@[simp] theorem reindex_links (e : ι → ι') (δ : Interaction ι) :
    (δ.reindex e).links = δ.links := rfl

theorem reindex_reindex (e : ι → ι') (e' : ι' → ι'') (δ : Interaction ι) :
    (δ.reindex e).reindex e' = δ.reindex (e' ∘ e) := by
  simp [reindex, List.map_map]

theorem reindex_of_leftInverse {e : ι → ι'} {e' : ι' → ι} (h : ∀ i, e' (e i) = i)
    (δ : Interaction ι) : (δ.reindex e).reindex e' = δ := by
  have : e' ∘ e = id := funext h
  rw [reindex_reindex, this]
  cases δ
  simp [reindex]

section Reindex

variable {P : ι → Clause Symbol} {Q : ι' → Clause Symbol} {e : ι → ι'}

theorem item_reindex (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) (o : Occurrence) :
    (δ.reindex e).item Q o = δ.item P o := by
  simp only [item_eq_bind, reindex_instances, List.getElem?_map]
  cases δ.instances[o.inst]? <;> simp [he]

theorem literal_reindex (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) (o : Occurrence) :
    (δ.reindex e).literal Q o = δ.literal P o := by
  simp [literal, item_reindex he]

theorem occurrences_reindex (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).occurrences Q = δ.occurrences P := by
  simp only [occurrences, reindex_instances, List.length_map, List.getElem?_map]
  congr 1
  funext n
  cases δ.instances[n]? <;> simp [he]

theorem unlinked_reindex (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).unlinked Q = δ.unlinked P := by
  simp [unlinked, occurrences_reindex he, endpoints, reindex_links]

theorem equations_reindex (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).equations Q = δ.equations P := by
  simp [equations, argument, literal_reindex he]

theorem solvable_reindex_iff (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).Solvable Q ↔ δ.Solvable P := by
  simp [Solvable, equations_reindex he]

theorem unifier_reindex [DecidableEq Symbol] (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).unifier Q = δ.unifier P :=
  unifier_congr (equations_reindex he δ)

theorem resolvent_reindex [DecidableEq Symbol] (he : ∀ i, Q (e i) = P i) (δ : Interaction ι) :
    (δ.reindex e).resolvent Q = δ.resolvent P := by
  rw [resolvent, resolvent, unifier_reindex he]
  simp [resolventWith, unlinked_reindex he, item_reindex he]

theorem admissible_reindex_iff (he : ∀ i, Q (e i) = P i) (A : Symbol → Prop)
    (δ : Interaction ι) : (δ.reindex e).Admissible Q A ↔ δ.Admissible P A := by
  constructor
  · intro h
    refine ⟨?_, ?_, h.disjoint, ?_⟩
    · intro hδ
      exact h.nonempty (by simp [hδ])
    · intro l hl
      simpa [literal_reindex he] using h.complementary l hl
    · intro n hn
      exact (reaches_iff_of_links (δ := δ.reindex e) (δ' := δ) rfl).1
        (h.connected n (by simpa using hn))
  · intro h
    refine ⟨?_, ?_, h.disjoint, ?_⟩
    · simpa using h.nonempty
    · intro l hl
      simpa [literal_reindex he] using h.complementary l hl
    · intro n hn
      exact (reaches_iff_of_links (δ := δ) (δ' := δ.reindex e) rfl).1
        (h.connected n (by simpa using hn))

theorem hasPartner_reindex_iff (he : ∀ i, Q (e i) = P i) (hs : ∀ i', ∃ i, e i = i')
    (a : Literal Symbol) : HasPartner Q a ↔ HasPartner P a := by
  constructor
  · rintro ⟨i', k, b, hb, hab⟩
    obtain ⟨i, rfl⟩ := hs i'
    exact ⟨i, k, b, by rwa [← he i], hab⟩
  · rintro ⟨i, k, b, hb, hab⟩
    exact ⟨e i, k, b, by rwa [he i], hab⟩

theorem requires_reindex_iff (he : ∀ i, Q (e i) = P i) (hs : ∀ i', ∃ i, e i = i')
    (A : Symbol → Prop) (c : Completion) (a : Literal Symbol) :
    c.Requires Q A a ↔ c.Requires P A a := by
  cases c <;> simp [Completion.Requires, hasPartner_reindex_iff he hs]

theorem complete_reindex_iff (he : ∀ i, Q (e i) = P i) (hs : ∀ i', ∃ i, e i = i')
    (A : Symbol → Prop) (c : Completion) (δ : Interaction ι) :
    (δ.reindex e).Complete Q A c ↔ δ.Complete P A c := by
  simp only [Complete, literal_reindex he, requires_reindex_iff he hs]
  rfl

/-- Under closure, completeness asks nothing of the other indices: it survives reindexing along
any map of indices that carries clauses to clauses, onto or not. -/
theorem complete_reindex_closed_iff (he : ∀ i, Q (e i) = P i) (A : Symbol → Prop)
    (δ : Interaction ι) :
    (δ.reindex e).Complete Q A .closed ↔ δ.Complete P A .closed := by
  simp only [Complete, literal_reindex he, Completion.Requires]
  rfl

theorem accepted_reindex_iff (he : ∀ i, Q (e i) = P i) (hs : ∀ i', ∃ i, e i = i')
    (A : Symbol → Prop) (c : Completion) (δ : Interaction ι) :
    (δ.reindex e).Accepted Q A c ↔ δ.Accepted P A c := by
  constructor
  · intro h
    exact ⟨(admissible_reindex_iff he A δ).1 h.admissible, (solvable_reindex_iff he δ).1 h.solvable,
      (complete_reindex_iff he hs A c δ).1 h.complete⟩
  · intro h
    exact ⟨(admissible_reindex_iff he A δ).2 h.admissible, (solvable_reindex_iff he δ).2 h.solvable,
      (complete_reindex_iff he hs A c δ).2 h.complete⟩

end Reindex

/-- Reindexing carries an isomorphism to an isomorphism, with the same maps of instances. -/
def Iso.reindex (e : ι → ι') {δ δ' : Interaction ι} (f : Iso δ δ') :
    Iso (δ.reindex e) (δ'.reindex e) where
  toFun := f.toFun
  invFun := f.invFun
  toFun_lt n hn := by simpa using f.toFun_lt n (by simpa using hn)
  invFun_lt m hm := by simpa using f.invFun_lt m (by simpa using hm)
  left_inv n hn := f.left_inv n (by simpa using hn)
  right_inv m hm := f.right_inv m (by simpa using hm)
  label n hn := by simp [f.label n (by simpa using hn)]
  links_fwd := f.links_fwd
  links_bwd := f.links_bwd

theorem Isomorphic.reindex (e : ι → ι') {δ δ' : Interaction ι} (h : δ.Isomorphic δ') :
    (δ.reindex e).Isomorphic (δ'.reindex e) :=
  h.elim fun f => ⟨f.reindex e⟩

/-! ## Moving positions -/

/-- Move an occurrence by a bijection of positions for each index: the position of an occurrence
at an instance with index `i` is moved by `π i`. An occurrence at no instance stays. -/
def moveOccurrence (π : ι → Nat → Nat) (δ : Interaction ι) (o : Occurrence) : Occurrence :=
  match δ.instances[o.inst]? with
  | some i => ⟨o.inst, π i o.pos⟩
  | none => o

/-- Move each end of each link of an interaction to its new position. The instances stay. -/
def movePositions (π : ι → Nat → Nat) (δ : Interaction ι) : Interaction ι where
  instances := δ.instances
  links := δ.links.map fun l => (δ.moveOccurrence π l.1, δ.moveOccurrence π l.2)

@[simp] theorem movePositions_instances (π : ι → Nat → Nat) (δ : Interaction ι) :
    (δ.movePositions π).instances = δ.instances := rfl

@[simp] theorem movePositions_links (π : ι → Nat → Nat) (δ : Interaction ι) :
    (δ.movePositions π).links =
      δ.links.map fun l => (δ.moveOccurrence π l.1, δ.moveOccurrence π l.2) := rfl

@[simp] theorem moveOccurrence_inst (π : ι → Nat → Nat) (δ : Interaction ι) (o : Occurrence) :
    (δ.moveOccurrence π o).inst = o.inst := by
  unfold moveOccurrence
  split <;> rfl

theorem moveOccurrence_of_some {π : ι → Nat → Nat} {δ : Interaction ι} {o : Occurrence} {i : ι}
    (h : δ.instances[o.inst]? = some i) : δ.moveOccurrence π o = ⟨o.inst, π i o.pos⟩ := by
  simp [moveOccurrence, h]

theorem moveOccurrence_of_none {π : ι → Nat → Nat} {δ : Interaction ι} {o : Occurrence}
    (h : δ.instances[o.inst]? = none) : δ.moveOccurrence π o = o := by
  simp [moveOccurrence, h]

section Inverse

variable {π π' : ι → Nat → Nat} (hinv : ∀ i k, π' i (π i k) = k)
include hinv

theorem moveOccurrence_moveOccurrence (δ : Interaction ι) (o : Occurrence) :
    (δ.movePositions π).moveOccurrence π' (δ.moveOccurrence π o) = o := by
  cases h : δ.instances[o.inst]? with
  | none =>
    rw [moveOccurrence_of_none h, moveOccurrence_of_none (by simpa using h)]
  | some i =>
    rw [moveOccurrence_of_some h, moveOccurrence_of_some (i := i) (by simpa using h), hinv]

theorem movePositions_movePositions (δ : Interaction ι) :
    (δ.movePositions π).movePositions π' = δ := by
  obtain ⟨I, L⟩ := δ
  simp only [movePositions, List.map_map, mk.injEq, true_and]
  conv => rhs; rw [← List.map_id L]
  refine List.map_congr_left fun l _ => ?_
  have h := moveOccurrence_moveOccurrence hinv ⟨I, L⟩
  simp only [movePositions] at h
  simp [h]

theorem moveOccurrence_injective (δ : Interaction ι) {o o' : Occurrence}
    (h : δ.moveOccurrence π o = δ.moveOccurrence π o') : o = o' := by
  rw [← moveOccurrence_moveOccurrence hinv δ o, h, moveOccurrence_moveOccurrence hinv δ o']

end Inverse

theorem endpoints_movePositions (π : ι → Nat → Nat) (δ : Interaction ι) :
    (δ.movePositions π).endpoints = δ.endpoints.map (δ.moveOccurrence π) := by
  simp [endpoints, movePositions, List.flatMap_map, List.map_flatMap]

theorem adjacent_movePositions_iff (π : ι → Nat → Nat) (δ : Interaction ι) {n m : Nat} :
    (δ.movePositions π).Adjacent n m ↔ δ.Adjacent n m := by
  constructor
  · rintro ⟨l', hl', h⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    exact ⟨l, hl, by simpa using h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨_, List.mem_map_of_mem hl, by simpa using h⟩

theorem reaches_movePositions_iff (π : ι → Nat → Nat) (δ : Interaction ι) {n m : Nat} :
    (δ.movePositions π).Reaches n m ↔ δ.Reaches n m := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ ha ih => exact .tail ih ((adjacent_movePositions_iff π δ).1 ha)
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ ha ih => exact .tail ih ((adjacent_movePositions_iff π δ).2 ha)

/-- The substitution that applies `σ i` to the variables of each instance with index `i`, keeping
instances apart: it maps `slot n x` to `σ iₙ x` renamed by `slot n`. -/
def instanceSubst {Symbol : Type v} (σ : ι → Nat → Term Symbol) (δ : Interaction ι) :
    Nat → Term Symbol := fun v =>
  match unslot v with
  | some (n, x) =>
    match δ.instances[n]? with
    | some i => (σ i x).rename (slot n)
    | none => .var v
  | none => .var v

theorem instanceSubst_slot {Symbol : Type v} (σ : ι → Nat → Term Symbol) (δ : Interaction ι)
    {n : Nat} {i : ι} (hn : δ.instances[n]? = some i) (x : Nat) :
    δ.instanceSubst σ (slot n x) = (σ i x).rename (slot n) := by
  simp [instanceSubst, hn]

/-- An item of the clause of instance `n`, transformed by `σ` of its index and renamed by `slot n`,
is the renamed item under the instance substitution. -/
theorem rename_subst_eq_subst_instanceSubst {Symbol : Type v} (σ : ι → Nat → Term Symbol)
    (δ : Interaction ι) {n : Nat} {i : ι} (hn : δ.instances[n]? = some i) (x : Item Symbol) :
    (x.subst (σ i)).rename (slot n) = (x.rename (slot n)).subst (δ.instanceSubst σ) := by
  simp only [Item.rename, Item.subst_comp, Term.subst_var, instanceSubst_slot σ δ hn, Term.rename]

theorem term_rename_subst_eq_subst_instanceSubst {Symbol : Type v} (σ : ι → Nat → Term Symbol)
    (δ : Interaction ι) {n : Nat} {i : ι} (hn : δ.instances[n]? = some i) (t : Term Symbol) :
    (t.subst (σ i)).rename (slot n) = (t.rename (slot n)).subst (δ.instanceSubst σ) := by
  simp only [Term.rename, Term.subst_comp, Term.subst_var, instanceSubst_slot σ δ hn]

section Renaming

variable {P Q : ι → Clause Symbol} (R : ∀ i, Clause.Renaming (P i) (Q i))

/-- The positions of the renamings. -/
def Renamings.pos (_R : ∀ i, Clause.Renaming (P i) (Q i)) : ι → Nat → Nat :=
  fun i => (_R i).pos

theorem item_movePositions (δ : Interaction ι) (o : Occurrence) :
    (δ.movePositions (Renamings.pos R)).item Q (δ.moveOccurrence (Renamings.pos R) o) =
      match δ.instances[o.inst]? with
      | some i => (δ.item P o).map (Item.subst (R i).forward)
      | none => none := by
  cases h : δ.instances[o.inst]? with
  | none =>
    rw [moveOccurrence_of_none h]
    simp [item_eq_bind, h]
  | some i =>
    rw [moveOccurrence_of_some h]
    simp [item_eq_bind, h, Renamings.pos, (R i).getElem?_pos]

theorem literal_movePositions (δ : Interaction ι) (o : Occurrence) :
    (δ.movePositions (Renamings.pos R)).literal Q (δ.moveOccurrence (Renamings.pos R) o) =
      match δ.instances[o.inst]? with
      | some i => (δ.literal P o).map (Literal.subst (R i).forward)
      | none => none := by
  have h := item_movePositions R δ o
  cases hn : δ.instances[o.inst]? with
  | none =>
    rw [hn] at h
    simp [literal, h]
  | some i =>
    rw [hn] at h
    simp only [literal, h]
    cases δ.item P o with
    | none => rfl
    | some x => cases x <;> rfl

theorem argument_movePositions (δ : Interaction ι) (o : Occurrence) :
    (δ.movePositions (Renamings.pos R)).argument Q (δ.moveOccurrence (Renamings.pos R) o) =
      (δ.argument P o).map (Term.subst (δ.instanceSubst fun i => (R i).forward)) := by
  simp only [argument, literal_movePositions R, moveOccurrence_inst]
  cases hn : δ.instances[o.inst]? with
  | none =>
    have : δ.literal P o = none := by simp [literal, item_eq_bind, hn]
    simp [this]
  | some i =>
    cases δ.literal P o with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Literal.subst_arg]
      rw [term_rename_subst_eq_subst_instanceSubst (fun i => (R i).forward) δ hn]

theorem equations_movePositions (δ : Interaction ι) :
    (δ.movePositions (Renamings.pos R)).equations Q =
      FiniteUnification.transform (δ.instanceSubst fun i => (R i).forward) (δ.equations P) := by
  unfold equations
  rw [movePositions_links, List.filterMap_map, FiniteUnification.transform, List.map_filterMap]
  congr 1
  funext l
  simp only [Function.comp, argument_movePositions R]
  cases δ.argument P l.1 <;> cases δ.argument P l.2 <;> rfl

theorem solvable_of_movePositions {δ : Interaction ι}
    (h : (δ.movePositions (Renamings.pos R)).Solvable Q) : δ.Solvable P := by
  obtain ⟨ρ, hρ⟩ := h
  rw [equations_movePositions R δ, FiniteUnification.solves_transform_iff] at hρ
  exact ⟨_, hρ⟩

/-- The positions of the inverse renamings. -/
theorem pos_symm : (Renamings.pos fun i => (R i).symm) = fun i => (R i).posInv := rfl

theorem movePositions_symm_movePositions (δ : Interaction ι) :
    (δ.movePositions (Renamings.pos R)).movePositions (Renamings.pos fun i => (R i).symm) = δ :=
  movePositions_movePositions (fun i => (R i).posInv_pos) δ

theorem movePositions_movePositions_symm (δ : Interaction ι) :
    (δ.movePositions (Renamings.pos fun i => (R i).symm)).movePositions (Renamings.pos R) = δ :=
  movePositions_movePositions (fun i => (R i).pos_posInv) δ

/-- Every occurrence of the moved interaction is the image of an occurrence. -/
theorem moveOccurrence_symm (δ : Interaction ι) (o' : Occurrence) :
    δ.moveOccurrence (Renamings.pos R)
      ((δ.movePositions (Renamings.pos R)).moveOccurrence (Renamings.pos fun i => (R i).symm) o') =
      o' := by
  have h := moveOccurrence_moveOccurrence (π := Renamings.pos fun i => (R i).symm)
    (π' := Renamings.pos R) (fun i => (R i).pos_posInv) (δ.movePositions (Renamings.pos R)) o'
  rwa [movePositions_symm_movePositions] at h

theorem mem_endpoints_movePositions_iff (δ : Interaction ι) (o : Occurrence) :
    δ.moveOccurrence (Renamings.pos R) o ∈ (δ.movePositions (Renamings.pos R)).endpoints ↔
      o ∈ δ.endpoints := by
  rw [endpoints_movePositions, List.mem_map]
  constructor
  · rintro ⟨o₀, h₀, he⟩
    rwa [moveOccurrence_injective (fun i => (R i).posInv_pos) δ he] at h₀
  · intro h
    exact ⟨o, h, rfl⟩

private theorem nodup_map_of_injective {α : Type u} {β : Type u'} {f : α → β} {l : List α}
    (hf : ∀ a b, f a = f b → a = b) (h : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.2 (h.imp fun hne he => hne (hf _ _ he))

theorem unlinked_movePositions_perm (δ : Interaction ι) :
    ((δ.movePositions (Renamings.pos R)).unlinked Q).Perm
      ((δ.unlinked P).map (δ.moveOccurrence (Renamings.pos R))) := by
  refine (List.perm_ext_iff_of_nodup (unlinked_nodup)
    (nodup_map_of_injective (fun _ _ e => moveOccurrence_injective (fun i => (R i).posInv_pos) δ e)
      (unlinked_nodup))).2 fun o' => ?_
  rw [List.mem_map]
  constructor
  · intro h
    refine ⟨_, ?_, moveOccurrence_symm R δ o'⟩
    rw [← moveOccurrence_symm R δ o'] at h
    obtain ⟨hocc, hne⟩ := mem_unlinked.1 h
    obtain ⟨x, hx⟩ := mem_occurrences_iff.1 hocc
    refine mem_unlinked.2 ⟨mem_occurrences_iff.2 ?_,
      fun he => hne ((mem_endpoints_movePositions_iff R δ _).2 he)⟩
    rw [item_movePositions R] at hx
    split at hx
    · obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hx
      exact ⟨y, hy⟩
    · cases hx
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨hocc, hne⟩ := mem_unlinked.1 ho
    obtain ⟨x, hx⟩ := mem_occurrences_iff.1 hocc
    refine mem_unlinked.2 ⟨mem_occurrences_iff.2 ?_,
      fun he => hne ((mem_endpoints_movePositions_iff R δ _).1 he)⟩
    show ∃ y, (δ.movePositions (Renamings.pos R)).item Q
      (δ.moveOccurrence (Renamings.pos R) o) = some y
    rw [item_movePositions R]
    cases hn : δ.instances[o.inst]? with
    | none => simp [item_eq_bind, hn] at hx
    | some i => exact ⟨_, by rw [hx]; rfl⟩

theorem resolventWith_movePositions_perm (δ : Interaction ι) (μ : Nat → Term Symbol) :
    ((δ.movePositions (Renamings.pos R)).resolventWith Q μ).Perm
      (δ.resolventWith P fun v => (δ.instanceSubst (fun i => (R i).forward) v).subst μ) := by
  unfold resolventWith
  refine ((unlinked_movePositions_perm R δ).filterMap _).trans (List.Perm.of_eq ?_)
  rw [List.filterMap_map]
  congr 1
  funext o
  simp only [Function.comp, moveOccurrence_inst, item_movePositions R]
  cases hn : δ.instances[o.inst]? with
  | none =>
    have : δ.item P o = none := by simp [item_eq_bind, hn]
    simp [this]
  | some i =>
    cases δ.item P o with
    | none => rfl
    | some x =>
      simp only [Option.map_some]
      rw [rename_subst_eq_subst_instanceSubst (fun i => (R i).forward) δ hn x, Item.subst_comp]

end Renaming

/-- Moving positions carries an isomorphism of interactions whose links join occurrences at
instances to an isomorphism, with the same maps of instances. -/
def Iso.movePositions (π : ι → Nat → Nat) {δ₁ δ₂ : Interaction ι} (f : Iso δ₁ δ₂)
    (h₁ : ∀ o ∈ δ₁.endpoints, o.inst < δ₁.instances.length)
    (h₂ : ∀ o ∈ δ₂.endpoints, o.inst < δ₂.instances.length) :
    Iso (δ₁.movePositions π) (δ₂.movePositions π) where
  toFun := f.toFun
  invFun := f.invFun
  toFun_lt := f.toFun_lt
  invFun_lt := f.invFun_lt
  left_inv := f.left_inv
  right_inv := f.right_inv
  label := f.label
  links_fwd l' hl' := by
    rw [movePositions_links] at hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    have key : ∀ o ∈ δ₁.endpoints, (δ₁.moveOccurrence π o).relabel f.toFun =
        δ₂.moveOccurrence π (o.relabel f.toFun) := by
      intro o ho
      have hlt := h₁ o ho
      obtain ⟨i, hi⟩ : ∃ i, δ₁.instances[o.inst]? = some i :=
        ⟨δ₁.instances[o.inst], List.getElem?_eq_getElem hlt⟩
      have hi' : δ₂.instances[(o.relabel f.toFun).inst]? = some i := by
        rw [Occurrence.relabel_inst, f.label o.inst hlt, hi]
      rw [moveOccurrence_of_some hi, moveOccurrence_of_some hi']
      rfl
    have e1 : l.1 ∈ δ₁.endpoints := mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩
    have e2 : l.2 ∈ δ₁.endpoints := mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩
    simp only
    rw [key _ e1, key _ e2]
    rcases f.links_fwd l hl with h | h
    · exact Or.inl (List.mem_map.2 ⟨_, h, rfl⟩)
    · exact Or.inr (List.mem_map.2 ⟨_, h, rfl⟩)
  links_bwd l' hl' := by
    rw [movePositions_links] at hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    have key : ∀ o ∈ δ₂.endpoints, (δ₂.moveOccurrence π o).relabel f.invFun =
        δ₁.moveOccurrence π (o.relabel f.invFun) := by
      intro o ho
      have hlt := h₂ o ho
      obtain ⟨i, hi⟩ : ∃ i, δ₂.instances[o.inst]? = some i :=
        ⟨δ₂.instances[o.inst], List.getElem?_eq_getElem hlt⟩
      have hi' : δ₁.instances[(o.relabel f.invFun).inst]? = some i :=
        (f.symm.label o.inst hlt).trans hi
      rw [moveOccurrence_of_some hi, moveOccurrence_of_some hi']
      rfl
    have e1 : l.1 ∈ δ₂.endpoints := mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩
    have e2 : l.2 ∈ δ₂.endpoints := mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩
    simp only
    rw [key _ e1, key _ e2]
    rcases f.links_bwd l hl with h | h
    · exact Or.inl (List.mem_map.2 ⟨_, h, rfl⟩)
    · exact Or.inr (List.mem_map.2 ⟨_, h, rfl⟩)

section Renaming

variable {P Q : ι → Clause Symbol} (R : ∀ i, Clause.Renaming (P i) (Q i))

theorem instanceOf_resolvent_movePositions [DecidableEq Symbol] {δ : Interaction ι}
    (hδ : δ.Solvable P) (hδ' : (δ.movePositions (Renamings.pos R)).Solvable Q) :
    Clause.InstanceOf (δ.resolvent P) ((δ.movePositions (Renamings.pos R)).resolvent Q) := by
  obtain ⟨μ, hμ⟩ := solvable_iff_unifier.1 hδ
  obtain ⟨μ', hμ'⟩ := solvable_iff_unifier.1 hδ'
  have hs : FiniteUnification.Solves (δ.equations P)
      (fun v => (δ.instanceSubst (fun i => (R i).forward) v).subst μ') := by
    have h := (unifier_principal hμ').1
    rw [equations_movePositions R δ, FiniteUnification.solves_transform_iff] at h
    exact h
  simp only [resolvent, hμ, hμ', Option.getD_some]
  exact (resolventWith_instanceOf (unifier_principal hμ) hs).trans
    (Clause.InstanceOf.of_perm (resolventWith_movePositions_perm R δ μ').symm)

theorem admissible_movePositions {A : Symbol → Prop} {δ : Interaction ι}
    (h : δ.Admissible P A) : (δ.movePositions (Renamings.pos R)).Admissible Q A := by
  refine ⟨h.nonempty, ?_, ?_, ?_⟩
  · intro l' hl'
    rw [movePositions_links] at hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary l hl
    obtain ⟨i, hi, hai⟩ := item_eq_some.1 (literal_eq_some.1 ha)
    obtain ⟨j, hj, hbj⟩ := item_eq_some.1 (literal_eq_some.1 hb)
    refine ⟨a.subst (R i).forward, b.subst (R j).forward, ?_, ?_, hA, ?_⟩
    · rw [literal_movePositions R, hi, ha]
      rfl
    · rw [literal_movePositions R, hj, hb]
      rfl
    · apply Literal.Complementary.of_subst (σ := (R i).backward) (τ := (R j).backward)
      have ea : (a.subst (R i).forward).subst (R i).backward = a := by
        have := (R i).backward_forward (.literal a) (List.mem_of_getElem? hai)
        simpa [Item.subst] using this
      have eb : (b.subst (R j).forward).subst (R j).backward = b := by
        have := (R j).backward_forward (.literal b) (List.mem_of_getElem? hbj)
        simpa [Item.subst] using this
      rw [ea, eb]
      exact hab
  · rw [endpoints_movePositions]
    exact nodup_map_of_injective
      (fun _ _ e => moveOccurrence_injective (fun i => (R i).posInv_pos) δ e) h.disjoint
  · intro n hn
    exact (reaches_movePositions_iff _ δ).2 (h.connected n (by simpa using hn))

theorem hasPartner_of_subst_forward {a : Literal Symbol} {j : ι}
    (h : HasPartner Q (a.subst (R j).forward)) : HasPartner P a := by
  obtain ⟨i, k, b', hb', hab⟩ := h
  have hk := (R i).getElem?_pos ((R i).posInv k)
  rw [(R i).pos_posInv, hb'] at hk
  cases hx : (P i)[(R i).posInv k]? with
  | none =>
    rw [hx] at hk
    cases hk
  | some x =>
    rw [hx] at hk
    cases x with
    | term t => simp [Item.subst] at hk
    | literal b =>
      have hb : b' = b.subst (R i).forward := by
        simp only [Option.map_some, Option.some.injEq, Item.subst, Item.literal.injEq] at hk
        exact hk
      subst hb
      exact ⟨i, (R i).posInv k, b, hx, Literal.Complementary.of_subst hab⟩

theorem complete_movePositions {A : Symbol → Prop} {c : Completion} {δ : Interaction ι}
    (h : δ.Complete P A c) : (δ.movePositions (Renamings.pos R)).Complete Q A c := by
  intro o' a' ho' hreq
  rw [← moveOccurrence_symm R δ o'] at ho' ⊢
  rw [literal_movePositions R] at ho'
  split at ho'
  · rename_i i _
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ho'
    have hreqP : c.Requires P A a := by
      cases c with
      | all => exact hreq.elim
      | closed => exact hreq
      | maximal => exact ⟨hreq.1, hasPartner_of_subst_forward R hreq.2⟩
    exact (mem_endpoints_movePositions_iff R δ _).2 (h _ a ha hreqP)
  · cases ho'

theorem accepted_movePositions {A : Symbol → Prop} {c : Completion} {δ : Interaction ι}
    (h : δ.Accepted P A c) : (δ.movePositions (Renamings.pos R)).Accepted Q A c := by
  refine ⟨admissible_movePositions R h.admissible, ?_, complete_movePositions R h.complete⟩
  have hs := h.solvable
  rw [← movePositions_symm_movePositions R δ] at hs
  exact solvable_of_movePositions (fun i => (R i).symm) hs

end Renaming

end Interaction

namespace Execution

variable {ι : Type u} {ι' : Type u'} {ι'' : Type u''} {Symbol : Type v}

/-- An accepted interaction covers the classes of a list when it is isomorphic to one of them.
Finitely many classes can always be represented by accepted interactions. -/
theorem finiteClasses_iff_accepted (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion) :
    FiniteClasses P A c ↔ ∃ L : List (Interaction ι), (∀ δ ∈ L, δ.Accepted P A c) ∧
      ∀ δ : Interaction ι, δ.Accepted P A c → ∃ δ' ∈ L, δ.Isomorphic δ' := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    let pick : Interaction ι → Option (Interaction ι) := fun δ₀ =>
      if h : ∃ δ : Interaction ι, δ.Accepted P A c ∧ δ.Isomorphic δ₀ then some (Classical.choose h)
      else none
    refine ⟨L.filterMap pick, ?_, ?_⟩
    · intro δ hδ
      obtain ⟨δ₀, -, hpick⟩ := List.mem_filterMap.1 hδ
      simp only [pick] at hpick
      split at hpick
      · rename_i h
        cases hpick
        exact (Classical.choose_spec h).1
      · cases hpick
    · intro δ hδ
      obtain ⟨δ₀, hδ₀, hiso⟩ := hL δ hδ
      have h : ∃ δ' : Interaction ι, δ'.Accepted P A c ∧ δ'.Isomorphic δ₀ := ⟨δ, hδ, hiso⟩
      refine ⟨Classical.choose h, List.mem_filterMap.2 ⟨δ₀, hδ₀, by simp [pick, h]⟩, ?_⟩
      exact hiso.trans (Classical.choose_spec h).2.symm
  · rintro ⟨L, -, hL⟩
    exact ⟨L, hL⟩

/-- A correspondence between the executions of two programmes, on the same symbols and with the
same completion: maps of interactions in both directions that preserve acceptance and
isomorphism, are inverse to each other up to isomorphism on accepted interactions, and preserve
resolvents up to variants. -/
structure Correspondence [DecidableEq Symbol] (P : ι → Clause Symbol) (Q : ι' → Clause Symbol)
    (A : Symbol → Prop) (c : Completion) where
  /-- The map from interactions over `P` to interactions over `Q`. -/
  toFun : Interaction ι → Interaction ι'
  /-- The map back. -/
  invFun : Interaction ι' → Interaction ι
  accepted_toFun : ∀ δ, δ.Accepted P A c → (toFun δ).Accepted Q A c
  accepted_invFun : ∀ δ, δ.Accepted Q A c → (invFun δ).Accepted P A c
  isomorphic_toFun : ∀ δ δ', δ.Accepted P A c → δ'.Accepted P A c → δ.Isomorphic δ' →
    (toFun δ).Isomorphic (toFun δ')
  isomorphic_invFun : ∀ δ δ', δ.Accepted Q A c → δ'.Accepted Q A c → δ.Isomorphic δ' →
    (invFun δ).Isomorphic (invFun δ')
  invFun_toFun : ∀ δ, δ.Accepted P A c → (invFun (toFun δ)).Isomorphic δ
  toFun_invFun : ∀ δ, δ.Accepted Q A c → (toFun (invFun δ)).Isomorphic δ
  resolvent_toFun : ∀ δ, δ.Accepted P A c →
    Clause.Variant ((toFun δ).resolvent Q) (δ.resolvent P)
  resolvent_invFun : ∀ δ, δ.Accepted Q A c →
    Clause.Variant ((invFun δ).resolvent P) (δ.resolvent Q)

namespace Correspondence

variable [DecidableEq Symbol] {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
  {R : ι'' → Clause Symbol} {A : Symbol → Prop} {c : Completion}

/-- The identity correspondence. -/
def refl (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion) :
    Correspondence P P A c where
  toFun := id
  invFun := id
  accepted_toFun _ h := h
  accepted_invFun _ h := h
  isomorphic_toFun _ _ _ _ h := h
  isomorphic_invFun _ _ _ _ h := h
  invFun_toFun δ _ := Interaction.Isomorphic.refl δ
  toFun_invFun δ _ := Interaction.Isomorphic.refl δ
  resolvent_toFun _ _ := Clause.Variant.refl _
  resolvent_invFun _ _ := Clause.Variant.refl _

/-- The inverse correspondence. -/
def symm (C : Correspondence P Q A c) : Correspondence Q P A c where
  toFun := C.invFun
  invFun := C.toFun
  accepted_toFun := C.accepted_invFun
  accepted_invFun := C.accepted_toFun
  isomorphic_toFun := C.isomorphic_invFun
  isomorphic_invFun := C.isomorphic_toFun
  invFun_toFun := C.toFun_invFun
  toFun_invFun := C.invFun_toFun
  resolvent_toFun := C.resolvent_invFun
  resolvent_invFun := C.resolvent_toFun

/-- The composite of two correspondences. -/
def trans (C : Correspondence P Q A c) (D : Correspondence Q R A c) : Correspondence P R A c where
  toFun δ := D.toFun (C.toFun δ)
  invFun δ := C.invFun (D.invFun δ)
  accepted_toFun δ h := D.accepted_toFun _ (C.accepted_toFun δ h)
  accepted_invFun δ h := C.accepted_invFun _ (D.accepted_invFun δ h)
  isomorphic_toFun δ δ' h h' hi :=
    D.isomorphic_toFun _ _ (C.accepted_toFun δ h) (C.accepted_toFun δ' h')
      (C.isomorphic_toFun δ δ' h h' hi)
  isomorphic_invFun δ δ' h h' hi :=
    C.isomorphic_invFun _ _ (D.accepted_invFun δ h) (D.accepted_invFun δ' h')
      (D.isomorphic_invFun δ δ' h h' hi)
  invFun_toFun δ h := by
    have h₁ := C.accepted_toFun δ h
    exact (C.isomorphic_invFun _ _ (D.accepted_invFun _ (D.accepted_toFun _ h₁)) h₁
      (D.invFun_toFun _ h₁)).trans (C.invFun_toFun δ h)
  toFun_invFun δ h := by
    have h₁ := D.accepted_invFun δ h
    exact (D.isomorphic_toFun _ _ (C.accepted_toFun _ (C.accepted_invFun _ h₁)) h₁
      (C.toFun_invFun _ h₁)).trans (D.toFun_invFun δ h)
  resolvent_toFun δ h :=
    (D.resolvent_toFun _ (C.accepted_toFun δ h)).trans (C.resolvent_toFun δ h)
  resolvent_invFun δ h :=
    (C.resolvent_invFun _ (D.accepted_invFun δ h)).trans (D.resolvent_invFun δ h)

/-- The map of executions a correspondence induces. -/
def execution (C : Correspondence P Q A c) : Execution P A c → Execution Q A c :=
  Quotient.lift (fun δ => Execution.mk Q A c (C.toFun δ.1) (C.accepted_toFun δ.1 δ.2))
    (fun δ δ' h => Quotient.sound (C.isomorphic_toFun δ.1 δ'.1 δ.2 δ'.2 h))

/-- The inverse map of executions. -/
def executionInv (C : Correspondence P Q A c) : Execution Q A c → Execution P A c :=
  C.symm.execution

theorem execution_mk (C : Correspondence P Q A c) (δ : Interaction ι) (h : δ.Accepted P A c) :
    C.execution (Execution.mk P A c δ h) = Execution.mk Q A c (C.toFun δ) (C.accepted_toFun δ h) :=
  rfl

theorem executionInv_execution (C : Correspondence P Q A c) (κ : Execution P A c) :
    C.executionInv (C.execution κ) = κ := by
  induction κ using Quotient.inductionOn with
  | h δ => exact Quotient.sound (C.invFun_toFun δ.1 δ.2)

theorem execution_executionInv (C : Correspondence P Q A c) (κ : Execution Q A c) :
    C.execution (C.executionInv κ) = κ := by
  induction κ using Quotient.inductionOn with
  | h δ => exact Quotient.sound (C.toFun_invFun δ.1 δ.2)

/-- **The map of executions preserves resolvents**: the resolvent of the image of a class is a
variant of the resolvent of the class. -/
theorem resolvent_execution (C : Correspondence P Q A c) (κ : Execution P A c) :
    Clause.Variant (Execution.resolvent Q A c (C.execution κ)) (Execution.resolvent P A c κ) := by
  induction κ using Quotient.inductionOn with
  | h δ =>
    have h₁ := Execution.resolvent_mk_variant (A := A) (c := c) (C.accepted_toFun δ.1 δ.2)
    have h₂ := Execution.resolvent_mk_variant (A := A) (c := c) δ.2
    exact h₁.trans ((C.resolvent_toFun δ.1 δ.2).trans h₂.symm)

theorem resolvent_executionInv (C : Correspondence P Q A c) (κ : Execution Q A c) :
    Clause.Variant (Execution.resolvent P A c (C.executionInv κ)) (Execution.resolvent Q A c κ) :=
  C.symm.resolvent_execution κ

theorem execution_injective (C : Correspondence P Q A c) : Function.Injective C.execution :=
  fun κ κ' h => by rw [← C.executionInv_execution κ, h, C.executionInv_execution]

theorem execution_surjective (C : Correspondence P Q A c) : Function.Surjective C.execution :=
  fun κ => ⟨C.executionInv κ, C.execution_executionInv κ⟩

/-- A correspondence carries finitely many classes across. -/
theorem finiteClasses (C : Correspondence P Q A c) (h : FiniteClasses P A c) :
    FiniteClasses Q A c := by
  obtain ⟨L, hacc, hL⟩ := (finiteClasses_iff_accepted P A c).1 h
  refine ⟨L.map C.toFun, fun δ hδ => ?_⟩
  obtain ⟨δ₀, hδ₀, hiso⟩ := hL _ (C.accepted_invFun δ hδ)
  refine ⟨C.toFun δ₀, List.mem_map_of_mem hδ₀, ?_⟩
  exact (C.toFun_invFun δ hδ).symm.trans
    (C.isomorphic_toFun _ _ (C.accepted_invFun δ hδ) (hacc δ₀ hδ₀) hiso)

theorem finiteClasses_iff (C : Correspondence P Q A c) :
    FiniteClasses P A c ↔ FiniteClasses Q A c :=
  ⟨C.finiteClasses, C.symm.finiteClasses⟩

/-- A correspondence carries exactly one class across. -/
theorem oneClass (C : Correspondence P Q A c) (h : OneClass P A c) : OneClass Q A c := by
  obtain ⟨δ, hδ, hall⟩ := h
  refine ⟨C.toFun δ, C.accepted_toFun δ hδ, fun δ' hδ' => ?_⟩
  have hinv := C.accepted_invFun δ' hδ'
  exact (C.isomorphic_toFun _ _ hδ hinv (hall _ hinv)).trans (C.toFun_invFun δ' hδ')

theorem oneClass_iff (C : Correspondence P Q A c) : OneClass P A c ↔ OneClass Q A c :=
  ⟨C.oneClass, C.symm.oneClass⟩

/-- **Reindexing.** A bijection of index types that carries one programme to the other gives a
correspondence, which preserves resolvents exactly. -/
def reindex (e : ι → ι') (e' : ι' → ι) (h₁ : ∀ i, e' (e i) = i) (h₂ : ∀ i', e (e' i') = i')
    (he : ∀ i, Q (e i) = P i) (A : Symbol → Prop) (c : Completion) : Correspondence P Q A c :=
  have he' : ∀ i', P (e' i') = Q i' := fun i' => by rw [← he, h₂]
  have hs : ∀ i', ∃ i, e i = i' := fun i' => ⟨e' i', h₂ i'⟩
  have hs' : ∀ i, ∃ i', e' i' = i := fun i => ⟨e i, h₁ i⟩
  { toFun := Interaction.reindex e
    invFun := Interaction.reindex e'
    accepted_toFun := fun δ h => (Interaction.accepted_reindex_iff he hs A c δ).2 h
    accepted_invFun := fun δ h => (Interaction.accepted_reindex_iff he' hs' A c δ).2 h
    isomorphic_toFun := fun _ _ _ _ h => h.reindex e
    isomorphic_invFun := fun _ _ _ _ h => h.reindex e'
    invFun_toFun := fun δ _ => by
      rw [Interaction.reindex_of_leftInverse h₁]
      exact Interaction.Isomorphic.refl δ
    toFun_invFun := fun δ _ => by
      rw [Interaction.reindex_of_leftInverse h₂]
      exact Interaction.Isomorphic.refl δ
    resolvent_toFun := fun δ _ => by
      rw [Interaction.resolvent_reindex he]
      exact Clause.Variant.refl _
    resolvent_invFun := fun δ _ => by
      rw [Interaction.resolvent_reindex he']
      exact Clause.Variant.refl _ }

/-- **Renaming clauses.** Replacing each clause by a renaming of it, its items permuted and its
variables renamed, gives a correspondence: links move with the positions. -/
def ofRenaming {P Q : ι → Clause Symbol} (R : ∀ i, Clause.Renaming (P i) (Q i))
    (A : Symbol → Prop) (c : Completion) : Correspondence P Q A c where
  toFun := Interaction.movePositions (Interaction.Renamings.pos R)
  invFun := Interaction.movePositions (Interaction.Renamings.pos fun i => (R i).symm)
  accepted_toFun _ h := Interaction.accepted_movePositions R h
  accepted_invFun _ h := Interaction.accepted_movePositions (fun i => (R i).symm) h
  isomorphic_toFun _ _ h h' hi :=
    hi.elim fun f => ⟨f.movePositions _ (fun _ => h.admissible.inst_lt_of_mem_endpoints)
      (fun _ => h'.admissible.inst_lt_of_mem_endpoints)⟩
  isomorphic_invFun _ _ h h' hi :=
    hi.elim fun f => ⟨f.movePositions _ (fun _ => h.admissible.inst_lt_of_mem_endpoints)
      (fun _ => h'.admissible.inst_lt_of_mem_endpoints)⟩
  invFun_toFun δ _ := by
    rw [Interaction.movePositions_symm_movePositions]
    exact Interaction.Isomorphic.refl δ
  toFun_invFun δ _ := by
    rw [Interaction.movePositions_movePositions_symm]
    exact Interaction.Isomorphic.refl δ
  resolvent_toFun δ h := by
    have h' := Interaction.accepted_movePositions R h
    refine ⟨?_, Interaction.instanceOf_resolvent_movePositions R h.solvable h'.solvable⟩
    have h'' := Interaction.instanceOf_resolvent_movePositions (fun i => (R i).symm) h'.solvable
      (by rw [Interaction.movePositions_symm_movePositions]; exact h.solvable)
    rwa [Interaction.movePositions_symm_movePositions] at h''
  resolvent_invFun δ h := by
    have h' := Interaction.accepted_movePositions (fun i => (R i).symm) h
    refine ⟨?_, Interaction.instanceOf_resolvent_movePositions (fun i => (R i).symm) h.solvable
      h'.solvable⟩
    have h'' := Interaction.instanceOf_resolvent_movePositions R h'.solvable
      (by rw [Interaction.movePositions_movePositions_symm]; exact h.solvable)
    rwa [Interaction.movePositions_movePositions_symm] at h''

/-- **Variants of clauses.** Replacing each clause by a variant of it gives a correspondence. -/
noncomputable def ofVariant {P Q : ι → Clause Symbol} (hv : ∀ i, Clause.Variant (P i) (Q i))
    (A : Symbol → Prop) (c : Completion) : Correspondence P Q A c :=
  ofRenaming (fun i => Classical.choice (hv i).renaming) A c

/-- **Reindexing up to variants.** A bijection of index types that carries each clause to a variant
of it gives a correspondence. -/
noncomputable def reindexVariant (e : ι → ι') (e' : ι' → ι) (h₁ : ∀ i, e' (e i) = i)
    (h₂ : ∀ i', e (e' i') = i') (hv : ∀ i, Clause.Variant (P i) (Q (e i)))
    (A : Symbol → Prop) (c : Completion) : Correspondence P Q A c :=
  (ofVariant (Q := fun i => Q (e i)) hv A c).trans (reindex e e' h₁ h₂ (fun _ => rfl) A c)

end Correspondence

end Execution

end TranscendentalSyntax
