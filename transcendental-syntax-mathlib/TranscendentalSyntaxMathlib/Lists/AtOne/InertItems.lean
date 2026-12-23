import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntaxMathlib.Lists.AtOne.UnusedItems
import TranscendentalSyntaxMathlib.Lists.AtOne.Cappings

/-!
# Inert items in an execution at 1

Paper III (Logic) at main 1bc4e5e9, on the series at 1 (Definition 2.5 (LOG-005)), executed as in
Definition 2.2 (LOG-002): the step "with `M` inert in each instance" of Lemma S, the lemma
"Records count instances" being placed in Paper III Section 5.6. Its paragraph says that
multiplying the clauses of one input by `[nil]` adds `[nil]` to the residual of an interaction once
for each instance of a clause of that input. This module proves it for any programme and any
items without literals on the symbols executed.

Add items `T i` at the end of the list of each index `i` of a programme (`Programme.extend`),
with no literal on the symbols `A` executed, and with no variable in common with the list.

* **Acceptance does not see the added items** (`admissible_append_iff`, `equations_append`,
  `complete_append_iff`, `accepted_append_iff`, `Programme.accepted_extend_iff`): an interaction
  is accepted under closure over the extended lists exactly when it is over the lists, with the
  same equations. So the classes are the same (`Programme.extendEquiv`).
* **The inert items of an interaction** (`unlinked_append_perm`, `resolventWith_append_perm`,
  `mk_resolvent_append`): the residual of an accepted interaction over the extended lists is its
  residual over the lists times the product of the added items of its instances. The added items
  use no variable of the equations, so a principal unifier only renames them apart
  (`mk_append_subst_of_unused`).
* **The execution with inert items** (`Programme.addedProduct`, `Programme.execution_extend`): the
  execution of the extended programme at `D` is the sum of the weights of the classes of the
  programme whose residual times their added items is `D`. For a test against a shape times `M`,
  this is the execution as a sum over classes with `k_i` instances of the shape and `M` inert in
  each: item (a) of Lemma S, used in `ShapeTests.lean`.

Core declarations used: `Interaction.item_eq_some`, `Interaction.literal_eq_some`,
`Interaction.argument_eq_some`, `Interaction.mem_equations`, `Interaction.mem_endpoints`,
`Interaction.mem_unlinked`, `Interaction.mem_occurrences_iff`, `Interaction.unlinked_nodup`,
`Interaction.resolventWith_subst`, `Interaction.unifier_congr`, `Interaction.solvable_iff_unifier`,
`Interaction.unifier_principal`, `Execution.mk_out`, `Execution.rep_accepted`, `Item.subst_var`,
`Term.mem_vars_subst`, `slot_inj`. Package declarations used: `mk_append_subst_of_unused`,
`Term.absent_of_not_mem_vars` (from `UnusedItems`), `mk_flatten_ofFn_rename_slot` (from
`Cappings`), `filterMap_range_getElem?` (from `Identity`), `Item.mem_vars_rename`,
`Configuration.mk_perm`, `Programme.residual_mk`, `Programme.classWeight_mk`,
`Programme.execution_apply`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification

universe u v

section InertItems

variable {Sym : Type u} {ι : Type v} {P T : ι → Clause Sym}
  {δ : TranscendentalSyntax.Interaction ι} {o : Occurrence}

/-! ## Items and literals at the occurrences -/

theorem item_append_of_item {x : Item Sym} (h : δ.item P o = some x) :
    δ.item (fun i => P i ++ T i) o = some x := by
  obtain ⟨i, hi, hx⟩ := TranscendentalSyntax.Interaction.item_eq_some.1 h
  refine TranscendentalSyntax.Interaction.item_eq_some.2 ⟨i, hi, ?_⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1, hx]

theorem literal_append_of_literal {b : Literal Sym} (h : δ.literal P o = some b) :
    δ.literal (fun i => P i ++ T i) o = some b :=
  TranscendentalSyntax.Interaction.literal_eq_some.2
    (item_append_of_item (TranscendentalSyntax.Interaction.literal_eq_some.1 h))

variable {A : Set Sym}

/-- A literal on `A` at an occurrence of the extended lists is a literal of the lists, when the
added items have no literal on `A`. -/
theorem literal_of_literal_append (hT : ∀ i b, Item.literal b ∈ T i → b.symbol ∉ A)
    {b : Literal Sym} (h : δ.literal (fun i => P i ++ T i) o = some b) (hb : b.symbol ∈ A) :
    δ.literal P o = some b := by
  obtain ⟨i, hi, hx⟩ := TranscendentalSyntax.Interaction.item_eq_some.1
    (TranscendentalSyntax.Interaction.literal_eq_some.1 h)
  refine TranscendentalSyntax.Interaction.literal_eq_some.2
    (TranscendentalSyntax.Interaction.item_eq_some.2 ⟨i, hi, ?_⟩)
  by_cases hp : o.pos < (P i).length
  · rwa [List.getElem?_append_left hp] at hx
  · rw [List.getElem?_append_right (by omega)] at hx
    exact absurd hb (hT i b (List.mem_of_getElem? hx))

theorem argument_append_of_literal {b : Literal Sym} (h : δ.literal P o = some b) :
    δ.argument (fun i => P i ++ T i) o = δ.argument P o := by
  simp only [TranscendentalSyntax.Interaction.argument, literal_append_of_literal h, h]

/-! ## Acceptance -/

section Acceptance

variable (hT : ∀ i b, Item.literal b ∈ T i → b.symbol ∉ A)
include hT

/-- Admissibility does not see the added items. -/
theorem admissible_append_iff :
    δ.Admissible (fun i => P i ++ T i) (· ∈ A) ↔ δ.Admissible P (· ∈ A) := by
  constructor
  · intro h
    refine ⟨h.nonempty, fun l hl => ?_, h.disjoint, h.connected⟩
    obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary l hl
    exact ⟨a, b, literal_of_literal_append hT ha hA,
      literal_of_literal_append hT hb (hab.2.1 ▸ hA), hA, hab⟩
  · intro h
    refine ⟨h.nonempty, fun l hl => ?_, h.disjoint, h.connected⟩
    obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary l hl
    exact ⟨a, b, literal_append_of_literal ha, literal_append_of_literal hb, hA, hab⟩

omit hT in
/-- The equations of an admissible interaction do not see the added items. -/
theorem equations_append (h : δ.Admissible P (· ∈ A)) :
    δ.equations (fun i => P i ++ T i) = δ.equations P := by
  unfold TranscendentalSyntax.Interaction.equations
  refine List.filterMap_congr rfl fun l hl => ?_
  obtain ⟨a, b, ha, hb, -, -⟩ := h.complementary l hl
  simp only [argument_append_of_literal ha, argument_append_of_literal hb]

/-- Completeness under closure does not see the added items. -/
theorem complete_append_iff :
    δ.Complete (fun i => P i ++ T i) (· ∈ A) .closed ↔ δ.Complete P (· ∈ A) .closed := by
  constructor
  · intro h o b hb hreq
    exact h o b (literal_append_of_literal hb) hreq
  · intro h o b hb hreq
    exact h o b (literal_of_literal_append hT hb hreq) hreq

/-- **Acceptance under closure does not see the added items**, when they have no literal on
`A`. -/
theorem accepted_append_iff :
    δ.Accepted (fun i => P i ++ T i) (· ∈ A) .closed ↔ δ.Accepted P (· ∈ A) .closed := by
  constructor
  · intro h
    have had := (admissible_append_iff hT).1 h.admissible
    refine ⟨had, ?_, (complete_append_iff hT).1 h.complete⟩
    obtain ⟨ρ, hρ⟩ := h.solvable
    exact ⟨ρ, by rwa [equations_append had] at hρ⟩
  · intro h
    refine ⟨(admissible_append_iff hT).2 h.admissible, ?_,
      (complete_append_iff hT).2 h.complete⟩
    obtain ⟨ρ, hρ⟩ := h.solvable
    exact ⟨ρ, by rwa [equations_append h.admissible]⟩

end Acceptance

/-! ## Residuals -/

variable (P T) in
/-- The occurrences of the added items of an interaction: in each instance, those after the
items of its list. -/
def addedOccurrences (δ : TranscendentalSyntax.Interaction ι) : List Occurrence :=
  (List.ofFn fun n : Fin δ.instances.length =>
    (List.range (T δ.instances[(n : ℕ)]).length).map fun k =>
      (⟨n, (P δ.instances[(n : ℕ)]).length + k⟩ : Occurrence)).flatten

variable (T) in
/-- The added items of an interaction: those of each instance, renamed by its slot. -/
def addedItems (δ : TranscendentalSyntax.Interaction ι) : Clause Sym :=
  (List.ofFn fun n : Fin δ.instances.length =>
    (T δ.instances[(n : ℕ)]).map (Item.rename (slot n))).flatten

theorem mem_addedOccurrences {o : Occurrence} :
    o ∈ addedOccurrences P T δ ↔ ∃ (n : Fin δ.instances.length) (k : ℕ),
      k < (T δ.instances[(n : ℕ)]).length ∧ o = ⟨n, (P δ.instances[(n : ℕ)]).length + k⟩ := by
  rw [addedOccurrences, List.mem_flatten]
  constructor
  · rintro ⟨l, hl, ho⟩
    obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    exact ⟨n, k, List.mem_range.1 hk, rfl⟩
  · rintro ⟨n, k, hk, rfl⟩
    exact ⟨_, List.mem_ofFn.2 ⟨n, rfl⟩, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩

theorem addedOccurrences_nodup : (addedOccurrences P T δ).Nodup := by
  rw [addedOccurrences, List.nodup_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hl
    exact List.nodup_range.map fun k k' h => by
      simp only [Occurrence.mk.injEq] at h
      omega
  · rw [List.pairwise_ofFn]
    intro n n' hnn' o h1 h2
    simp only [List.mem_map, List.mem_range] at h1 h2
    obtain ⟨k, -, rfl⟩ := h1
    obtain ⟨k', -, h⟩ := h2
    simp only [Occurrence.mk.injEq] at h
    exact absurd (Fin.ext h.1).symm (ne_of_lt hnn')

theorem item_append_added (n : Fin δ.instances.length) (k : ℕ) :
    δ.item (fun i => P i ++ T i) ⟨n, (P δ.instances[(n : ℕ)]).length + k⟩ =
      (T δ.instances[(n : ℕ)])[k]? := by
  simp only [TranscendentalSyntax.Interaction.item, List.getElem?_eq_getElem n.2,
    Option.bind_some]
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem item_eq_none_of_added (n : Fin δ.instances.length) (k : ℕ) :
    δ.item P ⟨n, (P δ.instances[(n : ℕ)]).length + k⟩ = none := by
  simp only [TranscendentalSyntax.Interaction.item, List.getElem?_eq_getElem n.2,
    Option.bind_some]
  exact List.getElem?_eq_none (Nat.le_add_right _ _)

/-- **The unlinked occurrences** of an admissible interaction over the extended lists: those over
the lists, and those of the added items. -/
theorem unlinked_append_perm (h : δ.Admissible P (· ∈ A)) :
    (δ.unlinked (fun i => P i ++ T i)).Perm (δ.unlinked P ++ addedOccurrences P T δ) := by
  have hend : ∀ o ∈ δ.endpoints, ∃ b, δ.literal P o = some b := by
    intro o ho
    obtain ⟨l, hl, rfl | rfl⟩ := TranscendentalSyntax.Interaction.mem_endpoints.1 ho
    · obtain ⟨a, b, ha, -, -, -⟩ := h.complementary l hl
      exact ⟨a, ha⟩
    · obtain ⟨a, b, -, hb, -, -⟩ := h.complementary l hl
      exact ⟨b, hb⟩
  refine (List.perm_ext_iff_of_nodup TranscendentalSyntax.Interaction.unlinked_nodup ?_).2
    fun o => ?_
  · refine List.Nodup.append TranscendentalSyntax.Interaction.unlinked_nodup
      addedOccurrences_nodup fun o h1 h2 => ?_
    obtain ⟨n, k, -, rfl⟩ := mem_addedOccurrences.1 h2
    obtain ⟨x, hx⟩ := TranscendentalSyntax.Interaction.mem_occurrences_iff.1
      (TranscendentalSyntax.Interaction.mem_unlinked.1 h1).1
    rw [item_eq_none_of_added] at hx
    simp at hx
  · rw [List.mem_append, TranscendentalSyntax.Interaction.mem_unlinked,
      TranscendentalSyntax.Interaction.mem_unlinked,
      TranscendentalSyntax.Interaction.mem_occurrences_iff,
      TranscendentalSyntax.Interaction.mem_occurrences_iff, mem_addedOccurrences]
    constructor
    · rintro ⟨⟨x, hx⟩, hne⟩
      obtain ⟨i, hi, hx⟩ := TranscendentalSyntax.Interaction.item_eq_some.1 hx
      obtain ⟨hlt, hii⟩ := List.getElem?_eq_some_iff.1 hi
      by_cases hp : o.pos < (P i).length
      · left
        refine ⟨⟨x, TranscendentalSyntax.Interaction.item_eq_some.2 ⟨i, hi, ?_⟩⟩, hne⟩
        rwa [List.getElem?_append_left hp] at hx
      · right
        rw [List.getElem?_append_right (by omega)] at hx
        refine ⟨⟨o.inst, hlt⟩, o.pos - (P i).length, ?_, ?_⟩
        · rw [hii]
          exact (List.getElem?_eq_some_iff.1 hx).1
        · rw [hii]
          exact Occurrence.eq_mk rfl (by omega)
    · rintro (⟨⟨x, hx⟩, hne⟩ | ⟨n, k, hk, rfl⟩)
      · exact ⟨⟨x, item_append_of_item hx⟩, hne⟩
      · refine ⟨⟨(T δ.instances[(n : ℕ)])[k], ?_⟩, fun hmem => ?_⟩
        · rw [item_append_added, List.getElem?_eq_getElem hk]
        · obtain ⟨b, hb⟩ := hend _ hmem
          rw [TranscendentalSyntax.Interaction.literal_eq_some, item_eq_none_of_added] at hb
          simp at hb

/-- **The resolvent over the extended lists** of an admissible interaction, with any
substitution: that over the lists, then the added items of each instance, renamed by its slot. -/
theorem resolventWith_append_perm (h : δ.Admissible P (· ∈ A)) (μ : ℕ → Term Sym) :
    (δ.resolventWith (fun i => P i ++ T i) μ).Perm
      (δ.resolventWith P μ ++ (addedItems T δ).map (Item.subst μ)) := by
  refine ((unlinked_append_perm h).filterMap _).trans (List.Perm.of_eq ?_)
  rw [List.filterMap_append]
  congr 1
  · refine List.filterMap_congr rfl fun o ho => ?_
    obtain ⟨x, hx⟩ := TranscendentalSyntax.Interaction.mem_occurrences_iff.1
      (TranscendentalSyntax.Interaction.mem_unlinked.1 ho).1
    rw [item_append_of_item hx, hx]
  · rw [addedOccurrences, addedItems, List.filterMap_flatten, List.map_flatten, List.map_ofFn,
      List.map_ofFn]
    congr 1
    refine List.ofFn_inj.2 (funext fun n => ?_)
    simp only [Function.comp_apply, List.filterMap_map, List.map_map]
    rw [← filterMap_range_getElem?]
    refine List.filterMap_congr rfl fun k _ => ?_
    simp only [item_append_added]
    rfl

/-! ## Variables by slots -/

theorem exists_slot_of_varOf_addedItems {u : ℕ} (h : VarOf u (addedItems T δ)) :
    ∃ (n : Fin δ.instances.length) (y : ℕ), VarOf y (T δ.instances[(n : ℕ)]) ∧
      slot n y = u := by
  obtain ⟨e, he, hu⟩ := h
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
  obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hel
  obtain ⟨y, hy, rfl⟩ := Item.mem_vars_rename.1 hu
  exact ⟨n, y, ⟨x, hx, hy⟩, rfl⟩

theorem exists_slot_of_item {o : Occurrence} {x : Item Sym} (h : δ.item P o = some x) {y : ℕ}
    (hy : y ∈ x.vars) :
    ∃ n : Fin δ.instances.length, (n : ℕ) = o.inst ∧ VarOf y (P δ.instances[(n : ℕ)]) := by
  obtain ⟨i, hi, hx⟩ := TranscendentalSyntax.Interaction.item_eq_some.1 h
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  exact ⟨⟨o.inst, hlt⟩, rfl, x, List.mem_of_getElem? hx, hy⟩

theorem exists_slot_of_varOf_resolventWith_var {u : ℕ}
    (h : VarOf u (δ.resolventWith P Term.var)) :
    ∃ (n : Fin δ.instances.length) (y : ℕ), VarOf y (P δ.instances[(n : ℕ)]) ∧
      slot n y = u := by
  obtain ⟨e, he, hu⟩ := h
  obtain ⟨o, -, ho⟩ := List.mem_filterMap.1 he
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ho
  rw [Item.subst_var] at hu
  obtain ⟨y, hy, rfl⟩ := Item.mem_vars_rename.1 hu
  obtain ⟨n, hn, hyP⟩ := exists_slot_of_item hx hy
  exact ⟨n, y, hyP, by rw [hn]⟩

theorem exists_slot_of_argument {o : Occurrence} {t : Term Sym} (h : δ.argument P o = some t)
    {u : ℕ} (hu : u ∈ t.vars) :
    ∃ (n : Fin δ.instances.length) (y : ℕ), VarOf y (P δ.instances[(n : ℕ)]) ∧
      slot n y = u := by
  obtain ⟨b, hb, rfl⟩ := TranscendentalSyntax.Interaction.argument_eq_some.1 h
  rw [Term.rename, Term.mem_vars_subst] at hu
  obtain ⟨y, hy, hyu⟩ := hu
  simp only [Term.vars, List.mem_singleton] at hyu
  obtain ⟨n, hn, hyP⟩ := exists_slot_of_item
    (TranscendentalSyntax.Interaction.literal_eq_some.1 hb) (x := .literal b) hy
  exact ⟨n, y, hyP, by rw [hn, hyu]⟩

/-- The added items use no variable of the equations, when each list is apart from its added
items. -/
theorem unused_of_varOf_addedItems (hap : ∀ i, Apart (P i) (T i)) {u : ℕ}
    (hu : VarOf u (addedItems T δ)) : Unused u (δ.equations P) := by
  obtain ⟨n, y, hyT, rfl⟩ := exists_slot_of_varOf_addedItems hu
  have key : ∀ {o : Occurrence} {t : Term Sym}, δ.argument P o = some t →
      Term.Absent (slot n y) t := fun {o t} ht =>
    Term.absent_of_not_mem_vars fun hmem => by
      obtain ⟨n', y', hyP, hslot⟩ := exists_slot_of_argument ht hmem
      obtain ⟨hnn, rfl⟩ := slot_inj.1 hslot
      have : n' = n := Fin.ext hnn
      subst this
      exact hap _ y' hyP hyT
  intro e he
  obtain ⟨l, -, h₁, h₂⟩ := TranscendentalSyntax.Interaction.mem_equations.1 he
  exact ⟨key h₁, key h₂⟩

theorem addedItems_apart (hap : ∀ i, Apart (P i) (T i)) :
    Apart (addedItems T δ) (δ.resolventWith P Term.var) := by
  intro u hu hu'
  obtain ⟨n, y, hyT, rfl⟩ := exists_slot_of_varOf_addedItems hu
  obtain ⟨n', y', hyP, hslot⟩ := exists_slot_of_varOf_resolventWith_var hu'
  obtain ⟨hnn, rfl⟩ := slot_inj.1 hslot
  have : n' = n := Fin.ext hnn
  subst this
  exact hap _ y' hyP hyT

theorem mk_addedItems :
    Configuration.mk (addedItems T δ) =
      (δ.instances.map fun i => Configuration.mk (T i)).prod := by
  have h := mk_flatten_ofFn_rename_slot δ.instances.length 0
    fun n : Fin δ.instances.length => T δ.instances[(n : ℕ)]
  simp only [Nat.add_zero] at h
  rw [addedItems, h]
  exact Fin.prod_univ_fun_getElem δ.instances fun i => Configuration.mk (T i)

variable [DecidableEq Sym]

/-- **The inert items of an interaction** (step "`M` is inert" of Lemma S, being placed in Paper
III (Logic) Section 5.6): when each list is apart from its added items, the residual of a
solvable admissible interaction over the extended lists is its residual over the lists times the
added items of its instances. -/
theorem mk_resolvent_append (hap : ∀ i, Apart (P i) (T i)) (h : δ.Admissible P (· ∈ A))
    (hs : δ.Solvable P) :
    Configuration.mk (δ.resolvent fun i => P i ++ T i) =
      Configuration.mk (δ.resolvent P) *
        (δ.instances.map fun i => Configuration.mk (T i)).prod := by
  have heq := equations_append (T := T) h
  obtain ⟨μ, hμ⟩ := TranscendentalSyntax.Interaction.solvable_iff_unifier.1 hs
  have hμ' : δ.unifier (fun i => P i ++ T i) = some μ := by
    rw [TranscendentalSyntax.Interaction.unifier_congr heq, hμ]
  have hpr := TranscendentalSyntax.Interaction.unifier_principal hμ
  have hV : δ.resolventWith P μ = (δ.resolventWith P Term.var).map (Item.subst μ) := by
    have := TranscendentalSyntax.Interaction.resolventWith_subst (P := P) (δ := δ) Term.var μ
    rw [Clause.subst] at this
    rw [this]
    rfl
  unfold TranscendentalSyntax.Interaction.resolvent
  rw [hμ', hμ, Option.getD_some,
    Configuration.mk_perm (resolventWith_append_perm h μ), hV,
    Configuration.mk_perm List.perm_append_comm,
    mk_append_subst_of_unused hpr (fun u hu => unused_of_varOf_addedItems hap hu)
      (addedItems_apart hap), mk_addedItems, mul_comm]

end InertItems

/-! ## The execution with inert items -/

namespace Programme

variable {Sym : Type u} {I : Type v}

/-- A programme with items added at the end of the list of each index. -/
def extend (P : Programme Sym I) (T : I → Clause Sym) : Programme Sym I where
  clause i := P.clause i ++ T i
  weight := P.weight

/-- The added items of a class: the product of those of the instances of its representative. -/
noncomputable def addedProduct (P : Programme Sym I) (R : Set Sym) (T : I → Clause Sym)
    (κ : Execution P.clause (· ∈ R) .closed) : Configuration Sym :=
  ((Execution.rep P.clause (· ∈ R) .closed κ).instances.map fun i =>
    Configuration.mk (T i)).prod

variable {P : Programme Sym I} {R : Set Sym} {T : I → Clause Sym}

/-- Acceptance does not see items without literals on the symbols executed. -/
theorem accepted_extend_iff (hT : ∀ i b, Item.literal b ∈ T i → b.symbol ∉ R)
    {δ : TranscendentalSyntax.Interaction I} :
    δ.Accepted (P.extend T).clause (· ∈ R) .closed ↔ δ.Accepted P.clause (· ∈ R) .closed :=
  accepted_append_iff hT

/-- The classes of a programme are those of the programme with inert items added. -/
def extendEquiv (hT : ∀ i b, Item.literal b ∈ T i → b.symbol ∉ R) :
    Execution P.clause (· ∈ R) .closed ≃ Execution (P.extend T).clause (· ∈ R) .closed :=
  Quotient.congr (Equiv.subtypeEquivRight fun _ => (accepted_extend_iff hT).symm)
    fun _ _ => Iff.rfl

theorem extendEquiv_apply (hT : ∀ i b, Item.literal b ∈ T i → b.symbol ∉ R)
    (κ : Execution P.clause (· ∈ R) .closed) :
    extendEquiv hT κ = Execution.mk (P.extend T).clause (· ∈ R) .closed
      (Execution.rep P.clause (· ∈ R) .closed κ)
      ((accepted_extend_iff hT).2 (Execution.rep_accepted P.clause (· ∈ R) .closed κ)) := by
  conv_lhs => rw [← Execution.mk_out P.clause (· ∈ R) .closed κ]
  rfl

variable [DecidableEq Sym]

/-- **The execution with inert items** (item (a) of Lemma S, the lemma "Records count
instances" being placed in Paper III (Logic) Section 5.6, on the series at 1 of Paper III (Logic)
at main 1bc4e5e9, Definition 2.5 (LOG-005)): when the added items have no literal on `R` and each
list is apart from its added items, the execution of the extended programme at `D` is the sum of
the weights of the classes of the programme whose residual times their added items is `D`. -/
theorem execution_extend (hT : ∀ i b, Item.literal b ∈ T i → b.symbol ∉ R)
    (hap : ∀ i, Apart (P.clause i) (T i)) (D : Configuration Sym) :
    (P.extend T).execution R D =
      ∑' κ : {κ : Execution P.clause (· ∈ R) .closed //
        P.residual R κ * P.addedProduct R T κ = D}, P.classWeight R κ := by
  have hres : ∀ κ, (P.extend T).residual R (extendEquiv hT κ) =
      P.residual R κ * P.addedProduct R T κ := fun κ => by
    have hacc := Execution.rep_accepted P.clause (· ∈ R) .closed κ
    rw [extendEquiv_apply, residual_mk]
    exact mk_resolvent_append hap hacc.admissible hacc.solvable
  have hwt : ∀ κ, (P.extend T).classWeight R (extendEquiv hT κ) = P.classWeight R κ :=
    fun κ => by
      rw [extendEquiv_apply, classWeight_mk]
      rfl
  rw [execution_apply]
  let f' := (extendEquiv hT).subtypeEquiv
    (p := fun κ => P.residual R κ * P.addedProduct R T κ = D)
    (q := fun κ' => (P.extend T).residual R κ' = D) fun κ => by rw [hres]
  calc ∑' κ' : {κ' // (P.extend T).residual R κ' = D}, (P.extend T).classWeight R κ'
      = ∑' κ : {κ // P.residual R κ * P.addedProduct R T κ = D},
          (P.extend T).classWeight R (f' κ) :=
        (f'.tsum_eq fun κ' : {κ' // (P.extend T).residual R κ' = D} =>
          (P.extend T).classWeight R κ'.1).symm
    _ = _ := tsum_congr fun κ => hwt κ.1

end Programme

end Contraction.AtOne
