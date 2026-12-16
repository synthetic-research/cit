import TranscendentalSyntax.Staging.Contraction
import TranscendentalSyntax.Staging.Surjection
import TranscendentalSyntax.Staging.Blocks
import TranscendentalSyntax.Staging.Expansion
import TranscendentalSyntax.Execution.Labelled.Enriched
import TranscendentalSyntax.Execution.Readings

/-!
# Hiding adequacy on sets

This module proves item 1 of the paper's Theorem `thm:HA` (hiding adequacy, F46): the map `q`,
from the classes of `W ⊎ Hide_A(X)` to those of `W ⊎ X`, is well defined, preserves residuals
with their labels, and is onto, so the two executions have the same resolvents
(`EnrichedObject.hiding_resolventsAgree`). Fix an enriched object `X`, selections
`A ⊆ B` and a context `W`. Each class of `X` for `A` is a piece: its fixed representative
(`EnrichedExecution.rep`), whose residual is a labelled clause of `Hide_A(X)`. The values of
`W ⊎ Hide_A(X)` are then the staged programme of `Staging/Staging.lean` with these pieces
(`EnrichedObject.values_union_hide`), and an interaction over it expands to an interaction over
`W ⊎ X` (`Staging.expand`).

* **Labels.** The label at an occurrence of an interaction over `W ⊎ Hide_A(X)` is the label at
  its image in the expansion (`EnrichedObject.item_labels_image`): position `p` of a residual is
  the `p`-th unlinked occurrence of the representative, whose label the residual keeps.
* **Acceptance.** The expansion of an accepted interaction is accepted
  (`EnrichedObject.accepted_expand`). Admissibility and solvability come from the staged
  programme (`Staging.admissible_expand`, `Staging.solvable_expand_iff`). Completeness holds
  because each unlinked occurrence of the expansion is the image of an unlinked occurrence
  (`Staging.perm_unlinked_expand`) with the same label, and hiding keeps the obligations
  (`EnrichedObject.obligation_union_hide`).
* **The map `q`.** Isomorphic interactions have isomorphic expansions
  (`Staging.Isomorphic.expand`), so expansion is a map of classes
  (`EnrichedObject.expansionClass`). The resolvent of the image of a class is a variant of the
  resolvent of the class (`EnrichedObject.resolvent_expansionClass`, from
  `Staging.variant_resolvent_expand`).
* **Labelled residuals.** The residual of the image of a class is a `LabelledClause.Variant` of
  the residual of the class (`EnrichedObject.residual_expansionClass`): the values are renamed
  jointly, the labels are equal, and the items are permuted. Under compatible substitutions the
  two residuals are permutations of each other (`EnrichedObject.perm_residualWith_expand`), and
  the principal unifiers factor through each other as in `Staging.variant_resolvent_expand`.

This direction needs no hypothesis on `W`. The paper's assumption that no symbol of `A` occurs
in `W` serves the converse, contraction:

* **Blocks.** Cut an accepted interaction over `W ⊎ X` into the blocks of
  `Staging/Blocks.lean`, the units of its links on symbols of `A`. When no symbol of `A`
  occurs in `W`, each block is accepted by `X` for `A` (`EnrichedObject.accepted_blockOf`), so it
  lies in a class of `X` for `A`. Admissibility and solvability are those of
  `Staging.admissible_blockOf` and `Staging.solvable_blockOf`. Completeness relative to the
  obligations of `X` is `EnrichedObject.complete_blockOf`: a label of a block complementary to
  an obligation of `X` is linked in the interaction, and the link is inner, since its symbol is
  in `A` and `W` has no literal with that symbol.
* **Back from expansions.** Completeness relative to the obligations is carried along
  isomorphisms (`EnrichedObject.complete_of_iso`, `EnrichedObject.accepted_of_iso`). An
  interaction over `W ⊎ Hide_A(X)` that is admissible, and whose expansion is accepted over
  `W ⊎ X`, is accepted (`EnrichedObject.accepted_of_accepted_expand`): an unlinked occurrence
  goes to an unlinked occurrence of the expansion with the same label.
* **`q` is onto.** An accepted interaction over `W ⊎ X` has a contraction
  (`Staging.Contraction.nonempty`), since each block lies in a class and is isomorphic to the
  class's representative. The contraction is admissible
  (`Staging.Contraction.admissible`), and its expansion is isomorphic to the interaction
  (`Staging.Contraction.iso`), so it is accepted and its class goes to the class of the
  interaction (`EnrichedObject.expansionClass_surjective`).
* **Sets.** Hence `Ex_B(W ⊎ Hide_A(X))` and `Ex_B(W ⊎ X)` have the same resolvents
  (`EnrichedObject.hiding_resolventsAgree`; in the library's reading `≃_E`,
  `EnrichedObject.hiding_sameClauses`), and for every clause `η`, `q` restricts to a surjection
  from the classes whose resolvent is a variant of `η` onto those of `W ⊎ X`
  (`EnrichedObject.expansionClass_surjective_withResolvent`), the paper's `|S_η| ≥ |U_η|`.
* **Counts from injectivity.** If `q` is injective, it is a bijection of classes that keeps
  resolvents, so the two executions are `≃_#` (`EnrichedObject.hiding_sameCounts_of_injective`),
  and a matching of classes gives the counts of `EnrichedObject.CountsAgree`
  (`EnrichedObject.countsAgree_of_sameCounts`).

Source: the paper's Theorem `thm:HA` (F46), item 1, with its proof's paragraphs *Contraction*
and *Expansion*. The paper writes `Hide_A(X) ⊎ W` and `X ⊎ W`; the context comes first here,
as in the staged programmes. The paper assumes `A` and `B` closed under `op`; a selection here
is a set of symbols, read with both signs, so the assumption always holds. The rest of item 2
(the fibres of `q` are the reattachments, and finite) and item 3 on counts are in
`Staging/Labelled/Fibres.lean`, and the part of item 3 on hidden classes is in
`Staging/Labelled/Rigidity.lean`.
-/

namespace TranscendentalSyntax

universe u v

namespace EnrichedObject

open Staging

variable {Symbol : Type v}

/-! ## Labels at the occurrences of an expansion -/

/-- A list mapped by a function defined on each of its elements is read position by
position. -/
private theorem getElem?_filterMap_of_isSome {α β : Type _} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∀ p : Nat, (l.filterMap f)[p]? = l[p]?.bind f
  | [], _, p => by simp
  | a :: l, h, p => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (List.mem_cons_self ..))
      rw [List.filterMap_cons, hb]
      cases p with
      | zero => simp [hb]
      | succ p =>
          simp only [List.getElem?_cons_succ]
          exact getElem?_filterMap_of_isSome (fun a ha => h a (List.mem_cons_of_mem _ ha)) p

section Expand

variable {ι ι' K : Type u} {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}
  {ε : Interaction (ι' ⊕ K)}

/-- The item of an expansion at the block of an instance of the rest, for any programme. -/
private theorem item_expand_inl_of (Q : ι' ⊕ ι → Clause Symbol) {n : Nat} {j : ι'}
    (hs : ε.instances[n]? = some (.inl j)) (p : Nat) :
    (expand Ψ rep ε).item Q ⟨offset rep ε n, p⟩ = (Q (.inl j))[p]? := by
  show ((expand Ψ rep ε).instances[offset rep ε n]?).bind (fun i => (Q i)[p]?) = _
  rw [getElem?_expand_inl hs]
  rfl

/-- The item of an expansion in the copy of a piece, for any programme. -/
private theorem item_expand_inr_of (Q : ι' ⊕ ι → Clause Symbol) {n : Nat} {k : K}
    (hs : ε.instances[n]? = some (.inr k)) {u : Occurrence}
    (hu : u.inst < (rep k).instances.length) :
    (expand Ψ rep ε).item Q (u.relabel (offset rep ε n + ·)) =
      (rep k).item (fun i => Q (.inr i)) u := by
  simp only [Interaction.item, Occurrence.relabel_inst, Occurrence.relabel_pos,
    getElem?_expand_inr hs hu]
  cases (rep k).instances[u.inst]? <;> rfl

end Expand

variable {ι κ : Type u}

/-- An occurrence holds a label exactly when it holds a value. -/
theorem isSome_item_labels (X : EnrichedObject ι Symbol) (δ : Interaction ι) (o : Occurrence) :
    (δ.item X.labels o).isSome = (δ.item X.values o).isSome := by
  rw [item_labels, item_values, Option.isSome_map, Option.isSome_map]

/-- The labels of a residual are the labels at the unlinked occurrences. -/
theorem labels_residualWith (X : EnrichedObject ι Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) :
    (X.residualWith δ μ).labels = (δ.unlinked X.values).filterMap (δ.item X.labels) := by
  unfold residualWith LabelledClause.labels
  rw [List.map_filterMap]
  congr 1
  funext o
  rw [Option.map_map, item_labels]
  rfl

/-- The label at position `p` of a residual is the label at the `p`-th unlinked occurrence. -/
theorem getElem?_labels_residualWith (X : EnrichedObject ι Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) (p : Nat) :
    (X.residualWith δ μ).labels[p]? = ((δ.unlinked X.values)[p]?).bind (δ.item X.labels) := by
  rw [labels_residualWith]
  refine getElem?_filterMap_of_isSome (fun o ho => ?_) p
  rw [isSome_item_labels]
  obtain ⟨x, hx⟩ := Interaction.mem_occurrences_iff.mp (Interaction.mem_unlinked.mp ho).1
  rw [hx]
  rfl

/-! ## The hiding as a staged programme -/

variable [DecidableEq Symbol] (X : EnrichedObject ι Symbol) (A : Symbol → Prop)

/-- The values of `W ⊎ Hide_A(X)` are the staged programme whose pieces are the fixed
representatives of the classes of `X` for `A`. -/
theorem values_union_hide (W : EnrichedObject κ Symbol) :
    (W.union (X.hide A)).values = staged W.values X.values (EnrichedExecution.rep X A) := by
  funext s
  cases s with
  | inl j => rfl
  | inr c => exact residual_values (EnrichedExecution.rep X A c)

omit [DecidableEq Symbol] in
/-- The values of `W ⊎ X` are the direct programme. -/
theorem values_union_eq_direct (W : EnrichedObject κ Symbol) :
    (W.union X).values = direct W.values X.values :=
  union_values

/-- Hiding keeps the obligations, so the union with a context does too. -/
theorem obligation_union_hide {W : EnrichedObject κ Symbol} {a : Literal Symbol} :
    (W.union (X.hide A)).Obligation a ↔ (W.union X).Obligation a := by
  rw [obligation_union, obligation_union, obligation_hide]

theorem linkable_union_hide {W : EnrichedObject κ Symbol} {B : Symbol → Prop}
    {a : Literal Symbol} : (W.union (X.hide A)).Linkable B a ↔ (W.union X).Linkable B a := by
  unfold Linkable
  constructor
  · rintro ⟨hB, b, hb, hab⟩
    exact ⟨hB, b, (obligation_union_hide X A).mp hb, hab⟩
  · rintro ⟨hB, b, hb, hab⟩
    exact ⟨hB, b, (obligation_union_hide X A).mpr hb, hab⟩

omit [DecidableEq Symbol] in
/-- Each piece, the fixed representative of a class, has its links on existing instances. -/
theorem rep_endpoints_lt (c : EnrichedExecution X A) :
    ∀ u ∈ (EnrichedExecution.rep X A c).endpoints,
      u.inst < (EnrichedExecution.rep X A c).instances.length :=
  fun _ hu => (EnrichedExecution.rep_accepted X A c).admissible.inst_lt_of_mem_endpoints hu

variable {X A}

/-- **Labels are carried by expansion.** The label at an occurrence of an interaction over
`W ⊎ Hide_A(X)` is the label at its image in the expansion over `W ⊎ X`: position `p` of a
residual is the `p`-th unlinked occurrence of the class's representative, whose label the
residual keeps. -/
theorem item_labels_image {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} {o : Occurrence} {x : Item Symbol}
    (hx : ε.item (W.union (X.hide A)).labels o = some x) :
    (expand X.values (EnrichedExecution.rep X A) ε).item (W.union X).labels
      (image X.values (EnrichedExecution.rep X A) ε o) = some x := by
  obtain ⟨s, hs, hx'⟩ := Interaction.item_eq_some.mp hx
  obtain ⟨n, p⟩ := o
  cases s with
  | inl j =>
      rw [image_inl hs p, item_expand_inl_of _ hs p]
      exact hx'
  | inr c =>
      have hl : (X.residualWith (EnrichedExecution.rep X A c)
          (((EnrichedExecution.rep X A c).unifier X.values).getD Term.var)).labels[p]? =
          some x := hx'
      rw [getElem?_labels_residualWith] at hl
      obtain ⟨u, hu, hux⟩ := Option.bind_eq_some_iff.mp hl
      rw [image_inr hs hu,
        item_expand_inr_of _ hs (Interaction.inst_lt_of_mem_unlinked (List.mem_of_getElem? hu))]
      exact hux

/-! ## Expansion of accepted interactions -/

variable {B : Symbol → Prop}

theorem admissible_staged {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε) :
    ε.Admissible (staged W.values X.values (EnrichedExecution.rep X A)) B := by
  rw [← values_union_hide]
  exact hε.admissible

theorem solvable_staged {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε) :
    ε.Solvable (staged W.values X.values (EnrichedExecution.rep X A)) := by
  rw [← values_union_hide]
  exact hε.solvable

/-- **Completeness is carried by expansion.** An unlinked occurrence of the expansion is the
image of an unlinked occurrence of the interaction, with the same label, and the obligations
of `W ⊎ Hide_A(X)` are those of `W ⊎ X`. -/
theorem complete_expand {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε) :
    (W.union X).Complete B (expand X.values (EnrichedExecution.rep X A) ε) := by
  intro o' a ha hlink
  refine Classical.byContradiction fun hno => ?_
  have hεa := admissible_staged hε
  have hitem := Interaction.literal_eq_some.mp ha
  have hocc : o' ∈ (expand X.values (EnrichedExecution.rep X A) ε).occurrences
      (direct W.values X.values) := by
    rw [Interaction.mem_occurrences_iff, ← values_union_eq_direct]
    have h1 := isSome_item_labels (W.union X) (expand X.values (EnrichedExecution.rep X A) ε) o'
    rw [hitem] at h1
    exact Option.isSome_iff_exists.mp h1.symm
  have hun := Interaction.mem_unlinked.mpr ⟨hocc, hno⟩
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ((perm_unlinked_expand
    (fun _ ho => hεa.exists_item ho) (rep_endpoints_lt X A)).mem_iff.mp hun)
  rw [← values_union_hide] at ho
  obtain ⟨hocc', hnot⟩ := Interaction.mem_unlinked.mp ho
  obtain ⟨y, hy⟩ := Interaction.mem_occurrences_iff.mp hocc'
  have h1 := isSome_item_labels (W.union (X.hide A)) ε o
  rw [hy] at h1
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h1
  have hz' := item_labels_image hz
  rw [hitem] at hz'
  cases hz'
  exact hnot (hε.complete o a (Interaction.literal_eq_some.mpr hz)
    ((linkable_union_hide X A).mpr hlink))

/-- **Expansion preserves acceptance.** For `A ⊆ B`, the expansion of an accepted interaction
over `W ⊎ Hide_A(X)` is accepted over `W ⊎ X`. -/
theorem accepted_expand (hAB : ∀ s, A s → B s) {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε) :
    (W.union X).Accepted B (expand X.values (EnrichedExecution.rep X A) ε) := by
  have hεa := admissible_staged hε
  refine ⟨?_, ?_, complete_expand hε⟩
  · rw [values_union_eq_direct]
    exact admissible_expand hAB hεa fun c => (EnrichedExecution.rep_accepted X A c).admissible
  · rw [values_union_eq_direct]
    exact (solvable_expand_iff (fun _ ho => hεa.exists_item ho)
      (fun c => (EnrichedExecution.rep_accepted X A c).solvable)
      (rep_endpoints_lt X A)).mpr (solvable_staged hε)

/-! ## The map of classes -/

variable (X A)

/-- **The expansion map `q`** of the paper's Theorem `thm:HA`: the class of an accepted
interaction over `W ⊎ Hide_A(X)` goes to the class of its expansion over `W ⊎ X`. Isomorphic
interactions have isomorphic expansions, so the map is well defined. -/
noncomputable def expansionClass (W : EnrichedObject κ Symbol) (B : Symbol → Prop)
    (hAB : ∀ s, A s → B s) :
    EnrichedExecution (W.union (X.hide A)) B → EnrichedExecution (W.union X) B :=
  Quotient.lift
    (fun ε => EnrichedExecution.mk (W.union X) B
      (expand X.values (EnrichedExecution.rep X A) ε.1) (accepted_expand hAB ε.2))
    (fun ε ε' (h : Interaction.Isomorphic ε.1 ε'.1) =>
      Quotient.sound (show Interaction.Isomorphic _ _ from
        Staging.Isomorphic.expand (admissible_staged ε.2) (admissible_staged ε'.2)
          (fun c => (EnrichedExecution.rep_accepted X A c).admissible) h))

variable {X A}

theorem expansionClass_mk {W : EnrichedObject κ Symbol} (hAB : ∀ s, A s → B s)
    (ε : Interaction (κ ⊕ EnrichedExecution X A)) (hε : (W.union (X.hide A)).Accepted B ε) :
    expansionClass X A W B hAB (EnrichedExecution.mk _ B ε hε) =
      EnrichedExecution.mk (W.union X) B (expand X.values (EnrichedExecution.rep X A) ε)
        (accepted_expand hAB hε) :=
  rfl

/-- **Expansion preserves resolvents** (the paper's Theorem `thm:HA`, item 1, entries): the
resolvent of the image of a class is a variant of the resolvent of the class. -/
theorem resolvent_expansionClass {W : EnrichedObject κ Symbol} (hAB : ∀ s, A s → B s)
    (c : EnrichedExecution (W.union (X.hide A)) B) :
    Clause.Variant (EnrichedExecution.resolvent (W.union X) B (expansionClass X A W B hAB c))
      (EnrichedExecution.resolvent (W.union (X.hide A)) B c) := by
  obtain ⟨ε, hε, rfl⟩ := EnrichedExecution.exists_mk _ B c
  rw [expansionClass_mk]
  have hεa := admissible_staged hε
  have h1 := (EnrichedExecution.resolvent_mk (W.union X) B _ (accepted_expand hAB hε)).symm
  have h2 := variant_resolvent_expand (fun _ ho => hεa.exists_item ho)
    (fun c => (EnrichedExecution.rep_accepted X A c).solvable) (rep_endpoints_lt X A)
    (solvable_staged hε)
  have h3 := EnrichedExecution.resolvent_mk (W.union (X.hide A)) B ε hε
  rw [values_union_eq_direct] at h1
  rw [values_union_hide] at h3
  exact h1.trans (h2.trans h3)

/-! ## Labelled residuals -/

private theorem filterMap_congr_of_mem {α β : Type _} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons_self ..),
        filterMap_congr_of_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

omit [DecidableEq Symbol] in
private theorem option_labelledItem_ext {a b : Option (LabelledItem Symbol)}
    (hv : a.map LabelledItem.value = b.map LabelledItem.value)
    (hl : a.map LabelledItem.label = b.map LabelledItem.label) : a = b := by
  cases a with
  | none => cases b <;> simp_all
  | some a =>
      cases b with
      | none => simp at hv
      | some b =>
          simp only [Option.map_some, Option.some.injEq] at hv hl
          rw [LabelledItem.ext hv hl]

omit [DecidableEq Symbol] in
/-- The value of a residual item is the item the interaction shows there, under the
substitution. -/
theorem map_value_labelledAt (Y : EnrichedObject κ Symbol) (δ : Interaction κ)
    (μ : Nat → Term Symbol) (o : Occurrence) :
    ((Y.labelledAt δ o).map (LabelledItem.instantiate fun y => μ (slot o.inst y))).map
      LabelledItem.value = δ.itemWith Y.values μ o := by
  unfold Interaction.itemWith
  rw [item_values, Option.map_map, Option.map_map]
  congr 1
  funext l
  simp only [Function.comp, LabelledItem.instantiate_value]
  rw [Staging.Item.rename_subst]

omit [DecidableEq Symbol] in
/-- The label of a residual item is the label at the occurrence. -/
theorem map_label_labelledAt (Y : EnrichedObject κ Symbol) (δ : Interaction κ)
    (μ : Nat → Term Symbol) (o : Occurrence) :
    ((Y.labelledAt δ o).map (LabelledItem.instantiate fun y => μ (slot o.inst y))).map
      LabelledItem.label = δ.item Y.labels o := by
  rw [item_labels, Option.map_map]
  rfl

omit [DecidableEq Symbol] in
/-- Instantiating a residual is taking the residual under the composed substitution. -/
theorem residualWith_instantiate (Y : EnrichedObject κ Symbol) (δ : Interaction κ)
    (μ θ : Nat → Term Symbol) :
    (Y.residualWith δ μ).instantiate θ = Y.residualWith δ fun v => (μ v).subst θ := by
  unfold residualWith LabelledClause.instantiate
  rw [List.map_filterMap]
  apply filterMap_congr_of_mem
  intro o _
  rw [Option.map_map]
  congr 1
  funext l
  exact LabelledItem.instantiate_instantiate _ _ l

/-- Under compatible substitutions, the residual of the expansion is a permutation of the
residual of the staged interaction, labels included. -/
theorem perm_residualWith_expand {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} {ν ρ : Nat → Term Symbol}
    (hc : Compatible X.values (EnrichedExecution.rep X A) ε ν ρ)
    (hε : ∀ o ∈ ε.endpoints,
      ∃ x, ε.item (staged W.values X.values (EnrichedExecution.rep X A)) o = some x) :
    ((W.union X).residualWith (expand X.values (EnrichedExecution.rep X A) ε) ρ).Perm
      ((W.union (X.hide A)).residualWith ε ν) := by
  unfold residualWith
  have hp := perm_unlinked_expand hε (rep_endpoints_lt X A)
  rw [← values_union_eq_direct] at hp
  refine (hp.filterMap _).trans ?_
  rw [List.filterMap_map, ← values_union_hide X A W]
  refine List.Perm.of_eq (filterMap_congr_of_mem fun o ho => ?_)
  obtain ⟨hocc, -⟩ := Interaction.mem_unlinked.mp ho
  obtain ⟨x, hx⟩ := Interaction.mem_occurrences_iff.mp hocc
  have h1 := isSome_item_labels (W.union (X.hide A)) ε o
  rw [hx] at h1
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h1
  apply option_labelledItem_ext
  · show Option.map LabelledItem.value (Option.map _ ((W.union X).labelledAt _ _)) = _
    rw [map_value_labelledAt, map_value_labelledAt, values_union_eq_direct,
      values_union_hide X A W]
    rw [values_union_hide X A W] at hx
    exact itemWith_image hc hx
  · show Option.map LabelledItem.label (Option.map _ ((W.union X).labelledAt _ _)) = _
    rw [map_label_labelledAt, map_label_labelledAt, hz]
    exact item_labels_image hz

/-- **Expansion preserves residuals with their labels.** For an accepted interaction over
`W ⊎ Hide_A(X)`, the residual of its expansion over `W ⊎ X` is a variant of its residual: the
values are renamed jointly and the labels are the same, up to the order of the items. -/
theorem residual_expand_variant (hAB : ∀ s, A s → B s) {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε) :
    LabelledClause.Variant
      ((W.union X).residual (expand X.values (EnrichedExecution.rep X A) ε))
      ((W.union (X.hide A)).residual ε) := by
  have hεa := admissible_staged hε
  have hεv : ∀ o ∈ ε.endpoints,
      ∃ x, ε.item (staged W.values X.values (EnrichedExecution.rep X A)) o = some x :=
    fun _ ho => hεa.exists_item ho
  have hrep := fun c => (EnrichedExecution.rep_accepted X A c).solvable
  obtain ⟨ν₀, hν₀⟩ := Interaction.solvable_iff_unifier.mp (solvable_staged hε)
  have hsolv' := (accepted_expand hAB hε).solvable
  rw [values_union_eq_direct] at hsolv'
  obtain ⟨σ₀, hσ₀⟩ := Interaction.solvable_iff_unifier.mp hsolv'
  have pν := Interaction.unifier_principal hν₀
  have pσ := Interaction.unifier_principal hσ₀
  unfold residual
  rw [values_union_eq_direct, hσ₀, values_union_hide X A W, hν₀, Option.getD_some,
    Option.getD_some]
  constructor
  · have hρ := solves_expand (compatible_expandSubst ε ν₀) hεv
      (fun c => (principal_pieceUnifier (hrep c)).1) (rep_endpoints_lt X A) pν.1
    obtain ⟨θ, hθ⟩ := pσ.2 _ hρ
    refine ⟨θ, ?_⟩
    rw [residualWith_instantiate, ← funext hθ]
    exact perm_residualWith_expand (compatible_expandSubst ε ν₀) hεv
  · obtain ⟨ν, hc⟩ := exists_compatible (fun c => principal_pieceUnifier (hrep c))
      (rep_endpoints_lt X A) pσ.1
    obtain ⟨θ, hθ⟩ := pν.2 _ (solves_of_expand hc hεv pσ.1)
    refine ⟨θ, ?_⟩
    rw [residualWith_instantiate, ← funext hθ]
    exact (perm_residualWith_expand hc hεv).symm

/-- **The map `q` preserves labelled residuals** (the paper's Theorem `thm:HA`, item 1,
labelled entries): the residual of the image of a class is a variant of the residual of the
class. -/
theorem residual_expansionClass {W : EnrichedObject κ Symbol} (hAB : ∀ s, A s → B s)
    (c : EnrichedExecution (W.union (X.hide A)) B) :
    LabelledClause.Variant
      (EnrichedExecution.residual (W.union X) B (expansionClass X A W B hAB c))
      (EnrichedExecution.residual (W.union (X.hide A)) B c) := by
  obtain ⟨ε, hε, rfl⟩ := EnrichedExecution.exists_mk _ B c
  rw [expansionClass_mk]
  exact (EnrichedExecution.residual_mk (W.union X) B _ (accepted_expand hAB hε)).symm.trans
    ((residual_expand_variant hAB hε).trans (EnrichedExecution.residual_mk _ B ε hε))

/-! ## Blocks of an accepted interaction over `W ⊎ X` -/

omit [DecidableEq Symbol] in
/-- The item of a block at the place of an instance, read in any programme. -/
private theorem item_blockOf_of {W : EnrichedObject κ Symbol} {δ : Interaction (κ ⊕ ι)}
    (Q' : κ → Clause Symbol) (Q : ι → Clause Symbol) {s m : Nat}
    (hs : IsInr δ s) (h : Same W.values X.values A δ s m) (p : Nat) :
    (blockOf W.values X.values A δ s).item Q ⟨place W.values X.values A δ s m, p⟩ =
      δ.item (Sum.elim Q' Q) ⟨m, p⟩ := by
  obtain ⟨i, hi⟩ := hs.of_same h
  show ((blockOf W.values X.values A δ s).instances[place W.values X.values A δ s m]?).bind
      (fun i => (Q i)[p]?) = (δ.instances[m]?).bind (fun i => (Sum.elim Q' Q i)[p]?)
  rw [getElem?_blockOf_place hs h hi, hi]
  rfl

omit [DecidableEq Symbol] in
/-- **Blocks are complete for the obligations of `X`** (the contraction step of the paper's
proof of Theorem `thm:HA`). Let `δ` be accepted over `W ⊎ X` for `B ⊇ A`, with no symbol of
`A` in `W`. A label of a block that is complementary to an obligation of `X`, with its symbol
in `A`, is complementary to an obligation of `W ⊎ X`, so its occurrence is linked in `δ`. That
link has its symbol in `A`, so its other end is not in `W`, and the link is inner: the
occurrence is linked in the block. -/
theorem complete_blockOf (hAB : ∀ s, A s → B s) {W : EnrichedObject κ Symbol}
    (hW : W.Avoids A) {δ : Interaction (κ ⊕ ι)} (hδ : (W.union X).Accepted B δ) {s : Nat}
    (hs : IsInr δ s) : X.Complete A (blockOf W.values X.values A δ s) := by
  have hδa : δ.Admissible (direct W.values X.values) B := by
    rw [← values_union_eq_direct]
    exact hδ.admissible
  intro o a ho hlink
  obtain ⟨b, p⟩ := o
  have hb := Interaction.inst_lt_of_literal_eq_some ho
  rw [length_blockOf hs] at hb
  obtain ⟨m, -, hmN, hsm, rfl⟩ := getElem?_unitOf hb
  have hoδ : δ.literal (W.union X).labels ⟨m, p⟩ = some a := by
    unfold Interaction.literal at ho ⊢
    rw [item_blockOf_of W.labels X.labels hs hsm p] at ho
    rw [union_labels]
    exact ho
  have hlink' : (W.union X).Linkable B a := by
    obtain ⟨hA, c, hc, hac⟩ := hlink
    exact ⟨hAB _ hA, c, obligation_union.mpr (Or.inr hc), hac⟩
  obtain ⟨l, hl, hol⟩ := Interaction.mem_endpoints.mp (hδ.complete _ a hoδ hlink')
  obtain ⟨σ, hσ⟩ := literal_values_of_labels hoδ
  rw [values_union_eq_direct] at hσ
  have hi := inner_of_link hδa hl hol (hs.of_same hsm) hσ hlink.1
    fun o' b' j _ hj hp hbs => by
      have hmem : Item.literal b' ∈ W.values j := List.mem_of_getElem? hp
      refine hW.not_mem_values hmem ?_
      rw [hbs]
      exact hlink.1
  exact (mem_endpoints_blockOf hmN hsm).2 ⟨l, hl, hi, hol⟩

omit [DecidableEq Symbol] in
/-- **Each block is accepted by `X` for `A`**, so it lies in a class of `X` for `A`. -/
theorem accepted_blockOf (hAB : ∀ s, A s → B s) {W : EnrichedObject κ Symbol}
    (hW : W.Avoids A) {δ : Interaction (κ ⊕ ι)} (hδ : (W.union X).Accepted B δ) {s : Nat}
    (hs : IsInr δ s) : X.Accepted A (blockOf W.values X.values A δ s) := by
  have hδa : δ.Admissible (direct W.values X.values) B := by
    rw [← values_union_eq_direct]
    exact hδ.admissible
  have hδs : δ.Solvable (direct W.values X.values) := by
    rw [← values_union_eq_direct]
    exact hδ.solvable
  exact ⟨admissible_blockOf hδa hs, solvable_blockOf hδs hs, complete_blockOf hAB hW hδ hs⟩

/-! ## Acceptance along isomorphisms, and back from expansions -/

omit [DecidableEq Symbol] in
/-- Completeness relative to the obligations is carried along an isomorphism. -/
theorem complete_of_iso {Y : EnrichedObject κ Symbol} {δ δ' : Interaction κ}
    (e : Interaction.Iso δ δ') (h : Y.Complete B δ) : Y.Complete B δ' := by
  intro o' a ha hlink
  have hlt := Interaction.inst_lt_of_literal_eq_some ha
  have ha' : δ.literal Y.labels (o'.relabel e.invFun) = some a := by
    rw [← Interaction.Iso.symm_toFun, e.symm.literal_relabel Y.labels hlt]
    exact ha
  have := e.relabel_mem_endpoints (h _ a ha' hlink)
  rwa [← Interaction.Iso.symm_toFun, ← Interaction.Iso.symm_invFun,
    e.symm.relabel_relabel hlt] at this

omit [DecidableEq Symbol] in
/-- Acceptance is carried along an isomorphism to an interaction admissible on the values. -/
theorem accepted_of_iso {Y : EnrichedObject κ Symbol} {δ δ' : Interaction κ}
    (e : Interaction.Iso δ δ') (h : Y.Accepted B δ) (h' : δ'.Admissible Y.values B) :
    Y.Accepted B δ' :=
  ⟨h', e.solvable Y.values h.solvable, complete_of_iso e h.complete⟩

/-- **Completeness comes back from the expansion.** If the expansion of an interaction over
`W ⊎ Hide_A(X)` is complete over `W ⊎ X`, the interaction is complete: an unlinked occurrence
goes to an unlinked occurrence of the expansion with the same label. -/
theorem complete_of_complete_expand {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)}
    (hεv : ∀ o ∈ ε.endpoints,
      ∃ x, ε.item (staged W.values X.values (EnrichedExecution.rep X A)) o = some x)
    (h : (W.union X).Complete B (expand X.values (EnrichedExecution.rep X A) ε)) :
    (W.union (X.hide A)).Complete B ε := by
  intro o a ha hlink
  refine Classical.byContradiction fun hno => ?_
  have hitem := Interaction.literal_eq_some.mp ha
  have hocc : o ∈ ε.occurrences (staged W.values X.values (EnrichedExecution.rep X A)) := by
    rw [Interaction.mem_occurrences_iff, ← values_union_hide]
    have h1 := isSome_item_labels (W.union (X.hide A)) ε o
    rw [hitem] at h1
    exact Option.isSome_iff_exists.mp h1.symm
  have hun := Interaction.mem_unlinked.mpr ⟨hocc, hno⟩
  have hun' := (perm_unlinked_expand hεv (rep_endpoints_lt X A)).mem_iff.mpr
    (List.mem_map.mpr ⟨o, hun, rfl⟩)
  have hlab := item_labels_image hitem
  exact (Interaction.mem_unlinked.mp hun').2
    (h _ a (Interaction.literal_eq_some.mpr hlab) ((linkable_union_hide X A).mp hlink))

/-- **Acceptance comes back from the expansion.** An interaction over `W ⊎ Hide_A(X)`,
admissible on `B`, whose expansion is accepted over `W ⊎ X`, is accepted. -/
theorem accepted_of_accepted_expand {W : EnrichedObject κ Symbol}
    {ε : Interaction (κ ⊕ EnrichedExecution X A)}
    (hεa : ε.Admissible (staged W.values X.values (EnrichedExecution.rep X A)) B)
    (h : (W.union X).Accepted B (expand X.values (EnrichedExecution.rep X A) ε)) :
    (W.union (X.hide A)).Accepted B ε := by
  have hεv : ∀ o ∈ ε.endpoints,
      ∃ x, ε.item (staged W.values X.values (EnrichedExecution.rep X A)) o = some x :=
    fun _ ho => hεa.exists_item ho
  refine ⟨?_, ?_, complete_of_complete_expand hεv h.complete⟩
  · rw [values_union_hide]
    exact hεa
  · rw [values_union_hide]
    have hs := h.solvable
    rw [values_union_eq_direct] at hs
    exact (solvable_expand_iff hεv (fun c => (EnrichedExecution.rep_accepted X A c).solvable)
      (rep_endpoints_lt X A)).mp hs

/-! ## Contraction: the map `q` is onto -/

section Contract

variable {W : EnrichedObject κ Symbol} {δ : Interaction (κ ⊕ ι)}

/-- **The map `q` is onto** (the paper's Theorem `thm:HA`, item 1). When no symbol of `A`
occurs in `W`, every class of `W ⊎ X` for `B` is the image of a class of `W ⊎ Hide_A(X)`:
the contraction of an accepted interaction is admissible, its expansion is isomorphic to the
interaction, so it is accepted, and its class goes to the class of the interaction. -/
theorem expansionClass_surjective (hAB : ∀ s, A s → B s) (hW : W.Avoids A) :
    Function.Surjective (expansionClass X A W B hAB) := by
  intro d
  obtain ⟨δ, hδ, rfl⟩ := EnrichedExecution.exists_mk _ B d
  have hδa : δ.Admissible (direct W.values X.values) B := by
    rw [← values_union_eq_direct]
    exact hδ.admissible
  have hδs : δ.Solvable (direct W.values X.values) := by
    rw [← values_union_eq_direct]
    exact hδ.solvable
  have hrepA := fun c => (EnrichedExecution.rep_accepted X A c).admissible
  have hrepS := fun c => (EnrichedExecution.rep_accepted X A c).solvable
  obtain ⟨con⟩ := Contraction.nonempty hδ.admissible.nonempty fun s i hs _ =>
    ⟨_, EnrichedExecution.isomorphic_rep X A _ (accepted_blockOf hAB hW hδ ⟨i, hs⟩)⟩
  have hεa := con.admissible hδa hδs hrepA hrepS
  have e := con.iso hδa hrepA
  have hexp : (W.union X).Accepted B
      (expand X.values (EnrichedExecution.rep X A) con.contracted) := by
    refine accepted_of_iso e hδ ?_
    rw [values_union_eq_direct]
    exact admissible_expand hAB hεa hrepA
  refine ⟨EnrichedExecution.mk _ B con.contracted
    (accepted_of_accepted_expand hεa hexp), ?_⟩
  rw [expansionClass_mk]
  exact (EnrichedExecution.mk_eq_mk (W.union X) B).mpr ⟨e.symm⟩

/-- **Hiding adequacy on sets** (the paper's Theorem `thm:HA`, item 1). When `A ⊆ B` and no
symbol of `A` occurs in `W`, `Ex_B(W ⊎ Hide_A(X))` and `Ex_B(W ⊎ X)` have the same
resolvents. -/
theorem hiding_resolventsAgree (hAB : ∀ s, A s → B s) (hW : W.Avoids A) :
    ResolventsAgree (W.union (X.hide A)) B (W.union X) B := by
  refine ⟨fun c => ⟨expansionClass X A W B hAB c, (resolvent_expansionClass hAB c).symm⟩,
    fun d => ?_⟩
  obtain ⟨c, rfl⟩ := expansionClass_surjective hAB hW d
  exact ⟨c, (resolvent_expansionClass hAB c).symm⟩

/-- **`|S_η| ≥ |U_η|`** (the paper's Theorem `thm:HA`, item 1): for every clause `η`, the map
`q` restricts to a surjection from the classes of `W ⊎ Hide_A(X)` whose resolvent is a variant
of `η` onto those of `W ⊎ X`. -/
theorem expansionClass_surjective_withResolvent (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (η : Clause Symbol) :
    ∃ f : EnrichedExecution.WithResolvent (W.union (X.hide A)) B η →
        EnrichedExecution.WithResolvent (W.union X) B η,
      Function.Surjective f := by
  refine ⟨fun c => ⟨expansionClass X A W B hAB c.1, (resolvent_expansionClass hAB c.1).trans c.2⟩,
    fun d => ?_⟩
  obtain ⟨c, hc⟩ := expansionClass_surjective hAB hW d.1
  have hv := resolvent_expansionClass hAB c
  rw [hc] at hv
  exact ⟨⟨c, hv.symm.trans d.2⟩, Subtype.ext hc⟩

/-- Hiding adequacy on sets in the library's reading `≃_E` (`Readings.SameClauses`, the paper's
Definition `def:readings`): the resolvents of the classes of `W ⊎ Hide_A(X)` and of `W ⊎ X` are
the same clauses up to variants. -/
theorem hiding_sameClauses (hAB : ∀ s, A s → B s) (hW : W.Avoids A) :
    Readings.SameClauses (EnrichedExecution.resolvent (W.union (X.hide A)) B)
      (EnrichedExecution.resolvent (W.union X) B) :=
  ⟨(hiding_resolventsAgree hAB hW).1, fun d =>
    ((hiding_resolventsAgree hAB hW).2 d).imp fun _ h => h.symm⟩

/-- **An injective `q` gives the same counts** (the paper's Theorem `thm:HA`, item 2, the
direction from injectivity): if `q` is injective, it is a bijection of classes that keeps
resolvents, so the two executions are `≃_#` (`Readings.SameCounts`). -/
theorem hiding_sameCounts_of_injective (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (hinj : Function.Injective (expansionClass X A W B hAB)) :
    Readings.SameCounts (EnrichedExecution.resolvent (W.union (X.hide A)) B)
      (EnrichedExecution.resolvent (W.union X) B) :=
  Readings.SameCounts.iff_exists_bijective.mpr ⟨expansionClass X A W B hAB, hinj,
    expansionClass_surjective hAB hW, fun c => (resolvent_expansionClass hAB c).symm⟩

end Contract

/-- A matching of the classes of two enriched executions restricts, for every clause `η`, to a
bijection between their classes whose resolvent is a variant of `η`. -/
theorem countsAgree_of_sameCounts {Y : EnrichedObject κ Symbol} {C : Symbol → Prop}
    (h : Readings.SameCounts (EnrichedExecution.resolvent X A) (EnrichedExecution.resolvent Y C)) :
    CountsAgree X A Y C := by
  obtain ⟨m⟩ := h
  intro η
  refine ⟨fun c => ⟨m.toFun c.1, (m.variant c.1).symm.trans c.2⟩,
    fun c c' hcc => Subtype.ext (m.toFun_injective (congrArg Subtype.val hcc)), fun d => ?_⟩
  refine ⟨⟨m.invFun d.1, ?_⟩, Subtype.ext (m.right_inv d.1)⟩
  have hv := m.variant (m.invFun d.1)
  rw [m.right_inv d.1] at hv
  exact hv.trans d.2

end EnrichedObject

end TranscendentalSyntax
