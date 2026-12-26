import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Selection

/-!
# Labels at required positions, and labels under completeness

Paper I (Structure) at main 53df42cb, Lemma 6.50 (Labels at required positions, STR-278) and
Lemma A.13 (Labels under completeness, STR-187).

* **Interactions that agree at their instances** (`item_congr_instances` to
  `admissible_congr_instances`). Two families of clauses that agree at the instances of an
  interaction give it the same items, literals, occurrences, unlinked occurrences, equations,
  unifier, solvability and admissibility.
* **Acceptance relative to a requirement** (`RequiredRelative`, `AcceptedRelative`). An occurrence
  is required on `A` relative to a set `r` of literals when its label is a literal with its symbol
  in `A` that lies in `r`; an interaction is accepted on `A` relative to `r` when it is admissible
  on `A` and solvable, on the values, and every occurrence so required is linked. Relative to the
  requirement of the programme this is the core's acceptance (`acceptedRelative_requirement_iff`).
* **Lemma 6.50** (`acceptedRelative_iff_of_required`, `residual_eq_of_required`). Let two
  programmes have the same values at the instances of an interaction, and let the occurrences
  required on `A` relative to `r` in the first be those required relative to `r'` in the second.
  Then the interaction is accepted relative to `r` in the first exactly when it is relative to
  `r'` in the second. If its labels in the two differ only at occurrences so required, and they
  are linked, the two residuals are equal.
* **Lemma A.13** (`accepted_union_embed_values_iff`, `residual_union_embed_values`,
  `gradedWeightedExecution_union_embed_values`). `requireAll X` is `X` with every literal required,
  Paper I's `X^cp` (Definition `def:completion`). Under it, on all symbols, an occurrence is
  required exactly when its value is a literal, by (W1) (`requiredRelative_requireAll_iff`). So
  `(U + W)^cp` and `(U^v + W)^cp` accept the same interactions; when the values of `U` are
  literals, their labels differ only at required occurrences, so the residuals are equal and the
  graded weighted executions agree, for all weights and degrees.

Readings of the paper's statements:
* Lemma 6.50 speaks of two interactions over two programmes with the same instances, occurrences,
  links and values. Here they are one interaction over two programmes on the same indices whose
  values agree at its instances; the occurrences are then the same
  (`occurrences_congr_instances`). The requirements `r` and `r'` are any sets of literals. The
  paper's admissibility reads labels and the core's reads values; for solvable interactions the
  two agree (the core's `Programme.admissible_labels_iff`), so acceptance is the paper's. Acceptance
  needs no condition on labels, and the residuals are equal, not only variants.
* In Lemma A.13, `U^v` is the core's `Programme.embed U.values`: each value labelled by itself.
  Its requirement is the one the values present, while the paper's `U^v` also keeps the
  requirement of `U`; the completion replaces both. The isomorphisms of interactions do not depend
  on the programme, so the same accepted interactions have the same isomorphisms. The programmes
  are families of labelled clauses on a type of indices, without groups.

Core declarations used: `Interaction.item`, `Interaction.literal`, `Interaction.occurrences`,
`Interaction.unlinked`, `Interaction.argument`, `Interaction.equations`, `Interaction.Solvable`,
`Interaction.Admissible`, `Interaction.unifier_congr`, `Interaction.mem_unlinked`,
`Programme.Accepted`, `Programme.item_values`, `Programme.item_labels`,
`Programme.literal_labels_of_values`, `Programme.literal_values_of_labels`, `Programme.residual`,
`Programme.embed`, `Programme.embed_values`, `Programme.embed_labels`, `Programme.union_values`,
`Programme.union_labels`. Package declarations used: `gradedWeightedExecution`,
`gradedWeightedExecution_eq_of_accepted_of_variant`.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u v

variable {Symbol : Type v}

/-! ## Interactions over families that agree at their instances -/

section Instances

variable {ι : Type u} {P Q : ι → Clause Symbol} {δ : Interaction ι}
  (h : ∀ i ∈ δ.instances, P i = Q i)

include h

/-- Families that agree at the instances give the same item at each occurrence. -/
theorem item_congr_instances (o : Occurrence) : δ.item P o = δ.item Q o := by
  unfold Interaction.item
  cases hn : δ.instances[o.inst]? with
  | none => rfl
  | some i =>
    rw [Option.bind_some, Option.bind_some, h i (List.mem_of_getElem? hn)]

/-- Families that agree at the instances give the same literal at each occurrence. -/
theorem literal_congr_instances (o : Occurrence) : δ.literal P o = δ.literal Q o := by
  unfold Interaction.literal
  rw [item_congr_instances h o]

/-- Families that agree at the instances give the same occurrences. -/
theorem occurrences_congr_instances : δ.occurrences P = δ.occurrences Q := by
  unfold Interaction.occurrences
  congr 1
  funext n
  cases hn : δ.instances[n]? with
  | none => rfl
  | some i => simp only [h i (List.mem_of_getElem? hn)]

/-- Families that agree at the instances give the same unlinked occurrences. -/
theorem unlinked_congr_instances : δ.unlinked P = δ.unlinked Q := by
  unfold Interaction.unlinked
  rw [occurrences_congr_instances h]

/-- Families that agree at the instances give the same argument at each occurrence. -/
theorem argument_congr_instances (o : Occurrence) : δ.argument P o = δ.argument Q o := by
  unfold Interaction.argument
  rw [literal_congr_instances h o]

/-- Families that agree at the instances give the same equations. -/
theorem equations_congr_instances : δ.equations P = δ.equations Q := by
  unfold Interaction.equations
  congr 1
  funext l
  rw [argument_congr_instances h l.1, argument_congr_instances h l.2]

/-- Families that agree at the instances give the same solvability. -/
theorem solvable_congr_instances : δ.Solvable P ↔ δ.Solvable Q := by
  unfold Interaction.Solvable
  rw [equations_congr_instances h]

/-- Families that agree at the instances give the same principal unifier. -/
theorem unifier_congr_instances [DecidableEq Symbol] : δ.unifier P = δ.unifier Q :=
  Interaction.unifier_congr (equations_congr_instances h)

/-- An interaction admissible over one family is admissible over a family that agrees with it at
the instances. -/
theorem admissible_of_congr_instances {A : Symbol → Prop} (hA : δ.Admissible P A) :
    δ.Admissible Q A where
  nonempty := hA.nonempty
  complementary l hl := by
    obtain ⟨a, b, ha, hb, hs, hab⟩ := hA.complementary l hl
    exact ⟨a, b, (literal_congr_instances h l.1).symm.trans ha,
      (literal_congr_instances h l.2).symm.trans hb, hs, hab⟩
  disjoint := hA.disjoint
  connected := hA.connected

/-- Families that agree at the instances give the same admissibility. -/
theorem admissible_congr_instances {A : Symbol → Prop} :
    δ.Admissible P A ↔ δ.Admissible Q A :=
  ⟨admissible_of_congr_instances h, admissible_of_congr_instances fun i hi => (h i hi).symm⟩

end Instances

/-! ## Acceptance relative to a requirement -/

section Relative

variable {ι : Type u}

/-- An occurrence is *required on `A` relative to `r`* (Paper I, Definition `def:interaction`):
its label is a literal with its symbol in `A` that lies in `r`. -/
def RequiredRelative (X : Programme ι Symbol) (r : Literal Symbol → Prop) (A : Symbol → Prop)
    (δ : Interaction ι) (o : Occurrence) : Prop :=
  ∃ a, δ.literal X.labels o = some a ∧ A a.symbol ∧ r a

/-- An interaction is *accepted on `A` relative to `r`*: admissible on `A` and solvable, on the
values, and every occurrence required on `A` relative to `r` is linked. -/
structure AcceptedRelative (X : Programme ι Symbol) (r : Literal Symbol → Prop)
    (A : Symbol → Prop) (δ : Interaction ι) : Prop where
  /-- Admissible on `A`, on the values. -/
  admissible : δ.Admissible X.values A
  /-- Solvable, on the values. -/
  solvable : δ.Solvable X.values
  /-- Every occurrence required on `A` relative to `r` is linked. -/
  complete : ∀ o, RequiredRelative X r A δ o → o ∈ δ.endpoints

/-- Acceptance relative to the requirement of the programme is the core's acceptance. -/
theorem acceptedRelative_requirement_iff {X : Programme ι Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} : AcceptedRelative X X.requirement A δ ↔ X.Accepted A δ :=
  ⟨fun h => ⟨h.admissible, h.solvable, fun o a ha hr => h.complete o ⟨a, ha, hr.1, hr.2⟩⟩,
    fun h => ⟨h.admissible, h.solvable, fun _ ⟨a, ha, hA, hr⟩ => h.complete _ a ha ⟨hA, hr⟩⟩⟩

variable {X X' : Programme ι Symbol} {r r' : Literal Symbol → Prop} {A : Symbol → Prop}
  {δ : Interaction ι}

/-- **Labels at required positions, acceptance** (Paper I, Lemma 6.50): with the same values at
the instances and the same required occurrences, an interaction is accepted relative to `r` in
`X` exactly when it is relative to `r'` in `X'`. -/
theorem acceptedRelative_iff_of_required (hv : ∀ i ∈ δ.instances, X.values i = X'.values i)
    (hreq : ∀ o, RequiredRelative X r A δ o ↔ RequiredRelative X' r' A δ o) :
    AcceptedRelative X r A δ ↔ AcceptedRelative X' r' A δ :=
  ⟨fun h => ⟨(admissible_congr_instances hv).1 h.admissible,
      (solvable_congr_instances hv).1 h.solvable, fun o ho => h.complete o ((hreq o).2 ho)⟩,
    fun h => ⟨(admissible_congr_instances hv).2 h.admissible,
      (solvable_congr_instances hv).2 h.solvable, fun o ho => h.complete o ((hreq o).1 ho)⟩⟩

/-- Labelled items with the same value and the same label are equal. -/
theorem labelledAt_eq_of_items {o : Occurrence} (hv : δ.item X.values o = δ.item X'.values o)
    (hl : δ.item X.labels o = δ.item X'.labels o) : X.labelledAt δ o = X'.labelledAt δ o := by
  rw [Programme.item_values, Programme.item_values] at hv
  rw [Programme.item_labels, Programme.item_labels] at hl
  cases h₁ : X.labelledAt δ o with
  | none =>
    rw [h₁, Option.map_none] at hv
    exact (Option.map_eq_none_iff.mp hv.symm).symm
  | some l =>
    rw [h₁, Option.map_some] at hv hl
    obtain ⟨l', hl', hv'⟩ := Option.map_eq_some_iff.mp hv.symm
    rw [hl', Option.map_some, Option.some.injEq] at hl
    rw [hl']
    exact congrArg some (LabelledItem.ext hv'.symm hl)

/-- **Labels at required positions, residuals** (Paper I, Lemma 6.50): with the same values at
the instances, labels that differ only at required occurrences, and every required occurrence
linked, the residuals are equal. -/
theorem residual_eq_of_required [DecidableEq Symbol]
    (hv : ∀ i ∈ δ.instances, X.values i = X'.values i)
    (hlab : ∀ o, δ.item X.labels o ≠ δ.item X'.labels o → RequiredRelative X r A δ o)
    (hc : ∀ o, RequiredRelative X r A δ o → o ∈ δ.endpoints) :
    X.residual δ = X'.residual δ := by
  unfold Programme.residual Programme.residualWith
  rw [unifier_congr_instances hv]
  refine List.filterMap_congr (unlinked_congr_instances hv) fun o ho => ?_
  have hne : o ∉ δ.endpoints := (Interaction.mem_unlinked.1 ho).2
  have hl : δ.item X.labels o = δ.item X'.labels o := by
    by_contra hd
    exact hne (hc o (hlab o hd))
  rw [labelledAt_eq_of_items (item_congr_instances hv o) hl]

end Relative

/-! ## Labels under completeness -/

section Completeness

variable {ι : Type u}

/-- `X` with every literal required: Paper I's `X^cp` (Definition `def:completion`). -/
def requireAll (X : Programme ι Symbol) : Programme ι Symbol where
  clauses := X.clauses
  requirement _ := True
  closedUnderRenaming _ _ _ h := h
  representationInvariant _ _ _ := trivial

/-- Under completeness on all symbols, an occurrence is required exactly when its value is a
literal: by (W1), its label then is one. -/
theorem requiredRelative_requireAll_iff {X : Programme ι Symbol} {δ : Interaction ι}
    {o : Occurrence} :
    RequiredRelative (requireAll X) (requireAll X).requirement (fun _ => True) δ o ↔
      ∃ a, δ.literal X.values o = some a := by
  constructor
  · rintro ⟨a, ha, -, -⟩
    obtain ⟨σ, hσ⟩ := Programme.literal_values_of_labels (X := X) ha
    exact ⟨_, hσ⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, σ, ha, -⟩ := Programme.literal_labels_of_values (X := X) hb
    exact ⟨a, ha, trivial, trivial⟩

variable {X X' : Programme ι Symbol}

/-- **Labels under completeness, acceptance**: programmes with the same values accept the same
interactions under completeness on all symbols. -/
theorem accepted_requireAll_iff (hv : ∀ i, X.values i = X'.values i) (δ : Interaction ι) :
    (requireAll X).Accepted (fun _ => True) δ ↔ (requireAll X').Accepted (fun _ => True) δ := by
  rw [← acceptedRelative_requirement_iff, ← acceptedRelative_requirement_iff]
  exact acceptedRelative_iff_of_required (fun i _ => hv i) fun o => by
    rw [requiredRelative_requireAll_iff, requiredRelative_requireAll_iff,
      literal_congr_instances (fun i _ => hv i) o]

/-- **Labels under completeness, residuals**: for programmes with the same values whose labels
differ only where the value is a literal, an interaction accepted under completeness on all
symbols has equal residuals. -/
theorem residual_requireAll_eq [DecidableEq Symbol] (hv : ∀ i, X.values i = X'.values i)
    (hl : ∀ i (k : ℕ), (X.labels i)[k]? ≠ (X'.labels i)[k]? →
      ∃ a, (X.values i)[k]? = some (Item.literal a))
    {δ : Interaction ι} (h : (requireAll X).Accepted (fun _ => True) δ) :
    (requireAll X).residual δ = (requireAll X').residual δ := by
  have key : ∀ o, δ.item (requireAll X).labels o ≠ δ.item (requireAll X').labels o →
      ∃ a, δ.literal X.values o = some a := by
    intro o hd
    unfold Interaction.item at hd
    cases hn : δ.instances[o.inst]? with
    | none =>
      rw [hn] at hd
      exact absurd rfl hd
    | some i =>
      rw [hn, Option.bind_some, Option.bind_some] at hd
      obtain ⟨a, ha⟩ := hl i o.pos hd
      exact ⟨a, by simp [Interaction.literal, Interaction.item, hn, ha]⟩
  exact residual_eq_of_required (fun i _ => hv i)
    (fun o hd => requiredRelative_requireAll_iff.2 (key o hd))
    (acceptedRelative_requirement_iff.2 h).complete

/-- **Labels under completeness, graded**: for programmes with the same values whose labels
differ only where the value is a literal, the graded weighted executions under completeness on
all symbols agree, for all weights and degrees. -/
theorem gradedWeightedExecution_requireAll_eq [DecidableEq Symbol]
    (hv : ∀ i, X.values i = X'.values i)
    (hl : ∀ i (k : ℕ), (X.labels i)[k]? ≠ (X'.labels i)[k]? →
      ∃ a, (X.values i)[k]? = some (Item.literal a))
    (w : ι → ℝ≥0∞) (deg : ι → ℕ) (n : ℕ) (R : LabelledClause Symbol) :
    gradedWeightedExecution (requireAll X) w deg (fun _ => True) n R =
      gradedWeightedExecution (requireAll X') w deg (fun _ => True) n R :=
  gradedWeightedExecution_eq_of_accepted_of_variant (accepted_requireAll_iff hv)
    (fun _ h => by
      rw [residual_requireAll_eq hv hl h]
      exact LabelledClause.Variant.refl _) w deg n R

end Completeness

/-! ## Lemma A.13: a programme and its values beside another -/

section Union

variable {J κ : Type u} {U : Programme J Symbol} {W : Programme κ Symbol}

/-- `U^v + W` has the values of `U + W`. -/
theorem values_union_embed_values (i : J ⊕ κ) :
    ((Programme.embed U.values).union W).values i = (U.union W).values i := by
  rw [Programme.union_values, Programme.union_values, Programme.embed_values]

/-- When the values of `U` are literals, the labels of `U + W` and of `U^v + W` differ only where
the value is a literal. -/
theorem labels_union_embed_values_ne (hU : ∀ j, ∀ x ∈ U.values j, ∃ a, x = Item.literal a)
    (i : J ⊕ κ) (k : ℕ)
    (hne : ((U.union W).labels i)[k]? ≠ (((Programme.embed U.values).union W).labels i)[k]?) :
    ∃ a, ((U.union W).values i)[k]? = some (Item.literal a) := by
  rw [Programme.union_labels, Programme.union_labels, Programme.embed_labels] at hne
  rw [Programme.union_values]
  cases i with
  | inl j =>
    simp only [Sum.elim_inl] at hne ⊢
    cases hx : (U.values j)[k]? with
    | none =>
      exfalso
      apply hne
      rw [hx]
      simp only [Programme.labels, Programme.values, LabelledClause.labels,
        LabelledClause.values, List.getElem?_map, Option.map_eq_none_iff] at hx ⊢
      exact hx
    | some x =>
      obtain ⟨a, rfl⟩ := hU j x (List.mem_of_getElem? hx)
      exact ⟨a, rfl⟩
  | inr w => exact absurd rfl hne

/-- **Labels under completeness, acceptance** (Paper I, Lemma A.13): `(U + W)^cp` and
`(U^v + W)^cp` accept the same interactions on all symbols. -/
theorem accepted_union_embed_values_iff (δ : Interaction (J ⊕ κ)) :
    (requireAll (U.union W)).Accepted (fun _ => True) δ ↔
      (requireAll ((Programme.embed U.values).union W)).Accepted (fun _ => True) δ :=
  accepted_requireAll_iff (fun i => (values_union_embed_values i).symm) δ

/-- **Labels under completeness, residuals** (Paper I, Lemma A.13): when the values of `U` are
literals, an interaction accepted by `(U + W)^cp` on all symbols has the residual it has over
`(U^v + W)^cp`. -/
theorem residual_union_embed_values [DecidableEq Symbol]
    (hU : ∀ j, ∀ x ∈ U.values j, ∃ a, x = Item.literal a) {δ : Interaction (J ⊕ κ)}
    (h : (requireAll (U.union W)).Accepted (fun _ => True) δ) :
    (requireAll (U.union W)).residual δ =
      (requireAll ((Programme.embed U.values).union W)).residual δ :=
  residual_requireAll_eq (fun i => (values_union_embed_values i).symm)
    (labels_union_embed_values_ne hU) h

/-- **Labels under completeness, graded** (Paper I, Lemma A.13): when the values of `U` are
literals, `(U + W)^cp` and `(U^v + W)^cp` have the same graded weighted executions on all
symbols, for all weights and degrees. -/
theorem gradedWeightedExecution_union_embed_values [DecidableEq Symbol]
    (hU : ∀ j, ∀ x ∈ U.values j, ∃ a, x = Item.literal a) (w : J ⊕ κ → ℝ≥0∞)
    (deg : J ⊕ κ → ℕ) (n : ℕ) (R : LabelledClause Symbol) :
    gradedWeightedExecution (requireAll (U.union W)) w deg (fun _ => True) n R =
      gradedWeightedExecution (requireAll ((Programme.embed U.values).union W)) w deg
        (fun _ => True) n R :=
  gradedWeightedExecution_requireAll_eq (fun i => (values_union_embed_values i).symm)
    (labels_union_embed_values_ne hU) w deg n R

end Union

end Contraction
