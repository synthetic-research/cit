import Mathlib.Logic.Equiv.Basic
import TranscendentalSyntax.Execution.Labelled.Programmes

/-!
# Completeness is execution relative to every literal

Paper III at 964c2c6a, Definition 2.2 (LOG-002), item 2: an interaction of a programme is
*accepted on `R`* when it is on `R`, connected, solvable and *complete on `R`*: every
occurrence of a literal on `R` is linked. This is the core's completion `Completion.closed`
(`TranscendentalSyntax.Interaction.Accepted P (· ∈ R) .closed`).

The first paper executes its enriched objects, the core's *programmes*, relative to their
requirement instead (`TranscendentalSyntax.Programme`, `TranscendentalSyntax.Programme.Accepted`):
an occurrence must be linked when its label is *required*, that is, on the selected symbols and
in the requirement. This module shows that Paper III's execution is the case where every literal
is required, the completeness of Paper I (Definition `def:completion`).

* **Requiring every literal** (`RequiresAll X A`): every literal on `A` lies in the
  requirement of `X`. Then a literal is required exactly when it is on `A` (`required_iff`),
  completeness relative to the requirement is completeness on `A` of the values
  (`complete_iff`), and an interaction is accepted by `X` exactly when it is accepted by its
  values under closure (`accepted_iff`). The two executions have the same classes
  (`executionEquiv`).
* **The closed embedding** (`closedEmbed P`): each item of a plain programme labelled by itself,
  as in the core's embedding `TranscendentalSyntax.Programme.embed`, but with every literal in
  its requirement, Paper I's `P^cp`. Its values are the plain programme (`closedEmbed_values`),
  and its accepted interactions on `A` are those of the plain programme under closure
  (`accepted_closedEmbed_iff`).
* **Unions and hiding.** A core programme requires every literal as soon as one side of a union
  does (`requiresAll_union_left`, `requiresAll_union_right`), and hiding keeps the requirement
  (`requiresAll_hide`).

So a plain programme under completeness is a core programme that requires every literal; with
the requirement that its literals present (the core's `TranscendentalSyntax.Programme.embed`)
the same execution is structural maximality (`TranscendentalSyntax.Programme.accepted_embed`).
The two completions of the first paper are one execution at the two extremes of the
requirement.

Core declarations used: `TranscendentalSyntax.Programme.requirement`,
`TranscendentalSyntax.Programme.Required`, `TranscendentalSyntax.Programme.Complete`,
`TranscendentalSyntax.Programme.Accepted`, `ProgrammeExecution`,
`TranscendentalSyntax.Programme.literal_labels_of_values`,
`TranscendentalSyntax.Programme.literal_values_of_labels`,
`TranscendentalSyntax.Programme.requirement_union`,
`TranscendentalSyntax.Programme.requirement_hide`, `Execution`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax

universe u v

variable {Symbol : Type v} {ι : Type u}

/-! ## Core programmes that require every literal -/

/-- A core programme *requires every literal on `A`* when every literal whose symbol is in `A`
lies in its requirement. -/
def RequiresAll (X : TranscendentalSyntax.Programme ι Symbol) (A : Symbol → Prop) : Prop :=
  ∀ a : Literal Symbol, A a.symbol → X.requirement a

variable {X : TranscendentalSyntax.Programme ι Symbol} {A : Symbol → Prop}

/-- When every literal on `A` is required, a literal is required exactly when it is on `A`. -/
theorem required_iff (h : RequiresAll X A) {a : Literal Symbol} : X.Required A a ↔ A a.symbol :=
  ⟨fun hl => hl.1, fun ha => ⟨ha, h a ha⟩⟩

/-- When every literal on `A` is required, completeness relative to the requirement is
completeness on `A` of the values: every occurrence of a literal on `A` is linked. -/
theorem complete_iff (h : RequiresAll X A) {δ : Interaction ι} :
    X.Complete A δ ↔ δ.Complete X.values A .closed := by
  constructor
  · intro hc o a ha hA
    obtain ⟨b, σ, hb, rfl⟩ := TranscendentalSyntax.Programme.literal_labels_of_values ha
    exact hc o b hb ((required_iff h).2 hA)
  · intro hc o b hb hl
    obtain ⟨σ, hσ⟩ := TranscendentalSyntax.Programme.literal_values_of_labels hb
    exact hc o (b.subst σ) hσ ((required_iff (a := b) h).1 hl)

/-- **Paper III's acceptance is a core programme's acceptance when every literal is required.**
When every literal on `A` is required, an interaction is accepted by the core programme exactly
when it is accepted by its values under closure. -/
theorem accepted_iff (h : RequiresAll X A) {δ : Interaction ι} :
    X.Accepted A δ ↔ δ.Accepted X.values A .closed :=
  ⟨fun hδ => ⟨hδ.admissible, hδ.solvable, (complete_iff h).1 hδ.complete⟩,
    fun hδ => ⟨hδ.admissible, hδ.solvable, (complete_iff h).2 hδ.complete⟩⟩

/-- **The classes are the same.** When every literal on `A` is required, the execution of the
core programme and the execution of its values under closure have the same classes. -/
def executionEquiv (h : RequiresAll X A) :
    ProgrammeExecution X A ≃ Execution X.values A .closed :=
  Quotient.congr (Equiv.subtypeEquivRight fun _ => accepted_iff h) fun _ _ => Iff.rfl

theorem executionEquiv_mk (h : RequiresAll X A) {δ : Interaction ι} (hδ : X.Accepted A δ) :
    executionEquiv h (ProgrammeExecution.mk X A δ hδ) =
      Execution.mk X.values A .closed δ ((accepted_iff h).1 hδ) :=
  rfl

theorem executionEquiv_symm_mk (h : RequiresAll X A) {δ : Interaction ι}
    (hδ : δ.Accepted X.values A .closed) :
    (executionEquiv h).symm (Execution.mk X.values A .closed δ hδ) =
      ProgrammeExecution.mk X A δ ((accepted_iff h).2 hδ) :=
  rfl

/-! ## Unions and hiding -/

/-- A union requires every literal on `A` when its left side does. -/
theorem requiresAll_union_left {κ : Type u} {Y : TranscendentalSyntax.Programme κ Symbol}
    (h : RequiresAll X A) : RequiresAll (X.union Y) A :=
  fun a ha => TranscendentalSyntax.Programme.requirement_union.2 (Or.inl (h a ha))

/-- A union requires every literal on `A` when its right side does. -/
theorem requiresAll_union_right {κ : Type u} {W : TranscendentalSyntax.Programme κ Symbol}
    (h : RequiresAll X A) : RequiresAll (W.union X) A :=
  fun a ha => TranscendentalSyntax.Programme.requirement_union.2 (Or.inr (h a ha))

/-- Hiding keeps the requirement, so it keeps requiring every literal, on any symbols. -/
theorem requiresAll_hide [DecidableEq Symbol] {B : Symbol → Prop} (h : RequiresAll X A) :
    RequiresAll (X.hide B) A :=
  fun a ha => TranscendentalSyntax.Programme.requirement_hide.2 (h a ha)

theorem RequiresAll.mono {A' : Symbol → Prop} (h : RequiresAll X A) (hA : ∀ s, A' s → A s) :
    RequiresAll X A' :=
  fun a ha => h a (hA _ ha)

/-! ## The closed embedding of a programme -/

/-- The *closed embedding* of a plain programme: each item labelled by itself, as in the core's
embedding `TranscendentalSyntax.Programme.embed`, and every literal in its requirement (Paper I's
`P^cp`, Definition `def:completion`). -/
def closedEmbed (P : ι → Clause Symbol) : TranscendentalSyntax.Programme ι Symbol where
  clauses i := (P i).map LabelledItem.self
  requirement _ := True
  closedUnderRenaming _ _ _ h := h
  representationInvariant _ _ _ := trivial

theorem closedEmbed_values (P : ι → Clause Symbol) : (closedEmbed P).values = P := by
  funext i
  simp [TranscendentalSyntax.Programme.values, closedEmbed, LabelledClause.values,
    Function.comp_def]

theorem closedEmbed_labels (P : ι → Clause Symbol) : (closedEmbed P).labels = P := by
  funext i
  simp [TranscendentalSyntax.Programme.labels, closedEmbed, LabelledClause.labels,
    Function.comp_def]

/-- The closed embedding requires every literal, on any symbols. -/
theorem requiresAll_closedEmbed (P : ι → Clause Symbol) (A : Symbol → Prop) :
    RequiresAll (closedEmbed P) A :=
  fun _ _ => trivial

/-- **Paper III's interactions are those of the closed embedding.** An interaction is accepted
by the closed embedding of `P` on `A` exactly when it is accepted by `P` on `A` under
closure (Paper III at 964c2c6a, Definition 2.2 (LOG-002), item 2). -/
theorem accepted_closedEmbed_iff {P : ι → Clause Symbol} {δ : Interaction ι} :
    (closedEmbed P).Accepted A δ ↔ δ.Accepted P A .closed := by
  rw [accepted_iff (requiresAll_closedEmbed P A), closedEmbed_values]

end Contraction.AtOne
