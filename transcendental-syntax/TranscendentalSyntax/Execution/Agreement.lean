import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Execution.Execution
import TranscendentalSyntax.Interactions.Interaction
import TranscendentalSyntax.Interactions.Isomorphism
import TranscendentalSyntax.Interactions.Literals

/-!
# Closure and structural maximality agree when every literal has a partner

Closure requires an interaction on the symbols `A` to link every literal whose symbol
is in `A`. Structural maximality requires it to link only those that are also
complementary to a literal of the programme. The two requirements differ only on
literals with no complementary literal in the programme. So when every literal of
the programme whose symbol is in `A` has one:

* on each literal of the programme the two completions require the same
  (`EveryLiteralHasPartner.requires_iff`);
* they accept the same interactions (`EveryLiteralHasPartner.complete_iff`,
  `EveryLiteralHasPartner.accepted_iff`);
* their executions correspond by mutually inverse maps that preserve the resolvent of
  each class (`EveryLiteralHasPartner.toMaximal`, `EveryLiteralHasPartner.toClosed`,
  `EveryLiteralHasPartner.resolvent_toMaximal`,
  `EveryLiteralHasPartner.resolvent_toClosed`), and the observations of the tests,
  finitely many classes and exactly one class, agree
  (`EveryLiteralHasPartner.finiteClasses_iff`, `EveryLiteralHasPartner.oneClass_iff`).

Without the hypothesis, closure still implies structural maximality
(`Interaction.complete_maximal_of_closed`, `Interaction.accepted_maximal_of_closed`).

The maps between executions are instances of a general one: two completions that
accept the same interactions have executions related by `Execution.changeCompletion`,
which keeps each class's representative and so its resolvent.

Sources. Closure is Maestracci's saturation (thesis, Definition 431); structural
maximality is ES2022's saturation (Definition 2.19; the paper's Fact 2.10). The
agreement is item 6 of §4.2 of `docs/reconstruction.md`, proved here in general; on
ES2022's vehicles and tests for multiplicative linear logic (Definition 4.27) its
hypothesis is proved in `TranscendentalSyntax.Sources.MLL`.
-/

namespace TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-- Every literal of the programme `P` whose symbol is in `A` is complementary to a
literal of `P`. -/
def EveryLiteralHasPartner (P : ι → Clause Symbol) (A : Symbol → Prop) : Prop :=
  ∀ (i : ι) (k : Nat) (a : Literal Symbol), (P i)[k]? = some (Item.literal a) →
    A a.symbol → HasPartner P a

namespace Interaction

/-- The literal at an occurrence of an interaction is a literal of the programme. -/
private theorem exists_of_literal_eq_some {P : ι → Clause Symbol} {δ : Interaction ι}
    {o : Occurrence} {a : Literal Symbol} (h : δ.literal P o = some a) :
    ∃ i, δ.instances[o.inst]? = some i ∧ (P i)[o.pos]? = some (Item.literal a) := by
  unfold literal item at h
  cases hi : δ.instances[o.inst]? with
  | none => simp [hi] at h
  | some i =>
    rw [hi, Option.bind_some] at h
    refine ⟨i, rfl, ?_⟩
    cases hk : (P i)[o.pos]? with
    | none => simp [hk] at h
    | some x =>
      rw [hk, Option.bind_some] at h
      cases x with
      | term _ => simp at h
      | literal b => simp only [Item.literal?_literal, Option.some.injEq] at h; rw [h]

/-- Closure requires more than structural maximality: an interaction complete under
closure is complete under structural maximality. -/
theorem complete_maximal_of_closed {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Complete P A .closed) : δ.Complete P A .maximal :=
  fun o a ho hr => h o a ho hr.1

/-- An interaction accepted under closure is accepted under structural maximality. -/
theorem accepted_maximal_of_closed {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Accepted P A .closed) : δ.Accepted P A .maximal :=
  ⟨h.admissible, h.solvable, complete_maximal_of_closed h.complete⟩

end Interaction

/-! ## A change of completion that keeps the accepted interactions -/

/-- The interactions with a property, identified up to isomorphism. -/
private def isoSetoid (Q : Interaction ι → Prop) : Setoid {δ : Interaction ι // Q δ} where
  r δ δ' := Interaction.Isomorphic δ.1 δ'.1
  iseqv := ⟨fun δ => Interaction.Isomorphic.refl δ.1, Interaction.Isomorphic.symm,
    Interaction.Isomorphic.trans⟩

/-- A class of interactions with one property is a class of interactions with a weaker
one. -/
private def widen {Q Q' : Interaction ι → Prop} (h : ∀ δ, Q δ → Q' δ) :
    Quotient (isoSetoid Q) → Quotient (isoSetoid Q') :=
  Quotient.lift (fun δ => Quotient.mk (isoSetoid Q') ⟨δ.1, h δ.1 δ.2⟩)
    (fun _ _ e => Quotient.sound e)

/-- When the two properties are equivalent, widening keeps the representative that a
choice of representatives fixes. -/
private theorem choose_widen {Q Q' : Interaction ι → Prop} (h : ∀ δ, Q δ ↔ Q' δ)
    (κ : Quotient (isoSetoid Q)) :
    (Classical.choose (Quotient.exists_rep (widen (fun δ => (h δ).1) κ))).1 =
      (Classical.choose (Quotient.exists_rep κ)).1 := by
  obtain rfl : Q = Q' := funext fun δ => propext (h δ)
  have hκ : widen (fun δ => (h δ).1) κ = κ := by
    induction κ using Quotient.ind
    rfl
  rw [hκ]

private theorem widen_widen {Q Q' : Interaction ι → Prop} (h : ∀ δ, Q δ → Q' δ)
    (h' : ∀ δ, Q' δ → Q δ) (κ : Quotient (isoSetoid Q)) : widen h' (widen h κ) = κ := by
  induction κ using Quotient.ind
  rfl

namespace Execution

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {c c' : Completion}

/-- When two completions accept the same interactions, a class of the execution under
the first is a class under the second: the class of the same interactions. -/
def changeCompletion (h : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A c') :
    Execution P A c → Execution P A c' :=
  widen (Q := fun δ => δ.Accepted P A c) (Q' := fun δ => δ.Accepted P A c') fun δ => (h δ).1

/-- The class of an accepted interaction goes to the class of the same interaction. -/
theorem changeCompletion_mk (h : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A c')
    (δ : Interaction ι) (hδ : δ.Accepted P A c) :
    changeCompletion h (mk P A c δ hδ) = mk P A c' δ ((h δ).1 hδ) :=
  rfl

/-- Changing the completion and changing it back gives the class one started from. -/
theorem changeCompletion_changeCompletion
    (h : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A c')
    (h' : ∀ δ : Interaction ι, δ.Accepted P A c' ↔ δ.Accepted P A c) (κ : Execution P A c) :
    changeCompletion h' (changeCompletion h κ) = κ :=
  widen_widen (Q := fun δ => δ.Accepted P A c) (Q' := fun δ => δ.Accepted P A c')
    (fun δ => (h δ).1) (fun δ => (h' δ).1) κ

/-- Changing the completion keeps the representative the execution fixes for a class. -/
theorem rep_changeCompletion (h : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A c')
    (κ : Execution P A c) : rep P A c' (changeCompletion h κ) = rep P A c κ :=
  choose_widen (Q := fun δ => δ.Accepted P A c) (Q' := fun δ => δ.Accepted P A c') h κ

/-- Changing the completion keeps the resolvent of each class. -/
theorem resolvent_changeCompletion [DecidableEq Symbol]
    (h : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A c') (κ : Execution P A c) :
    resolvent P A c' (changeCompletion h κ) = resolvent P A c κ := by
  unfold resolvent
  rw [rep_changeCompletion h κ]

/-- Two completions that accept the same interactions have finitely many classes
together. -/
theorem finiteClasses_iff_of_accepted_iff
    (h : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A c') :
    FiniteClasses P A c ↔ FiniteClasses P A c' :=
  ⟨fun ⟨L, hL⟩ => ⟨L, fun δ hδ => hL δ ((h δ).2 hδ)⟩,
    fun ⟨L, hL⟩ => ⟨L, fun δ hδ => hL δ ((h δ).1 hδ)⟩⟩

/-- Two completions that accept the same interactions have exactly one class together. -/
theorem oneClass_iff_of_accepted_iff
    (h : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A c') :
    OneClass P A c ↔ OneClass P A c' :=
  ⟨fun ⟨δ, hδ, hu⟩ => ⟨δ, (h δ).1 hδ, fun δ' hδ' => hu δ' ((h δ').2 hδ')⟩,
    fun ⟨δ, hδ, hu⟩ => ⟨δ, (h δ).2 hδ, fun δ' hδ' => hu δ' ((h δ').1 hδ')⟩⟩

end Execution

/-! ## Closure and structural maximality -/

namespace EveryLiteralHasPartner

variable {P : ι → Clause Symbol} {A : Symbol → Prop}

/-- On a literal of the programme, closure and structural maximality require the same. -/
theorem requires_iff (h : EveryLiteralHasPartner P A) {i : ι} {k : Nat}
    {a : Literal Symbol} (ha : (P i)[k]? = some (Item.literal a)) :
    Completion.closed.Requires P A a ↔ Completion.maximal.Requires P A a :=
  ⟨fun hA => ⟨hA, h i k a ha hA⟩, fun hm => hm.1⟩

/-- An interaction is complete under closure exactly when it is complete under
structural maximality. -/
theorem complete_iff (h : EveryLiteralHasPartner P A) (δ : Interaction ι) :
    δ.Complete P A .closed ↔ δ.Complete P A .maximal := by
  refine ⟨Interaction.complete_maximal_of_closed, fun hm o a ho hr => ?_⟩
  obtain ⟨_, _, hk⟩ := Interaction.exists_of_literal_eq_some ho
  exact hm o a ho ((h.requires_iff hk).1 hr)

/-- Closure and structural maximality accept the same interactions. -/
theorem accepted_iff (h : EveryLiteralHasPartner P A) (δ : Interaction ι) :
    δ.Accepted P A .closed ↔ δ.Accepted P A .maximal :=
  ⟨Interaction.accepted_maximal_of_closed,
    fun hm => ⟨hm.admissible, hm.solvable, (h.complete_iff δ).2 hm.complete⟩⟩

/-- A class of the execution under closure, as a class under structural maximality. -/
def toMaximal (h : EveryLiteralHasPartner P A) :
    Execution P A .closed → Execution P A .maximal :=
  Execution.changeCompletion h.accepted_iff

/-- A class of the execution under structural maximality, as a class under closure. -/
def toClosed (h : EveryLiteralHasPartner P A) :
    Execution P A .maximal → Execution P A .closed :=
  Execution.changeCompletion fun δ => (h.accepted_iff δ).symm

theorem toClosed_toMaximal (h : EveryLiteralHasPartner P A) (κ : Execution P A .closed) :
    h.toClosed (h.toMaximal κ) = κ :=
  Execution.changeCompletion_changeCompletion _ _ κ

theorem toMaximal_toClosed (h : EveryLiteralHasPartner P A) (κ : Execution P A .maximal) :
    h.toMaximal (h.toClosed κ) = κ :=
  Execution.changeCompletion_changeCompletion _ _ κ

theorem resolvent_toMaximal [DecidableEq Symbol] (h : EveryLiteralHasPartner P A)
    (κ : Execution P A .closed) :
    Execution.resolvent P A .maximal (h.toMaximal κ) = Execution.resolvent P A .closed κ :=
  Execution.resolvent_changeCompletion _ κ

theorem resolvent_toClosed [DecidableEq Symbol] (h : EveryLiteralHasPartner P A)
    (κ : Execution P A .maximal) :
    Execution.resolvent P A .closed (h.toClosed κ) = Execution.resolvent P A .maximal κ :=
  Execution.resolvent_changeCompletion _ κ

/-- Closure gives finitely many classes exactly when structural maximality does. -/
theorem finiteClasses_iff (h : EveryLiteralHasPartner P A) :
    Execution.FiniteClasses P A .closed ↔ Execution.FiniteClasses P A .maximal :=
  Execution.finiteClasses_iff_of_accepted_iff h.accepted_iff

/-- Closure gives exactly one class exactly when structural maximality does. -/
theorem oneClass_iff (h : EveryLiteralHasPartner P A) :
    Execution.OneClass P A .closed ↔ Execution.OneClass P A .maximal :=
  Execution.oneClass_iff_of_accepted_iff h.accepted_iff

/-- For a programme written as a list, indexed by the positions of the list: it is
enough that each literal of a clause of the list, with its symbol in `A`, is
complementary to a literal of a clause of the list. -/
theorem of_list {L : List (Clause Symbol)} {A : Symbol → Prop}
    (h : ∀ C ∈ L, ∀ a, Item.literal a ∈ C → A a.symbol →
      ∃ C' ∈ L, ∃ b, Item.literal b ∈ C' ∧ a.Complementary b) :
    EveryLiteralHasPartner (fun i : Fin L.length => L[i]) A := by
  intro i k a ha hA
  obtain ⟨C', hC', b, hb, hab⟩ :=
    h L[i] (List.getElem_mem i.2) a (List.mem_of_getElem? ha) hA
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hC'
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hb
  exact ⟨⟨j, hj⟩, m, b, hm, hab⟩

end EveryLiteralHasPartner

end TranscendentalSyntax
