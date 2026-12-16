import TranscendentalSyntax.Examples.Staging.DropOut
import TranscendentalSyntax.Interactions.Transfer

/-!
# What structural maximality forces, for the audit's own witnesses

Some witnesses of the audit are computed in `Audit/TwoColours`,
`Audit/DropOutUncoloured` and `Audit/DropOutCycles`, not in `Examples/`. This module
proves the facts about structural maximality, ES2022's saturation, that those computations share.

* **A required literal is linked** (`Interaction.Accepted.exists_opposite`): in an accepted
  interaction under structural maximality, a selected literal with a partner in the programme is
  linked, so some instance has a literal of the other sign on the same symbol. So a clause whose
  literal can only be linked to a stuck clause lies in no accepted interaction.
* **No unlinked occurrence** (`Interaction.resolvent_eq_nil_of_required`): when every item of every
  instance is a literal that the completion requires, a complete interaction has the empty
  resolvent.
* **Completeness from the unlinked literals** (`Interaction.complete_maximal_of_unlinked`): an
  interaction is complete under structural maximality when none of its unlinked literals has a
  partner in the programme.
* **No accepted interaction** (`Interaction.not_accepted_of_forall_not_mem`,
  `Interaction.not_accepted_of_empty`): an accepted interaction has an instance, so there is none
  when no clause can be one, in particular when the programme has no clause.
* **Arguments of the examples** (`Examples.arg_subst_of_nil`): a literal whose argument is `nil`
  keeps it under every substitution.
* **The stuck clause** (`Examples.DropOut.not_mem_of_eq_K`): `K = [−c, +c, +c, +e]` is in no
  accepted interaction of a programme where it is the only clause with a literal of symbol `c`
  (the paper's Lemma 3.3, `lem:stuck`, item F35, proved as
  `Interaction.stuckClause_not_mem_instances_maximal`).
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

variable {ι : Type u} {Symbol : Type v} {P : ι → Clause Symbol} {A : Symbol → Prop}
  {δ : Interaction ι}

/-- **A required literal is linked to a complementary one.** In an accepted interaction under
structural maximality, a literal of an instance whose symbol is selected and which has a partner in
the programme is linked, so some instance has a literal of the other sign on the same symbol. -/
theorem Accepted.exists_opposite (h : δ.Accepted P A .maximal) {i : ι} (hi : i ∈ δ.instances)
    {a : Literal Symbol} (ha : a ∈ (P i).filterMap Item.literal?) (hA : A a.symbol)
    (hp : HasPartner P a) :
    ∃ j ∈ δ.instances, ∃ b ∈ (P j).filterMap Item.literal?,
      b.sign ≠ a.sign ∧ b.symbol = a.symbol := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hi
  obtain ⟨x, hx, hxa⟩ := List.mem_filterMap.1 ha
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
  have hxl : x = .literal a := by
    cases x with
    | term t => cases hxa
    | literal a' =>
      cases hxa
      rfl
  subst hxl
  have ho : δ.literal P ⟨m, k⟩ = some a := literal_eq_some.2 (item_eq_some.2 ⟨i, hm, hk⟩)
  obtain ⟨l, hl, hol⟩ := mem_endpoints.1 (h.complete ⟨m, k⟩ a ho ⟨hA, hp⟩)
  obtain ⟨a', b', ha', hb', -, hab⟩ := h.admissible.complementary l hl
  rcases hol with hol | hol
  · rw [← hol, ho, Option.some.injEq] at ha'
    subst ha'
    obtain ⟨j, hj, hk'⟩ := item_eq_some.1 (literal_eq_some.1 hb')
    exact ⟨j, List.mem_of_getElem? hj, b',
      List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hk', rfl⟩, hab.1.symm, hab.2.1.symm⟩
  · rw [← hol, ho, Option.some.injEq] at hb'
    subst hb'
    obtain ⟨j, hj, hk'⟩ := item_eq_some.1 (literal_eq_some.1 ha')
    exact ⟨j, List.mem_of_getElem? hj, a',
      List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hk', rfl⟩, hab.1, hab.2.1⟩

/-- **No unlinked occurrence.** When every item of every instance is a literal that the completion
requires, a complete interaction leaves no occurrence unlinked, and its resolvent is empty. -/
theorem resolvent_eq_nil_of_required [DecidableEq Symbol] {c : Completion}
    (h : δ.Complete P A c)
    (hreq : ∀ i ∈ δ.instances, ∀ x ∈ P i, ∃ a, x = .literal a ∧ c.Requires P A a) :
    δ.resolvent P = [] := by
  have hu : δ.unlinked P = [] := List.eq_nil_iff_forall_not_mem.2 fun o ho => by
    obtain ⟨⟨x, hx⟩, hn⟩ := mem_unlinked_iff.1 ho
    obtain ⟨i, hi, hk⟩ := item_eq_some.1 hx
    obtain ⟨a, rfl, hr⟩ := hreq i (List.mem_of_getElem? hi) x (List.mem_of_getElem? hk)
    exact hn (h o a (literal_eq_some.2 hx) hr)
  unfold resolvent resolventWith
  rw [hu]
  rfl

/-- **Completeness from the unlinked literals.** An interaction is complete under structural
maximality when none of its unlinked literals has a partner in the programme. -/
theorem complete_maximal_of_unlinked
    (h : ∀ o ∈ δ.unlinked P, ∀ a, δ.literal P o = some a → ¬ HasPartner P a) :
    δ.Complete P A .maximal := by
  intro o a ha hreq
  refine Classical.byContradiction fun hn => h o ?_ a ha hreq.2
  exact mem_unlinked.2 ⟨mem_occurrences_of_item_eq_some (literal_eq_some.1 ha), hn⟩

/-- **No accepted interaction when no clause can be an instance**: an accepted interaction has an
instance. -/
theorem not_accepted_of_forall_not_mem {c : Completion}
    (hn : δ.Accepted P A c → ∀ i, i ∉ δ.instances) : ¬ δ.Accepted P A c := fun h => by
  cases hδ : δ.instances with
  | nil => exact h.admissible.nonempty hδ
  | cons i _ => exact hn h i (by simp [hδ])

/-- **A programme with no clause has no accepted interaction.** -/
theorem not_accepted_of_empty {c : Completion} (hι : ι → False) : ¬ δ.Accepted P A c :=
  not_accepted_of_forall_not_mem fun _ i => (hι i).elim

end Interaction

namespace Examples

/-- A literal whose argument is `nil` keeps it under every substitution: the condition of
`Interaction.Admissible.solvable_of_ground` for programmes whose literals all have the argument
`nil`, which `decide` checks clause by clause. -/
theorem arg_subst_of_nil {ι : Type u} {P : ι → Clause Sym}
    (h : ∀ i, ∀ x ∈ (P i).filterMap Item.literal?, x.arg = .symbol .nil) (i : ι) (k : Nat)
    (x : Literal Sym) (hk : (P i)[k]? = some (.literal x)) (ρ : Nat → Term Sym) :
    x.arg.subst ρ = x.arg := by
  rw [h i x (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hk, rfl⟩)]
  rfl

namespace DropOut

/-- **`K` is the only clause with a literal of symbol `c`** in a programme whose other clauses have
none. -/
theorem only_k_of {ι : Type u} {P : ι → Clause Sym}
    (hP : ∀ i, P i = K ∨ ∀ b ∈ (P i).filterMap Item.literal?, b.symbol ≠ .c) (i : ι) (k : Nat)
    (b : Literal Sym) (hk : (P i)[k]? = some (.literal b)) (hb : b.symbol = .c) :
    P i = Interaction.stuckClause Sym.c Sym.e (.symbol .nil) (.symbol .nil) := by
  rcases hP i with h | h
  · rw [h]
    rfl
  · exact absurd hb (h b (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hk, rfl⟩))

/-- **`K` is stuck** (the paper's Lemma 3.3): it is in no accepted interaction of a programme where
it is the only clause with a literal of symbol `c`. -/
theorem not_mem_of_eq_K {ι : Type u} {P : ι → Clause Sym}
    (hP : ∀ i, P i = K ∨ ∀ b ∈ (P i).filterMap Item.literal?, b.symbol ≠ .c)
    {δ : Interaction ι} (h : δ.Accepted P all .maximal) {i : ι} (hi : P i = K) :
    i ∉ δ.instances := fun hm =>
  Interaction.stuckClause_not_mem_instances_maximal (by decide) trivial (only_k_of hP) h.admissible
    h.complete i hm hi

end DropOut

end Examples

end TranscendentalSyntax
