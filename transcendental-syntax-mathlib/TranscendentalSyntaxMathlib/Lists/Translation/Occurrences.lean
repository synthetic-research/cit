import TranscendentalSyntaxMathlib.Lists.Families.MatchingOn
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Automorphisms
import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Interactions.Transfer

/-!
# The first paper's interactions as matchings of their occurrences

The contraction paper at a38b294d, the paragraph after Definition 6.2: the connected, solvable
interactions of a family are the interactions of the first paper at f4bcd4dd that are admissible on
`A` and solvable (its Definitions 2.6 and 2.7); the closed ones are those complete for closure (its
Definition 2.8), and the residual is the resolvent. "A link of a solvable interaction joins
complementary literals, since a unifier of its equation gives a common instance."

This module compares, for one interaction `δ` of the core library
(`TranscendentalSyntax.Interaction`), the core's definitions with the package's matchings
(Definition 2.6 of the contraction paper), on the family of the items at the occurrences of `δ`.

* **Links that match literals** (`LinksMatch`): each link joins a positive and a negative literal
  of one symbol in `A`, and the links are disjoint. Admissible interactions satisfy it
  (`linksMatch_of_admissible`); and an interaction whose links match literals is admissible as soon
  as it has an instance, is connected and is solvable (`admissible_of_linksMatch`): a link of a
  solvable interaction joins complementary literals (`complementary_of_solvable`), which is the
  sentence of the paragraph quoted above.
* **The family of the occurrences.** The item at an occurrence, renamed by its instance as in the
  resolvent (`occurrenceItem`), on the finite set of occurrences (`occurrenceSet`), with the links
  each written with its positive end first (`orientedLinks`). When the links match literals on `A`,
  these pairs are a matching on `A` of the family (`LinksMatch.isMatching`), between occurrences
  (`pairsIn_orientedLinks`), whose positions are the linked occurrences
  (`LinksMatch.mem_support_iff`), and:
  - its equations have the solutions of the core's (`LinksMatch.solves_iff`), so it is solvable
    exactly when the interaction is (`LinksMatch.solvable_iff`), with the same principal unifiers
    (`LinksMatch.principal_iff`);
  - it is closed on `A` exactly when the interaction is complete for closure
    (`LinksMatch.isClosedOn_iff`);
  - when the interaction is solvable, the contraction of the family along it is the configuration
    of the resolvent (`LinksMatch.residualOn_eq`): the positions outside the pairs are the unlinked
    occurrences, in the order of the resolvent.

Core declarations related: `Interaction.Admissible`, `Interaction.Solvable`,
`Interaction.equations`, `Interaction.resolvent`, `Interaction.unlinked`, `Interaction.Complete`
and `Completion.closed`.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification Configuration

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Links that match literals -/

/-- The links of an interaction *match literals on `A`*: each link joins a positive and a negative
literal of one symbol in `A` (in either order), no occurrence is in two links and no link joins an
occurrence to itself. Admissibility asks this, with arguments that have a common instance, at least
one instance and connectedness (the first paper's Definition 2.6). -/
structure LinksMatch (P : ι → Clause Symbol) (A : Symbol → Prop)
    (δ : TranscendentalSyntax.Interaction ι) : Prop where
  literals : ∀ l ∈ δ.links, ∃ a b, δ.literal P l.1 = some a ∧ δ.literal P l.2 = some b ∧
    A a.symbol ∧ a.sign ≠ b.sign ∧ a.symbol = b.symbol
  disjoint : δ.endpoints.Nodup

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : TranscendentalSyntax.Interaction ι}

theorem linksMatch_of_admissible (h : δ.Admissible P A) : LinksMatch P A δ where
  literals l hl := by
    obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary l hl
    exact ⟨a, b, ha, hb, hA, hab.1, hab.2.1⟩
  disjoint := h.disjoint

/-- **A link of a solvable interaction joins complementary literals**, since a unifier of its
equation gives a common instance (the paragraph after Definition 6.2). -/
theorem complementary_of_solvable (hs : δ.Solvable P) {l : Link} (hl : l ∈ δ.links)
    {a b : Literal Symbol} (ha : δ.literal P l.1 = some a) (hb : δ.literal P l.2 = some b)
    (hsign : a.sign ≠ b.sign) (hsym : a.symbol = b.symbol) : a.Complementary b := by
  obtain ⟨ρ, hρ⟩ := hs
  have h := hρ _ (TranscendentalSyntax.Interaction.mem_equations_of_mem_links hl
    (s := a.arg.rename (slot l.1.inst)) (t := b.arg.rename (slot l.2.inst))
    (by simp [TranscendentalSyntax.Interaction.argument, ha])
    (by simp [TranscendentalSyntax.Interaction.argument, hb]))
  refine ⟨hsign, hsym, fun x => ρ (slot l.1.inst x), fun x => ρ (slot l.2.inst x), ?_⟩
  simpa only [Term.subst_rename] using h

/-- An interaction whose links match literals on `A`, with an instance, connected and solvable, is
admissible on `A`. -/
theorem admissible_of_linksMatch (h : LinksMatch P A δ) (hs : δ.Solvable P)
    (hne : δ.instances ≠ []) (hc : ∀ n < δ.instances.length, δ.Reaches 0 n) :
    δ.Admissible P A where
  nonempty := hne
  complementary l hl := by
    obtain ⟨a, b, ha, hb, hA, hsign, hsym⟩ := h.literals l hl
    exact ⟨a, b, ha, hb, hA, complementary_of_solvable hs hl ha hb hsign hsym⟩
  disjoint := h.disjoint
  connected := hc

namespace LinksMatch

/-- The links join instances. -/
theorem linksAtInstances (h : LinksMatch P A δ) : LinksAtInstances δ := fun l hl => by
  obtain ⟨a, b, ha, hb, -⟩ := h.literals l hl
  exact ⟨TranscendentalSyntax.Interaction.inst_lt_of_literal_eq_some ha,
    TranscendentalSyntax.Interaction.inst_lt_of_literal_eq_some hb⟩

/-- Two linked occurrences hold literals of opposite signs and one symbol in `A`. -/
theorem literals_of_linked (h : LinksMatch P A δ) {o o' : Occurrence} (hl : δ.Linked o o') :
    ∃ a b, δ.literal P o = some a ∧ δ.literal P o' = some b ∧ A a.symbol ∧ a.sign ≠ b.sign ∧
      a.symbol = b.symbol := by
  rcases hl with hl | hl
  · exact h.literals _ hl
  · obtain ⟨a, b, ha, hb, hA, hs, hf⟩ := h.literals _ hl
    exact ⟨b, a, hb, ha, hf ▸ hA, fun e => hs e.symm, hf.symm⟩

/-- An occurrence is linked to at most one occurrence. -/
theorem linked_unique (h : LinksMatch P A δ) {o x y : Occurrence} (hx : δ.Linked o x)
    (hy : δ.Linked o y) : x = y := by
  have hnd := h.disjoint
  have key : ∀ {z : Occurrence}, δ.Linked o z →
      ∃ l ∈ δ.links, (l.1 = o ∧ l.2 = z) ∨ (l.1 = z ∧ l.2 = o) := by
    rintro z (hz | hz)
    · exact ⟨_, hz, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, hz, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨l, hl, hlx⟩ := key hx
  obtain ⟨l', hl', hly⟩ := key hy
  have hne : l.1 ≠ l.2 := (TranscendentalSyntax.Interaction.endpoints_nodup_iff.1 hnd).1 l hl
  have hll : l = l' := TranscendentalSyntax.Interaction.link_eq_of_mem hnd hl hl'
    (o := o) (by rcases hlx with ⟨h₁, -⟩ | ⟨-, h₂⟩ <;> simp_all)
    (by rcases hly with ⟨h₁, -⟩ | ⟨-, h₂⟩ <;> simp_all)
  subst hll
  rcases hlx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hly with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
  · exact h₂.symm.trans h₂'
  · exact absurd (h₁.trans h₂'.symm) hne
  · exact absurd (h₁'.trans h₂.symm) hne
  · exact h₁.symm.trans h₁'

end LinksMatch

/-! ## The family of the occurrences -/

variable (P δ) in
/-- The item at an occurrence, renamed by its instance as in the resolvent; a placeholder term at a
number that names no occurrence. -/
def occurrenceItem (o : Occurrence) : Item Symbol :=
  ((δ.item P o).getD (.term (.var 0))).rename (slot o.inst)

variable (P δ) in
/-- The occurrences of an interaction, as a finite set. -/
def occurrenceSet : Finset Occurrence := (δ.occurrences P).toFinset

variable (P δ) in
/-- The literal at an occurrence is positive. -/
def PositiveAt (o : Occurrence) : Prop := (δ.literal P o).map Literal.sign = some .pos

instance instDecidablePositiveAt : DecidablePred (PositiveAt P δ) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

instance instDecidableLinked (o o' : Occurrence) : Decidable (δ.Linked o o') :=
  inferInstanceAs (Decidable (_ ∨ _))

variable (P δ) in
/-- The links of an interaction, each written with its positive end first: the pairs `(o, o')` of
linked occurrences with a positive literal at `o`. -/
def orientedLinks : Finset (Occurrence × Occurrence) :=
  (occurrenceSet P δ ×ˢ occurrenceSet P δ).filter fun Q => δ.Linked Q.1 Q.2 ∧ PositiveAt P δ Q.1

theorem mem_occurrenceSet {o : Occurrence} :
    o ∈ occurrenceSet P δ ↔ ∃ x, δ.item P o = some x := by
  rw [occurrenceSet, List.mem_toFinset, TranscendentalSyntax.Interaction.mem_occurrences_iff]

theorem mem_occurrenceSet_of_literal {o : Occurrence} {a : Literal Symbol}
    (h : δ.literal P o = some a) : o ∈ occurrenceSet P δ :=
  mem_occurrenceSet.2 ⟨_, TranscendentalSyntax.Interaction.literal_eq_some.1 h⟩

theorem occurrenceItem_of_item {o : Occurrence} {x : Item Symbol} (h : δ.item P o = some x) :
    occurrenceItem P δ o = x.rename (slot o.inst) := by
  rw [occurrenceItem, h, Option.getD_some]

theorem occurrenceItem_of_literal {o : Occurrence} {a : Literal Symbol}
    (h : δ.literal P o = some a) :
    occurrenceItem P δ o = .literal (a.rename (slot o.inst)) := by
  rw [occurrenceItem_of_item (TranscendentalSyntax.Interaction.literal_eq_some.1 h)]
  rfl

theorem positiveAt_iff {o : Occurrence} {a : Literal Symbol} (h : δ.literal P o = some a) :
    PositiveAt P δ o ↔ a.sign = .pos := by
  rw [PositiveAt, h, Option.map_some, Option.some.injEq]

theorem mem_orientedLinks {Q : Occurrence × Occurrence} :
    Q ∈ orientedLinks P δ ↔ Q.1 ∈ occurrenceSet P δ ∧ Q.2 ∈ occurrenceSet P δ ∧
      δ.Linked Q.1 Q.2 ∧ PositiveAt P δ Q.1 := by
  rw [orientedLinks, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem pairsIn_orientedLinks : PairsIn (occurrenceSet P δ) (orientedLinks P δ) :=
  fun _ hQ => ⟨(mem_orientedLinks.1 hQ).1, (mem_orientedLinks.1 hQ).2.1⟩

namespace LinksMatch

theorem mem_orientedLinks_iff (h : LinksMatch P A δ) {Q : Occurrence × Occurrence} :
    Q ∈ orientedLinks P δ ↔ δ.Linked Q.1 Q.2 ∧ PositiveAt P δ Q.1 := by
  rw [mem_orientedLinks]
  constructor
  · exact fun hQ => hQ.2.2
  · rintro ⟨hl, hp⟩
    obtain ⟨a, b, ha, hb, -⟩ := h.literals_of_linked hl
    exact ⟨mem_occurrenceSet_of_literal ha, mem_occurrenceSet_of_literal hb, hl, hp⟩

/-- Each link appears among the oriented links in exactly one of its two orientations. -/
theorem linked_iff (h : LinksMatch P A δ) {o o' : Occurrence} :
    δ.Linked o o' ↔ (o, o') ∈ orientedLinks P δ ∨ (o', o) ∈ orientedLinks P δ := by
  rw [h.mem_orientedLinks_iff, h.mem_orientedLinks_iff]
  constructor
  · intro hl
    obtain ⟨a, b, ha, hb, -, hs, -⟩ := h.literals_of_linked hl
    rw [positiveAt_iff ha, positiveAt_iff hb]
    cases ha' : a.sign <;> cases hb' : b.sign
    · exact absurd (ha'.trans hb'.symm) hs
    · exact .inl ⟨hl, rfl⟩
    · exact .inr ⟨hl.symm, rfl⟩
    · exact absurd (ha'.trans hb'.symm) hs
  · rintro (⟨hl, -⟩ | ⟨hl, -⟩)
    · exact hl
    · exact hl.symm

/-- The positions of the oriented links are the linked occurrences. -/
theorem mem_support_iff (h : LinksMatch P A δ) {o : Occurrence} :
    o ∈ support (orientedLinks P δ) ↔ o ∈ δ.endpoints := by
  rw [Contraction.mem_support]
  constructor
  · rintro ⟨Q, hQ, rfl | rfl⟩
    · exact (h.mem_orientedLinks_iff.1 hQ).1.left_mem_endpoints
    · exact (h.mem_orientedLinks_iff.1 hQ).1.right_mem_endpoints
  · intro ho
    obtain ⟨l, hl, rfl | rfl⟩ := TranscendentalSyntax.Interaction.mem_endpoints.1 ho
    · rcases h.linked_iff.1 (Or.inl hl : δ.Linked l.1 l.2) with h' | h'
      · exact ⟨_, h', .inl rfl⟩
      · exact ⟨_, h', .inr rfl⟩
    · rcases h.linked_iff.1 (Or.inl hl : δ.Linked l.1 l.2) with h' | h'
      · exact ⟨_, h', .inr rfl⟩
      · exact ⟨_, h', .inl rfl⟩

end LinksMatch

/-- **The oriented links of an interaction whose links match literals on `A` are a matching on `A`
of the family of its occurrences.** -/
theorem LinksMatch.isMatching {A : Set Symbol} (h : LinksMatch P (· ∈ A) δ) :
    IsMatching A (occurrenceItem P δ) (orientedLinks P δ) where
  isPair Q hQ := by
    obtain ⟨hl, hp⟩ := h.mem_orientedLinks_iff.1 hQ
    obtain ⟨a, b, ha, hb, hA, hs, hf⟩ := h.literals_of_linked hl
    have ha' : a.sign = .pos := (positiveAt_iff ha).1 hp
    have hb' : b.sign = .neg := by
      cases hb'' : b.sign
      · exact absurd (ha'.trans hb''.symm) hs
      · rfl
    refine ⟨a.symbol, hA, ?_, ?_⟩
    · rw [occurrenceItem_of_literal ha, ← ha']
      rfl
    · rw [occurrenceItem_of_literal hb, ← hb', hf]
      rfl
  fst_inj Q hQ Q' hQ' he := by
    have h₁ := (h.mem_orientedLinks_iff.1 hQ).1
    have h₂ := (h.mem_orientedLinks_iff.1 hQ').1
    rw [← he] at h₂
    exact Prod.ext he (h.linked_unique h₁ h₂)
  snd_inj Q hQ Q' hQ' he := by
    have h₁ := (h.mem_orientedLinks_iff.1 hQ).1.symm
    have h₂ := (h.mem_orientedLinks_iff.1 hQ').1.symm
    rw [← he] at h₂
    exact Prod.ext (h.linked_unique h₁ h₂) he

/-! ## Equations and solvability -/

theorem arg_occurrenceItem {o : Occurrence} {a : Literal Symbol} (h : δ.literal P o = some a) :
    Item.arg (occurrenceItem P δ o) = a.arg.rename (slot o.inst) := by
  rw [occurrenceItem_of_literal h]
  rfl

theorem argument_of_literal {o : Occurrence} {a : Literal Symbol} (h : δ.literal P o = some a) :
    δ.argument P o = some (a.arg.rename (slot o.inst)) := by
  simp [TranscendentalSyntax.Interaction.argument, h]

namespace LinksMatch

/-- The equations of the oriented links have the solutions of the interaction's equations. -/
theorem solves_iff (h : LinksMatch P A δ) {ρ : ℕ → Term Symbol} :
    Solves (equations (occurrenceItem P δ) (orientedLinks P δ)) ρ ↔ Solves (δ.equations P) ρ := by
  rw [Contraction.solves_equations_iff, TranscendentalSyntax.Interaction.solves_equations_iff]
  constructor
  · intro hρ l hl s t hs ht
    obtain ⟨a, b, ha, hb, -⟩ := h.literals l hl
    rw [argument_of_literal ha, Option.some.injEq] at hs
    rw [argument_of_literal hb, Option.some.injEq] at ht
    subst hs ht
    rcases h.linked_iff.1 (Or.inl hl : δ.Linked l.1 l.2) with h' | h'
    · have := hρ _ h'
      rwa [arg_occurrenceItem ha, arg_occurrenceItem hb] at this
    · have := hρ _ h'
      rw [arg_occurrenceItem ha, arg_occurrenceItem hb] at this
      exact this.symm
  · intro hρ Q hQ
    obtain ⟨hl, -⟩ := h.mem_orientedLinks_iff.1 hQ
    obtain ⟨a, b, ha, hb, -⟩ := h.literals_of_linked hl
    rw [arg_occurrenceItem ha, arg_occurrenceItem hb]
    rcases hl with hl | hl
    · exact hρ _ hl _ _ (argument_of_literal ha) (argument_of_literal hb)
    · exact (hρ _ hl _ _ (argument_of_literal hb) (argument_of_literal ha)).symm

/-- **The interaction is solvable exactly when its oriented links are.** -/
theorem solvable_iff (h : LinksMatch P A δ) :
    Solvable (occurrenceItem P δ) (orientedLinks P δ) ↔ δ.Solvable P :=
  exists_congr fun _ => h.solves_iff

/-- The oriented links and the interaction have the same principal unifiers. -/
theorem principal_iff (h : LinksMatch P A δ) {μ : ℕ → Term Symbol} :
    Principal (equations (occurrenceItem P δ) (orientedLinks P δ)) μ ↔
      Principal (δ.equations P) μ := by
  simp only [Principal, h.solves_iff]

end LinksMatch

/-! ## Closedness -/

/-- **The oriented links are closed on `A` exactly when the interaction is complete for
closure.** -/
theorem LinksMatch.isClosedOn_iff {A : Set Symbol} (h : LinksMatch P (· ∈ A) δ) :
    IsClosedOn A (occurrenceItem P δ) (occurrenceSet P δ) (orientedLinks P δ) ↔
      δ.Complete P (· ∈ A) .closed := by
  constructor
  · intro hc o a ha hA
    have := hc o (mem_occurrenceSet_of_literal ha) (by
      rw [occurrenceItem_of_literal ha]
      exact hA)
    exact h.mem_support_iff.1 this
  · intro hc o ho hA
    obtain ⟨x, hx⟩ := mem_occurrenceSet.1 ho
    rw [occurrenceItem_of_item hx, isLiteralOn_rename] at hA
    cases x with
    | term t => exact hA.elim
    | literal a =>
      exact h.mem_support_iff.2
        (hc o a (TranscendentalSyntax.Interaction.literal_eq_some.2 hx) hA)

/-! ## The residual is the resolvent -/

/-- The unlinked occurrences, numbered in the order of the resolvent, are the positions of the
family outside the oriented links. -/
noncomputable def LinksMatch.unlinkedEquiv (h : LinksMatch P A δ) :
    Fin (δ.unlinked P).length ≃
      {s : occurrenceSet P δ // s ∉ support (restrictPairs (occurrenceSet P δ) (orientedLinks P δ))} :=
  Equiv.ofBijective
    (fun p => ⟨⟨(δ.unlinked P)[p], by
        have hp := TranscendentalSyntax.Interaction.mem_unlinked.1 (List.getElem_mem p.2)
        exact List.mem_toFinset.2 hp.1⟩, by
        rw [mem_support_restrictPairs pairsIn_orientedLinks, h.mem_support_iff]
        exact (TranscendentalSyntax.Interaction.mem_unlinked.1 (List.getElem_mem p.2)).2⟩)
    ⟨fun p p' he => by
        have he' : (δ.unlinked P)[p] = (δ.unlinked P)[p'] :=
          congrArg (fun r => r.1.1) he
        exact Fin.ext ((TranscendentalSyntax.Interaction.unlinked_nodup.getElem_inj_iff).1 he'),
     fun r => by
        have hs : r.1.1 ∈ δ.unlinked P := by
          rw [TranscendentalSyntax.Interaction.mem_unlinked]
          refine ⟨List.mem_toFinset.1 r.1.2, ?_⟩
          have := r.2
          rwa [mem_support_restrictPairs pairsIn_orientedLinks, h.mem_support_iff] at this
        obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.1 hs
        exact ⟨⟨p, hp⟩, Subtype.ext (Subtype.ext hpe)⟩⟩

theorem LinksMatch.unlinkedEquiv_apply (h : LinksMatch P A δ) (p : Fin (δ.unlinked P).length) :
    ((h.unlinkedEquiv p : occurrenceSet P δ) : Occurrence) = (δ.unlinked P)[p] := rfl

/-- **The residual is the resolvent.** When the interaction is solvable, the contraction of the
family of its occurrences along its oriented links is the configuration of its resolvent. -/
theorem LinksMatch.residualOn_eq [DecidableEq Symbol] (h : LinksMatch P A δ)
    (hs : δ.Solvable P) :
    residualOn (occurrenceItem P δ) (occurrenceSet P δ) (orientedLinks P δ) =
      Configuration.mk (δ.resolvent P) := by
  obtain ⟨μ, hμ⟩ := TranscendentalSyntax.Interaction.solvable_iff_unifier.1 hs
  have hp : Principal (equations (fun s : occurrenceSet P δ => occurrenceItem P δ s)
      (restrictPairs (occurrenceSet P δ) (orientedLinks P δ))) μ :=
    (principal_congr_mem (fun q => mem_equations_restrictPairs pairsIn_orientedLinks) μ).2
      (h.principal_iff.2 (TranscendentalSyntax.Interaction.unifier_principal hμ))
  have hres : δ.resolvent P = δ.resolventWith P μ := by
    rw [TranscendentalSyntax.Interaction.resolvent, hμ, Option.getD_some]
  have hlen : (δ.unlinked P).length = (δ.resolventWith P μ).length :=
    (TranscendentalSyntax.Interaction.length_resolventWith P δ μ).symm
  rw [residualOn, residual_eq hp, hres, ← ofFamily_fin,
    ← ofFamily_comp_equiv h.unlinkedEquiv, ← ofFamily_comp_equiv (finCongr hlen)]
  congr 1
  funext p
  have hmem := List.getElem_mem p.2
  obtain ⟨x, hx⟩ := (TranscendentalSyntax.Interaction.mem_unlinked_iff.1 hmem).1
  have hget := TranscendentalSyntax.Interaction.getElem?_resolventWith P δ μ p
  rw [List.getElem?_eq_getElem p.2, Option.bind_some,
    TranscendentalSyntax.Interaction.itemWith, hx, Option.map_some,
    List.getElem?_eq_getElem (hlen ▸ p.2)] at hget
  simp only [Function.comp_apply, residualFamily, h.unlinkedEquiv_apply, finCongr_apply,
    List.get_eq_getElem, Fin.val_cast, Fin.getElem_fin, occurrenceItem_of_item hx]
  exact (Option.some.inj hget).symm

end Contraction
