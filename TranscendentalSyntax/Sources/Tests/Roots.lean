import TranscendentalSyntax.Sources.Tests.Orthogonality

/-!
# Roots and ES2022's test ⊥R

ES2022's third test asks that the union of two programmes execute to a single clause: the clause of
all the terms of the union, its *roots*.

* **Roots.** The terms of a clause are its items that are terms, in order (`Clause.terms`). The
  roots of a programme over a list of indices `L` are the terms of the clauses at `L[0]`, `L[1]`,
  …, in order, those of the `n`-th clause renamed by `slot n` (`roots`), so that two clauses share
  no variable, as two instances of an interaction share none. ⊥R uses a list `L` that names, once
  each, all the clauses with a term (`ListsTerms`). When infinitely many clauses have terms, no list
  does, and ⊥R fails.
* **The test, on counts.** One class, whose resolvent is a variant of the roots
  (`Execution.RootsClass`); `P₁ ⊥R P₂` when this holds for the union over a list that names its
  clauses with terms (`Orthogonal.Roots`).
* **The test, on sets.** Some accepted interaction, and the resolvent of each is a variant of the
  roots (`Execution.RootsResolvent`, `Orthogonal.RootsSets`).
* **Facts.** Counts imply sets (`Execution.RootsClass.rootsResolvent`, `Orthogonal.Roots.sets`);
  ⊥R implies ⊥1 in each reading (`Execution.RootsClass.oneClass`,
  `Execution.RootsResolvent.oneResolvent`); the roots have one item per term of the listed clauses
  (`length_roots`), so a list naming two clauses with terms gives roots with at least two items
  (`add_le_length_roots`).

Sources. ES2022, Definition 5.1: "`Φ₁ ⊥R_A Φ₂` when `Ex(Φ₁ ⊎ Φ₂) = {Roots(Φ₁ ⊎ Φ₂)}` where
`Roots(Φ)` is the star of uncoloured rays in `Φ`." An uncoloured ray is a term; a star is a clause.
ES2022 writes `Ex`, the execution on all colours, where the other two tests write `Ex_A`; here the
selected symbols `A` and the completion are parameters, and ES2022's test is the case where every
symbol is selected and the completion is structural maximality. ES2022 does not say how the
variables of different stars are kept apart in `Roots`; its stars are taken up to renaming each
(Section 2.1), and here they are renamed apart. `Audit/PrintedRoots.lean` states ⊥R with the
roots as printed, not renamed, the old library's reading, and proves that the two readings agree
when every term is ground (`Orthogonal.printedRoots_iff_roots`,
`Orthogonal.printedRootsSets_iff_rootsSets`). The equality of the execution with a singleton is
read on counts (one class) and on sets (one resolvent up to variants), as for the other tests.
The design note (`docs/reconstruction.md`, §2.8 and §4.2, item 4) keeps ⊥R here, outside the
library's tests.
-/

namespace TranscendentalSyntax

universe u u' v

variable {ι : Type u} {Symbol : Type v}

namespace Item

/-- The item is a term. -/
def isTerm : Item Symbol → Bool
  | .term _ => true
  | .literal _ => false

end Item

namespace Clause

/-- The terms of a clause: its items that are terms, in order. -/
def terms (c : Clause Symbol) : Clause Symbol :=
  c.filter Item.isTerm

end Clause

/-- The terms of the clauses at the indices of a list, in order, those of the clause at position `n`
of the list renamed by `slot (n₀ + n)`. -/
def rootsFrom (P : ι → Clause Symbol) : Nat → List ι → Clause Symbol
  | _, [] => []
  | n, i :: L => (P i).terms.map (Item.rename (slot n)) ++ rootsFrom P (n + 1) L

/-- The roots of a programme over a list of indices: the terms of the clauses at the indices, in
order, those of the `n`-th clause renamed by `slot n`. -/
def roots (P : ι → Clause Symbol) (L : List ι) : Clause Symbol :=
  rootsFrom P 0 L

/-- The list names, once each, every clause of the programme that has a term. -/
structure ListsTerms (P : ι → Clause Symbol) (L : List ι) : Prop where
  nodup : L.Nodup
  mem : ∀ i, (P i).terms ≠ [] → i ∈ L

theorem length_rootsFrom (P : ι → Clause Symbol) :
    ∀ (n : Nat) (L : List ι),
      (rootsFrom P n L).length = (L.map fun i => (P i).terms.length).sum
  | _, [] => rfl
  | n, i :: L => by
    rw [rootsFrom, List.length_append, List.length_map, length_rootsFrom P (n + 1) L,
      List.map_cons, List.sum_cons]

/-- The roots have one item per term of the listed clauses. -/
theorem length_roots (P : ι → Clause Symbol) (L : List ι) :
    (roots P L).length = (L.map fun i => (P i).terms.length).sum :=
  length_rootsFrom P 0 L

private theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem add_le_sum_map {α : Type _} (f : α → Nat) :
    ∀ {L : List α} {x y : α}, x ∈ L → y ∈ L → x ≠ y → f x + f y ≤ (L.map f).sum
  | [], _, _, hx, _, _ => absurd hx List.not_mem_nil
  | z :: L, x, y, hx, hy, hne => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact absurd rfl hne
    · have := le_sum_of_mem (List.mem_map_of_mem (f := f) hy')
      omega
    · have := le_sum_of_mem (List.mem_map_of_mem (f := f) hx')
      omega
    · have := add_le_sum_map f hx' hy' hne
      omega

/-- Two different listed clauses contribute all their terms to the roots. -/
theorem add_le_length_roots (P : ι → Clause Symbol) {L : List ι} {i j : ι} (hi : i ∈ L)
    (hj : j ∈ L) (hij : i ≠ j) :
    (P i).terms.length + (P j).terms.length ≤ (roots P L).length := by
  rw [length_roots]
  exact add_le_sum_map (fun i => (P i).terms.length) hi hj hij

namespace Execution

variable [DecidableEq Symbol] (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion)

/-- ⊥R's condition on counts, over the list `L`: exactly one class, whose resolvent is a variant of
the roots. -/
def RootsClass (L : List ι) : Prop :=
  ∃ δ : Interaction ι, δ.Accepted P A c ∧
    (∀ δ' : Interaction ι, δ'.Accepted P A c → δ.Isomorphic δ') ∧
    Clause.Variant (δ.resolvent P) (roots P L)

/-- ⊥R's condition on sets, over the list `L`: some accepted interaction, and the resolvent of
each accepted interaction is a variant of the roots. -/
def RootsResolvent (L : List ι) : Prop :=
  (∃ δ : Interaction ι, δ.Accepted P A c) ∧
    ∀ δ : Interaction ι, δ.Accepted P A c → Clause.Variant (δ.resolvent P) (roots P L)

variable {P A c}

theorem RootsClass.oneClass {L : List ι} (h : RootsClass P A c L) : OneClass P A c := by
  obtain ⟨δ, hδ, hall, -⟩ := h
  exact ⟨δ, hδ, hall⟩

/-- Counts imply sets. -/
theorem RootsClass.rootsResolvent {L : List ι} (h : RootsClass P A c L) :
    RootsResolvent P A c L := by
  obtain ⟨δ, hδ, hall, hv⟩ := h
  refine ⟨⟨δ, hδ⟩, fun δ' hδ' => ?_⟩
  obtain ⟨e⟩ := hall δ' hδ'
  exact (e.resolvent_variant P).symm.trans hv

theorem RootsResolvent.oneResolvent {L : List ι} (h : RootsResolvent P A c L) :
    OneResolvent P A c := by
  obtain ⟨⟨δ, hδ⟩, hall⟩ := h
  exact ⟨δ, hδ, fun δ' hδ' => (hall δ' hδ').trans (hall δ hδ).symm⟩

/-- On counts, ⊥R's condition is one class together with the condition on sets. -/
theorem rootsClass_iff {L : List ι} :
    RootsClass P A c L ↔ OneClass P A c ∧ RootsResolvent P A c L := by
  constructor
  · intro h
    exact ⟨h.oneClass, h.rootsResolvent⟩
  · rintro ⟨⟨δ, hδ, hall⟩, -, hres⟩
    exact ⟨δ, hδ, hall, hres δ hδ⟩

end Execution

namespace Orthogonal

variable {ι₁ : Type u} {ι₂ : Type u'} [DecidableEq Symbol]

/-- ⊥R on counts: over a list that names, once each, the clauses of the union with a term, the union
has exactly one class, and its resolvent is a variant of the roots. -/
def Roots (P₁ : ι₁ → Clause Symbol) (P₂ : ι₂ → Clause Symbol) (A : Symbol → Prop)
    (c : Completion) : Prop :=
  ∃ L : List (ι₁ ⊕ ι₂), ListsTerms (Sum.elim P₁ P₂) L ∧
    Execution.RootsClass (Sum.elim P₁ P₂) A c L

/-- ⊥R on sets: over a list that names, once each, the clauses of the union with a term, the union
has an accepted interaction, and the resolvent of each is a variant of the roots. -/
def RootsSets (P₁ : ι₁ → Clause Symbol) (P₂ : ι₂ → Clause Symbol) (A : Symbol → Prop)
    (c : Completion) : Prop :=
  ∃ L : List (ι₁ ⊕ ι₂), ListsTerms (Sum.elim P₁ P₂) L ∧
    Execution.RootsResolvent (Sum.elim P₁ P₂) A c L

variable {P₁ : ι₁ → Clause Symbol} {P₂ : ι₂ → Clause Symbol} {A : Symbol → Prop} {c : Completion}

theorem Roots.sets (h : Roots P₁ P₂ A c) : RootsSets P₁ P₂ A c := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hL, h.rootsResolvent⟩

theorem Roots.oneClass (h : Roots P₁ P₂ A c) : OneClass P₁ P₂ A c := by
  obtain ⟨L, -, h⟩ := h
  exact h.oneClass

theorem RootsSets.oneResolvent (h : RootsSets P₁ P₂ A c) : OneResolvent P₁ P₂ A c := by
  obtain ⟨L, -, h⟩ := h
  exact h.oneResolvent

end Orthogonal

end TranscendentalSyntax
