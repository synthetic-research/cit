import TranscendentalSyntax.Interactions.Interaction

/-!
# Connectivity

Reachability along links is an equivalence on instance numbers (`Reaches.trans`,
`Reaches.symm`). It is carried along any map of instance numbers that carries adjacency
(`Reaches.map`), in particular from an interaction to one with more links (`Reaches.mono`).
A path from a set of instances to its outside crosses it by a link (`Reaches.exists_crossing`).
A set of instances that each link enters exactly when it leaves is closed under reachability
(`Reaches.closed`), so it contains every instance of a connected interaction once it contains one
(`mem_of_closed`).

No source statement is proved here.
-/

namespace TranscendentalSyntax

universe u

namespace Interaction

variable {ι : Type u} {δ δ' : Interaction ι} {n m k : Nat}

theorem Adjacent.symm (h : δ.Adjacent n m) : δ.Adjacent m n := by
  obtain ⟨l, hl, h⟩ := h
  exact ⟨l, hl, h.symm⟩

theorem Reaches.single (h : δ.Adjacent n m) : δ.Reaches n m :=
  .tail (.refl n) h

theorem Reaches.trans (h₁ : δ.Reaches n m) (h₂ : δ.Reaches m k) : δ.Reaches n k := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hadj ih => exact .tail ih hadj

theorem Reaches.symm (h : δ.Reaches n m) : δ.Reaches m n := by
  induction h with
  | refl => exact .refl _
  | tail _ hadj ih => exact (Reaches.single hadj.symm).trans ih

/-- Reachability is carried along a map of instance numbers that carries adjacency. -/
theorem Reaches.map (f : Nat → Nat) (hf : ∀ {a b}, δ.Adjacent a b → δ'.Adjacent (f a) (f b))
    (h : δ.Reaches n m) : δ'.Reaches (f n) (f m) := by
  induction h with
  | refl => exact .refl _
  | tail _ hadj ih => exact .tail ih (hf hadj)

/-- Reachability survives adding links. -/
theorem Reaches.mono (hsub : ∀ l ∈ δ.links, l ∈ δ'.links) (h : δ.Reaches n m) :
    δ'.Reaches n m :=
  Reaches.map id (fun ⟨l, hl, h⟩ => ⟨l, hsub l hl, h⟩) h

/-- A path from inside a set of instances to its outside crosses it by a link. -/
theorem Reaches.exists_crossing {S : Nat → Prop} (h : δ.Reaches n m) (hn : S n) (hm : ¬ S m) :
    ∃ l ∈ δ.links, (S l.1.inst ∧ ¬ S l.2.inst) ∨ (S l.2.inst ∧ ¬ S l.1.inst) := by
  induction h with
  | refl => exact absurd hn hm
  | @tail a b hab hadj ih =>
      by_cases ha : S a
      · obtain ⟨l, hl, h⟩ := hadj
        refine ⟨l, hl, ?_⟩
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁ ▸ ha, h₂ ▸ hm⟩
        · exact Or.inr ⟨h₂ ▸ ha, h₁ ▸ hm⟩
      · exact ih ha

/-! ## Closed sets of instances -/

/-- **Reachability stays in a set of instances that each link enters exactly when it leaves.** -/
theorem Reaches.closed {δ : Interaction ι} {S : Nat → Prop}
    (hS : ∀ l ∈ δ.links, S l.1.inst ↔ S l.2.inst) {n m : Nat} (h : δ.Reaches n m) :
    S n → S m := by
  induction h with
  | refl => exact id
  | tail _ hadj ih =>
    intro hn
    obtain ⟨l, hl, h | h⟩ := hadj
    · rw [← h.2]
      exact (hS l hl).1 (h.1 ▸ ih hn)
    · rw [← h.1]
      exact (hS l hl).2 (h.2 ▸ ih hn)

/-- **A closed set of instances that contains one instance of a connected interaction contains
them all.** -/
theorem mem_of_closed {δ : Interaction ι} (hc : ∀ m < δ.instances.length, δ.Reaches 0 m)
    {S : Nat → Prop} (hS : ∀ l ∈ δ.links, S l.1.inst ↔ S l.2.inst) {a : Nat}
    (ha : a < δ.instances.length) (hSa : S a) {m : Nat} (hm : m < δ.instances.length) : S m :=
  Reaches.closed hS ((hc a ha).symm.trans (hc m hm)) hSa

end Interaction

end TranscendentalSyntax
