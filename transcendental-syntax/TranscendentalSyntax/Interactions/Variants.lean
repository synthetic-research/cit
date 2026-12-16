import TranscendentalSyntax.Interactions.Literals

/-!
# Clauses up to permutation and renaming

Resolvents are defined up to the order of their items and the names of their
variables: exchanging two isomorphic instances permutes a resolvent, and another
principal unifier renames it. Two clauses are *variants* when each is, up to the
order of its items, an instance of the other.
-/

namespace TranscendentalSyntax

universe u

variable {Symbol : Type u}

namespace Item

@[simp] theorem subst_var (x : Item Symbol) : x.subst Term.var = x := by
  cases x with
  | term t => simp [subst, Term.subst_id]
  | literal a => simp [subst, Literal.subst, Term.subst_id]

end Item

namespace Clause

/-- Apply a substitution to every item of a clause. -/
def subst (ρ : Nat → Term Symbol) (c : Clause Symbol) : Clause Symbol :=
  c.map (Item.subst ρ)

@[simp] theorem subst_var (c : Clause Symbol) : c.subst Term.var = c := by
  have h : Item.subst (Symbol := Symbol) Term.var = id := funext Item.subst_var
  simp [subst, h]

theorem subst_subst (ρ σ : Nat → Term Symbol) (c : Clause Symbol) :
    (c.subst ρ).subst σ = c.subst (fun y => (ρ y).subst σ) := by
  simp [subst, Item.subst_comp, Function.comp_def]

/-- `c'` is an instance of `c` up to the order of its items. -/
def InstanceOf (c c' : Clause Symbol) : Prop :=
  ∃ ρ : Nat → Term Symbol, (c.subst ρ).Perm c'

/-- Variants: each clause is, up to the order of its items, an instance of the other.
Resolvents are compared this way. -/
def Variant (c c' : Clause Symbol) : Prop :=
  InstanceOf c c' ∧ InstanceOf c' c

theorem InstanceOf.refl (c : Clause Symbol) : InstanceOf c c :=
  ⟨Term.var, by simp⟩

theorem InstanceOf.trans {c c' c'' : Clause Symbol} (h : InstanceOf c c')
    (h' : InstanceOf c' c'') : InstanceOf c c'' := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨σ, hσ⟩ := h'
  refine ⟨fun y => (ρ y).subst σ, ?_⟩
  rw [← subst_subst]
  exact (hρ.map (Item.subst σ)).trans hσ

theorem InstanceOf.of_perm {c c' : Clause Symbol} (h : c.Perm c') : InstanceOf c c' :=
  ⟨Term.var, by simpa using h⟩

theorem Variant.refl (c : Clause Symbol) : Variant c c :=
  ⟨InstanceOf.refl c, InstanceOf.refl c⟩

theorem Variant.symm {c c' : Clause Symbol} (h : Variant c c') : Variant c' c :=
  ⟨h.2, h.1⟩

theorem Variant.trans {c c' c'' : Clause Symbol} (h : Variant c c') (h' : Variant c' c'') :
    Variant c c'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Variant.of_perm {c c' : Clause Symbol} (h : c.Perm c') : Variant c c' :=
  ⟨InstanceOf.of_perm h, InstanceOf.of_perm h.symm⟩

end Clause

end TranscendentalSyntax
