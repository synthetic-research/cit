import TranscendentalSyntax.Interactions.Sign
import TranscendentalSyntax.Terms.Term

/-!
# Literals, items and clauses

A *literal* `+f(t)` or `−f(t)` is a signed symbol applied to a term. A *clause*
is a list of *items*, each a term or a literal. Two literals are
*complementary* when their signs differ, their symbols are equal and their
arguments have a common instance once their variables are renamed apart.

Signs occur only at the head of a literal, by construction, so substitution
never turns a term into a literal. They are defined in `Interactions/Sign.lean`.

In Eng and Seiller's 2022 paper (ES2022) a literal is a coloured ray: its colour
`+f` is a signed symbol (Definition 2.1), and complementarity is its duality
(Definition 2.11). A term is an uncoloured ray, and a clause is a star.
-/

namespace TranscendentalSyntax

universe u

/-- A literal `±f(t)`: a sign and a symbol applied to a term. -/
structure Literal (Symbol : Type u) where
  sign : Sign
  symbol : Symbol
  arg : Term Symbol
  deriving DecidableEq, Repr

/-- An item of a clause: a term, or a literal. -/
inductive Item (Symbol : Type u) where
  | term : Term Symbol → Item Symbol
  | literal : Literal Symbol → Item Symbol
  deriving DecidableEq, Repr

/-- A clause: a finite list of items. Its variables are local to it. -/
abbrev Clause (Symbol : Type u) := List (Item Symbol)

variable {Symbol : Type u}

namespace Term

/-- Rename the variables of a term. -/
def rename (f : Nat → Nat) (t : Term Symbol) : Term Symbol :=
  t.subst fun x => .var (f x)

theorem subst_rename (f : Nat → Nat) (ρ : Nat → Term Symbol) (t : Term Symbol) :
    (t.rename f).subst ρ = t.subst (fun x => ρ (f x)) := by
  simp [rename, subst_comp]

end Term

namespace Literal

/-- Apply a substitution to the argument of a literal. -/
def subst (ρ : Nat → Term Symbol) (a : Literal Symbol) : Literal Symbol :=
  { a with arg := a.arg.subst ρ }

/-- Rename the variables of a literal. -/
def rename (f : Nat → Nat) (a : Literal Symbol) : Literal Symbol :=
  { a with arg := a.arg.rename f }

@[simp] theorem subst_sign (ρ : Nat → Term Symbol) (a : Literal Symbol) :
    (a.subst ρ).sign = a.sign := rfl

@[simp] theorem subst_symbol (ρ : Nat → Term Symbol) (a : Literal Symbol) :
    (a.subst ρ).symbol = a.symbol := rfl

@[simp] theorem subst_arg (ρ : Nat → Term Symbol) (a : Literal Symbol) :
    (a.subst ρ).arg = a.arg.subst ρ := rfl

/-- Complementary literals: opposite signs, the same symbol, and arguments with a
common instance after renaming apart. This is ES2022's duality (Definition 2.11). -/
def Complementary (a b : Literal Symbol) : Prop :=
  a.sign ≠ b.sign ∧ a.symbol = b.symbol ∧
    ∃ ρ τ : Nat → Term Symbol, a.arg.subst ρ = b.arg.subst τ

theorem Complementary.symm {a b : Literal Symbol} (h : Complementary a b) :
    Complementary b a := by
  obtain ⟨hs, hf, ρ, τ, he⟩ := h
  exact ⟨fun e => hs e.symm, hf.symm, τ, ρ, he.symm⟩

theorem complementary_comm {a b : Literal Symbol} : Complementary a b ↔ Complementary b a :=
  ⟨Complementary.symm, Complementary.symm⟩

/-- No literal is complementary to itself: its sign is not opposite to its own. -/
theorem not_complementary_self (a : Literal Symbol) : ¬ Complementary a a :=
  fun h => h.1 rfl

/-- Complementarity descends from instances: if instances of two literals are
complementary, so are the literals. -/
theorem Complementary.of_subst {a b : Literal Symbol} {σ τ : Nat → Term Symbol}
    (h : Complementary (a.subst σ) (b.subst τ)) : Complementary a b := by
  obtain ⟨hs, hf, ρ, ρ', he⟩ := h
  refine ⟨hs, hf, fun x => (σ x).subst ρ, fun x => (τ x).subst ρ', ?_⟩
  simpa [subst, Term.subst_comp] using he

end Literal

namespace Item

/-- Apply a substitution to an item. -/
def subst (ρ : Nat → Term Symbol) : Item Symbol → Item Symbol
  | .term t => .term (t.subst ρ)
  | .literal a => .literal (a.subst ρ)

/-- Rename the variables of an item. -/
def rename (f : Nat → Nat) (x : Item Symbol) : Item Symbol :=
  x.subst fun y => .var (f y)

/-- The literal an item is, if it is one. -/
def literal? : Item Symbol → Option (Literal Symbol)
  | .term _ => none
  | .literal a => some a

@[simp] theorem literal?_term (t : Term Symbol) : (Item.term t).literal? = none := rfl

@[simp] theorem literal?_literal (a : Literal Symbol) : (Item.literal a).literal? = some a := rfl

/-- Substitution never turns a term into a literal, nor a literal into a term. -/
theorem literal?_subst (ρ : Nat → Term Symbol) (x : Item Symbol) :
    (x.subst ρ).literal? = x.literal?.map (Literal.subst ρ) := by
  cases x <;> rfl

/-- A substitution of an item is a literal exactly when the item is. -/
theorem subst_eq_literal {x : Item Symbol} {σ : Nat → Term Symbol} {a : Literal Symbol}
    (h : x.subst σ = .literal a) : ∃ a', x = .literal a' ∧ a = a'.subst σ := by
  cases x with
  | term t => cases h
  | literal b =>
      cases h
      exact ⟨b, rfl, rfl⟩

/-- An item that a substitution sends to a literal is a literal, with the sign and the symbol of
that literal. -/
theorem literal_of_subst {x : Item Symbol} {σ : Nat → Term Symbol} {a : Literal Symbol}
    (h : x.subst σ = .literal a) :
    ∃ b : Literal Symbol, x = .literal b ∧ b.sign = a.sign ∧ b.symbol = a.symbol := by
  obtain ⟨b, rfl, rfl⟩ := subst_eq_literal h
  exact ⟨b, rfl, rfl, rfl⟩

theorem subst_comp (ρ σ : Nat → Term Symbol) (x : Item Symbol) :
    (x.subst ρ).subst σ = x.subst (fun y => (ρ y).subst σ) := by
  cases x <;> simp [subst, Literal.subst, Term.subst_comp]

end Item

end TranscendentalSyntax
