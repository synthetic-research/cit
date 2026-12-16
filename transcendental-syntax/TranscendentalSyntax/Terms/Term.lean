/-!
# Terms and substitutions

A term is a variable, a symbol, or a pair of terms. Lists are notation:
with a designated symbol `nil`, the list `[t₁, …, tₙ]` is
`pair t₁ (pair t₂ (… (pair tₙ nil)))`. Pairing is deliberately not
associative. The certified unifier of this directory is total and returns
principal unifiers.
-/

namespace TranscendentalSyntax

universe u

inductive Term (Symbol : Type u) where
  | var : Nat → Term Symbol
  | symbol : Symbol → Term Symbol
  | pair : Term Symbol → Term Symbol → Term Symbol
  deriving DecidableEq, Repr

namespace Term

variable {Symbol : Type u}

def subst (ρ : Nat → Term Symbol) : Term Symbol → Term Symbol
  | .var x => ρ x
  | .symbol a => .symbol a
  | .pair a b => .pair (subst ρ a) (subst ρ b)

@[simp] theorem subst_var (ρ : Nat → Term Symbol) (x : Nat) :
    subst ρ (.var x) = ρ x := rfl

@[simp] theorem subst_symbol (ρ : Nat → Term Symbol) (a : Symbol) :
    subst ρ (.symbol a) = .symbol a := rfl

@[simp] theorem subst_pair (ρ : Nat → Term Symbol) (a b : Term Symbol) :
    subst ρ (.pair a b) = .pair (subst ρ a) (subst ρ b) := rfl

theorem subst_id (t : Term Symbol) : subst var t = t := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ha hb => simp [ha, hb]

theorem subst_comp (ρ σ : Nat → Term Symbol) (t : Term Symbol) :
    subst σ (subst ρ t) = subst (fun x => subst σ (ρ x)) t := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ha hb => simp [ha, hb]

theorem pair_right_injective {a x y : Term Symbol}
    (h : Term.pair a x = Term.pair a y) : x = y := by
  cases h
  rfl

end Term
end TranscendentalSyntax
