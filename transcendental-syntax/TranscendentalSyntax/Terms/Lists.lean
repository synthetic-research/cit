import TranscendentalSyntax.Terms.Term

/-!
# Lists as terms

Lists are notation (docs/reconstruction.md §2.1): with a designated symbol `nil`, the list
`[t₁, …, tₙ]` is the term `pair t₁ (pair t₂ (… (pair tₙ (symbol nil))))` (`Term.list`). The
converse fails: a pair whose second part is a variable, such as `[x | y]`, is a term but not a
list.

Proved here: two lists are equal exactly when their elements are (`Term.list_inj`), and
substitution acts on a list element by element (`Term.subst_list`).

No source statement is proved here.
-/

namespace TranscendentalSyntax

universe u

namespace Term

variable {Symbol : Type u}

/-- The list `[t₁, …, tₙ]`: `pair t₁ (… (pair tₙ (symbol nil)))`, for a designated symbol
`nil`. -/
def list (nil : Symbol) (ts : List (Term Symbol)) : Term Symbol :=
  ts.foldr pair (.symbol nil)

@[simp] theorem list_nil (nil : Symbol) : list nil [] = .symbol nil := rfl

@[simp] theorem list_cons (nil : Symbol) (t : Term Symbol) (ts : List (Term Symbol)) :
    list nil (t :: ts) = .pair t (list nil ts) := rfl

/-- Two lists are equal exactly when their elements are. -/
theorem list_inj {nil : Symbol} {ts ts' : List (Term Symbol)} :
    list nil ts = list nil ts' ↔ ts = ts' := by
  constructor
  · intro h
    induction ts generalizing ts' with
    | nil =>
        cases ts' with
        | nil => rfl
        | cons _ _ => cases h
    | cons t ts ih =>
        cases ts' with
        | nil => cases h
        | cons t' ts' =>
            simp only [list_cons, pair.injEq] at h
            rw [h.1, ih h.2]
  · intro h
    rw [h]

/-- Substitution acts on a list element by element. -/
theorem subst_list (nil : Symbol) (ρ : Nat → Term Symbol) (ts : List (Term Symbol)) :
    (list nil ts).subst ρ = list nil (ts.map (subst ρ)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ih]

end Term

end TranscendentalSyntax
