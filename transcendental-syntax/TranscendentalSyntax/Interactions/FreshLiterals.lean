import TranscendentalSyntax.Interactions.Literals
import TranscendentalSyntax.Terms.Unification.PrincipalUnifier

/-!
# Clauses whose literals have fresh arguments

A clause has *fresh literal arguments* (`Clause.FreshLiterals`) when the argument of each of its
literals is a variable that occurs in the argument of no other literal of the clause. Only the
arguments of literals count: a plain term of the clause may contain the variable of a literal.
Literals at different positions then have different arguments (`Clause.FreshLiterals.arg_ne`).

It is the condition on the clauses of `Interaction.solvable_of_freshEnds` (`FreshEnds.lean`) and
on the capped clause of `Interaction.capped_accepted` (`Execution/Caps.lean`). In Paper III
(Logic) at main 1bc4e5e9 it is "each of its equations binds a variable of a block test that occurs
once", in step (c) of the proof of Theorem 5.7(3) (LOG-052), and "as the arguments of `E` are
variables", in step (e) of the proof of the theorem "Tight types at F_rec" (LOG-154), being
placed in Paper III Section 5.6. No source names it.

Declarations used: `Clause`, `Literal`, `Item.literal`, `Term.var`, `Term.Absent`.
-/

namespace TranscendentalSyntax

universe u

variable {Symbol : Type u}

namespace Clause

/-- **Fresh literal arguments**: the argument of every literal of the clause is a variable, which
occurs in the argument of no other literal of the clause. Plain terms may contain it. -/
def FreshLiterals (L : Clause Symbol) : Prop :=
  ∀ (q : Nat) (a : Literal Symbol), L[q]? = some (.literal a) → ∃ x, a.arg = .var x ∧
    ∀ (q' : Nat) (b : Literal Symbol), L[q']? = some (.literal b) → q' ≠ q → Term.Absent x b.arg

/-- The argument of a literal of a clause with fresh literal arguments is a variable. -/
theorem FreshLiterals.var {L : Clause Symbol} (h : L.FreshLiterals) {q : Nat}
    {a : Literal Symbol} (hq : L[q]? = some (.literal a)) : ∃ x, a.arg = .var x :=
  (h q a hq).imp fun _ hx => hx.1

/-- **Literals at different positions of a clause with fresh literal arguments have different
arguments.** -/
theorem FreshLiterals.arg_ne {L : Clause Symbol} (h : L.FreshLiterals) {q q' : Nat}
    {a b : Literal Symbol} (hq : L[q]? = some (.literal a)) (hq' : L[q']? = some (.literal b))
    (hne : q' ≠ q) : a.arg ≠ b.arg := by
  obtain ⟨x, hx, habs⟩ := h q a hq
  intro e
  have hb := habs q' b hq' hne
  rw [← e, hx] at hb
  exact hb rfl

end Clause

end TranscendentalSyntax
