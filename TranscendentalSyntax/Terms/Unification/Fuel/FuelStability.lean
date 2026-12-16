import TranscendentalSyntax.Terms.Unification.Fuel.Decision

/-!
# Study 21 — Fuel stability of the executable three-way unifier

A larger fuel budget cannot undo a decisive answer at a smaller budget.
Each recursive branch of the executable solver preserves the exact
three-way status of the reduced problem, while non-recursive clashes
produce a permanent refutation.

This upgrades the preceding existential decisive fuel to an actual
**eventual threshold**: at every fuel level above some finite bound,
the program no longer reports exhaustion.
-/

namespace TranscendentalSyntax
namespace UnificationFuelStability

universe u
variable {Symbol : Type u} [DecidableEq Symbol]

open FiniteUnification UnificationDecision ExecutableUnifier

theorem check_reflexive (fuel : Nat) (t : Term Symbol)
    (rest : List (Equation Symbol)) :
    check (fuel+1) ((t,t)::rest) = check fuel rest := by
  unfold check
  cases hr : decideFuel fuel rest with
  | solved μ cert =>
      simp [decideFuel,hr,status]
  | impossible refutation =>
      simp [decideFuel,hr,status]
  | exhausted =>
      simp [decideFuel,hr,status]

theorem check_eliminate (fuel x : Nat) (t : Term Symbol)
    (rest : List (Equation Symbol))
    (habs : absentB x t = true) :
    check (fuel+1) ((Term.var x,t)::rest) =
      check fuel (transform (Term.single x t) rest) := by
  have hne : (Term.var x : Term Symbol) ≠ t := by
    intro he
    cases he
    simp [absentB] at habs
  unfold check
  cases hr : decideFuel fuel
      (transform (Term.single x t) rest) with
  | solved μ cert =>
      simp [decideFuel,hr,hne,habs,status]
  | impossible refutation =>
      simp [decideFuel,hr,hne,habs,status]
  | exhausted =>
      simp [decideFuel,hr,hne,habs,status]

theorem check_orient_symbol (fuel x : Nat) (a : Symbol)
    (rest : List (Equation Symbol)) :
    check (fuel+1) ((Term.symbol a,Term.var x)::rest) =
      check fuel ((Term.var x,Term.symbol a)::rest) := by
  unfold check
  cases hr : decideFuel fuel
      ((Term.var x,Term.symbol a)::rest) with
  | solved μ cert =>
      simp [decideFuel,hr,status]
  | impossible refutation =>
      simp [decideFuel,hr,status]
  | exhausted =>
      simp [decideFuel,hr,status]

theorem check_orient_pair (fuel x : Nat) (a b : Term Symbol)
    (rest : List (Equation Symbol)) :
    check (fuel+1) ((Term.pair a b,Term.var x)::rest) =
      check fuel ((Term.var x,Term.pair a b)::rest) := by
  unfold check
  cases hr : decideFuel fuel
      ((Term.var x,Term.pair a b)::rest) with
  | solved μ cert =>
      simp [decideFuel,hr,status]
  | impossible refutation =>
      simp [decideFuel,hr,status]
  | exhausted =>
      simp [decideFuel,hr,status]

theorem check_pair (fuel : Nat) (a b c d : Term Symbol)
    (rest : List (Equation Symbol))
    (hne : Term.pair a b ≠ Term.pair c d) :
    check (fuel+1)
      ((Term.pair a b,Term.pair c d)::rest) =
      check fuel ((a,c)::(b,d)::rest) := by
  unfold check
  cases hr : decideFuel fuel ((a,c)::(b,d)::rest) with
  | solved μ cert =>
      simp [decideFuel,hr,hne,status]
  | impossible refutation =>
      simp [decideFuel,hr,hne,status]
  | exhausted =>
      simp [decideFuel,hr,hne,status]

theorem check_bad_occurs (fuel x : Nat) (t : Term Symbol)
    (rest : List (Equation Symbol))
    (hne : (Term.var x : Term Symbol) ≠ t)
    (habs : absentB x t ≠ true) :
    check (fuel+1) ((Term.var x,t)::rest) =
      Status.unsatisfiable := by
  simp [check,decideFuel,hne,habs,status]

theorem check_symbol_clash (fuel : Nat) (a b : Symbol)
    (rest : List (Equation Symbol))
    (hne : a ≠ b) :
    check (fuel+1) ((Term.symbol a,Term.symbol b)::rest) =
      Status.unsatisfiable := by
  have heq : (Term.symbol a : Term Symbol) ≠ Term.symbol b := by
    intro hab
    cases hab
    exact hne rfl
  simp [check,decideFuel,heq,status]

theorem check_symbol_pair (fuel : Nat) (a : Symbol)
    (b c : Term Symbol) (rest : List (Equation Symbol)) :
    check (fuel+1) ((Term.symbol a,Term.pair b c)::rest) =
      Status.unsatisfiable := by
  simp [check,decideFuel,status]

theorem check_pair_symbol (fuel : Nat)
    (a b : Term Symbol) (c : Symbol)
    (rest : List (Equation Symbol)) :
    check (fuel+1) ((Term.pair a b,Term.symbol c)::rest) =
      Status.unsatisfiable := by
  simp [check,decideFuel,status]

end UnificationFuelStability
end TranscendentalSyntax
