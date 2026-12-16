import TranscendentalSyntax.Terms.Unification.Fuel.Decision
import TranscendentalSyntax.Terms.Unification.ExecutableUnifier

/-!
# Study 21 — Decisive fuel survives each certified reduction

If the reduced problem decides with k fuel units, the original
problem decides with k+1 units. This is a statement about the
actual executable three-way solver, not just its abstract calculus.

These lifting lemmas will combine with the well-founded termination
measure to prove the existence of sufficient fuel.
-/

namespace TranscendentalSyntax
namespace UnificationFuelLifting

universe u
variable {Symbol : Type u} [DecidableEq Symbol]

open UnificationDecision ExecutableUnifier FiniteUnification

def Decisive (fuel : Nat) (eqs : List (Equation Symbol)) : Prop :=
  check fuel eqs ≠ Status.outOfFuel

theorem reflexive (fuel : Nat) (t : Term Symbol)
    (rest : List (Equation Symbol))
    (h : Decisive fuel rest) :
    Decisive (fuel+1) ((t,t)::rest) := by
  unfold Decisive check at h ⊢
  cases hrun : decideFuel fuel rest with
  | solved μ cert =>
      simp [decideFuel, hrun, status]
  | impossible ref =>
      simp [decideFuel, hrun, status]
  | exhausted =>
      simp [status, hrun] at h

theorem eliminate (fuel x : Nat) (rhs : Term Symbol)
    (rest : List (Equation Symbol))
    (hAbsent : absentB x rhs = true)
    (h : Decisive fuel (transform (Term.single x rhs) rest)) :
    Decisive (fuel+1) ((Term.var x,rhs)::rest) := by
  have hne : (Term.var x : Term Symbol) ≠ rhs := by
    intro he
    cases he
    simp [absentB] at hAbsent
  unfold Decisive check at h ⊢
  cases hrun : decideFuel fuel
      (transform (Term.single x rhs) rest) with
  | solved μ cert =>
      simp [decideFuel, hne, hAbsent, hrun, status]
  | impossible ref =>
      simp [decideFuel, hne, hAbsent, hrun, status]
  | exhausted =>
      simp [status, hrun] at h

theorem orient_symbol (fuel x : Nat) (a : Symbol)
    (rest : List (Equation Symbol))
    (h : Decisive fuel ((Term.var x,Term.symbol a)::rest)) :
    Decisive (fuel+1) ((Term.symbol a,Term.var x)::rest) := by
  unfold Decisive check at h ⊢
  cases hrun : decideFuel fuel
      ((Term.var x,Term.symbol a)::rest) with
  | solved μ cert =>
      simp [decideFuel, hrun, status]
  | impossible ref =>
      simp [decideFuel, hrun, status]
  | exhausted =>
      simp [status, hrun] at h

theorem orient_pair (fuel x : Nat) (a b : Term Symbol)
    (rest : List (Equation Symbol))
    (h : Decisive fuel ((Term.var x,Term.pair a b)::rest)) :
    Decisive (fuel+1) ((Term.pair a b,Term.var x)::rest) := by
  unfold Decisive check at h ⊢
  cases hrun : decideFuel fuel
      ((Term.var x,Term.pair a b)::rest) with
  | solved μ cert =>
      simp [decideFuel, hrun, status]
  | impossible ref =>
      simp [decideFuel, hrun, status]
  | exhausted =>
      simp [status, hrun] at h

theorem pair (fuel : Nat) (a b c d : Term Symbol)
    (rest : List (Equation Symbol))
    (hne : Term.pair a b ≠ Term.pair c d)
    (h : Decisive fuel ((a,c)::(b,d)::rest)) :
    Decisive (fuel+1)
      ((Term.pair a b,Term.pair c d)::rest) := by
  unfold Decisive check at h ⊢
  cases hrun : decideFuel fuel ((a,c)::(b,d)::rest) with
  | solved μ cert =>
      simp [decideFuel, hne, hrun, status]
  | impossible ref =>
      simp [decideFuel, hne, hrun, status]
  | exhausted =>
      simp [status, hrun] at h

end UnificationFuelLifting
end TranscendentalSyntax
