import TranscendentalSyntax.Terms.Unification.FiniteUnification

/-!
# Study 21 — Executable, proof-producing finite first-order unification

A fuel-bounded executable implementation of the four verified
`FiniteUnification.Derivation` rules. Unlike the previous abstract
certificate system, this actually computes principal substitutions.

The result is a dependent pair of an executable substitution and a
Lean proof that its derivation is correct. By
`FiniteUnification.Derivation.principal`, every successful returned
substitution is an MGU for the *entire* original list.

Fuel exhaustion and impossible unifications both return `none` in
this first version. Thus `none` is NOT a proved unsatisfiability
verdict and fuel-independent completeness remains open.
-/

namespace TranscendentalSyntax
namespace ExecutableUnifier

universe u
variable {Symbol : Type u}

open FiniteUnification

/-- Decidable occurs check, independent of any classical choice. -/
def absentB (x : Nat) : Term Symbol → Bool
  | .var y => decide (y ≠ x)
  | .symbol _ => true
  | .pair a b => absentB x a && absentB x b

theorem absentB_iff (x : Nat) (t : Term Symbol) :
    absentB x t = true ↔ Term.Absent x t := by
  induction t with
  | var y =>
      simp [absentB, Term.Absent]
  | symbol a =>
      simp [absentB, Term.Absent]
  | pair a b ha hb =>
      simp [absentB, Term.Absent, ha, hb]

/-- A successful result carries the *entire* derivation certificate. -/
abbrev Certified (eqs : List (Equation Symbol)) :=
  { μ : Nat → Term Symbol // Derivation eqs μ }

/-- Search by the standard leftmost Martelli–Montanari-style steps.
    Branch selection uses decidable syntactic equality and the
    executable occurs check, never oracle choices. -/
def solveFuel [DecidableEq Symbol] :
    (fuel : Nat) → (eqs : List (Equation Symbol)) →
      Option (Certified eqs)
  | 0, _ => none
  | _ + 1, [] =>
      some ⟨Term.var, Derivation.empty⟩
  | fuel + 1, (lhs, rhs) :: rest =>
      if hEq : lhs = rhs then
        match solveFuel fuel rest with
        | none => none
        | some ⟨μ, hμ⟩ =>
            some ⟨μ, by
              subst rhs
              exact Derivation.reflexive lhs hμ⟩
      else
        match lhs, rhs with
        | .var x, t =>
            if hAbsent : absentB x t = true then
              match solveFuel fuel
                  (transform (Term.single x t) rest) with
              | none => none
              | some ⟨ν, hν⟩ =>
                  some ⟨compose (Term.single x t) ν,
                    Derivation.eliminate x t
                      ((absentB_iff x t).mp hAbsent) hν⟩
            else none
        | t, .var x =>
            match solveFuel fuel ((.var x, t) :: rest) with
            | none => none
            | some ⟨μ, hμ⟩ =>
                some ⟨μ, Derivation.orient t x hμ⟩
        | .pair a b, .pair c d =>
            match solveFuel fuel ((a,c) :: (b,d) :: rest) with
            | none => none
            | some ⟨μ, hμ⟩ =>
                some ⟨μ, Derivation.pair a b c d hμ⟩
        | _, _ => none

/-- The unifier can be used as an ordinary executable function,
    forgetting its erased proof certificate only at the public edge. -/
def findMGU [DecidableEq Symbol]
    (fuel : Nat) (eqs : List (Equation Symbol)) :
    Option (Nat → Term Symbol) :=
  (solveFuel fuel eqs).map Subtype.val

/-- Certified success always means a genuine most-general unifier. -/
theorem solveFuel_principal [DecidableEq Symbol]
    (fuel : Nat) (eqs : List (Equation Symbol))
    (result : Certified eqs)
    (_h : solveFuel fuel eqs = some result) :
    Principal eqs result.val := by
  exact Derivation.principal result.property

/-- Even after erasing the certificate from the API, successful
    execution can be promoted to a theorem about that very output. -/
theorem findMGU_principal [DecidableEq Symbol]
    (fuel : Nat) (eqs : List (Equation Symbol))
    (μ : Nat → Term Symbol)
    (h : findMGU fuel eqs = some μ) :
    Principal eqs μ := by
  unfold findMGU at h
  cases hrun : solveFuel fuel eqs with
  | none =>
      simp [hrun] at h
  | some result =>
      have heq : result.val = μ := by
        simpa [hrun] using h
      rw [← heq]
      exact Derivation.principal result.property

/-- Reify a finite prefix of the computed substitution for executable
    regression fixtures. `none` means failure or exhausted fuel. -/
def sampleMGU [DecidableEq Symbol] (fuel count : Nat)
    (eqs : List (Equation Symbol)) : Option (List (Term Symbol)) :=
  (findMGU fuel eqs).map fun μ => (List.range count).map μ

end ExecutableUnifier
end TranscendentalSyntax
