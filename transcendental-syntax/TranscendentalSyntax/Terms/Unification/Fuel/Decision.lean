import TranscendentalSyntax.Terms.Unification.Obstructions
import TranscendentalSyntax.Terms.Unification.ExecutableUnifier

/-!
# Study 21 — Evidence-bearing three-way finite unification search

The original fuelled solver returns `none` both for inconsistency and
for exhaustion. This refinement returns one of three outcomes:

* a successful finite derivation and therefore a principal unifier;
* a refutation proving no substitution can solve the input;
* an explicitly inconclusive fuel-exhaustion marker.

Every reduction step transports *negative* certificates backwards,
just as the earlier derivation system transports positive certificates.
No failure is silently interpreted as mathematical inconsistency.

Fuel-independent termination and the claim that enough fuel always
produces a decisive outcome are separate obligations.
-/

namespace TranscendentalSyntax
namespace UnificationDecision

universe u
variable {Symbol : Type u}

open FiniteUnification UnificationObstructions ExecutableUnifier

/-- A decision always explains its mathematical status: successful
    unification, refuted unification, or simply too little fuel. -/
inductive Outcome (eqs : List (Equation Symbol)) where
  | solved (μ : Nat → Term Symbol) (certificate : Derivation eqs μ)
  | impossible (refutation : Unsatisfiable eqs)
  | exhausted

/-- One pass of leftmost first-order unification, with explicit
    fuel and proof-carrying positive and negative results. -/
def decideFuel [DecidableEq Symbol] :
    (fuel : Nat) → (eqs : List (Equation Symbol)) → Outcome eqs
  | 0, _ => .exhausted
  | _ + 1, [] => .solved Term.var Derivation.empty
  | fuel + 1, (lhs,rhs)::rest =>
      if hEq : lhs = rhs then
        match decideFuel fuel rest with
        | .solved μ h =>
            .solved μ (by
              subst rhs
              exact Derivation.reflexive lhs h)
        | .impossible h =>
            .impossible (by
              subst rhs
              exact unsat_reflexive lhs rest h)
        | .exhausted => .exhausted
      else
        match lhs, rhs with
        | .var x, t =>
            if hAbsent : absentB x t = true then
              match decideFuel fuel
                  (transform (Term.single x t) rest) with
              | .solved ν h =>
                  .solved (compose (Term.single x t) ν)
                    (Derivation.eliminate x t
                      ((absentB_iff x t).mp hAbsent) h)
              | .impossible h =>
                  .impossible (unsat_eliminate x t rest h)
              | .exhausted => .exhausted
            else
              .impossible (by
                have hnot : ¬ Term.Absent x t := by
                  intro hab
                  exact hAbsent ((absentB_iff x t).mpr hab)
                have hocc : Occurs x t :=
                  (occurs_iff_not_absent x t).mpr hnot
                have hne : t ≠ .var x := by
                  intro he
                  exact hEq he.symm
                exact unsat_occurs x t rest hocc hne)
        | t, .var x =>
            match decideFuel fuel ((.var x,t)::rest) with
            | .solved μ h =>
                .solved μ (Derivation.orient t x h)
            | .impossible h =>
                .impossible (unsat_flip t x rest h)
            | .exhausted => .exhausted
        | .pair a b, .pair c d =>
            match decideFuel fuel ((a,c)::(b,d)::rest) with
            | .solved μ h =>
                .solved μ (Derivation.pair a b c d h)
            | .impossible h =>
                .impossible (unsat_pair a b c d rest h)
            | .exhausted => .exhausted
        | .symbol a, .symbol b =>
            .impossible (by
              have hab : a ≠ b := by
                intro he
                apply hEq
                cases he
                rfl
              exact unsat_symbol_clash a b rest hab)
        | .symbol a, .pair b c =>
            .impossible (unsat_symbol_pair a b c rest)
        | .pair a b, .symbol c =>
            .impossible (unsat_pair_symbol a b c rest)

/-- A semantic summary of all three outcomes. This theorem is
    exhaustive even for runs which stop without deciding anything. -/
theorem outcome_certificate {eqs : List (Equation Symbol)}
    (result : Outcome eqs) :
    match result with
    | .solved μ _ => Principal eqs μ
    | .impossible _ => Unsatisfiable eqs
    | .exhausted => True := by
  cases result with
  | solved μ h => exact Derivation.principal h
  | impossible h => exact h
  | exhausted => trivial

/-- A solved outcome cannot occur for an unsatisfiable input. -/
theorem no_false_positive
    (eqs : List (Equation Symbol)) (result : Outcome eqs)
    (h : Unsatisfiable eqs) :
    ∀ μ certificate, result ≠ Outcome.solved μ certificate := by
  intro μ cert he
  subst result
  exact False.elim (h μ (Derivation.principal cert).1)

/-- A refuted outcome cannot occur for an input with a solution. -/
theorem no_false_refutation
    (eqs : List (Equation Symbol)) (result : Outcome eqs)
    (ρ : Nat → Term Symbol) (h : Solves eqs ρ) :
    ∀ certificate, result ≠ Outcome.impossible certificate := by
  intro cert he
  subst result
  exact False.elim (cert ρ h)

/-- Forgetting proofs still leaves a three-way external status.
    A caller must distinguish `outOfFuel` from `unsatisfiable`. -/
inductive Status where
  | success
  | unsatisfiable
  | outOfFuel
  deriving DecidableEq, Repr

def status {eqs : List (Equation Symbol)} (result : Outcome eqs) : Status :=
  match result with
  | .solved _ _ => .success
  | .impossible _ => .unsatisfiable
  | .exhausted => .outOfFuel

def check [DecidableEq Symbol] (fuel : Nat)
    (eqs : List (Equation Symbol)) : Status :=
  status (decideFuel fuel eqs)

end UnificationDecision
end TranscendentalSyntax
