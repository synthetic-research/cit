import TranscendentalSyntax.Terms.Unification.Fuel.FuelLifting
import TranscendentalSyntax.Terms.Unification.Fuel.Induction

/-!
# Study 21 — Every finite first-order system has sufficient decision fuel

The well-founded progress rank gives a finite derivation depth even
when variable elimination duplicates terms. The executable solver
therefore cannot exhaust its fuel indefinitely: for EVERY finite system
there exists some fuel at which it returns either a principal unifier or
a sound impossibility certificate.

This theorem establishes eventual decisiveness, not yet a concrete
closed-form numeric bound, nor a proof that all larger fuel values
necessarily give identical results.
-/

namespace TranscendentalSyntax
namespace UnificationFuel

universe u
variable {Symbol : Type u} [DecidableEq Symbol]

open FiniteUnification UnificationProgress UnificationTermination
open UnificationDecision ExecutableUnifier UnificationFuelLifting
open UnificationInduction

/-- Under any valid finite variable-index bound, the actual executable
    decision will produce a decisive answer at some finite fuel level. -/
theorem exists_decisive_within (N : Nat)
    (eqs : List (Equation Symbol))
    (hwithin : Within N eqs) :
    ∃ fuel : Nat, Decisive fuel eqs := by
  refine (bounded_state_induction N
    (fun eqs _ => ∃ fuel, Decisive fuel eqs) ?_) eqs hwithin
  intro equations hwithin ih
  cases equations with
  | nil =>
      refine ⟨1,?_⟩
      simp [Decisive,check,status,decideFuel]
  | cons equation rest =>
      rcases equation with ⟨lhs,rhs⟩
      by_cases heq : lhs = rhs
      · subst rhs
        have hc : Within N rest :=
          within_tail N lhs rest hwithin
        obtain ⟨fuel,hfuel⟩ :=
          ih rest hc (reflexive_smaller N lhs rest)
        exact ⟨fuel+1,
          UnificationFuelLifting.reflexive fuel lhs rest hfuel⟩
      · cases lhs with
        | var x =>
            by_cases habs : absentB x rhs = true
            · have hx : x < N :=
                hwithin x (seen_pivot x rhs rest)
              have hc : Within N
                  (transform (Term.single x rhs) rest) :=
                within_eliminate N x rhs rest hwithin
              have hlt :
                  StateLess N (transform (Term.single x rhs) rest)
                    ((Term.var x,rhs)::rest) :=
                eliminate_smaller N x rhs rest
                  ((absentB_iff x rhs).mp habs) hx
              obtain ⟨fuel,hfuel⟩ := ih _ hc hlt
              exact ⟨fuel+1,
                UnificationFuelLifting.eliminate
                  fuel x rhs rest habs hfuel⟩
            · refine ⟨1,?_⟩
              simp [Decisive,check,status,decideFuel,heq,habs]
        | symbol a =>
            cases rhs with
            | var x =>
                have hc : Within N
                    ((Term.var x,Term.symbol a)::rest) :=
                  within_flip N x (Term.symbol a) rest hwithin
                obtain ⟨fuel,hfuel⟩ :=
                  ih _ hc (orient_symbol_smaller N x a rest)
                exact ⟨fuel+1,
                  UnificationFuelLifting.orient_symbol
                    fuel x a rest hfuel⟩
            | symbol b =>
                refine ⟨1,?_⟩
                simp [Decisive,check,status,decideFuel,heq]
            | pair b c =>
                refine ⟨1,?_⟩
                simp [Decisive,check,status,decideFuel]
        | pair a b =>
            cases rhs with
            | var x =>
                have hc : Within N
                    ((Term.var x,Term.pair a b)::rest) :=
                  within_flip N x (Term.pair a b) rest hwithin
                obtain ⟨fuel,hfuel⟩ :=
                  ih _ hc (orient_pair_smaller N x a b rest)
                exact ⟨fuel+1,
                  UnificationFuelLifting.orient_pair
                    fuel x a b rest hfuel⟩
            | symbol c =>
                refine ⟨1,?_⟩
                simp [Decisive,check,status,decideFuel]
            | pair c d =>
                have hc : Within N ((a,c)::(b,d)::rest) :=
                  within_pair N a b c d rest hwithin
                obtain ⟨fuel,hfuel⟩ :=
                  ih _ hc (pair_smaller N a b c d rest)
                exact ⟨fuel+1,
                  UnificationFuelLifting.pair
                    fuel a b c d rest heq hfuel⟩

/-- No finite equation system can remain inconclusive at every finite
    fuel level: every such system eventually produces an MGU or a
    mathematically certified refutation. -/
theorem exists_decisive (eqs : List (Equation Symbol)) :
    ∃ fuel : Nat, Decisive fuel eqs := by
  obtain ⟨N,hN⟩ := exists_within eqs
  exact exists_decisive_within N eqs hN

set_option linter.extra.unusedDecidableInType false in
/-- A finite complete answer is a disjunction of a principality
    certificate and a refutation. The cases are mutually exclusive
    by the prior soundness results. -/
theorem principal_or_unsatisfiable
    (eqs : List (Equation Symbol)) :
    (∃ μ : Nat → Term Symbol, Principal eqs μ) ∨
      UnificationObstructions.Unsatisfiable eqs := by
  obtain ⟨fuel,hfuel⟩ := exists_decisive eqs
  unfold Decisive check at hfuel
  cases hrun : decideFuel fuel eqs with
  | solved μ h =>
      exact Or.inl ⟨μ,Derivation.principal h⟩
  | impossible h =>
      exact Or.inr h
  | exhausted =>
      simp [status,hrun] at hfuel

end UnificationFuel
end TranscendentalSyntax
