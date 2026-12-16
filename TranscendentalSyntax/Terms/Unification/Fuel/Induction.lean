import TranscendentalSyntax.Terms.Unification.Termination

/-!
# Study 21 — Well-founded induction over finite unification states

The termination rank is a lexicographic triple of natural numbers.
The relation is proved well-founded even though substitution can
duplicate terms: elimination decreases its highest-priority distinct-
variable count and never introduces a new variable.

The state records an upper bound on all variable identifiers, an
invariant maintained by the individual reduction rules.
-/

namespace TranscendentalSyntax
namespace UnificationInduction

universe u
variable {Symbol : Type u}

open FiniteUnification UnificationProgress UnificationTermination

/-- Well-founded induction with preservation of the finite variable
    identifier bound baked into the recursive hypothesis. -/
theorem bounded_state_induction
    (N : Nat)
    (P : ∀ eqs : List (Equation Symbol), Within N eqs → Prop)
    (step : ∀ (eqs : List (Equation Symbol)) (h : Within N eqs),
      (∀ (child : List (Equation Symbol)) (hc : Within N child),
        StateLess N child eqs → P child hc) →
      P eqs h) :
    ∀ (eqs : List (Equation Symbol)) (h : Within N eqs),
      P eqs h := by
  let State := { eqs : List (Equation Symbol) // Within N eqs }
  have wf : WellFounded (fun a b : State =>
      StateLess N a.val b.val) := by
    exact InvImage.wf (fun s : State => s.val)
      (state_wellFounded (Symbol := Symbol) N)
  have all : ∀ s : State, P s.val s.property :=
    wf.fix (fun s rec =>
      step s.val s.property
        (fun child hc hlt => rec ⟨child,hc⟩ hlt))
  intro eqs h
  exact all ⟨eqs,h⟩

end UnificationInduction
end TranscendentalSyntax
