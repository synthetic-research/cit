import TranscendentalSyntax.Terms.Unification.Fuel.FuelThreshold

/-!
# Study 21 — Stable answers beyond the sufficient-fuel threshold

The solver's soundness theorems exclude disagreement between two
decisive runs: if one yields a principal solution, no other can
produce a valid refutation; conversely if one yields a refutation,
none can return a genuine solution.

Together with the monotonic non-exhaustion theorem, this proves
that **the exact success/refutation status** is unchanged at
all larger fuel levels. Principal substitutions themselves need
not be syntactically equal; the theorem concerns their certified
semantic outcome.
-/

namespace TranscendentalSyntax
namespace UnificationStableStatus

universe u
variable {Symbol : Type u} [DecidableEq Symbol]

open FiniteUnification UnificationDecision
open UnificationFuelLifting UnificationFuelThreshold

/-- Once a finite equation system is decided, the three-way status
    cannot change at any greater fuel value. -/
theorem check_stable (eqs : List (Equation Symbol))
    (fuel later : Nat) (hle : fuel ≤ later)
    (h : Decisive fuel eqs) :
    check later eqs = check fuel eqs := by
  have hn : Decisive later eqs := by
    have heq : fuel + (later-fuel) = later := by omega
    rw [←heq]
    exact decisive_add fuel (later-fuel) eqs h
  unfold Decisive UnificationDecision.check at h hn
  unfold UnificationDecision.check
  cases hr1 : decideFuel fuel eqs with
  | solved μ cert =>
      cases hr2 : decideFuel later eqs with
      | solved ν other =>
          simp [status]
      | impossible refutation =>
          exact False.elim
            (refutation μ (Derivation.principal cert).1)
      | exhausted =>
          simp [status,hr2] at hn
  | impossible refutation =>
      cases hr2 : decideFuel later eqs with
      | solved ν cert =>
          exact False.elim
            (refutation ν (Derivation.principal cert).1)
      | impossible other =>
          simp [status]
      | exhausted =>
          simp [status,hr2] at hn
  | exhausted =>
      simp [status,hr1] at h

/-- Every finite input has a *permanent* final status once a
    sufficiently high fuel level is reached. -/
theorem exists_stable_status (eqs : List (Equation Symbol)) :
    ∃ threshold : Nat, ∀ fuel : Nat, threshold ≤ fuel →
      check fuel eqs = check threshold eqs ∧
      check fuel eqs ≠ Status.outOfFuel := by
  obtain ⟨threshold,hthreshold⟩ :=
    exists_sufficient_threshold eqs
  refine ⟨threshold,?_⟩
  intro fuel hle
  exact ⟨check_stable eqs threshold fuel hle
      (hthreshold threshold (Nat.le_refl threshold)),
    hthreshold fuel hle⟩

end UnificationStableStatus
end TranscendentalSyntax
