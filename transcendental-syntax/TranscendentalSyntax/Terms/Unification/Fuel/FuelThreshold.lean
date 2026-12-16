import TranscendentalSyntax.Terms.Unification.Fuel.FuelStability
import TranscendentalSyntax.Terms.Unification.Fuel.Fuel

/-!
# Study 21 — A stable sufficient-fuel threshold exists

Eventual decisiveness alone says there is at least one successful
budget. We prove the stronger and operationally useful statement:
once a finite first-order unification problem has a decisive outcome,
every *larger* fuel budget remains decisive.

Consequently, every finite problem has a threshold N such that all
fuel levels k >= N return either a principal solution or a sound
refutation. An explicit computable closed-form formula for N remains
outside this theorem.
-/

namespace TranscendentalSyntax
namespace UnificationFuelThreshold

universe u
variable {Symbol : Type u} [DecidableEq Symbol]

open FiniteUnification UnificationDecision ExecutableUnifier
open UnificationFuelLifting UnificationFuelStability

/-- The decisive status of a finite unification problem cannot be
    lost by adding a single unit of fuel. -/
theorem decisive_next (fuel : Nat) :
    ∀ eqs : List (Equation Symbol),
      Decisive fuel eqs → Decisive (fuel+1) eqs := by
  induction fuel with
  | zero =>
      intro eqs h
      unfold Decisive check at h
      simp [decideFuel,status] at h
  | succ k ih =>
      intro eqs h
      cases eqs with
      | nil =>
          simp [Decisive,check,decideFuel,status]
      | cons equation rest =>
          rcases equation with ⟨lhs,rhs⟩
          by_cases heq : lhs = rhs
          · subst rhs
            have hc : Decisive k rest := by
              unfold Decisive at h ⊢
              rw [check_reflexive k lhs rest] at h
              exact h
            have hnext := ih rest hc
            unfold Decisive at hnext ⊢
            rw [check_reflexive (k+1) lhs rest]
            exact hnext
          · cases lhs with
            | var x =>
                by_cases hab : absentB x rhs = true
                · have hc : Decisive k
                      (transform (Term.single x rhs) rest) := by
                    unfold Decisive at h ⊢
                    rw [check_eliminate k x rhs rest hab] at h
                    exact h
                  have hnext := ih _ hc
                  unfold Decisive at hnext ⊢
                  rw [check_eliminate (k+1) x rhs rest hab]
                  exact hnext
                · unfold Decisive
                  rw [check_bad_occurs (k+1) x rhs rest heq hab]
                  decide
            | symbol a =>
                cases rhs with
                | var x =>
                    have hc : Decisive k
                        ((Term.var x,Term.symbol a)::rest) := by
                      unfold Decisive at h ⊢
                      rw [check_orient_symbol k x a rest] at h
                      exact h
                    have hnext := ih _ hc
                    unfold Decisive at hnext ⊢
                    rw [check_orient_symbol (k+1) x a rest]
                    exact hnext
                | symbol b =>
                    have hab : a ≠ b := by
                      intro he
                      apply heq
                      cases he
                      rfl
                    unfold Decisive
                    rw [check_symbol_clash (k+1) a b rest hab]
                    decide
                | pair b c =>
                    unfold Decisive
                    rw [check_symbol_pair (k+1) a b c rest]
                    decide
            | pair a b =>
                cases rhs with
                | var x =>
                    have hc : Decisive k
                        ((Term.var x,Term.pair a b)::rest) := by
                      unfold Decisive at h ⊢
                      rw [check_orient_pair k x a b rest] at h
                      exact h
                    have hnext := ih _ hc
                    unfold Decisive at hnext ⊢
                    rw [check_orient_pair (k+1) x a b rest]
                    exact hnext
                | symbol c =>
                    unfold Decisive
                    rw [check_pair_symbol (k+1) a b c rest]
                    decide
                | pair c d =>
                    have hc : Decisive k
                        ((a,c)::(b,d)::rest) := by
                      unfold Decisive at h ⊢
                      rw [check_pair k a b c d rest heq] at h
                      exact h
                    have hnext := ih _ hc
                    unfold Decisive at hnext ⊢
                    rw [check_pair (k+1) a b c d rest heq]
                    exact hnext

theorem decisive_add (fuel extra : Nat)
    (eqs : List (Equation Symbol))
    (h : Decisive fuel eqs) :
    Decisive (fuel+extra) eqs := by
  induction extra with
  | zero =>
      simpa using h
  | succ n ih =>
      have hnext := decisive_next (fuel+n) eqs ih
      simpa only [Nat.add_succ] using hnext

/-- This is a genuine finite *threshold* rather than a one-off
    existential budget: all larger supplied budgets decide. -/
theorem exists_sufficient_threshold
    (eqs : List (Equation Symbol)) :
    ∃ threshold : Nat, ∀ fuel : Nat, threshold ≤ fuel →
      Decisive fuel eqs := by
  obtain ⟨threshold,h⟩ := UnificationFuel.exists_decisive eqs
  refine ⟨threshold,?_⟩
  intro fuel hle
  have hs : threshold + (fuel-threshold) = fuel := by omega
  rw [←hs]
  exact decisive_add threshold (fuel-threshold) eqs h

end UnificationFuelThreshold
end TranscendentalSyntax
