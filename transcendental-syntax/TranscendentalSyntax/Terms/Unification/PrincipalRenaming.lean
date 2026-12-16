import TranscendentalSyntax.Terms.Unification.FiniteUnification

/-!
# Principal unifiers rename the variables their equations do not use

A variable is *unused* by a finite system of equations when it occurs in none of them
(`FiniteUnification.Unused`). This module proves that a principal unifier `μ` of the system can
be undone on its unused variables: some substitution `θ` sends `μ v` back to the variable `v`
for every unused `v` (`Principal.undo_unused`). So `μ` maps each unused variable to a variable
(`Principal.var_of_unused`), and distinct unused variables to distinct variables
(`Principal.injective_unused`).

The proof: change `μ` to the identity on the unused variables. The result agrees with `μ` on
every variable of the equations (`Term.subst_congr_of_absent`), so it still solves them, and by
principality it factors through `μ`. On an unused variable the factorisation reads
`(μ v).subst θ = v`, and a term that a substitution sends to a variable is a variable. This last
step is the argument of `subst_eq_of_subst_subst_eq` (`Sources/RankedTerms.lean`), there for
every variable of a term.

Also proved: renaming a term by `f` leaves a variable `v` absent when `f` sends no variable of the
term to `v` (`Term.absent_subst_var`), and a term that every substitution fixes has no variable
(`Term.absent_of_forall_subst_eq`).

No source statement is proved here. The paper's proof of its Proposition 4.16 (`prop:hbr`, item
F44 of its appendix on Lean declarations) uses `Principal.undo_unused`: "the principal solution
`u_κ` can be taken to fix these variables" (`Staging/Instantiation.lean`).
-/

namespace TranscendentalSyntax

universe u

variable {Symbol : Type u}

namespace Term

/-- Two substitutions that agree on the variables of a term agree on the term. -/
theorem subst_congr_of_absent {ρ σ : Nat → Term Symbol} :
    ∀ {t : Term Symbol}, (∀ v, ¬ Absent v t → ρ v = σ v) → t.subst ρ = t.subst σ
  | .var x, h => h x fun hx => hx rfl
  | .symbol _, _ => rfl
  | .pair a b, h => by
      have ha := subst_congr_of_absent (t := a) fun v hv => h v fun hab => hv hab.1
      have hb := subst_congr_of_absent (t := b) fun v hv => h v fun hab => hv hab.2
      simp only [subst_pair, ha, hb]

/-- Renaming the variables of a term by `f` leaves `v` absent when `f` sends no variable of the
term to `v`. -/
theorem absent_subst_var {f : Nat → Nat} {v : Nat} :
    ∀ {t : Term Symbol}, (∀ z, ¬ Absent z t → f z ≠ v) →
      Absent v (t.subst fun z => .var (f z))
  | .var x, h => h x fun hx => hx rfl
  | .symbol _, _ => trivial
  | .pair a b, h =>
      ⟨absent_subst_var (t := a) fun z hz => h z fun hab => hz hab.1,
        absent_subst_var (t := b) fun z hz => h z fun hab => hz hab.2⟩

/-- A term that every substitution fixes has no variable. -/
theorem absent_of_forall_subst_eq (v : Nat) :
    ∀ {t : Term Symbol}, (∀ ρ : Nat → Term Symbol, t.subst ρ = t) → Absent v t
  | .var x, h => by
      have := h fun _ => .pair (.var x) (.var x)
      cases this
  | .symbol _, _ => trivial
  | .pair a b, h => by
      have hab : ∀ ρ : Nat → Term Symbol, a.subst ρ = a ∧ b.subst ρ = b := fun ρ => by
        have := h ρ
        simp only [subst_pair, pair.injEq] at this
        exact this
      exact ⟨absent_of_forall_subst_eq v fun ρ => (hab ρ).1,
        absent_of_forall_subst_eq v fun ρ => (hab ρ).2⟩

end Term

namespace FiniteUnification

/-- The variable `v` is unused by the equations `eqs`: it occurs in none of them. -/
def Unused (v : Nat) (eqs : List (Equation Symbol)) : Prop :=
  ∀ e ∈ eqs, Term.Absent v e.1 ∧ Term.Absent v e.2

/-- **A principal unifier can be undone on the unused variables.** Some substitution `θ` sends
`μ v` back to `v` for every variable `v` that the equations do not use. -/
theorem Principal.undo_unused {eqs : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (h : Principal eqs μ) :
    ∃ θ : Nat → Term Symbol, ∀ v, Unused v eqs → (μ v).subst θ = .var v := by
  classical
  let ν : Nat → Term Symbol := fun v => if Unused v eqs then .var v else μ v
  have hν : ∀ e ∈ eqs, ∀ t, (t = e.1 ∨ t = e.2) → t.subst ν = t.subst μ := by
    intro e he t ht
    refine Term.subst_congr_of_absent fun v hv => ?_
    have hnot : ¬ Unused v eqs := fun hu => by
      rcases ht with rfl | rfl
      · exact hv (hu e he).1
      · exact hv (hu e he).2
    simp only [ν, hnot, ↓reduceIte]
  have hsol : Solves eqs ν := by
    intro e he
    rw [hν e he e.1 (Or.inl rfl), hν e he e.2 (Or.inr rfl)]
    exact h.1 e he
  obtain ⟨θ, hθ⟩ := h.2 ν hsol
  refine ⟨θ, fun v hv => ?_⟩
  have := hθ v
  simp only [ν, hv, ↓reduceIte] at this
  exact this.symm

/-- **A principal unifier maps each unused variable to a variable**, which a single
substitution `θ` sends back. -/
theorem Principal.var_of_unused {eqs : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (h : Principal eqs μ) :
    ∃ θ : Nat → Term Symbol, ∀ v, Unused v eqs → ∃ w, μ v = .var w ∧ θ w = .var v := by
  obtain ⟨θ, hθ⟩ := h.undo_unused
  refine ⟨θ, fun v hv => ?_⟩
  have hv' := hθ v hv
  cases hμ : μ v with
  | var w =>
      rw [hμ] at hv'
      exact ⟨w, rfl, hv'⟩
  | symbol a =>
      rw [hμ] at hv'
      cases hv'
  | pair a b =>
      rw [hμ] at hv'
      cases hv'

/-- **A principal unifier is injective on the unused variables.** -/
theorem Principal.injective_unused {eqs : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (h : Principal eqs μ) {v v' : Nat} (hv : Unused v eqs) (hv' : Unused v' eqs)
    (he : μ v = μ v') : v = v' := by
  obtain ⟨θ, hθ⟩ := h.undo_unused
  have h₁ := hθ v hv
  rw [he, hθ v' hv'] at h₁
  cases h₁
  rfl

end FiniteUnification

end TranscendentalSyntax
