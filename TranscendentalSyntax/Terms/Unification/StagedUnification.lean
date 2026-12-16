import TranscendentalSyntax.Terms.Unification.FiniteUnification

/-!
# Staged unification

A finite system of equations can be solved in two stages: first a part `E₁`,
then the rest `E₂` with the first stage's principal unifier applied. This is
the paper's Fact 2.16 (`fact:F2`, item F33 of its appendix on Lean
declarations):

* `Principal.factor_append`: every solution of `E₁ ++ E₂` factors through a
  principal unifier `μ` of `E₁` (item 1);
* `Principal.compose_append`: if `τ` is a principal unifier of `transform μ E₂`,
  then `compose μ τ`, which applies `μ` and then `τ`, is a principal unifier of
  `E₁ ++ E₂` (item 2);
* `Principal.solvable_append_iff`: `E₁ ++ E₂` has a solution exactly when
  `transform μ E₂` has one.

A solution of a system depends only on which equations it contains
(`solves_congr_mem`), so the same holds of principality (`principal_congr_mem`),
and a system can be split into two parts in any order. Renaming the variables of
a system is the transformation by a substitution that sends variables to
variables; a substitution solves the renamed system exactly when its composite
with the renaming solves the original one (`solves_rename_iff`).

The paper states Fact 2.16 for sets of equations with a global solution; here a
system is a list, and a solution is a substitution of all variables, as in
`FiniteUnification`.
-/

namespace TranscendentalSyntax
namespace FiniteUnification

universe u
variable {Symbol : Type u}

/-- A solution of a system solves every system whose equations it contains. -/
theorem Solves.of_subset {E E' : List (Equation Symbol)} (h : ∀ e ∈ E, e ∈ E')
    {ρ : Nat → Term Symbol} (hρ : Solves E' ρ) : Solves E ρ :=
  fun e he => hρ e (h e he)

/-- Solving a system depends only on which equations it contains. -/
theorem solves_congr_mem {E E' : List (Equation Symbol)} (h : ∀ e, e ∈ E ↔ e ∈ E')
    (ρ : Nat → Term Symbol) : Solves E ρ ↔ Solves E' ρ :=
  ⟨Solves.of_subset fun e he => (h e).2 he, Solves.of_subset fun e he => (h e).1 he⟩

/-- Principality depends only on which equations a system contains. -/
theorem principal_congr_mem {E E' : List (Equation Symbol)} (h : ∀ e, e ∈ E ↔ e ∈ E')
    (μ : Nat → Term Symbol) : Principal E μ ↔ Principal E' μ := by
  unfold Principal
  constructor
  · rintro ⟨hμ, hfac⟩
    exact ⟨(solves_congr_mem h μ).1 hμ, fun ρ hρ => hfac ρ ((solves_congr_mem h ρ).2 hρ)⟩
  · rintro ⟨hμ, hfac⟩
    exact ⟨(solves_congr_mem h μ).2 hμ, fun ρ hρ => hfac ρ ((solves_congr_mem h ρ).1 hρ)⟩

/-- A substitution solves a concatenation exactly when it solves both parts. -/
theorem solves_append_iff (E₁ E₂ : List (Equation Symbol)) (ρ : Nat → Term Symbol) :
    Solves (E₁ ++ E₂) ρ ↔ Solves E₁ ρ ∧ Solves E₂ ρ := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h₁, h₂⟩ e he
    rcases List.mem_append.1 he with he | he
    · exact h₁ e he
    · exact h₂ e he

/-- A unifier stays a unifier after any further substitution. -/
theorem Solves.compose {E : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (h : Solves E μ) (τ : Nat → Term Symbol) : Solves E (compose μ τ) := by
  intro e he
  change Term.subst (fun x => Term.subst τ (μ x)) e.1 =
    Term.subst (fun x => Term.subst τ (μ x)) e.2
  rw [← Term.subst_comp, ← Term.subst_comp, h e he]

/-- A factorisation of substitutions extends from variables to all terms. -/
theorem FactorsThrough.subst_eq {ρ μ θ : Nat → Term Symbol}
    (h : ∀ x, ρ x = Term.subst θ (μ x)) (t : Term Symbol) :
    Term.subst ρ t = Term.subst θ (Term.subst μ t) := by
  rw [Term.subst_comp]
  exact congrArg (fun σ => Term.subst σ t) (funext h)

/-- **Fact 2.16, item 1.** Every solution of `E₁ ++ E₂` factors through a
principal unifier of `E₁`. -/
theorem Principal.factor_append {E₁ E₂ : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (hμ : Principal E₁ μ) {ρ : Nat → Term Symbol} (hρ : Solves (E₁ ++ E₂) ρ) :
    FactorsThrough ρ μ :=
  hμ.2 ρ ((solves_append_iff E₁ E₂ ρ).1 hρ).1

/-- If `ρ` factors through a unifier `μ` of `E₁` by `θ` and solves `E₂`, then `θ`
solves `transform μ E₂`. -/
theorem solves_transform_of_factor {E₂ : List (Equation Symbol)}
    {ρ μ θ : Nat → Term Symbol} (hθ : ∀ x, ρ x = Term.subst θ (μ x))
    (hρ : Solves E₂ ρ) : Solves (transform μ E₂) θ := by
  apply (solves_transform_iff E₂ μ θ).2
  exact (solves_congr E₂ hθ).1 hρ

/-- **Fact 2.16, item 2.** If `μ` is a principal unifier of `E₁` and `τ` a principal
unifier of `transform μ E₂`, then `compose μ τ` is a principal unifier of
`E₁ ++ E₂`. -/
theorem Principal.compose_append {E₁ E₂ : List (Equation Symbol)}
    {μ τ : Nat → Term Symbol} (hμ : Principal E₁ μ)
    (hτ : Principal (transform μ E₂) τ) : Principal (E₁ ++ E₂) (compose μ τ) := by
  constructor
  · exact (solves_append_iff E₁ E₂ _).2
      ⟨hμ.1.compose τ, (solves_transform_iff E₂ μ τ).1 hτ.1⟩
  · intro ρ hρ
    obtain ⟨h₁, h₂⟩ := (solves_append_iff E₁ E₂ ρ).1 hρ
    obtain ⟨θ, hθ⟩ := hμ.2 ρ h₁
    obtain ⟨θ', hθ'⟩ := hτ.2 θ (solves_transform_of_factor hθ h₂)
    refine ⟨θ', fun x => ?_⟩
    rw [hθ x]
    exact FactorsThrough.subst_eq hθ' (μ x)

/-- **Fact 2.16, solvability.** Given a principal unifier `μ` of `E₁`, the system
`E₁ ++ E₂` has a solution exactly when `transform μ E₂` has one. -/
theorem Principal.solvable_append_iff {E₁ E₂ : List (Equation Symbol)}
    {μ : Nat → Term Symbol} (hμ : Principal E₁ μ) :
    (∃ ρ, Solves (E₁ ++ E₂) ρ) ↔ ∃ ν, Solves (transform μ E₂) ν := by
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨h₁, h₂⟩ := (solves_append_iff E₁ E₂ ρ).1 hρ
    obtain ⟨θ, hθ⟩ := hμ.2 ρ h₁
    exact ⟨θ, solves_transform_of_factor hθ h₂⟩
  · rintro ⟨ν, hν⟩
    exact ⟨compose μ ν, (solves_append_iff E₁ E₂ _).2
      ⟨hμ.1.compose ν, (solves_transform_iff E₂ μ ν).1 hν⟩⟩

/-- Rename the variables of a system: the transformation by the substitution that
sends each variable `x` to the variable `f x`. -/
def renameEquations (f : Nat → Nat) (E : List (Equation Symbol)) : List (Equation Symbol) :=
  transform (fun x => .var (f x)) E

/-- A substitution solves a renamed system exactly when its composite with the
renaming solves the original system. -/
theorem solves_rename_iff (f : Nat → Nat) (E : List (Equation Symbol))
    (ρ : Nat → Term Symbol) :
    Solves (renameEquations f E) ρ ↔ Solves E (fun x => ρ (f x)) :=
  solves_transform_iff E _ ρ

/-- Under a renaming with a left inverse `g`, principality transfers: if `μ` is a
principal unifier of the renamed system, then `fun x => μ (f x)` is a principal
unifier of the original. -/
theorem Principal.of_rename {f g : Nat → Nat} (hgf : ∀ x, g (f x) = x)
    {E : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (hμ : Principal (renameEquations f E) μ) : Principal E (fun x => μ (f x)) := by
  constructor
  · exact (solves_rename_iff f E μ).1 hμ.1
  · intro ρ hρ
    have hρ' : Solves (renameEquations f E) (fun x => ρ (g x)) := by
      apply (solves_rename_iff f E _).2
      exact (solves_congr E (fun x => by simp only [hgf])).1 hρ
    obtain ⟨θ, hθ⟩ := hμ.2 _ hρ'
    refine ⟨θ, fun x => ?_⟩
    have h := hθ (f x)
    simp only [hgf] at h
    exact h

end FiniteUnification
end TranscendentalSyntax
