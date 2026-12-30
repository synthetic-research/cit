import TranscendentalSyntax.Terms.Unification.StagedUnification
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Unifier

/-!
# Principal unifiers are unique up to a renaming

Paper I (Structure) at main 34894def, Lemma 2.3 (STR-007), *Principal unifiers*. Sets of
equations are the core's lists (`FiniteUnification.Equation`), principal unifiers the core's
`FiniteUnification.Principal`, and expressions, terms or literals, the core's items (`Item`). A
renaming of a set of variables is a substitution that maps it injectively to variables, and two
families of expressions are variants when one renaming of the variables of the first carries it
onto the second (the text after Definition 2.1).

* The first sentence, `θ' = θσ` for a substitution `σ` that is a renaming of the variables of the
  terms `x[θ]`, is `principal_factor_renaming` (`Unifier.lean`): `θ' x = (θ x).subst μ` for every
  variable `x`, and `μ` sends the variables of the terms `θ x` injectively to variables.
* `principal_subst_variant`: the second sentence. For every family of expressions `(e i)_i`,
  indexed by any type, one renaming of the variables of the family `((e i)[θ])_i` carries it onto
  `((e i)[θ'])_i`.
* `principal_renameEquations_iff`: the second part of the lemma in Paper I at 78e8571e, where it
  is Lemma A.1(2). For a permutation `π` of the variables, read as a substitution, `θ` is a
  principal unifier of `E[π]` exactly when `πθ`, the substitution `x ↦ θ (π x)`, is a principal
  unifier of `E`. One direction is the core's `FiniteUnification.Principal.of_rename`.

The package declaration used is `principal_factor_renaming`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Unifier.lean`). The core declarations used
are `FiniteUnification.Equation`, `Solves`, `Principal`, `FactorsThrough`, `Principal.of_rename`,
`renameEquations` and `solves_rename_iff`; `Item`, `Item.subst`, `Item.subst_comp`, `Item.vars` and
`Item.mem_vars_subst`; and `Term`, `Term.var`, `Term.subst` and `Term.vars`.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification

universe u

variable {Symbol : Type u}

/-- **Lemma 2.3, second sentence** (Paper I). For principal unifiers `θ` and `θ'` of a system `E`
and every family of expressions `e`, indexed by any type, one renaming `σ` of the variables of the
family `((e i)[θ])_i` carries it onto `((e i)[θ'])_i`: `σ` sends each variable `y` of the family to
the variable `g y`, `g` is injective on these variables, and `(e i)[θ'] = ((e i)[θ])[σ]` for
every `i`. -/
theorem principal_subst_variant {E : List (Equation Symbol)} {θ θ' : ℕ → Term Symbol}
    (hθ : Principal E θ) (hθ' : Principal E θ') {ι : Sort*} (e : ι → Item Symbol) :
    ∃ (σ : ℕ → Term Symbol) (g : ℕ → ℕ),
      (∀ i, (e i).subst θ' = ((e i).subst θ).subst σ) ∧
      (∀ i, ∀ y ∈ ((e i).subst θ).vars, σ y = .var (g y)) ∧
      ∀ i j, ∀ y₁ ∈ ((e i).subst θ).vars, ∀ y₂ ∈ ((e j).subst θ).vars,
        g y₁ = g y₂ → y₁ = y₂ := by
  obtain ⟨μ, g, hμ, hg, hinj⟩ := principal_factor_renaming hθ hθ'
  refine ⟨μ, g, fun i => ?_, fun i y hy => ?_, fun i j y₁ hy₁ y₂ hy₂ h => ?_⟩
  · rw [Item.subst_comp]
    exact congrArg (fun ρ => (e i).subst ρ) (funext hμ)
  · obtain ⟨x, -, hx⟩ := Item.mem_vars_subst.1 hy
    exact hg x y hx
  · obtain ⟨x₁, -, hx₁⟩ := Item.mem_vars_subst.1 hy₁
    obtain ⟨x₂, -, hx₂⟩ := Item.mem_vars_subst.1 hy₂
    exact hinj x₁ x₂ y₁ hx₁ y₂ hx₂ h

/-- **Lemma A.1(2)** (Paper I at 78e8571e, *Principal unifiers*; Lemma 2.3 at main 34894def has
no second part). For a permutation `π` of the variables, read as a substitution, a substitution `θ`
is a principal unifier of `E[π]`, the system `E` with every variable `x` renamed to `π x`, exactly
when `πθ`, the substitution `x ↦ θ (π x)`, is a principal unifier of `E`. -/
theorem principal_renameEquations_iff (π : Equiv.Perm ℕ) {E : List (Equation Symbol)}
    {θ : ℕ → Term Symbol} :
    Principal (renameEquations π E) θ ↔ Principal E (fun x => θ (π x)) := by
  refine ⟨Principal.of_rename (f := ⇑π) (g := ⇑π.symm) π.symm_apply_apply, fun h => ?_⟩
  refine ⟨(solves_rename_iff π E θ).2 h.1, fun ρ hρ => ?_⟩
  obtain ⟨τ, hτ⟩ := h.2 _ ((solves_rename_iff π E ρ).1 hρ)
  exact ⟨τ, fun y => by simpa only [Equiv.apply_symm_apply] using hτ (π.symm y)⟩

end Contraction
