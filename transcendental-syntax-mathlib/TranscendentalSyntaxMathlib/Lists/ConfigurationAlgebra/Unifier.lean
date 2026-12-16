import Mathlib.Data.Finset.Union
import TranscendentalSyntax.Terms.Unification.TotalExecutableUnifier
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Configuration

/-!
# Tidy unifiers

The contraction paper at a38b294d, Section 2: Fact 2.5 (tidy unifiers), and the lemma behind the
well-definedness remark after Definition 2.6 (any two principal unifiers act on finitely many terms
as the same substitution up to a renaming, `exists_perm_of_principal`).

Systems of equations are the core's lists `FiniteUnification.Equation`, and principal unifiers the
core's `FiniteUnification.Principal`. A variable is *used* by a system (`UsedIn`) when it occurs in
one of its equations. A unifier is *tidy* (`Tidy`) when it fixes every variable the system does not
use and its values on the used variables have only used variables.

* **Fact 2.5(1)** (`exists_tidy_principal`): a solvable system has a tidy principal unifier. The
  core's total unification algorithm (`TotalExecutableUnifier.solve`) returns, for a solvable
  system, a derivation of a principal unifier; every derivation produces a tidy one
  (`tidy_of_derivation`).
* **Fact 2.5(2)** (`tidy_unique`): two tidy principal unifiers differ by a permutation of the
  variables that fixes every variable outside the system.

Fact 2.7 (staged unification) is the core's `FiniteUnification.Principal.factor_append` (item 1),
`FiniteUnification.Principal.compose_append` and `FiniteUnification.Principal.solvable_append_iff`
(item 2), for systems as lists; principality depends only on which equations a system contains
(`FiniteUnification.principal_congr_mem`). The later modules use them directly.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification

universe u

variable {Symbol : Type u}

/-! ## Terms -/

/-- The occurs check and the list of variables agree. -/
theorem absent_iff_not_mem_vars {x : ℕ} : ∀ {t : Term Symbol}, Term.Absent x t ↔ x ∉ t.vars
  | .var y => by
      simp only [Term.Absent, Term.vars, List.mem_singleton]
      exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
  | .symbol _ => by simp [Term.Absent, Term.vars]
  | .pair a b => by
      simp only [Term.Absent, Term.vars, List.mem_append, not_or]
      exact and_congr absent_iff_not_mem_vars absent_iff_not_mem_vars

/-- A term that a substitution fixes has each of its variables fixed. -/
theorem subst_var_of_subst_eq_self {ρ : ℕ → Term Symbol} :
    ∀ {t : Term Symbol}, t.subst ρ = t → ∀ y ∈ t.vars, ρ y = .var y
  | .var x, h, y, hy => by
      simp only [Term.vars, List.mem_singleton] at hy
      subst hy
      exact h
  | .symbol _, _, y, hy => by simp [Term.vars] at hy
  | .pair a b, h, y, hy => by
      simp only [Term.subst, Term.pair.injEq] at h
      simp only [Term.vars, List.mem_append] at hy
      rcases hy with hy | hy
      · exact subst_var_of_subst_eq_self h.1 y hy
      · exact subst_var_of_subst_eq_self h.2 y hy

/-- Renaming a term by a function on variables. -/
theorem Term.rename_eq_subst (f : ℕ → ℕ) (t : Term Symbol) :
    t.rename f = t.subst fun x => .var (f x) := rfl

/-! ## Variables of a system -/

/-- The variable `x` is *used* by the system `E`: it occurs in one of its equations. -/
def UsedIn (x : ℕ) (E : List (Equation Symbol)) : Prop :=
  ∃ q ∈ E, x ∈ q.1.vars ∨ x ∈ q.2.vars

theorem usedIn_cons {x : ℕ} {q : Equation Symbol} {E : List (Equation Symbol)} :
    UsedIn x (q :: E) ↔ (x ∈ q.1.vars ∨ x ∈ q.2.vars) ∨ UsedIn x E := by
  simp [UsedIn]

theorem usedIn_congr_mem {x : ℕ} {E E' : List (Equation Symbol)} (h : ∀ q, q ∈ E ↔ q ∈ E') :
    UsedIn x E ↔ UsedIn x E' := by
  simp only [UsedIn, h]

/-- The used variables of a system, as a finite set. -/
noncomputable def usedVars (E : List (Equation Symbol)) : Finset ℕ :=
  (E.flatMap fun q => q.1.vars ++ q.2.vars).toFinset

theorem mem_usedVars {x : ℕ} {E : List (Equation Symbol)} : x ∈ usedVars E ↔ UsedIn x E := by
  simp [usedVars, UsedIn]

/-- Two unifiers that agree on the used variables are unifiers together. -/
theorem solves_congr_used {E : List (Equation Symbol)} {ρ ρ' : ℕ → Term Symbol}
    (h : ∀ x, UsedIn x E → ρ x = ρ' x) : Solves E ρ ↔ Solves E ρ' := by
  have key : ∀ q ∈ E, q.1.subst ρ = q.1.subst ρ' ∧ q.2.subst ρ = q.2.subst ρ' := fun q hq =>
    ⟨Term.subst_congr fun x hx => h x ⟨q, hq, .inl hx⟩,
      Term.subst_congr fun x hx => h x ⟨q, hq, .inr hx⟩⟩
  constructor
  · intro hρ q hq
    rw [← (key q hq).1, ← (key q hq).2]
    exact hρ q hq
  · intro hρ q hq
    rw [(key q hq).1, (key q hq).2]
    exact hρ q hq

/-! ## Tidy unifiers -/

/-- A substitution is *tidy* for a system (Fact 2.5(1)) when it fixes every variable the system
does not use, and its values on the used variables have only used variables. -/
def Tidy (E : List (Equation Symbol)) (θ : ℕ → Term Symbol) : Prop :=
  (∀ x, ¬ UsedIn x E → θ x = .var x) ∧ ∀ x, UsedIn x E → ∀ y ∈ (θ x).vars, UsedIn y E

/-- Tidiness passes to a system that uses more variables. -/
theorem Tidy.mono {E E' : List (Equation Symbol)} {θ : ℕ → Term Symbol} (h : Tidy E θ)
    (hE : ∀ x, UsedIn x E → UsedIn x E') : Tidy E' θ := by
  refine ⟨fun x hx => h.1 x fun hx' => hx (hE x hx'), fun x hx y hy => ?_⟩
  by_cases hxE : UsedIn x E
  · exact hE y (h.2 x hxE y hy)
  · rw [h.1 x hxE] at hy
    simp only [Term.vars, List.mem_singleton] at hy
    exact hy ▸ hx

/-- The variables of the system after the elimination step `x ↦ rhs`. -/
theorem usedIn_transform_single {x z : ℕ} {rhs : Term Symbol} {E : List (Equation Symbol)}
    (hx : Term.Absent x rhs) (hz : UsedIn z (transform (Term.single x rhs) E)) :
    z ≠ x ∧ UsedIn z ((.var x, rhs) :: E) := by
  obtain ⟨q', hq', hzq⟩ := hz
  simp only [transform, List.mem_map] at hq'
  obtain ⟨q, hq, rfl⟩ := hq'
  have hside : ∀ t : Term Symbol, (t = q.1 ∨ t = q.2) →
      z ∈ (t.subst (Term.single x rhs)).vars → z ≠ x ∧ UsedIn z ((.var x, rhs) :: E) := by
    intro t ht hzt
    obtain ⟨w, hw, hzw⟩ := Term.mem_vars_subst.1 hzt
    by_cases hwx : w = x
    · subst hwx
      rw [Term.single_self] at hzw
      refine ⟨fun hzx => absent_iff_not_mem_vars.1 hx (hzx ▸ hzw), usedIn_cons.2 (.inl (.inr hzw))⟩
    · rw [Term.single_other x w rhs hwx] at hzw
      simp only [Term.vars, List.mem_singleton] at hzw
      subst hzw
      refine ⟨hwx, usedIn_cons.2 (.inr ⟨q, hq, ?_⟩)⟩
      rcases ht with rfl | rfl
      · exact .inl hw
      · exact .inr hw
  rcases hzq with h | h
  · exact hside q.1 (.inl rfl) h
  · exact hside q.2 (.inr rfl) h

/-- Every unification derivation produces a tidy unifier. -/
theorem tidy_of_derivation {E : List (Equation Symbol)} {μ : ℕ → Term Symbol}
    (h : Derivation E μ) : Tidy E μ := by
  induction h with
  | empty => exact ⟨fun _ _ => rfl, fun x hx => by simp [UsedIn] at hx⟩
  | reflexive t rest ih =>
      exact ih.mono fun x hx => usedIn_cons.2 (.inr hx)
  | orient t x rest ih =>
      refine ih.mono fun y hy => ?_
      rcases usedIn_cons.1 hy with hy | hy
      · exact usedIn_cons.2 (.inl hy.symm)
      · exact usedIn_cons.2 (.inr hy)
  | pair a b c d rest ih =>
      refine ih.mono fun y hy => ?_
      rcases usedIn_cons.1 hy with hy | hy
      · rcases hy with hy | hy
        · exact usedIn_cons.2 (.inl (.inl (List.mem_append_left _ hy)))
        · exact usedIn_cons.2 (.inl (.inr (List.mem_append_left _ hy)))
      · rcases usedIn_cons.1 hy with hy | hy
        · rcases hy with hy | hy
          · exact usedIn_cons.2 (.inl (.inl (List.mem_append_right _ hy)))
          · exact usedIn_cons.2 (.inl (.inr (List.mem_append_right _ hy)))
        · exact usedIn_cons.2 (.inr hy)
  | @eliminate x rhs eqs ν habs rest ih =>
      have hxE : UsedIn x ((.var x, rhs) :: eqs) := usedIn_cons.2 (.inl (.inl (by simp [Term.vars])))
      refine ⟨fun y hy => ?_, fun y hy z hz => ?_⟩
      · have hyx : y ≠ x := fun h => hy (h ▸ hxE)
        have hyT : ¬ UsedIn y (transform (Term.single x rhs) eqs) := fun h =>
          hy (usedIn_transform_single habs h).2
        change (Term.single x rhs y).subst ν = .var y
        rw [Term.single_other x y rhs hyx]
        exact ih.1 y hyT
      · change z ∈ ((Term.single x rhs y).subst ν).vars at hz
        by_cases hyx : y = x
        · subst hyx
          rw [Term.single_self] at hz
          obtain ⟨w, hw, hzw⟩ := Term.mem_vars_subst.1 hz
          by_cases hwT : UsedIn w (transform (Term.single y rhs) eqs)
          · exact (usedIn_transform_single habs (ih.2 w hwT z hzw)).2
          · rw [ih.1 w hwT] at hzw
            simp only [Term.vars, List.mem_singleton] at hzw
            subst hzw
            exact usedIn_cons.2 (.inl (.inr hw))
        · rw [Term.single_other x y rhs hyx] at hz
          change z ∈ (ν y).vars at hz
          by_cases hyT : UsedIn y (transform (Term.single x rhs) eqs)
          · exact (usedIn_transform_single habs (ih.2 y hyT z hz)).2
          · rw [ih.1 y hyT] at hz
            simp only [Term.vars, List.mem_singleton] at hz
            exact hz ▸ hy

/-- **Fact 2.5(1).** A solvable system has a tidy principal unifier. -/
theorem exists_tidy_principal {E : List (Equation Symbol)} (h : ∃ ρ, Solves E ρ) :
    ∃ θ, Principal E θ ∧ Tidy E θ := by
  classical
  match TotalExecutableUnifier.solve E with
  | .solved μ d => exact ⟨μ, d.principal, tidy_of_derivation d⟩
  | .impossible r =>
      obtain ⟨ρ, hρ⟩ := h
      exact absurd hρ (r ρ)

/-- A solvable system has a principal unifier. -/
theorem exists_principal {E : List (Equation Symbol)} (h : ∃ ρ, Solves E ρ) :
    ∃ θ, Principal E θ :=
  (exists_tidy_principal h).imp fun _ h => h.1

/-! ## Two principal unifiers differ by a renaming -/

/-- Two principal unifiers `θ` and `θ'` of a system: `θ' = μ ∘ θ`, and `μ` maps the variables of
the values of `θ` injectively to variables. -/
theorem principal_factor_renaming {E : List (Equation Symbol)} {θ θ' : ℕ → Term Symbol}
    (hθ : Principal E θ) (hθ' : Principal E θ') :
    ∃ (μ : ℕ → Term Symbol) (g : ℕ → ℕ), (∀ x, θ' x = (θ x).subst μ) ∧
      (∀ x, ∀ y ∈ (θ x).vars, μ y = .var (g y)) ∧
      ∀ x₁ x₂, ∀ y₁ ∈ (θ x₁).vars, ∀ y₂ ∈ (θ x₂).vars, g y₁ = g y₂ → y₁ = y₂ := by
  obtain ⟨μ, hμ⟩ := hθ.2 θ' hθ'.1
  obtain ⟨μ', hμ'⟩ := hθ'.2 θ hθ.1
  have hfix : ∀ x, ∀ y ∈ (θ x).vars, (μ y).subst μ' = .var y := by
    intro x
    refine subst_var_of_subst_eq_self ?_
    rw [← Term.subst_comp μ μ' (θ x), ← hμ x, ← hμ' x]
  let g : ℕ → ℕ := fun y => match μ y with
    | .var z => z
    | _ => y
  have hg : ∀ x, ∀ y ∈ (θ x).vars, μ y = .var (g y) ∧ μ' (g y) = .var y := by
    intro x y hy
    have h := hfix x y hy
    cases hμy : μ y with
    | var z =>
        rw [hμy] at h
        simp only [g, hμy]
        exact ⟨trivial, h⟩
    | symbol a =>
        rw [hμy] at h
        cases h
    | pair a b =>
        rw [hμy] at h
        cases h
  refine ⟨μ, g, hμ, fun x y hy => (hg x y hy).1, fun x₁ x₂ y₁ hy₁ y₂ hy₂ he => ?_⟩
  have h₁ := (hg x₁ y₁ hy₁).2
  rw [he, (hg x₂ y₂ hy₂).2] at h₁
  cases h₁
  rfl

/-- Any two principal unifiers of a system act on finitely many variables as the same substitution
followed by a permutation of the variables. -/
theorem exists_perm_of_principal {E : List (Equation Symbol)} {θ θ' : ℕ → Term Symbol}
    (hθ : Principal E θ) (hθ' : Principal E θ') (S : Finset ℕ) :
    ∃ σ : Equiv.Perm ℕ, ∀ x ∈ S, θ' x = (θ x).rename σ := by
  classical
  obtain ⟨μ, g, hμ, hg, hinj⟩ := principal_factor_renaming hθ hθ'
  let W : Finset ℕ := S.biUnion fun x => (θ x).vars.toFinset
  have hW : ∀ y ∈ W, ∃ x, y ∈ (θ x).vars := by
    intro y hy
    obtain ⟨x, -, hy⟩ := Finset.mem_biUnion.1 hy
    exact ⟨x, List.mem_toFinset.1 hy⟩
  obtain ⟨σ, hσ, -⟩ := exists_perm_extend (S := W) (V := W ∪ W.image g) (f := g)
    Finset.subset_union_left (fun y hy => Finset.mem_union_right _ (Finset.mem_image_of_mem g hy))
    (by
      intro y₁ hy₁ y₂ hy₂ he
      obtain ⟨x₁, hx₁⟩ := hW y₁ hy₁
      obtain ⟨x₂, hx₂⟩ := hW y₂ hy₂
      exact hinj x₁ x₂ y₁ hx₁ y₂ hx₂ he)
  refine ⟨σ, fun x hx => ?_⟩
  rw [hμ x, Term.rename_eq_subst]
  refine Term.subst_congr fun y hy => ?_
  rw [hg x y hy, hσ y (Finset.mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 hy⟩)]

/-- **Fact 2.5(2).** Two tidy principal unifiers of a system differ by a permutation of the
variables that fixes every variable the system does not use. -/
theorem tidy_unique {E : List (Equation Symbol)} {θ θ' : ℕ → Term Symbol}
    (hθ : Principal E θ) (ht : Tidy E θ) (hθ' : Principal E θ') (ht' : Tidy E θ') :
    ∃ ρ : Equiv.Perm ℕ, (∀ x, ¬ UsedIn x E → ρ x = x) ∧
      ∀ t : Term Symbol, t.subst θ' = (t.subst θ).rename ρ := by
  classical
  obtain ⟨μ, g, hμ, hg, hinj⟩ := principal_factor_renaming hθ hθ'
  let V := usedVars E
  let W : Finset ℕ := V.biUnion fun x => (θ x).vars.toFinset
  have hW : ∀ y ∈ W, ∃ x, UsedIn x E ∧ y ∈ (θ x).vars := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.1 hy
    exact ⟨x, mem_usedVars.1 hx, List.mem_toFinset.1 hy⟩
  obtain ⟨ρ, hρ, hρV⟩ := exists_perm_extend (S := W) (V := V) (f := g)
    (fun y hy => by
      obtain ⟨x, hx, hy⟩ := hW y hy
      exact mem_usedVars.2 (ht.2 x hx y hy))
    (fun y hy => by
      obtain ⟨x, hx, hy⟩ := hW y hy
      refine mem_usedVars.2 (ht'.2 x hx (g y) ?_)
      rw [hμ x]
      exact Term.mem_vars_subst.2 ⟨y, hy, by rw [hg x y hy]; simp [Term.vars]⟩)
    (by
      intro y₁ hy₁ y₂ hy₂ he
      obtain ⟨x₁, -, hx₁⟩ := hW y₁ hy₁
      obtain ⟨x₂, -, hx₂⟩ := hW y₂ hy₂
      exact hinj x₁ x₂ y₁ hx₁ y₂ hx₂ he)
  have hvar : ∀ x, θ' x = (θ x).rename ρ := by
    intro x
    by_cases hx : UsedIn x E
    · rw [hμ x, Term.rename_eq_subst]
      refine Term.subst_congr fun y hy => ?_
      rw [hg x y hy, hρ y (Finset.mem_biUnion.2 ⟨x, mem_usedVars.2 hx, List.mem_toFinset.2 hy⟩)]
    · rw [ht'.1 x hx, ht.1 x hx, Term.rename_eq_subst]
      simp only [Term.subst]
      rw [hρV x (fun h => hx (mem_usedVars.1 h))]
  refine ⟨ρ, fun x hx => hρV x (fun h => hx (mem_usedVars.1 h)), fun t => ?_⟩
  rw [Term.rename_eq_subst, Term.subst_comp]
  exact congrArg (fun σ => t.subst σ) (funext fun x => by rw [hvar x, Term.rename_eq_subst])

end Contraction
