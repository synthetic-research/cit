import TranscendentalSyntax.Interactions.Invariance

/-!
# Equations between variables

When both sides of every equation are variables, unification is trivial.

* **Equations between variables are solvable** (`FiniteUnification.solves_const_of_vars`): the
  substitution that sends every variable to one term solves them.
* **A principal unifier of equations between variables sends every variable to a variable**
  (`FiniteUnification.Principal.eq_var_of_vars`). It factors the substitution that sends every
  variable to the variable `0`, and only a variable has a variable as an instance
  (`Term.eq_var_of_subst_eq_var`).
* Literals with opposite signs, the same symbol and variable arguments are complementary
  (`Literal.complementary_of_vars`).

For interactions: when the argument of every literal of a programme is a variable
(`Interaction.VarArgs`), the equations of every interaction are between variables
(`Interaction.equations_vars`). So every interaction is solvable
(`Interaction.solvable_of_varArgs`), its unifier sends every variable to a variable
(`Interaction.unifier_var_of_varArgs`), and every literal of its resolvent has a variable as its
argument (`Interaction.resolvent_varArgs`).

No source statement is proved here. These lemmas serve examples with variables, such as
`Examples/Staging/WitnessSymmetryBySymbols.lean`.
-/

namespace TranscendentalSyntax

universe u v

variable {Symbol : Type v}

/-- **Only a variable has a variable as an instance.** -/
theorem Term.eq_var_of_subst_eq_var {t : Term Symbol} {θ : Nat → Term Symbol} {v : Nat}
    (h : t.subst θ = .var v) : ∃ u, t = .var u := by
  cases t with
  | var u => exact ⟨u, rfl⟩
  | symbol s => simp at h
  | pair t₁ t₂ => simp at h

namespace FiniteUnification

/-- Both sides of every equation are variables. -/
def BetweenVars (eqs : List (Equation Symbol)) : Prop :=
  ∀ e ∈ eqs, (∃ u, e.1 = .var u) ∧ ∃ v, e.2 = .var v

/-- **Equations between variables are solvable**: sending every variable to one term solves
them. -/
theorem solves_const_of_vars {eqs : List (Equation Symbol)} (h : BetweenVars eqs)
    (t : Term Symbol) : Solves eqs fun _ => t := by
  intro e he
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h e he
  rw [hu, hv]
  simp

/-- **A principal unifier of equations between variables sends every variable to a
variable.** -/
theorem Principal.eq_var_of_vars {eqs : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (hμ : Principal eqs μ) (h : BetweenVars eqs) (x : Nat) : ∃ u, μ x = .var u := by
  obtain ⟨θ, hθ⟩ := hμ.2 (fun _ => .var 0) (solves_const_of_vars h _)
  exact Term.eq_var_of_subst_eq_var (hθ x).symm

end FiniteUnification

/-- **Literals with opposite signs, the same symbol and variable arguments are
complementary.** -/
theorem Literal.complementary_of_vars {x y : Literal Symbol} (hs : x.sign ≠ y.sign)
    (ha : x.symbol = y.symbol) (hx : ∃ w, x.arg = .var w) (hy : ∃ u, y.arg = .var u) :
    x.Complementary y := by
  obtain ⟨w, hw⟩ := hx
  obtain ⟨u, hu⟩ := hy
  exact ⟨hs, ha, Term.var, fun _ => .var w, by rw [hw, hu]; simp⟩

namespace Interaction

open FiniteUnification

variable {ι : Type u}

/-- The argument of every literal of the programme is a variable. -/
def VarArgs (P : ι → Clause Symbol) : Prop :=
  ∀ (i : ι) (k : Nat) (a : Literal Symbol), (P i)[k]? = some (Item.literal a) → ∃ v, a.arg = .var v

variable {P : ι → Clause Symbol}

theorem argument_eq_var (hP : VarArgs P) {δ : Interaction ι} {o : Occurrence} {s : Term Symbol}
    (h : δ.argument P o = some s) : ∃ u, s = .var u := by
  unfold argument at h
  cases hl : δ.literal P o with
  | none => simp [hl] at h
  | some a =>
    simp only [hl, Option.map_some, Option.some.injEq] at h
    obtain ⟨i, -, hk⟩ := item_eq_some.1 (literal_eq_some.1 hl)
    obtain ⟨w, hw⟩ := hP i o.pos a hk
    exact ⟨slot o.inst w, by rw [← h, hw]; rfl⟩

/-- With variable arguments, the equations of an interaction are between variables. -/
theorem equations_vars (hP : VarArgs P) (δ : Interaction ι) : BetweenVars (δ.equations P) := by
  intro e he
  obtain ⟨l, -, h₁, h₂⟩ := mem_equations.1 he
  exact ⟨argument_eq_var hP h₁, argument_eq_var hP h₂⟩

/-- **With variable arguments, every interaction is solvable.** -/
theorem solvable_of_varArgs (hP : VarArgs P) (δ : Interaction ι) : δ.Solvable P :=
  ⟨fun _ => .var 0, solves_const_of_vars (equations_vars hP δ) _⟩

variable [DecidableEq Symbol]

/-- **With variable arguments, the unifier sends every variable to a variable.** -/
theorem unifier_var_of_varArgs (hP : VarArgs P) (δ : Interaction ι) :
    ∃ μ, δ.unifier P = some μ ∧ ∀ x, ∃ u, μ x = .var u := by
  obtain ⟨μ, hμ⟩ := solvable_iff_unifier.1 (solvable_of_varArgs hP δ)
  exact ⟨μ, hμ, (unifier_principal hμ).eq_var_of_vars (equations_vars hP δ)⟩

/-- **With variable arguments, the literals of a resolvent have variable arguments.** -/
theorem resolvent_varArgs (hP : VarArgs P) (δ : Interaction ι) {x : Literal Symbol}
    (hx : Item.literal x ∈ δ.resolvent P) : ∃ v, x.arg = .var v := by
  obtain ⟨μ, hμ, hvar⟩ := unifier_var_of_varArgs hP δ
  rw [resolvent, hμ, Option.getD_some, resolventWith, List.mem_filterMap] at hx
  obtain ⟨o, -, ho⟩ := hx
  cases hy : δ.item P o with
  | none => simp [hy] at ho
  | some y =>
    rw [hy, Option.map_some, Option.some.injEq] at ho
    cases y with
    | term t => simp [Item.rename, Item.subst] at ho
    | literal a =>
      simp only [Item.rename, Item.subst, Item.literal.injEq] at ho
      subst ho
      obtain ⟨i, -, hk⟩ := item_eq_some.1 hy
      obtain ⟨w, hw⟩ := hP i o.pos a hk
      obtain ⟨u, hu⟩ := hvar (slot o.inst w)
      exact ⟨u, by simp [Literal.subst, hw, hu]⟩

end Interaction

end TranscendentalSyntax
