import TranscendentalSyntax.Terms.Unification.PrincipalRenaming

/-!
# Equations that bind fresh variables

A solvable list of equations stays solvable when equations `t = x` are added in which each `x`
is a variable that occurs in none of the old equations and in none of the left sides `t` of the
new ones, and two new equations that bind the same variable have the same left side
(`solves_append_fresh`). A solution is the old one, with each such `x` sent to the old solution's
value of its `t`.

This is the step "each new equation binds a variable that occurs nowhere else" of the proof of
Theorem 5.7(3) (LOG-052), step (b), in Paper III (Logic) at main 1bc4e5e9, and of the proof of the
theorem "Tight types at F_rec" (LOG-154), being placed in Paper III Section 5.6. No source states
it separately.
-/

namespace TranscendentalSyntax

universe u

namespace FiniteUnification

variable {Symbol : Type u}

open Term

/-- **Equations that bind fresh variables keep a system solvable.** Let `θ` solve `E₀`, and let
each equation of `E₁` have a variable `x` as its right side, where `x` occurs in no equation of
`E₀` and in no left side of `E₁`, and every equation of `E₁` with the right side `x` has the
same left side. Then `E₀ ++ E₁` is solvable. -/
theorem solves_append_fresh {E₀ E₁ : List (Equation Symbol)} {θ : Nat → Term Symbol}
    (h₀ : Solves E₀ θ)
    (h₁ : ∀ e ∈ E₁, ∃ x, e.2 = .var x ∧ (∀ e' ∈ E₀, Absent x e'.1 ∧ Absent x e'.2) ∧
      ∀ e' ∈ E₁, Absent x e'.1 ∧ (e'.2 = .var x → e'.1 = e.1)) :
    ∃ θ' : Nat → Term Symbol, Solves (E₀ ++ E₁) θ' := by
  classical
  let Bound : Nat → Prop := fun x => ∃ e ∈ E₁, e.2 = .var x
  let θ' : Nat → Term Symbol := fun x =>
    if h : Bound x then (Classical.choose h).1.subst θ else θ x
  -- a term in which no bound variable occurs is moved alike by `θ` and `θ'`
  have hfix : ∀ t : Term Symbol, (∀ x, Bound x → Absent x t) → t.subst θ' = t.subst θ := by
    intro t ht
    refine subst_congr_of_absent fun v hv => ?_
    have hnb : ¬ Bound v := fun hb => hv (ht v hb)
    simp only [θ', hnb, ↓reduceDIte]
  have hleft : ∀ e' ∈ E₁, ∀ x, Bound x → Absent x e'.1 := by
    rintro e' he' x ⟨e, he, hex⟩
    obtain ⟨x', hx', -, h⟩ := h₁ e he
    rw [hex] at hx'
    cases hx'
    exact (h e' he').1
  have hold : ∀ e' ∈ E₀, ∀ x, Bound x → Absent x e'.1 ∧ Absent x e'.2 := by
    rintro e' he' x ⟨e, he, hex⟩
    obtain ⟨x', hx', h, -⟩ := h₁ e he
    rw [hex] at hx'
    cases hx'
    exact h e' he'
  refine ⟨θ', fun e he => ?_⟩
  rcases List.mem_append.1 he with he | he
  · rw [hfix _ fun x hx => (hold e he x hx).1, hfix _ fun x hx => (hold e he x hx).2]
    exact h₀ e he
  · obtain ⟨x, hx, -, h⟩ := h₁ e he
    have hb : Bound x := ⟨e, he, hx⟩
    rw [hfix _ (hleft e he), hx, subst_var]
    simp only [θ', hb, ↓reduceDIte]
    have hc := Classical.choose_spec hb
    rw [(h _ hc.1).2 hc.2]

end FiniteUnification

end TranscendentalSyntax
