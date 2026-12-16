import TranscendentalSyntax.Terms.Term

/-!
# Principal unification of one acyclic address equation

A first formal link between Study 15 (unification), Study 57 (scoped
addresses), and Study 58 (promotion-copy instantiation).

We prove that the elementary equation `X = t`, where `X` does not occur
in `t`, has a most-general unifier. This is a *proved, narrowly scoped*
fragment of first-order unification, not an MGU algorithm for arbitrary
finite systems of equations.
-/

namespace TranscendentalSyntax
namespace Term

universe u
variable {Symbol : Type u}

/-- The syntactic occurs check for one variable. -/
def Absent (x : Nat) : Term Symbol → Prop
  | .var y => y ≠ x
  | .symbol _ => True
  | .pair a b => Absent x a ∧ Absent x b

/-- Assign one variable to one term; leave all other variables unchanged. -/
def single (x : Nat) (rhs : Term Symbol) : Nat → Term Symbol :=
  fun y => if y = x then rhs else .var y

@[simp] theorem single_self (x : Nat) (rhs : Term Symbol) :
    single x rhs x = rhs := by
  simp [single]

@[simp] theorem single_other (x y : Nat) (rhs : Term Symbol)
    (h : y ≠ x) : single x rhs y = .var y := by
  simp [single, h]

/-- If a term omits the assigned variable, assigning it changes nothing.
    We induct on the inspected term, holding the substitution fixed. -/
theorem subst_single_of_absent (x : Nat) (rhs t : Term Symbol)
    (h : Absent x t) :
    subst (single x rhs) t = t := by
  induction t with
  | var y =>
      change y ≠ x at h
      simp [single, h, subst]
  | symbol a =>
      rfl
  | pair a b ha hb =>
      change Absent x a ∧ Absent x b at h
      simp [subst, ha h.1, hb h.2]

/-- An acyclic single substitution does not change its own right-hand side. -/
theorem single_subst_rhs (x : Nat) (rhs : Term Symbol)
    (h : Absent x rhs) :
    subst (single x rhs) rhs = rhs :=
  subst_single_of_absent x rhs rhs h

/-- The occurs-check hypothesis makes the single assignment a unifier. -/
theorem single_unifies (x : Nat) (rhs : Term Symbol)
    (h : Absent x rhs) :
    single x rhs x = subst (single x rhs) rhs := by
  simp [single_subst_rhs x rhs h]

/-- Every solution of X=t factors through the one-variable substitution.
    The factorizing substitution is the purported solution itself. -/
theorem single_factorization (x : Nat) (rhs : Term Symbol)
    (ρ : Nat → Term Symbol)
    (h : ρ x = subst ρ rhs) :
    ∃ σ : Nat → Term Symbol,
      ∀ y, ρ y = subst σ (single x rhs y) := by
  refine ⟨ρ, ?_⟩
  intro y
  by_cases hy : y = x
  · subst y
    simpa only [single_self] using h
  · simp [single_other x y rhs hy]

/-- A correct single-equation unifier through which all other unifiers factor. -/
theorem single_is_principal (x : Nat) (rhs : Term Symbol)
    (h : Absent x rhs) :
    (single x rhs x = subst (single x rhs) rhs) ∧
    (∀ ρ : Nat → Term Symbol,
      ρ x = subst ρ rhs →
      ∃ σ : Nat → Term Symbol,
        ∀ y, ρ y = subst σ (single x rhs y)) := by
  constructor
  · exact single_unifies x rhs h
  · intro ρ hr
    exact single_factorization x rhs ρ hr

/-- Matching a shared address suffix inside the same constructor reduces
    to the elementary equation, so the same principal unifier applies. -/
theorem pair_suffix_factorization (x : Nat) (rhs head : Term Symbol)
    (ρ : Nat → Term Symbol)
    (h : subst ρ (.pair head (.var x)) =
      subst ρ (.pair head rhs)) :
    ∃ σ : Nat → Term Symbol,
      ∀ y, ρ y = subst σ (single x rhs y) := by
  have hpair : Term.pair (subst ρ head) (ρ x) =
      Term.pair (subst ρ head) (subst ρ rhs) := by
    simpa [subst] using h
  have hx : ρ x = subst ρ rhs := pair_right_injective hpair
  exact single_factorization x rhs ρ hx

end Term
end TranscendentalSyntax
