import TranscendentalSyntax.Terms.Unification.FiniteUnification

/-!
# Study 21 — Refutations of finite first-order unification

A failed search must not be identified with genuine inconsistency unless
it carries a mathematical obstruction. We prove two such obstructions:
constructor clashes and the finite occurs check. We also establish that
the standard equation-reduction rules transport unsatisfiability
backwards to the unreduced equation list.

The occurs-check proof uses the strict growth of finite first-order
terms under a constructor containing one of their own variables.
It does not depend on a choice of executable unification strategy.
-/

namespace TranscendentalSyntax
namespace UnificationObstructions

universe u
variable {Symbol : Type u}

open FiniteUnification

/-- A variable occurs anywhere in a term, including at the root. -/
def Occurs (x : Nat) : Term Symbol → Prop
  | .var y => y = x
  | .symbol _ => False
  | .pair a b => Occurs x a ∨ Occurs x b

/-- An occurrence is precisely the negation of the existing
    structural absence predicate. -/
theorem occurs_iff_not_absent (x : Nat) (t : Term Symbol) :
    Occurs x t ↔ ¬ Term.Absent x t := by
  induction t with
  | var y =>
      simp [Occurs, Term.Absent, eq_comm]
  | symbol a =>
      simp [Occurs, Term.Absent]
  | pair a b ha hb =>
      change (Occurs x a ∨ Occurs x b) ↔
        ¬ (Term.Absent x a ∧ Term.Absent x b)
      by_cases hA : Term.Absent x a <;>
        by_cases hB : Term.Absent x b <;>
        simp [ha, hb, hA, hB]

/-- Size of a finite first-order term. -/
def weight : Term Symbol → Nat
  | .var _ => 1
  | .symbol _ => 1
  | .pair a b => weight a + weight b + 1

/-- If x occurs in t, its substituted image cannot be larger than
    the whole substituted term. -/
theorem occurs_weight_le
    (ρ : Nat → Term Symbol) (x : Nat) (t : Term Symbol)
    (h : Occurs x t) :
    weight (ρ x) ≤ weight (Term.subst ρ t) := by
  induction t with
  | var y =>
      change y = x at h
      subst y
      exact Nat.le_refl _
  | symbol _ =>
      cases h
  | pair a b ha hb =>
      change Occurs x a ∨ Occurs x b at h
      rcases h with hx | hx
      · have hle := ha hx
        have hlt : weight (Term.subst ρ a) <
            weight (Term.subst ρ (.pair a b)) := by
          simp only [Term.subst_pair, weight]
          omega
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt hle hlt)
      · have hle := hb hx
        have hlt : weight (Term.subst ρ b) <
            weight (Term.subst ρ (.pair a b)) := by
          simp only [Term.subst_pair, weight]
          omega
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt hle hlt)

/-- A genuinely recursive variable equation cannot have a finite
    first-order solution: the image would strictly contain itself. -/
theorem occurs_no_fixed_point
    (ρ : Nat → Term Symbol) (x : Nat) (t : Term Symbol)
    (hocc : Occurs x t) (hne : t ≠ .var x) :
    ρ x ≠ Term.subst ρ t := by
  cases t with
  | var y =>
      change y = x at hocc
      subst y
      exact False.elim (hne rfl)
  | symbol _ =>
      cases hocc
  | pair a b =>
      intro hfixed
      have hlt : weight (ρ x) <
          weight (Term.subst ρ (.pair a b)) := by
        change Occurs x a ∨ Occurs x b at hocc
        rcases hocc with hx | hx
        · have hle := occurs_weight_le ρ x a hx
          have hsmall : weight (Term.subst ρ a) <
              weight (Term.subst ρ (.pair a b)) := by
            simp only [Term.subst_pair, weight]
            omega
          exact Nat.lt_of_le_of_lt hle hsmall
        · have hle := occurs_weight_le ρ x b hx
          have hsmall : weight (Term.subst ρ b) <
              weight (Term.subst ρ (.pair a b)) := by
            simp only [Term.subst_pair, weight]
            omega
          exact Nat.lt_of_le_of_lt hle hsmall
      rw [hfixed] at hlt
      exact (Nat.lt_irrefl _) hlt

def Unsatisfiable (eqs : List (Equation Symbol)) : Prop :=
  ∀ ρ : Nat → Term Symbol, ¬ Solves eqs ρ

/-- An occurs-check failure is a proof of impossibility only once
    the identical-variable reflexive case has been excluded. -/
theorem unsat_occurs (x : Nat) (t : Term Symbol)
    (rest : List (Equation Symbol))
    (hocc : Occurs x t) (hne : t ≠ .var x) :
    Unsatisfiable ((Term.var x,t)::rest) := by
  intro ρ hs
  have heq := ((solves_cons_iff _ _ rest ρ).mp hs).1
  apply occurs_no_fixed_point ρ x t hocc hne
  simpa using heq

theorem unsat_symbol_clash (a b : Symbol)
    (rest : List (Equation Symbol)) (hne : a ≠ b) :
    Unsatisfiable ((Term.symbol a,Term.symbol b)::rest) := by
  intro ρ hs
  have heq := ((solves_cons_iff _ _ rest ρ).mp hs).1
  simp only [Term.subst_symbol] at heq
  cases heq
  exact hne rfl

theorem unsat_symbol_pair (a : Symbol) (b c : Term Symbol)
    (rest : List (Equation Symbol)) :
    Unsatisfiable ((Term.symbol a,Term.pair b c)::rest) := by
  intro ρ hs
  have heq := ((solves_cons_iff _ _ rest ρ).mp hs).1
  simp only [Term.subst_symbol,Term.subst_pair] at heq
  cases heq

theorem unsat_pair_symbol (a b : Term Symbol) (c : Symbol)
    (rest : List (Equation Symbol)) :
    Unsatisfiable ((Term.pair a b,Term.symbol c)::rest) := by
  intro ρ hs
  have heq := ((solves_cons_iff _ _ rest ρ).mp hs).1
  simp only [Term.subst_symbol,Term.subst_pair] at heq
  cases heq

/-- Exhaustiveness of negative evidence is preserved when deleting
    a reflexive equation from the head of the input. -/
theorem unsat_reflexive (t : Term Symbol)
    (rest : List (Equation Symbol))
    (h : Unsatisfiable rest) :
    Unsatisfiable ((t,t)::rest) := by
  intro ρ hs
  exact h ρ (((solves_cons_iff _ _ rest ρ).mp hs).2)

theorem unsat_flip (t : Term Symbol) (x : Nat)
    (rest : List (Equation Symbol))
    (h : Unsatisfiable ((Term.var x,t)::rest)) :
    Unsatisfiable ((t,Term.var x)::rest) := by
  intro ρ hs
  exact h ρ ((solves_flip_iff t x rest ρ).mp hs)

theorem unsat_pair (a b c d : Term Symbol)
    (rest : List (Equation Symbol))
    (h : Unsatisfiable ((a,c)::(b,d)::rest)) :
    Unsatisfiable ((Term.pair a b,Term.pair c d)::rest) := by
  intro ρ hs
  exact h ρ ((solves_pair_iff a b c d rest ρ).mp hs)

/-- Even if the transformed tail is inconsistent, a purported source
    solution would induce a transformed-tail solution by factorisation.
    The argument uses the variable equation itself and is independent
    of whether the occurs check succeeded. -/
theorem unsat_eliminate (x : Nat) (rhs : Term Symbol)
    (rest : List (Equation Symbol))
    (h : Unsatisfiable (transform (Term.single x rhs) rest)) :
    Unsatisfiable ((Term.var x,rhs)::rest) := by
  intro ρ hs
  obtain ⟨hpivot,htail⟩ :=
    (solves_cons_iff _ _ rest ρ).mp hs
  have hx : ρ x = Term.subst ρ rhs := by
    simpa using hpivot
  have hfactor : ∀ y, ρ y =
      compose (Term.single x rhs) ρ y :=
    pivot_factor x rhs ρ hx
  have htail' : Solves rest (compose (Term.single x rhs) ρ) :=
    (solves_congr rest hfactor).mp htail
  exact h ρ ((solves_transform_iff rest
    (Term.single x rhs) ρ).mpr htail')

end UnificationObstructions
end TranscendentalSyntax
