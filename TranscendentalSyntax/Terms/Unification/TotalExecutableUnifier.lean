import TranscendentalSyntax.Terms.Unification.RecursiveUnification

/-!
# Study 21 — Computable variable bounds

All free variable identifiers in a finite first-order equation system
have a computable upper bound. This module supplies both the bound
and its proof for the fuel-free recursive unifier.
-/

namespace TranscendentalSyntax
namespace TotalExecutableUnifier

universe u
variable {Symbol : Type u}

def termBound : Term Symbol → Nat
  | .var x => x + 1
  | .symbol _ => 0
  | .pair a b => max (termBound a) (termBound b)

theorem termBound_sound (t : Term Symbol) :
    ∀ x, UnificationObstructions.Occurs x t →
      x < termBound t := by
  induction t with
  | var y =>
      intro x hx
      change y = x at hx
      simp [termBound, hx]
  | symbol _ =>
      intro x hx
      cases hx
  | pair a b ha hb =>
      intro x hx
      change UnificationObstructions.Occurs x a ∨
        UnificationObstructions.Occurs x b at hx
      rcases hx with hx | hx
      · exact Nat.lt_of_lt_of_le (ha x hx) (Nat.le_max_left ..)
      · exact Nat.lt_of_lt_of_le (hb x hx) (Nat.le_max_right ..)

def systemBound : List (FiniteUnification.Equation Symbol) → Nat
  | [] => 0
  | (a,b)::rest =>
      max (termBound a) (max (termBound b) (systemBound rest))

theorem systemBound_sound
    (eqs : List (FiniteUnification.Equation Symbol)) :
    UnificationProgress.Within (systemBound eqs) eqs := by
  induction eqs with
  | nil =>
      intro x hx
      obtain ⟨e,he,_⟩ := hx
      cases he
  | cons e rest ih =>
      rcases e with ⟨a,b⟩
      intro x hx
      obtain ⟨q,hq,ho⟩ := hx
      rcases List.mem_cons.mp hq with hfirst | hrest
      · subst q
        rcases ho with ha | hb
        · exact Nat.lt_of_lt_of_le
            (termBound_sound a x ha) (Nat.le_max_left ..)
        · exact Nat.lt_of_lt_of_le
            (termBound_sound b x hb)
            (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
      · exact Nat.lt_of_lt_of_le
          (ih x ⟨q,hrest,ho⟩)
          (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))

def solve [DecidableEq Symbol]
    (eqs : List (FiniteUnification.Equation Symbol)) :
    TotalUnification.Result eqs :=
  RecursiveUnification.decideBounded
    (systemBound eqs) eqs (systemBound_sound eqs)

end TotalExecutableUnifier
end TranscendentalSyntax
