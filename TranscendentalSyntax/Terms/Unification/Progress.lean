import TranscendentalSyntax.Terms.Unification.Obstructions

/-!
# Study 21 — Variable support decreases under occurs-checked elimination

A finite substitution may duplicate arbitrary subterms, so the naive
total term-size measure does not always decrease at elimination.
The correct first component of a termination argument is the number of
*distinct live variables*. Eliminating x with x absent from its right-hand
side cannot introduce a previously unseen variable, and x disappears
from every transformed equation.

This module proves those support claims directly from finite terms and
the existing occurs-check predicate. The eventual decision-fuel proof
will use them with a secondary size and orientation measure.
-/

namespace TranscendentalSyntax
namespace UnificationProgress

universe u
variable {Symbol : Type u}

open FiniteUnification UnificationObstructions

/-- A variable occurs in at least one address of a finite system. -/
def Seen (x : Nat) (eqs : List (Equation Symbol)) : Prop :=
  ∃ e ∈ eqs, Occurs x e.1 ∨ Occurs x e.2

/-- The variables appearing after a single assignment must occur
    either in the original inspected term or in the assignment RHS. -/
theorem occurs_subst_single (x y : Nat)
    (rhs t : Term Symbol)
    (h : Occurs y (Term.subst (Term.single x rhs) t)) :
    Occurs y t ∨ Occurs y rhs := by
  induction t with
  | var z =>
      by_cases hz : z = x
      · subst z
        right
        simpa [Term.single, Term.subst] using h
      · left
        have hy : z = y := by
          simpa [Term.single, Term.subst, hz, Occurs] using h
        simpa [Occurs] using hy
  | symbol a =>
      simp only [Term.subst_symbol, Occurs] at h
  | pair a b ha hb =>
      change Occurs y (Term.subst (Term.single x rhs) a) ∨
        Occurs y (Term.subst (Term.single x rhs) b) at h
      rcases h with h | h
      · rcases ha h with hs | hr
        · exact Or.inl (Or.inl hs)
        · exact Or.inr hr
      · rcases hb h with hs | hr
        · exact Or.inl (Or.inr hs)
        · exact Or.inr hr

/-- If x is absent from rhs, substituting rhs for x eradicates
    every occurrence of x, including within arbitrarily nested pairs. -/
theorem absent_subst_single (x : Nat)
    (rhs t : Term Symbol)
    (h : Term.Absent x rhs) :
    Term.Absent x (Term.subst (Term.single x rhs) t) := by
  induction t with
  | var z =>
      by_cases hz : z = x
      · subst z
        simpa [Term.single,Term.subst] using h
      · simp [Term.single,Term.subst,Term.Absent,hz]
  | symbol a =>
      trivial
  | pair a b ha hb =>
      exact ⟨ha, hb⟩

/-- Every variable in the transformed tail already appeared in the
    original pivot equation or in the unchanged tail. -/
theorem seen_transform_subset (x y : Nat)
    (rhs : Term Symbol) (rest : List (Equation Symbol))
    (hy : Seen y (transform (Term.single x rhs) rest)) :
    Seen y ((Term.var x,rhs)::rest) := by
  obtain ⟨e,he,hocc⟩ := hy
  obtain ⟨original,ho,heq⟩ := List.mem_map.mp he
  have hmem : original ∈ rest := ho
  have hterm :
      (Occurs y original.1 ∨ Occurs y original.2) ∨
        Occurs y rhs := by
    subst e
    rcases hocc with hleft | hright
    · rcases occurs_subst_single x y rhs original.1 hleft with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases occurs_subst_single x y rhs original.2 hright with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  rcases hterm with h | hr
  · exact ⟨original, by simp [hmem], h⟩
  · exact ⟨(Term.var x,rhs), by simp, Or.inr hr⟩

/-- Every transformed equation is free of the eliminated variable,
    provided the pivot passed its finite occurs check. -/
theorem not_seen_transform_pivot (x : Nat) (rhs : Term Symbol)
    (rest : List (Equation Symbol)) (h : Term.Absent x rhs) :
    ¬ Seen x (transform (Term.single x rhs) rest) := by
  intro hs
  obtain ⟨e,he,hocc⟩ := hs
  obtain ⟨original,ho,heq⟩ := List.mem_map.mp he
  subst e
  have ha := absent_subst_single x rhs original.1 h
  have hb := absent_subst_single x rhs original.2 h
  rcases hocc with hocc | hocc
  · exact ((occurs_iff_not_absent x _).mp hocc) ha
  · exact ((occurs_iff_not_absent x _).mp hocc) hb

theorem seen_pivot (x : Nat) (rhs : Term Symbol)
    (rest : List (Equation Symbol)) :
    Seen x ((Term.var x,rhs)::rest) :=
  ⟨(.var x,rhs), by simp, Or.inl (by simp [Occurs])⟩

/-- For any fixed variable index bound, count distinct variables by
    adding one for each index that is currently seen. -/
noncomputable def activeCount : Nat →
    List (Equation Symbol) → Nat
  | 0, _ => 0
  | n + 1, eqs => by
      classical
      exact activeCount n eqs + (if Seen n eqs then 1 else 0)

/-- Inclusion of variable support implies inequality of the
    corresponding bounded distinct-variable counts. -/
theorem activeCount_mono
    (N : Nat) (a b : List (Equation Symbol))
    (h : ∀ y, Seen y a → Seen y b) :
    activeCount N a ≤ activeCount N b := by
  classical
  induction N with
  | zero =>
      simp [activeCount]
  | succ n ih =>
      simp only [activeCount]
      have hbit : (if Seen n a then 1 else 0) ≤
          (if Seen n b then 1 else 0) := by
        by_cases ha : Seen n a
        · have hb : Seen n b := h n ha
          simp [ha,hb]
        · by_cases hb : Seen n b
          · simp [ha,hb]
          · simp [ha,hb]
      exact Nat.add_le_add ih hbit

/-- A variable x seen in b but absent from a causes a **strict**
    support-count decrease, assuming no other variable is introduced. -/
theorem activeCount_strict
    (N x : Nat) (a b : List (Equation Symbol))
    (hsub : ∀ y, Seen y a → Seen y b)
    (hx : x < N) (hxa : ¬ Seen x a) (hxb : Seen x b) :
    activeCount N a < activeCount N b := by
  classical
  induction N with
  | zero =>
      omega
  | succ n ih =>
      have hle := activeCount_mono n a b hsub
      simp only [activeCount]
      by_cases hxn : x = n
      · subst x
        simp only [ite_eq_right hxa, ite_eq_left hxb]
        omega
      · have hn : x < n := by omega
        have hlt := ih hn
        have hbit : (if Seen n a then 1 else 0) ≤
            (if Seen n b then 1 else 0) := by
          by_cases ha : Seen n a
          · have hb : Seen n b := hsub n ha
            simp [ha,hb]
          · by_cases hb : Seen n b
            · simp [ha,hb]
            · simp [ha,hb]
        omega

/-- The first component of the intended lexicographic termination
    measure decreases at every successful occurs-checked elimination. -/
theorem elimination_reduces_variables
    (N x : Nat) (rhs : Term Symbol)
    (rest : List (Equation Symbol))
    (habsent : Term.Absent x rhs) (hx : x < N) :
    activeCount N (transform (Term.single x rhs) rest) <
      activeCount N ((Term.var x,rhs)::rest) := by
  apply activeCount_strict N x _ _
    (fun y hy => seen_transform_subset x y rhs rest hy)
    hx
    (not_seen_transform_pivot x rhs rest habsent)
    (seen_pivot x rhs rest)

end UnificationProgress
end TranscendentalSyntax
