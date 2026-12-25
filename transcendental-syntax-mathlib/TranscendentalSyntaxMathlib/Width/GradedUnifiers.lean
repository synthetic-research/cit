import TranscendentalSyntaxMathlib.Width.GradedFlows

/-!
# Unifiers of graded systems of equations

Theorem 7.12 (RES-082) of Paper IV (Resources) at main 1bc4e5e9 says that a finite programme `P`
in a row of its Table 5 satisfies hypothesis (H) on `R`, that every matching is solvable,
exactly when it satisfies `H_d` (Definition 7.2, RES-072) for the `d` of its row: every matching
has a ground unifier under which every argument on `R` of every instance, linked or not, has
height at most `d`. Row 14, "graded", being placed in Paper IV Section 7 with Proposition
"Graded clauses", takes `d := h := hgt(P)` for the programmes in which, within each index, all
the places of each variable among the arguments on `R` have one depth.

The equations of the links of a matching join arguments on `R` of its instances, whose variables
are renamed apart, `y` becoming `y_γ` in the instance `γ`. On a graded programme, give `y_γ` the
one depth of `y` among the arguments on `R` of the index of `γ`: one depth map `δ` then serves
all these arguments, each of height at most `h`. This module proves that equations between
terms that one depth map serves, of heights at most `h`, have a ground unifier under which every
one of the terms has height at most `h` as soon as they have a unifier at all
(`graded_ground_unifier`; with no symbol at hand, a unifier with the same heights:
`graded_unifier`). So (H) implies `H_h` on graded programmes, and `H_h` implies (H) by
definition: row 14's bound. `Width/GradedMatchings.lean` reads the equations of a matching
as such a system (`graded_satisfiesH_iff`), and `H_h` (Proposition 7.5, RES-075) is decided by
`summaryCheck_iff` and `decideSatisfiesHeight` of `Width/TreeSummaries.lean`, which
`Width/GradedDecision.lean` applies to graded programmes.

The proof cuts any unifier at the height `h`, as the core's `principal_height` cuts the
endpoints of a path (`clip`, `clip_subst`). It needs no principal unifier, and neither the cells
of a matching nor Lemma 7.1 (RES-071), which the proof of row 14 being placed in the appendix
("Graded clauses: row 14") uses. Row 1 of Table 5
(arguments on `R` that are variables or ground terms, with the bound `h`) is the case of the
depth map `0` (`Width/VariablesOrGround.lean`).

Uses, from the core: `ResourcePath.clip`, `clip_subst`, `height_clip`, `depthOK`;
`ProtectedFork.height`; `FiniteUnification.Solves`, `compose`; `Term.subst_comp`,
`Term.Absent`. From this package: `Width/GradedFlows.lean` (`truncate`, `truncate_subst`,
`height_truncate`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ProtectedFork FiniteUnification

universe u
variable {Symbol : Type u}

/-- Cutting keeps a variable absent. -/
theorem absent_clip (c : Symbol) (x : Nat) :
    ∀ (n : Nat) (t : Term Symbol), Term.Absent x t → Term.Absent x (clip c n t)
  | n, .var _, h => by cases n <;> exact h
  | n, .symbol _, h => by cases n <;> exact h
  | 0, .pair _ _, _ => trivial
  | n + 1, .pair a b, ⟨ha, hb⟩ => ⟨absent_clip c x n a ha, absent_clip c x n b hb⟩

/-- Sending every variable to a symbol leaves no variable. -/
theorem absent_subst_symbol (c : Symbol) (x : Nat) :
    ∀ t : Term Symbol, Term.Absent x (t.subst fun _ => .symbol c)
  | .var _ => trivial
  | .symbol _ => trivial
  | .pair a b => ⟨absent_subst_symbol c x a, absent_subst_symbol c x b⟩

/-- **Graded systems have short unifiers.** Let `ts` be terms whose variables sit at the depths
`δ`, of heights at most `H`, and `eqs` equations between them. If `eqs` has a unifier, it has
one under which every term of `ts` has height at most `H`: the given unifier, cut at the depth
`H - δ x` on each variable `x`, pairs below becoming the variable `v`. -/
theorem graded_unifier (v H : Nat) (δ : Nat → Nat) (ts : List (Term Symbol))
    (hts : ∀ t ∈ ts, depthOK δ 0 t ∧ height t ≤ H) (eqs : List (Equation Symbol))
    (heqs : ∀ e ∈ eqs, e.1 ∈ ts ∧ e.2 ∈ ts) {ρ : Nat → Term Symbol} (hρ : Solves eqs ρ) :
    ∃ σ : Nat → Term Symbol, Solves eqs σ ∧ ∀ t ∈ ts, height (t.subst σ) ≤ H := by
  have hcut : ∀ t ∈ ts,
      t.subst (fun x => truncate v (H - δ x) (ρ x)) = truncate v H (t.subst ρ) := by
    intro t ht
    have h := truncate_subst v H δ ρ t 0 (hts t ht).1 (by have := (hts t ht).2; omega)
    rw [Nat.sub_zero] at h
    exact h.symm
  refine ⟨fun x => truncate v (H - δ x) (ρ x), fun e he => ?_, fun t ht => ?_⟩
  · rw [hcut e.1 (heqs e he).1, hcut e.2 (heqs e he).2, hρ e he]
  · rw [hcut t ht]
    exact height_truncate v H _

/-- **Graded systems have short ground unifiers** (row 14's bound in Theorem 7.12, RES-082, of
Paper IV (Resources) at main 1bc4e5e9, for the equations of a matching). Let `ts` be terms whose
variables sit at the depths `δ`, of heights at most `H`, and `eqs` equations between them. If
`eqs` has a unifier, it has a ground one, whose values have no variable, under which every term
of `ts` has height at most `H`. -/
theorem graded_ground_unifier (c : Symbol) (H : Nat) (δ : Nat → Nat) (ts : List (Term Symbol))
    (hts : ∀ t ∈ ts, depthOK δ 0 t ∧ height t ≤ H) (eqs : List (Equation Symbol))
    (heqs : ∀ e ∈ eqs, e.1 ∈ ts ∧ e.2 ∈ ts) {ρ : Nat → Term Symbol} (hρ : Solves eqs ρ) :
    ∃ σ : Nat → Term Symbol, Solves eqs σ ∧ (∀ x y, Term.Absent y (σ x)) ∧
      ∀ t ∈ ts, height (t.subst σ) ≤ H := by
  let κ : Nat → Term Symbol := fun _ => .symbol c
  have hground : ∀ t : Term Symbol, t.subst (compose ρ κ) = (t.subst ρ).subst κ :=
    fun t => (Term.subst_comp ρ κ t).symm
  have hcut : ∀ t ∈ ts, t.subst (fun x => clip c (H - δ x) (compose ρ κ x)) =
      clip c H ((t.subst ρ).subst κ) := by
    intro t ht
    have h := clip_subst c H δ (compose ρ κ) t 0 (hts t ht).1
      (by have := (hts t ht).2; omega)
    rw [Nat.sub_zero, hground] at h
    exact h.symm
  refine ⟨fun x => clip c (H - δ x) (compose ρ κ x), fun e he => ?_,
    fun x y => absent_clip c y _ _ (absent_subst_symbol c y (ρ x)), fun t ht => ?_⟩
  · rw [hcut e.1 (heqs e he).1, hcut e.2 (heqs e he).2, hρ e he]
  · rw [hcut t ht]
    exact height_clip c H _

end GradedFlows
end Contraction
