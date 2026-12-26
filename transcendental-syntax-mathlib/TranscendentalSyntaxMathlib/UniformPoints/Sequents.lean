import Mathlib.Algebra.Group.Pointwise.Set.Basic
import TranscendentalSyntaxMathlib.ProofNets.Linkings
import TranscendentalSyntaxMathlib.UniformPoints.Execution

/-!
# The tests of a sequent

Paper III (Logic) at main 556a49f3 reads a sequent as the par of its formulas (Section 5, the
paragraph "Formulas and proofs"). The sums of a test of each formula are the tests of that par
for the slack types of Section 8 (Proposition 8.15(1), LOG-455, as the proof of Theorem 8.29,
LOG-468, says), and for tight types they generate them: the points of the par are their polar
(Definition 4.9, LOG-036). This module gives these sums once, for any tests of the formulas, in
one set of symbols over any model of the rules of `Execution.lean`. The tight types of
`Formulas.lean` and the slack types of `Slack.lean` take their sequent tests from here
(`Interpretation.seqTests`, `SlackInterpretation.seqTests`).

* **The tests of a sequent** (`seqTestsOf`): the sums of a test of each formula. Those of a
  concatenation are the sums of tests of the parts (`seqTestsOf_append`), and they do not depend
  on the order of the formulas (`seqTestsOf_perm`).
* **Support** (`liesOn_of_mem_seqTestsOf`): when the tests of each formula lie on its leaves, the
  tests of a sequent lie on the leaves of the sequent.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Sequent.leaves`, `Sequent.leaves_cons` (from `ProofNets/`); `OneSetExecution`, `LiesOn`,
`liesOn_zero`, `LiesOn.add`, `LiesOn.mono` (from `Execution.lean`).
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open TranscendentalSyntax.ProofNets
open scoped Pointwise

universe u v

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser]

/-- **The tests of a sequent**, the par of its formulas, for the tests `tests F` of each formula
`F`: the sums of a test of each formula, and `0` for the empty sequent. -/
def seqTestsOf (tests : Formula Sym → Set Ser) : List (Formula Sym) → Set Ser
  | [] => 0
  | G :: Γ => tests G + seqTestsOf tests Γ

variable (tests : Formula Sym → Set Ser)

@[simp] theorem seqTestsOf_nil : seqTestsOf tests [] = 0 := rfl

@[simp] theorem seqTestsOf_cons (G : Formula Sym) (Γ : List (Formula Sym)) :
    seqTestsOf tests (G :: Γ) = tests G + seqTestsOf tests Γ := rfl

/-- The tests of a concatenation are the sums of tests of its two parts. -/
theorem seqTestsOf_append : ∀ (Γ Δ : List (Formula Sym)),
    seqTestsOf tests (Γ ++ Δ) = seqTestsOf tests Γ + seqTestsOf tests Δ
  | [], Δ => by simp
  | G :: Γ, Δ => by simp [seqTestsOf_append Γ Δ, add_assoc]

/-- The tests of a sequent do not depend on the order of its formulas. -/
theorem seqTestsOf_perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ) :
    seqTestsOf tests Γ = seqTestsOf tests Δ := by
  induction h with
  | nil => rfl
  | cons G _ ih => simp [ih]
  | swap G H Γ => simp [add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

variable [OneSetExecution Sym Ser] [DecidableEq Sym] {tests}

/-- **The tests of a sequent lie on its leaves** when the tests of each formula lie on its
leaves, with the same signs `t`. -/
theorem liesOn_of_mem_seqTestsOf {t : Sym → Sign}
    (h : ∀ F : Formula Sym, ∀ x ∈ tests F, LiesOn x t ↑F.leaves) :
    ∀ {Γ : List (Formula Sym)} {x : Ser}, x ∈ seqTestsOf tests Γ →
      LiesOn x t ↑(Sequent.leaves Γ)
  | [], x, hx => by
    rw [seqTestsOf_nil, Set.mem_zero] at hx
    rw [hx]
    exact liesOn_zero _ _
  | G :: Γ, _, hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [Sequent.leaves_cons, Finset.coe_union]
    exact ((h G a ha).mono Set.subset_union_left).add
      ((liesOn_of_mem_seqTestsOf h hb).mono Set.subset_union_right)

end Contraction.UniformPoints
