import TranscendentalSyntaxMathlib.Width.LinearArguments
import TranscendentalSyntaxMathlib.Width.StepCycleDecision
import TranscendentalSyntaxMathlib.Width.VariablesOrGround

/-!
# Rows 2 and 4: the decisions

The decisions in rows 2 ("unary symbols") and 4 ("linear") of Table 5 of Theorem 7.12 (RES-082)
of Paper IV (Resources), Section 7.7: from the clauses and a list of every index, whether a finite
programme lies in the row and, when it does, whether it satisfies (H).

* **Row 4 from the clauses** (`linearArgumentsB`, `linearArgumentsB_iff`, made a decision by
  `decideLinearArguments`): the list of the variables of every argument on `R` has no repeats.
  This is the core's `ResourceOverlay.Linear` (`linear_iff_nodup_vars`).
* **Row 2 from the clauses** (`unarySymbolsB`, `unarySymbolsB_iff`, `decideUnarySymbols`): every
  argument on `R` has no variable or is a unary chain (`isGroundOrUnary_iff`, `isUnaryChain_iff`).
* **The decisions** (`linearArgumentsDecision`, `unarySymbolsDecision`, their `_eq_none_iff` and
  `_eq_some_iff`, and `linearArgumentsDecisionOn` and `unarySymbolsDecisionOn` on a list of every
  index). In row 4, (H) is `H_{2|P|}` (`linearArguments_satisfiesH_iff`), which the check of
  Proposition 7.5(2) decides (`summaryCheck_iff`), with `|P|` computed (`sizeOnROf_eq`):
  `linearArguments_summaryCheck_iff`, made a decision by `decideSatisfiesHOfLinearArguments`.
  Row 2 lies in row 4 (`UnarySymbols.linearArguments`).

These are other decisions than the printed one (Appendix A.6, "Linear arguments and one-sided
sharing"). It searches the address automaton, a pushdown system, for two kinds of situations, by
the reachability of Bouajjani, Esparza and Maler, in polynomial time. The paper decides row 11 as
these decisions do, by Proposition 7.5(2). Neither the pushdown search nor any cost is formalised.
The decisions are too costly to run on examples: at each position on `R`, the check of `H_{2|P|}`
tries every ground term within height `2|P|` over the symbols of the arguments and `z`
(`rootChoices`), and there are doubly exponentially many in `|P|`.

Uses, from the core: `Term.vars`, `Term.Absent`, `ResourceOverlay.Linear`,
`ResourceOverlay.Disjoint`, `Item`, `Literal`. From Lean: `List.nodup_append`. From Mathlib:
`Fintype.ofList`. From this package: `Width/Matchings.lean` (`SatisfiesH`),
`Width/LinearArguments.lean` (`LinearArguments`, `UnarySymbols`, `UnaryChain`,
`UnarySymbols.linearArguments`, `linearArguments_satisfiesH_iff`), `Width/VariablesOrGround.lean`
(`forall_absent_iff_vars_eq_nil`), `Width/GradedDecision.lean` (`argumentsOnR`,
`mem_argumentsOnR`), `Width/TreeSummaries.lean` (`summaryCheck`, `summaryCheck_iff`),
`Width/StepCycleDecision.lean` (`sizeOnROf`, `sizeOnROf_eq`) and `Width/ShiftGradedHypothesis.lean`
(`IndexList`).

The core has the first two lemmas below for `ResourceOverlay.occurrences`, a second definition of
`Term.vars`: `ResourceClosure.absent_iff_not_mem`, and `ResourceClosure.linear_nodup`, one
direction of `linear_iff_nodup_vars` (core `Width/Chains/Composition.lean`).
`Lists/ConfigurationAlgebra/Unifier.lean` proves `absent_iff_not_mem_vars` too; this folder does
not import it.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Linear terms and unary chains, read from the terms -/

/-- A variable is absent from a term exactly when it is not in the list of its variables. -/
theorem absent_iff_not_mem_vars {x : Nat} : ∀ {t : Term Symbol}, Term.Absent x t ↔ x ∉ t.vars
  | .var y => by
    change y ≠ x ↔ x ∉ [y]
    rw [List.mem_singleton, ne_comm]
  | .symbol _ => ⟨fun _ h => (nomatch h), fun _ => trivial⟩
  | .pair a b => by
    change Term.Absent x a ∧ Term.Absent x b ↔ x ∉ a.vars ++ b.vars
    rw [List.mem_append, not_or, absent_iff_not_mem_vars, absent_iff_not_mem_vars]

/-- **A term is linear exactly when its list of variables has no repeats**: the core's
`ResourceOverlay.Linear`, read from `Term.vars`. -/
theorem linear_iff_nodup_vars : ∀ {t : Term Symbol}, ResourceOverlay.Linear t ↔ t.vars.Nodup
  | .var x => ⟨fun _ => List.nodup_singleton x, fun _ => trivial⟩
  | .symbol _ => ⟨fun _ => List.nodup_nil, fun _ => trivial⟩
  | .pair a b => by
    change ResourceOverlay.Linear a ∧ ResourceOverlay.Linear b ∧ ResourceOverlay.Disjoint a b ↔
      (a.vars ++ b.vars).Nodup
    rw [List.nodup_append, linear_iff_nodup_vars, linear_iff_nodup_vars]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h x hx y hy hxy
      rw [← hxy] at hy
      exact absent_iff_not_mem_vars.mp (h x fun ha => absent_iff_not_mem_vars.mp ha hx) hy
    · intro h x hx
      exact absent_iff_not_mem_vars.mpr fun hb =>
        hx (absent_iff_not_mem_vars.mpr fun ha => h x ha x hb rfl)

/-- Whether a term is a unary chain `a₁(a₂(⋯ aₙ(y)))`. -/
def isUnaryChain : Term Symbol → Bool
  | .var _ => true
  | .symbol _ => false
  | .pair (.var _) _ => false
  | .pair (.symbol _) t => isUnaryChain t
  | .pair (.pair _ _) _ => false

/-- **The check of a unary chain is correct.** -/
theorem isUnaryChain_iff : ∀ {t : Term Symbol}, isUnaryChain t = true ↔ UnaryChain t
  | .var y => ⟨fun _ => .var y, fun _ => rfl⟩
  | .symbol _ => ⟨fun h => absurd h Bool.false_ne_true, fun h => nomatch h⟩
  | .pair (.var _) _ => ⟨fun h => absurd h Bool.false_ne_true, fun h => nomatch h⟩
  | .pair (.symbol a) t => by
    change isUnaryChain t = true ↔ _
    rw [isUnaryChain_iff]
    exact ⟨UnaryChain.cons a, fun h => by cases h; assumption⟩
  | .pair (.pair _ _) _ => ⟨fun h => absurd h Bool.false_ne_true, fun h => nomatch h⟩

/-- Whether a term is ground or a unary chain. -/
def isGroundOrUnary (t : Term Symbol) : Bool :=
  t.vars.isEmpty || isUnaryChain t

/-- **The check of a term of row 2 is correct**: it passes exactly on the ground terms and the
unary chains. -/
theorem isGroundOrUnary_iff {t : Term Symbol} :
    isGroundOrUnary t = true ↔ (∀ y, Term.Absent y t) ∨ UnaryChain t := by
  rw [isGroundOrUnary, Bool.or_eq_true, List.isEmpty_iff, ← forall_absent_iff_vars_eq_nil,
    isUnaryChain_iff]

/-! ## Rows 4 and 2 from the clauses -/

section Clauses

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (idx : List ι)

/-- **Whether `P` lies in row 4**, read from the clauses of the indices in `idx`: the list of the
variables of every argument on `R` has no repeats. -/
def linearArgumentsB : Bool :=
  idx.all fun j => (argumentsOnR P R j).all fun t => decide t.vars.Nodup

/-- **Whether `P` lies in row 2**, read from the clauses of the indices in `idx`: every argument
on `R` is ground or a unary chain. -/
def unarySymbolsB : Bool :=
  idx.all fun j => (argumentsOnR P R j).all isGroundOrUnary

variable {P R idx}

/-- **The check of row 4 is correct**: when `idx` lists every index, `linearArgumentsB` passes
exactly when `P` lies in row 4. -/
theorem linearArgumentsB_iff (hidx : ∀ j, j ∈ idx) :
    linearArgumentsB P R idx = true ↔ LinearArguments P R := by
  simp only [linearArgumentsB, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i a ha hR
    exact linear_iff_nodup_vars.mpr (h i (hidx i) a.arg (mem_argumentsOnR.mpr ⟨a, ha, hR, rfl⟩))
  · intro h j _ t ht
    obtain ⟨a, ha, hR, rfl⟩ := mem_argumentsOnR.mp ht
    exact linear_iff_nodup_vars.mp (h j a ha hR)

/-- **The check of row 2 is correct**: when `idx` lists every index, `unarySymbolsB` passes
exactly when `P` lies in row 2. -/
theorem unarySymbolsB_iff (hidx : ∀ j, j ∈ idx) :
    unarySymbolsB P R idx = true ↔ UnarySymbols P R := by
  simp only [unarySymbolsB, List.all_eq_true]
  constructor
  · intro h i a ha hR
    exact isGroundOrUnary_iff.mp (h i (hidx i) a.arg (mem_argumentsOnR.mpr ⟨a, ha, hR, rfl⟩))
  · intro h j _ t ht
    obtain ⟨a, ha, hR, rfl⟩ := mem_argumentsOnR.mp ht
    exact isGroundOrUnary_iff.mpr (h j a ha hR)

/-- **Whether `P` lies in row 4 is decidable**, for a programme with finitely many indices, listed
in `idx`: by `linearArgumentsB`, through `decidable_of_iff`. -/
def decideLinearArguments (hidx : ∀ j, j ∈ idx) : Decidable (LinearArguments P R) :=
  decidable_of_iff _ (linearArgumentsB_iff hidx)

/-- **Whether `P` lies in row 2 is decidable**, for a programme with finitely many indices, listed
in `idx`: by `unarySymbolsB`, through `decidable_of_iff`. -/
def decideUnarySymbols (hidx : ∀ j, j ∈ idx) : Decidable (UnarySymbols P R) :=
  decidable_of_iff _ (unarySymbolsB_iff hidx)

end Clauses

/-! ## The decisions -/

section Decision

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (z : Symbol)

/-- **The decision of (H) in row 4**: `none` when `P` does not lie in row 4, and otherwise the
check of `H_{2|P|}` of Proposition 7.5(2), with `|P|` computed. The symbol `z` plays the paper's
`nil`. The answers mean this only when `idx` lists every index; `linearArgumentsDecisionOn` takes
the list with the proof that it lists every index. -/
def linearArgumentsDecision (idx : List ι) : Option Bool :=
  if linearArgumentsB P R idx then some (summaryCheck P R z idx (2 * sizeOnROf P R idx)) else none

/-- **The decision of (H) in row 2**: `none` when `P` does not lie in row 2, and otherwise the
decision of row 4, which applies as row 2 lies in row 4. -/
def unarySymbolsDecision (idx : List ι) : Option Bool :=
  if unarySymbolsB P R idx then linearArgumentsDecision P R z idx else none

variable {P R}

/-- **(H) in row 4 is a check of `H_{2|P|}`**: for a programme of row 4 with its indices listed in
`idx`, the check of Proposition 7.5(2) at `2|P|`, with `|P|` computed, passes exactly when `P`
satisfies (H) on `R`. -/
theorem linearArguments_summaryCheck_iff {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (hP : LinearArguments P R) :
    summaryCheck P R z idx (2 * sizeOnROf P R idx) = true ↔ SatisfiesH P R := by
  let _ : Fintype ι := Fintype.ofList idx hidx
  rw [sizeOnROf_eq hidx, summaryCheck_iff P R z hidx]
  exact (linearArguments_satisfiesH_iff z hP).symm

/-- **(H) is decidable in row 4**, for a programme with finitely many indices, listed in `idx`: by
the check of `H_{2|P|}`. -/
def decideSatisfiesHOfLinearArguments {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (hP : LinearArguments P R) : Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (linearArguments_summaryCheck_iff z hidx hP)

/-- **`linearArgumentsDecision` says when it does not apply**: it returns `none` exactly when `P`
does not lie in row 4. -/
theorem linearArgumentsDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    linearArgumentsDecision P R z idx = none ↔ ¬ LinearArguments P R := by
  unfold linearArgumentsDecision
  split
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun h' => absurd ((linearArgumentsB_iff hidx).mp h) h'⟩
  · rename_i h
    exact ⟨fun _ hr => h ((linearArgumentsB_iff hidx).mpr hr), fun _ => rfl⟩

/-- **`linearArgumentsDecision` decides (H) in row 4** (Theorem 7.12, RES-082, row 4 of its Table
5, the decision of (H) and of whether `P` lies in the row): it returns `some v` exactly when `P`
lies in row 4 and `v` says whether `P` satisfies (H) on `R`. -/
theorem linearArgumentsDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    linearArgumentsDecision P R z idx = some v ↔
      LinearArguments P R ∧ (v = true ↔ SatisfiesH P R) := by
  unfold linearArgumentsDecision
  split
  · rename_i h
    have hr := (linearArgumentsB_iff hidx).mp h
    rw [Option.some.injEq, ← linearArguments_summaryCheck_iff z hidx hr]
    exact ⟨fun hv => ⟨hr, by rw [hv]⟩, fun ⟨_, hv⟩ => Bool.eq_iff_iff.mpr hv.symm⟩
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun ⟨hr, _⟩ => absurd ((linearArgumentsB_iff hidx).mpr hr) h⟩

/-- **`unarySymbolsDecision` says when it does not apply**: it returns `none` exactly when `P`
does not lie in row 2. -/
theorem unarySymbolsDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    unarySymbolsDecision P R z idx = none ↔ ¬ UnarySymbols P R := by
  unfold unarySymbolsDecision
  split
  · rename_i h
    have hr := (unarySymbolsB_iff hidx).mp h
    exact ⟨fun h' => absurd hr.linearArguments ((linearArgumentsDecision_eq_none_iff z hidx).mp h'),
      fun h' => absurd hr h'⟩
  · rename_i h
    exact ⟨fun _ hr => h ((unarySymbolsB_iff hidx).mpr hr), fun _ => rfl⟩

/-- **`unarySymbolsDecision` decides (H) in row 2** (Theorem 7.12, RES-082, row 2 of its Table 5,
the decision of (H) and of whether `P` lies in the row): it returns `some v` exactly when `P` lies
in row 2 and `v` says whether `P` satisfies (H) on `R`. -/
theorem unarySymbolsDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    unarySymbolsDecision P R z idx = some v ↔
      UnarySymbols P R ∧ (v = true ↔ SatisfiesH P R) := by
  unfold unarySymbolsDecision
  split
  · rename_i h
    have hr := (unarySymbolsB_iff hidx).mp h
    rw [linearArgumentsDecision_eq_some_iff z hidx v]
    exact ⟨fun ⟨_, hv⟩ => ⟨hr, hv⟩, fun ⟨_, hv⟩ => ⟨hr.linearArguments, hv⟩⟩
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun ⟨hr, _⟩ => absurd ((unarySymbolsB_iff hidx).mpr hr) h⟩

variable (P R)

/-- **The decision of (H) in row 4 on a list of every index**: `linearArgumentsDecision` on the
list of `idx`, whose answers need no further hypothesis (`linearArgumentsDecisionOn_eq_none_iff`,
`linearArgumentsDecisionOn_eq_some_iff`). -/
def linearArgumentsDecisionOn (idx : IndexList ι) : Option Bool :=
  linearArgumentsDecision P R z idx.list

/-- **The decision of (H) in row 2 on a list of every index**: `unarySymbolsDecision` on the list
of `idx`, whose answers need no further hypothesis (`unarySymbolsDecisionOn_eq_none_iff`,
`unarySymbolsDecisionOn_eq_some_iff`). -/
def unarySymbolsDecisionOn (idx : IndexList ι) : Option Bool :=
  unarySymbolsDecision P R z idx.list

variable {P R}

/-- **`linearArgumentsDecisionOn` says when it does not apply**: it returns `none` exactly when
`P` does not lie in row 4. -/
theorem linearArgumentsDecisionOn_eq_none_iff (idx : IndexList ι) :
    linearArgumentsDecisionOn P R z idx = none ↔ ¬ LinearArguments P R :=
  linearArgumentsDecision_eq_none_iff z idx.mem_list

/-- **`linearArgumentsDecisionOn` decides (H) in row 4** (Theorem 7.12, RES-082, row 4 of its
Table 5): it returns `some v` exactly when `P` lies in row 4 and `v` says whether `P` satisfies
(H) on `R`. -/
theorem linearArgumentsDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    linearArgumentsDecisionOn P R z idx = some v ↔
      LinearArguments P R ∧ (v = true ↔ SatisfiesH P R) :=
  linearArgumentsDecision_eq_some_iff z idx.mem_list v

/-- **`unarySymbolsDecisionOn` says when it does not apply**: it returns `none` exactly when `P`
does not lie in row 2. -/
theorem unarySymbolsDecisionOn_eq_none_iff (idx : IndexList ι) :
    unarySymbolsDecisionOn P R z idx = none ↔ ¬ UnarySymbols P R :=
  unarySymbolsDecision_eq_none_iff z idx.mem_list

/-- **`unarySymbolsDecisionOn` decides (H) in row 2** (Theorem 7.12, RES-082, row 2 of its Table
5): it returns `some v` exactly when `P` lies in row 2 and `v` says whether `P` satisfies (H) on
`R`. -/
theorem unarySymbolsDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    unarySymbolsDecisionOn P R z idx = some v ↔
      UnarySymbols P R ∧ (v = true ↔ SatisfiesH P R) :=
  unarySymbolsDecision_eq_some_iff z idx.mem_list v

end Decision

end Matchings
end Contraction
