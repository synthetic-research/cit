import TranscendentalSyntaxMathlib.Width.PureArguments
import TranscendentalSyntaxMathlib.Width.StepCycleDecision
import TranscendentalSyntaxMathlib.Width.VariablesOrGround

/-!
# Row 5: the decisions

The decisions in row 5 ("pure") of Table 5 of Theorem 7.12 (RES-082) of Paper IV (Resources) at
main 56c3623e, Section 7.7: from the clauses and a list of every index, whether a finite programme
lies in row 5 and, when it does, whether it satisfies (H).

* **Pure terms, read from the terms** (`isPureIn`, `isPureIn_iff`, `isPure`, `isPure_iff`): a term
  is pure in `y` when its leaves are all `y`, and pure when it is pure in its first variable.
* **Row 5 from the clauses** (`pureArgumentsB`, `pureArgumentsB_iff`, made a decision by
  `decidePureArguments`): every argument on `R` has no variable or is pure
  (`isGroundOrPure_iff`).
* **The height of row 5, computed** (`pureBoundOf`, `pureBoundOf_eq`): `h(2|pos|(2h + 1) + 1)`,
  with `h = hgt(P)` and `|pos|` computed (`heightBound_eq_hgt`, `positionCountOf_eq`).
* **The decisions** (`pureArgumentsDecision`, its `_eq_none_iff` and `_eq_some_iff`, and
  `pureArgumentsDecisionOn` on a list of every index). In row 5, (H) is `H_d` for that `d`
  (`pureArguments_satisfiesH_iff_hgt`), which the check of Proposition 7.5(2) decides
  (`summaryCheck_iff`): `pureArguments_summaryCheck_iff`.

These are other decisions than the printed one (Appendix A.6, the proof of row 5). It factors the
arguments, builds the letter programme and decides (H) for it as in row 4, in polynomial time.
Neither the search for the factors nor any cost is formalised.

Uses, from the core: `Term.vars`, `Term.Absent`, `Item`, `Literal`. From this package:
`Width/PureArguments.lean` (`IsPure`, `GroundOrPure`, `PureArguments`,
`pureArguments_satisfiesH_iff_hgt`), `Width/PureTerms.lean` (`PureTerm`),
`Width/VariablesOrGround.lean` (`forall_absent_iff_vars_eq_nil`), `Width/GradedDecision.lean`
(`argumentsOnR`, `mem_argumentsOnR`, `heightBound`, `heightsAtMost_heightBound`),
`Width/Matchings.lean` (`hgt`, `height_le_hgt`, `hgt_le`, `le_foldr_max`, `foldr_max_le`),
`Width/TreeSummaries.lean` (`summaryCheck`, `summaryCheck_iff`), `Width/StepCycleDecision.lean`
(`positionCountOf`, `positionCountOf_eq`) and `Width/ShiftGradedHypothesis.lean` (`IndexList`).
From Mathlib: `Fintype.ofList`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Pure terms, read from the terms -/

section Terms

/-- Whether a term is pure in the variable `y`: its leaves are all `y`. -/
def isPureIn (y : Nat) : Term Symbol → Bool
  | .var x => x == y
  | .symbol _ => false
  | .pair a b => isPureIn y a && isPureIn y b

/-- **The check of a pure term in `y` is correct**: it passes exactly on the terms `φ[y/y]`. -/
theorem isPureIn_iff {y : Nat} :
    ∀ {t : Term Symbol}, isPureIn y t = true ↔ ∃ φ : PureTerm, t = φ.subst (.var y)
  | .var x => by
    change (x == y) = true ↔ _
    rw [beq_iff_eq]
    constructor
    · rintro rfl
      exact ⟨.var, rfl⟩
    · rintro ⟨φ, hφ⟩
      cases φ with
      | var => exact Term.var.inj hφ
      | pair _ _ => exact nomatch hφ
  | .symbol _ => by
    change false = true ↔ _
    refine ⟨fun h => absurd h Bool.false_ne_true, ?_⟩
    rintro ⟨φ, hφ⟩
    cases φ with
    | var => exact nomatch hφ
    | pair _ _ => exact nomatch hφ
  | .pair a b => by
    change (isPureIn y a && isPureIn y b) = true ↔ _
    rw [Bool.and_eq_true, isPureIn_iff, isPureIn_iff]
    constructor
    · rintro ⟨⟨φa, rfl⟩, ⟨φb, rfl⟩⟩
      exact ⟨.pair φa φb, rfl⟩
    · rintro ⟨φ, hφ⟩
      cases φ with
      | var => exact nomatch hφ
      | pair φa φb =>
        obtain ⟨h₁, h₂⟩ := Term.pair.inj hφ
        exact ⟨⟨φa, h₁⟩, ⟨φb, h₂⟩⟩

/-- The first variable of `φ[y/y]` is `y`. -/
theorem exists_vars_subst_var (y : Nat) :
    ∀ φ : PureTerm, ∃ l, (φ.subst (.var y : Term Symbol)).vars = y :: l
  | .var => ⟨[], rfl⟩
  | .pair φa φb => by
    obtain ⟨l, hl⟩ := exists_vars_subst_var y φa
    refine ⟨l ++ (φb.subst (.var y : Term Symbol)).vars, ?_⟩
    change (φa.subst (.var y : Term Symbol)).vars ++ (φb.subst (.var y : Term Symbol)).vars = _
    rw [hl, List.cons_append]

/-- Whether a term is pure: pure in its first variable, if it has one. -/
def isPure (t : Term Symbol) : Bool :=
  match t.vars with
  | [] => false
  | y :: _ => isPureIn y t

/-- **The check of a pure term is correct.** -/
theorem isPure_iff {t : Term Symbol} : isPure t = true ↔ IsPure t := by
  constructor
  · intro h
    unfold isPure at h
    split at h
    · exact absurd h Bool.false_ne_true
    · next y _ _ =>
      obtain ⟨φ, hφ⟩ := isPureIn_iff.mp h
      exact ⟨φ, y, hφ⟩
  · rintro ⟨φ, y, rfl⟩
    obtain ⟨l, hl⟩ := exists_vars_subst_var y φ
    unfold isPure
    rw [hl]
    exact isPureIn_iff.mpr ⟨φ, rfl⟩

/-- Whether a term is ground or pure. -/
def isGroundOrPure (t : Term Symbol) : Bool :=
  t.vars.isEmpty || isPure t

/-- **The check of a term of row 5 is correct**: it passes exactly on the ground terms and the
pure ones. -/
theorem isGroundOrPure_iff {t : Term Symbol} : isGroundOrPure t = true ↔ GroundOrPure t := by
  rw [isGroundOrPure, Bool.or_eq_true, List.isEmpty_iff, ← forall_absent_iff_vars_eq_nil,
    isPure_iff]
  rfl

end Terms

/-! ## Row 5 from the clauses -/

section Clauses

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (idx : List ι)

/-- **Whether `P` lies in row 5**, read from the clauses of the indices in `idx`: every argument
on `R` is ground or pure. -/
def pureArgumentsB : Bool :=
  idx.all fun j => (argumentsOnR P R j).all isGroundOrPure

variable {P R idx}

/-- **The check of row 5 is correct**: when `idx` lists every index, `pureArgumentsB` passes
exactly when `P` lies in row 5. -/
theorem pureArgumentsB_iff (hidx : ∀ j, j ∈ idx) :
    pureArgumentsB P R idx = true ↔ PureArguments P R := by
  simp only [pureArgumentsB, List.all_eq_true]
  constructor
  · intro h i a ha hR
    exact isGroundOrPure_iff.mp (h i (hidx i) a.arg (mem_argumentsOnR.mpr ⟨a, ha, hR, rfl⟩))
  · intro h j _ t ht
    obtain ⟨a, ha, hR, rfl⟩ := mem_argumentsOnR.mp ht
    exact isGroundOrPure_iff.mpr (h j a ha hR)

/-- **Whether `P` lies in row 5 is decidable**, for a programme with finitely many indices, listed
in `idx`: by `pureArgumentsB`, through `decidable_of_iff`. -/
def decidePureArguments (hidx : ∀ j, j ∈ idx) : Decidable (PureArguments P R) :=
  decidable_of_iff _ (pureArgumentsB_iff hidx)

/-- **`h` is computed**: when `idx` lists every index, `heightBound` is `hgt(P)`, the largest
height of an argument on `R`. -/
theorem heightBound_eq_hgt [Fintype ι] (hidx : ∀ j, j ∈ idx) : heightBound P R idx = hgt P R := by
  refine Nat.le_antisymm (foldr_max_le fun n hn => ?_) (hgt_le (heightsAtMost_heightBound hidx))
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hn
  refine foldr_max_le fun m hm => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  obtain ⟨a, ha, hR, rfl⟩ := mem_argumentsOnR.mp ht
  exact height_le_hgt j a ha hR

end Clauses

/-! ## The decisions -/

section Decision

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (z : Symbol)

/-- **The height of row 5, computed** from the clauses of the indices in `idx`:
`h(2|pos|(2h + 1) + 1)`, with `h` the largest height of an argument on `R` and `|pos|` the number
of positions on `R`. -/
def pureBoundOf (idx : List ι) : Nat :=
  heightBound P R idx * (2 * (positionCountOf P R idx * (2 * heightBound P R idx + 1)) + 1)

/-- **The decision of (H) in row 5**: `none` when `P` does not lie in row 5, and otherwise the
check of `H_d` of Proposition 7.5(2) for the `d` of row 5, computed. The symbol `z` plays the
paper's `nil`. The answers mean this only when `idx` lists every index; `pureArgumentsDecisionOn`
takes the list with the proof that it lists every index. -/
def pureArgumentsDecision (idx : List ι) : Option Bool :=
  if pureArgumentsB P R idx then some (summaryCheck P R z idx (pureBoundOf P R idx)) else none

variable {P R}

omit [DecidableEq Symbol] in
/-- **The computed height is the `d` of row 5**: when `idx` lists every index, `pureBoundOf` is
`h(2|pos|(2h + 1) + 1)` for `h = hgt(P)`. -/
theorem pureBoundOf_eq [Fintype ι] {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    pureBoundOf P R idx = hgt P R * (2 * (positionCount P R * (2 * hgt P R + 1)) + 1) := by
  rw [pureBoundOf, heightBound_eq_hgt hidx, positionCountOf_eq hidx]

/-- **(H) in row 5 is a check of `H_d`**: for a programme of row 5 with its indices listed in
`idx`, the check of Proposition 7.5(2) at `d = h(2|pos|(2h + 1) + 1)`, computed, passes exactly
when `P` satisfies (H) on `R`. -/
theorem pureArguments_summaryCheck_iff {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (hP : PureArguments P R) :
    summaryCheck P R z idx (pureBoundOf P R idx) = true ↔ SatisfiesH P R := by
  let _ : Fintype ι := Fintype.ofList idx hidx
  rw [pureBoundOf_eq hidx, summaryCheck_iff P R z hidx]
  exact (pureArguments_satisfiesH_iff_hgt z hP).symm

/-- **(H) is decidable in row 5**, for a programme with finitely many indices, listed in `idx`: by
the check of `H_d` for the `d` of row 5. -/
def decideSatisfiesHOfPureArguments {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (hP : PureArguments P R) : Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (pureArguments_summaryCheck_iff z hidx hP)

/-- **`pureArgumentsDecision` says when it does not apply**: it returns `none` exactly when `P`
does not lie in row 5. -/
theorem pureArgumentsDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    pureArgumentsDecision P R z idx = none ↔ ¬ PureArguments P R := by
  unfold pureArgumentsDecision
  split
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun h' => absurd ((pureArgumentsB_iff hidx).mp h) h'⟩
  · rename_i h
    exact ⟨fun _ hr => h ((pureArgumentsB_iff hidx).mpr hr), fun _ => rfl⟩

/-- **`pureArgumentsDecision` decides (H) in row 5** (Theorem 7.12, RES-082, row 5 of its Table 5,
the decision of (H) and of whether `P` lies in the row): it returns `some v` exactly when `P` lies
in row 5 and `v` says whether `P` satisfies (H) on `R`. -/
theorem pureArgumentsDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    pureArgumentsDecision P R z idx = some v ↔
      PureArguments P R ∧ (v = true ↔ SatisfiesH P R) := by
  unfold pureArgumentsDecision
  split
  · rename_i h
    have hr := (pureArgumentsB_iff hidx).mp h
    rw [Option.some.injEq, ← pureArguments_summaryCheck_iff z hidx hr]
    exact ⟨fun hv => ⟨hr, by rw [hv]⟩, fun ⟨_, hv⟩ => Bool.eq_iff_iff.mpr hv.symm⟩
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun ⟨hr, _⟩ => absurd ((pureArgumentsB_iff hidx).mpr hr) h⟩

variable (P R)

/-- **The decision of (H) in row 5 on a list of every index**: `pureArgumentsDecision` on the list
of `idx`, whose answers need no further hypothesis (`pureArgumentsDecisionOn_eq_none_iff`,
`pureArgumentsDecisionOn_eq_some_iff`). -/
def pureArgumentsDecisionOn (idx : IndexList ι) : Option Bool :=
  pureArgumentsDecision P R z idx.list

variable {P R}

/-- **`pureArgumentsDecisionOn` says when it does not apply**: it returns `none` exactly when `P`
does not lie in row 5. -/
theorem pureArgumentsDecisionOn_eq_none_iff (idx : IndexList ι) :
    pureArgumentsDecisionOn P R z idx = none ↔ ¬ PureArguments P R :=
  pureArgumentsDecision_eq_none_iff z idx.mem_list

/-- **`pureArgumentsDecisionOn` decides (H) in row 5** (Theorem 7.12, RES-082, row 5 of its Table
5): it returns `some v` exactly when `P` lies in row 5 and `v` says whether `P` satisfies (H) on
`R`. -/
theorem pureArgumentsDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    pureArgumentsDecisionOn P R z idx = some v ↔
      PureArguments P R ∧ (v = true ↔ SatisfiesH P R) :=
  pureArgumentsDecision_eq_some_iff z idx.mem_list v

end Decision

end Matchings
end Contraction
