import TranscendentalSyntaxMathlib.Width.GradedMatchings
import TranscendentalSyntaxMathlib.Width.ShiftGradedHypothesis
import TranscendentalSyntaxMathlib.Width.TreeSummaries

/-!
# Deciding (H) in row 14

Row 14 ("graded") of Table 5 of Theorem 7.12 (RES-082) of Paper IV (Resources), being placed in
Paper IV Section 7 with Proposition "Graded clauses": whether a finite programme lies in row 14,
and, when it does, whether it satisfies (H), are decided from its clauses.

* **Whether `P` is graded** (`gradedB`, `gradedB_iff`): within each index, any two places of one
  variable among the arguments on `R` have one depth. The places of the variables of a term are
  listed with their depths (`placeDepths`, `mem_placeDepths`).
* **A bound of the heights** (`heightBound`, `heightsAtMost_heightBound`): the largest height of an
  argument on `R`, computed from the clauses.
* **The decision** (`gradedDecision`, `gradedDecision_eq_none_iff`, `gradedDecision_eq_some_iff`,
  and `gradedDecisionOn` on a list of every index): on a graded programme, (H) is `H_h` for every
  bound `h` of the heights of the arguments on `R` (`graded_satisfiesH_iff`), and `H_h` is decided
  by the summaries of the trees (`summaryCheck_iff`, Proposition 7.5(2)).
* **(H) read on tree matchings** (`graded_satisfiesH_iff_treeMatchings`, Theorem 7.14(1),
  RES-140): a finite graded programme satisfies (H) exactly when every tree matching is solvable.

Uses, from the core: `Item`, `Literal`, `Interaction.Solvable`, `ProtectedFork.height`. From this
package: `Width/GradedMatchings.lean` (`graded_satisfiesH_iff`, `graded_satisfiesH_iff_hgt`,
`graded_ground_unifier_of_solvable`), `Width/Matchings.lean` (`GradedProgramme`,
`HeightsAtMost`, `SatisfiesH`, `IsTreeMatching`, `height_le_hgt`, `le_foldr_max`),
`Width/GradedFlows.lean` (`GradedFlows.PlaceAt`), `Width/ShiftGradedHypothesis.lean`
(`IndexList`), `Width/TreeCoverings.lean` (`satisfiesHeight_iff_treeMatchings`) and
`Width/TreeSummaries.lean` (`summaryCheck`, `summaryCheck_iff`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Places and their depths -/

/-- The places of the variables of a term, each as the pair of its variable and its depth, when the
term sits at the depth `d`. -/
def placeDepths : Nat → Term Symbol → List (Nat × Nat)
  | d, .var y => [(y, d)]
  | _, .symbol _ => []
  | d, .pair a b => placeDepths (d + 1) a ++ placeDepths (d + 1) b

theorem mem_placeDepths {x i : Nat} :
    ∀ {d : Nat} {t : Term Symbol}, (x, i) ∈ placeDepths d t ↔ GradedFlows.PlaceAt x i d t
  | d, .var y => by
    simp only [placeDepths, List.mem_singleton, Prod.mk.injEq, GradedFlows.PlaceAt]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
  | _, .symbol _ => by simp [placeDepths, GradedFlows.PlaceAt]
  | d, .pair a b => by
    change (x, i) ∈ placeDepths (d + 1) a ++ placeDepths (d + 1) b ↔
      GradedFlows.PlaceAt x i (d + 1) a ∨ GradedFlows.PlaceAt x i (d + 1) b
    rw [List.mem_append, mem_placeDepths, mem_placeDepths]

/-! ## Row 14 from the clauses -/

section Clauses

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]

/-- The arguments on `R` of the clause of `j`. -/
def argumentsOnR (j : ι) : List (Term Symbol) :=
  (P j).filterMap fun it =>
    match it with
    | .literal a => if R a.symbol then some a.arg else none
    | .term _ => none

variable {P R} in
theorem mem_argumentsOnR {j : ι} {t : Term Symbol} :
    t ∈ argumentsOnR P R j ↔ ∃ a, Item.literal a ∈ P j ∧ R a.symbol ∧ a.arg = t := by
  simp only [argumentsOnR, List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, h⟩
    cases it with
    | term _ => simp at h
    | literal a =>
      by_cases hR : R a.symbol
      · simp only [hR, ↓reduceIte, Option.some.injEq] at h
        exact ⟨a, hit, hR, h⟩
      · simp [hR] at h
  · rintro ⟨a, ha, hR, rfl⟩
    exact ⟨.literal a, ha, by simp [hR]⟩

variable (idx : List ι)

/-- **Whether `P` is graded**, read from the clauses of the indices in `idx`: within each index,
any two places of one variable among the arguments on `R` have one depth. -/
def gradedB : Bool :=
  idx.all fun j => (argumentsOnR P R j).all fun s => (argumentsOnR P R j).all fun t =>
    (placeDepths 0 s).all fun p => (placeDepths 0 t).all fun q => decide (p.1 = q.1 → p.2 = q.2)

/-- **A bound of the heights** of the arguments on `R`, computed from the clauses of the indices
in `idx`: the largest of their heights. -/
def heightBound : Nat :=
  (idx.map fun j => ((argumentsOnR P R j).map height).foldr max 0).foldr max 0

variable {P R idx}

/-- **The check of row 14 is correct**: when `idx` lists every index, `gradedB` passes exactly
when `P` is graded on `R` (row 14 of Table 5 of Theorem 7.12, RES-082). -/
theorem gradedB_iff (hidx : ∀ j, j ∈ idx) : gradedB P R idx = true ↔ GradedProgramme P R := by
  simp only [gradedB, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i a b ha hRa hb hRb x d e hd he
    exact h i (hidx i) a.arg (mem_argumentsOnR.mpr ⟨a, ha, hRa, rfl⟩) b.arg
      (mem_argumentsOnR.mpr ⟨b, hb, hRb, rfl⟩) (x, d) (mem_placeDepths.mpr hd) (x, e)
      (mem_placeDepths.mpr he) rfl
  · intro h j _ s hs t ht p hp q hq hpq
    obtain ⟨a, ha, hRa, rfl⟩ := mem_argumentsOnR.mp hs
    obtain ⟨b, hb, hRb, rfl⟩ := mem_argumentsOnR.mp ht
    have hq' : GradedFlows.PlaceAt p.1 q.2 0 b.arg := by
      rw [hpq]
      exact mem_placeDepths.mp hq
    exact h j a b ha hRa hb hRb p.1 p.2 q.2 (mem_placeDepths.mp hp) hq'

/-- The computed bound bounds the heights of the arguments on `R`, when `idx` lists every
index. -/
theorem heightsAtMost_heightBound (hidx : ∀ j, j ∈ idx) :
    HeightsAtMost P R (heightBound P R idx) := by
  intro i a ha hR
  have h₁ : height a.arg ≤ ((argumentsOnR P R i).map height).foldr max 0 :=
    le_foldr_max (List.mem_map_of_mem (mem_argumentsOnR.mpr ⟨a, ha, hR, rfl⟩))
  exact h₁.trans (le_foldr_max (List.mem_map_of_mem
    (f := fun j => ((argumentsOnR P R j).map height).foldr max 0) (hidx i)))

end Clauses

/-! ## Tree matchings -/

section Trees

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- **(H) on a graded programme is read on its tree matchings** (Theorem 7.14(1), RES-140, of
Paper IV): a finite graded programme satisfies (H) on `R` exactly when every tree matching of it
is solvable. The symbol `c` plays the paper's `nil`. The printed proof reads the cell graphs;
here a solvable matching of a graded programme has a ground unifier within height `hgt(P)`
(`graded_ground_unifier_of_solvable`), so the tree matchings give `H_h` by Proposition 7.5(1)
(`satisfiesHeight_iff_treeMatchings`), and `H_h` is (H) (`graded_satisfiesH_iff_hgt`). -/
theorem graded_satisfiesH_iff_treeMatchings [Fintype ι] (c : Symbol) (hP : GradedProgramme P R) :
    SatisfiesH P R ↔
      ∀ Γ : TranscendentalSyntax.Interaction ι, IsTreeMatching P R Γ → Γ.Solvable P := by
  have : Nonempty Symbol := ⟨c⟩
  refine ⟨fun h Γ hΓ => h Γ hΓ.1, fun h => ?_⟩
  rw [graded_satisfiesH_iff_hgt c hP, satisfiesHeight_iff_treeMatchings]
  exact fun Γ hΓ => graded_ground_unifier_of_solvable c hP height_le_hgt hΓ.1 (h Γ hΓ)

end Trees

/-! ## The decision -/

section Decision

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (z : Symbol)

/-- **The decision of (H) in row 14**: `none` when `P` is not graded, and otherwise the answer of
the check of `H_h` (`summaryCheck`), for the computed bound `h` of the heights. The symbol `z`
plays the paper's `nil`. The answers mean this only when `idx` lists every index, as
`gradedDecision_eq_none_iff` and `gradedDecision_eq_some_iff` assume; `gradedDecisionOn` takes
the list with the proof that it lists every index. -/
def gradedDecision (idx : List ι) : Option Bool :=
  if gradedB P R idx then some (summaryCheck P R z idx (heightBound P R idx)) else none

variable {P R}

/-- **`gradedDecision` says when it does not apply**: it returns `none` exactly when `P` is not
graded on `R`. -/
theorem gradedDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    gradedDecision P R z idx = none ↔ ¬ GradedProgramme P R := by
  rw [← gradedB_iff hidx]
  unfold gradedDecision
  split <;> simp_all

/-- **`gradedDecision` decides (H) in row 14** (Theorem 7.12, RES-082, row 14 of its Table 5, the
decision of (H) and of whether `P` lies in the row): it returns `some v` exactly when `P` is
graded on `R` and `v` says whether `P` satisfies (H) on `R`. -/
theorem gradedDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    gradedDecision P R z idx = some v ↔ GradedProgramme P R ∧ (v = true ↔ SatisfiesH P R) := by
  unfold gradedDecision
  split
  · rename_i h
    have hg := (gradedB_iff hidx).mp h
    have hc : summaryCheck P R z idx (heightBound P R idx) = true ↔ SatisfiesH P R :=
      (summaryCheck_iff P R z hidx _).trans
        (graded_satisfiesH_iff z hg (heightsAtMost_heightBound hidx)).symm
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨hg, hc⟩
    · rintro ⟨-, hv⟩
      cases v <;> cases e : summaryCheck P R z idx (heightBound P R idx) <;> simp_all
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    intro hg
    exact absurd ((gradedB_iff hidx).mpr hg) h

/-- **Whether `P` is graded is decidable**, for a programme with finitely many indices, listed in
`idx`: by `gradedB`, through `decidable_of_iff`. -/
def decideGraded {idx : List ι} (hidx : ∀ j, j ∈ idx) : Decidable (GradedProgramme P R) :=
  decidable_of_iff _ (gradedB_iff hidx)

/-- **(H) is decidable on a graded programme** with finitely many indices, listed in `idx` (row 14
of Table 5 of Theorem 7.12, RES-082): by the check of `H_h` for the computed bound `h`. -/
def decideSatisfiesHOfGraded {idx : List ι} (hidx : ∀ j, j ∈ idx) (hP : GradedProgramme P R) :
    Decidable (SatisfiesH P R) :=
  decidable_of_iff _ ((summaryCheck_iff P R z hidx (heightBound P R idx)).trans
    (graded_satisfiesH_iff z hP (heightsAtMost_heightBound hidx)).symm)

variable (P R)

/-- **The decision of (H) in row 14 on a list of every index**: `gradedDecision` on the list of
`idx`, whose answers need no further hypothesis (`gradedDecisionOn_eq_none_iff`,
`gradedDecisionOn_eq_some_iff`). -/
def gradedDecisionOn (idx : IndexList ι) : Option Bool :=
  gradedDecision P R z idx.list

variable {P R}

/-- **`gradedDecisionOn` says when it does not apply**: it returns `none` exactly when `P` is not
graded on `R`. -/
theorem gradedDecisionOn_eq_none_iff (idx : IndexList ι) :
    gradedDecisionOn P R z idx = none ↔ ¬ GradedProgramme P R :=
  gradedDecision_eq_none_iff z idx.mem_list

/-- **`gradedDecisionOn` decides (H) in row 14** (Theorem 7.12, RES-082, row 14 of its Table 5):
it returns `some v` exactly when `P` is graded on `R` and `v` says whether `P` satisfies (H) on
`R`. -/
theorem gradedDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    gradedDecisionOn P R z idx = some v ↔ GradedProgramme P R ∧ (v = true ↔ SatisfiesH P R) :=
  gradedDecision_eq_some_iff z idx.mem_list v

end Decision

end Matchings
end Contraction
