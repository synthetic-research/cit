import TranscendentalSyntaxMathlib.Width.GradedDecision

/-!
# Row 1: variables or ground terms

Row 1 ("variables or ground terms") of Table 5 of Theorem 7.12 (RES-082) of Paper IV (Resources),
Section 7.7: every argument on `R` is a variable or a ground term. Every place of a variable among
these arguments then sits at depth `0`, so the programme is graded and row 1 lies in row 14
(`VariablesOrGround.graded`): its bound `h := hgt(P)` and its decision are those of row 14.

* **The row** (`VariablesOrGround`), read from the clauses (`isVariableOrGround`,
  `variablesOrGroundB`, `variablesOrGroundB_iff`, made a decision by `decideVariablesOrGround`).
* **Its bound** (`variablesOrGround_satisfiesH_iff_hgt`): a finite programme of row 1 satisfies (H)
  on `R` exactly when it satisfies `H_h`, by `graded_satisfiesH_iff_hgt`.
* **Its decision** (`variablesOrGroundDecision`, `variablesOrGroundDecision_eq_none_iff`,
  `variablesOrGroundDecision_eq_some_iff`, and `variablesOrGroundDecisionOn` on a list of every
  index): whether `P` lies in row 1 and, when it does, whether it satisfies (H), by the decision of
  row 14 (`gradedDecision`).

This is another proof than the printed one (Appendix A.6, "Rows 1, 3 and 13"), which solves the
equations of a matching along chains of variables and ground terms, and decides (H) by a search in
a graph `G_1` with two vertices for each position, in `O(|pos|^3)` operations; that graph and that
cost are not formalised. A ground term is read as in the rest of this folder: every variable is
absent from it (`Term.Absent`); this is the same as an empty list of variables
(`forall_absent_iff_vars_eq_nil`), the reading of some other folders of this package.

Uses, from the core: `Term.vars`, `Term.Absent`, `Item`, `Literal`. From this package:
`Width/GradedFlows.lean` (`GradedFlows.PlaceAt`, `GradedFlows.not_absent_of_placeAt`),
`Width/GradedMatchings.lean` (`graded_satisfiesH_iff_hgt`), `Width/Matchings.lean`
(`GradedProgramme`, `SatisfiesH`, `SatisfiesHeight`, `hgt`), `Width/ShiftGradedHypothesis.lean`
(`IndexList`) and `Width/GradedDecision.lean` (`argumentsOnR`, `mem_argumentsOnR`,
`gradedDecision`, `gradedDecision_eq_none_iff`, `gradedDecision_eq_some_iff`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- **Row 1 of Table 5** ("variables or ground terms", Theorem 7.12, RES-082): every argument on
`R` is a variable or a ground term. -/
def VariablesOrGround (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∀ (i : ι) (a : Literal Symbol), Item.literal a ∈ P i → R a.symbol →
    (∃ y, a.arg = .var y) ∨ ∀ y, Term.Absent y a.arg

/-- **Row 1 lies in row 14**: every place of a variable among the arguments on `R` sits at depth
`0`, so a programme of row 1 is graded. -/
theorem VariablesOrGround.graded {P : ι → Clause Symbol} {R : Symbol → Prop}
    (h : VariablesOrGround P R) : GradedProgramme P R := by
  have depth : ∀ {i : ι} {a : Literal Symbol}, Item.literal a ∈ P i → R a.symbol →
      ∀ {x d : Nat}, GradedFlows.PlaceAt x d 0 a.arg → d = 0 := by
    intro i a ha hR x d hp
    rcases h i a ha hR with ⟨y, hy⟩ | hg
    · rw [hy] at hp
      obtain ⟨-, hd⟩ := hp
      omega
    · exact absurd (hg x) (GradedFlows.not_absent_of_placeAt hp)
  intro i a b ha hRa hb hRb x d e hd he
  rw [depth ha hRa hd, depth hb hRb he]

/-- **Row 1's bound** (Theorem 7.12, RES-082, row 1 of its Table 5): a finite programme of row 1
satisfies (H) on `R` exactly when it satisfies `H_h`, for `h := hgt(P)`. The symbol `c` plays the
paper's `nil`. -/
theorem variablesOrGround_satisfiesH_iff_hgt [Fintype ι] {P : ι → Clause Symbol}
    {R : Symbol → Prop} (c : Symbol) (hP : VariablesOrGround P R) :
    SatisfiesH P R ↔ SatisfiesHeight P R (hgt P R) :=
  graded_satisfiesH_iff_hgt c hP.graded

/-! ## Row 1 from the clauses -/

/-- No variable is left exactly when the list of the variables of the term is empty. -/
theorem forall_absent_iff_vars_eq_nil : ∀ {t : Term Symbol}, (∀ y, Term.Absent y t) ↔ t.vars = []
  | .var x => ⟨fun h => absurd rfl (h x), fun h => absurd h (List.cons_ne_nil _ _)⟩
  | .symbol _ => ⟨fun _ => rfl, fun _ _ => trivial⟩
  | .pair a b => by
    change (∀ y, Term.Absent y a ∧ Term.Absent y b) ↔ a.vars ++ b.vars = []
    rw [List.append_eq_nil_iff, ← forall_absent_iff_vars_eq_nil, ← forall_absent_iff_vars_eq_nil]
    exact ⟨fun h => ⟨fun y => (h y).1, fun y => (h y).2⟩, fun h y => ⟨h.1 y, h.2 y⟩⟩

/-- Whether a term is a variable or a ground term. -/
def isVariableOrGround : Term Symbol → Bool
  | .var _ => true
  | .symbol _ => true
  | .pair a b => (Term.pair a b).vars.isEmpty

theorem isVariableOrGround_iff {t : Term Symbol} :
    isVariableOrGround t = true ↔ (∃ y, t = .var y) ∨ ∀ y, Term.Absent y t := by
  cases t with
  | var x => exact ⟨fun _ => Or.inl ⟨x, rfl⟩, fun _ => rfl⟩
  | symbol _ => exact ⟨fun _ => Or.inr fun _ => trivial, fun _ => rfl⟩
  | pair a b =>
    change (Term.pair a b).vars.isEmpty = true ↔ _
    rw [List.isEmpty_iff, ← forall_absent_iff_vars_eq_nil]
    exact ⟨Or.inr, fun h => h.resolve_left fun ⟨_, hy⟩ => nomatch hy⟩

section Clauses

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (idx : List ι)

/-- **Whether `P` lies in row 1**, read from the clauses of the indices in `idx`: every argument
on `R` is a variable or a ground term. -/
def variablesOrGroundB : Bool :=
  idx.all fun j => (argumentsOnR P R j).all isVariableOrGround

variable {P R idx}

/-- **The check of row 1 is correct**: when `idx` lists every index, `variablesOrGroundB` passes
exactly when `P` lies in row 1. -/
theorem variablesOrGroundB_iff (hidx : ∀ j, j ∈ idx) :
    variablesOrGroundB P R idx = true ↔ VariablesOrGround P R := by
  simp only [variablesOrGroundB, List.all_eq_true]
  constructor
  · intro h i a ha hR
    exact isVariableOrGround_iff.mp (h i (hidx i) a.arg (mem_argumentsOnR.mpr ⟨a, ha, hR, rfl⟩))
  · intro h j _ t ht
    obtain ⟨a, ha, hR, rfl⟩ := mem_argumentsOnR.mp ht
    exact isVariableOrGround_iff.mpr (h j a ha hR)

/-- **Whether `P` lies in row 1 is decidable**, for a programme with finitely many indices, listed
in `idx`: by `variablesOrGroundB`, through `decidable_of_iff`. -/
def decideVariablesOrGround (hidx : ∀ j, j ∈ idx) : Decidable (VariablesOrGround P R) :=
  decidable_of_iff _ (variablesOrGroundB_iff hidx)

end Clauses

/-! ## The decision -/

section Decision

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (z : Symbol)

/-- **The decision of (H) in row 1**: `none` when `P` does not lie in row 1, and otherwise the
decision of row 14, which applies as row 1 lies in row 14. The symbol `z` plays the paper's `nil`.
The answers mean this only when `idx` lists every index; `variablesOrGroundDecisionOn` takes the
list with the proof that it lists every index. -/
def variablesOrGroundDecision (idx : List ι) : Option Bool :=
  if variablesOrGroundB P R idx then gradedDecision P R z idx else none

variable {P R}

/-- **`variablesOrGroundDecision` says when it does not apply**: it returns `none` exactly when
`P` does not lie in row 1. -/
theorem variablesOrGroundDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    variablesOrGroundDecision P R z idx = none ↔ ¬ VariablesOrGround P R := by
  unfold variablesOrGroundDecision
  split
  · rename_i h
    have hr := (variablesOrGroundB_iff hidx).mp h
    exact ⟨fun h' => absurd hr.graded ((gradedDecision_eq_none_iff z hidx).mp h'),
      fun h' => absurd hr h'⟩
  · rename_i h
    exact ⟨fun _ hr => h ((variablesOrGroundB_iff hidx).mpr hr), fun _ => rfl⟩

/-- **`variablesOrGroundDecision` decides (H) in row 1** (Theorem 7.12, RES-082, row 1 of its
Table 5, the decision of (H) and of whether `P` lies in the row): it returns `some v` exactly when
`P` lies in row 1 and `v` says whether `P` satisfies (H) on `R`. -/
theorem variablesOrGroundDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    variablesOrGroundDecision P R z idx = some v ↔
      VariablesOrGround P R ∧ (v = true ↔ SatisfiesH P R) := by
  unfold variablesOrGroundDecision
  split
  · rename_i h
    have hr := (variablesOrGroundB_iff hidx).mp h
    rw [gradedDecision_eq_some_iff z hidx v]
    exact ⟨fun ⟨_, hv⟩ => ⟨hr, hv⟩, fun ⟨_, hv⟩ => ⟨hr.graded, hv⟩⟩
  · rename_i h
    exact ⟨fun h' => (nomatch h'),
      fun ⟨hr, _⟩ => absurd ((variablesOrGroundB_iff hidx).mpr hr) h⟩

variable (P R)

/-- **The decision of (H) in row 1 on a list of every index**: `variablesOrGroundDecision` on the
list of `idx`, whose answers need no further hypothesis
(`variablesOrGroundDecisionOn_eq_none_iff`, `variablesOrGroundDecisionOn_eq_some_iff`). -/
def variablesOrGroundDecisionOn (idx : IndexList ι) : Option Bool :=
  variablesOrGroundDecision P R z idx.list

variable {P R}

/-- **`variablesOrGroundDecisionOn` says when it does not apply**: it returns `none` exactly when
`P` does not lie in row 1. -/
theorem variablesOrGroundDecisionOn_eq_none_iff (idx : IndexList ι) :
    variablesOrGroundDecisionOn P R z idx = none ↔ ¬ VariablesOrGround P R :=
  variablesOrGroundDecision_eq_none_iff z idx.mem_list

/-- **`variablesOrGroundDecisionOn` decides (H) in row 1** (Theorem 7.12, RES-082, row 1 of its
Table 5): it returns `some v` exactly when `P` lies in row 1 and `v` says whether `P` satisfies
(H) on `R`. -/
theorem variablesOrGroundDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    variablesOrGroundDecisionOn P R z idx = some v ↔
      VariablesOrGround P R ∧ (v = true ↔ SatisfiesH P R) :=
  variablesOrGroundDecision_eq_some_iff z idx.mem_list v

end Decision

end Matchings
end Contraction
