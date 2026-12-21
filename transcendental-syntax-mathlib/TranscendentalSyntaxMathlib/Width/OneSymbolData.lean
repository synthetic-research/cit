import TranscendentalSyntaxMathlib.Width.ShiftGradedDecision

/-!
# The data of a one-symbol programme, read off its clauses

A one-symbol programme on `R` (`OneSymbol`, `Width/RouteFlows.lean`, being placed in Paper IV
(Resources) Section 7.9, "Two positions per index") comes with its data: the symbol `b`, the flows
`E` and the two positions `negAt` and `posAt` of each index. Here these data are read off the
clauses, so that the decisions of `H_d` (Proposition 7.5(2), RES-075, of Paper IV at main
1bc4e5e9) and of (H) (Theorem "Shift-graded clauses"(1), RES-139, being placed in Paper IV
Section 7.9) take the programme alone.

* **The positions** (`signedOnB`, `firstPosition`, `negAtOf`, `posAtOf`): the first position of
  the clause `P i` with a negative literal whose symbol is in `R`, and the first with a positive
  one; `0` when there is none.
* **The flows and the symbol** (`argAt`, `flowOf`, `symbolAt`, `symbolOf`): the arguments of the
  literals at these positions, and the symbol of the negative literal of the first index of a
  list with a position on `R`.
* **They are one-symbol data** (`OneSymbol.firstPosition_neg`, `OneSymbol.negAtOf_eq`,
  `OneSymbol.flowOf_eq`, `OneSymbol.symbolOf_eq`, `OneSymbol.ofClauses`, `OneSymbol.ofSymbolOf`):
  when a programme is a one-symbol programme on `R` with some data, the data read off its clauses
  agree with them at every index with a position on `R`, where alone `OneSymbol` looks at them
  (`OneSymbol.congr`). So it is a one-symbol programme with the data read off its clauses.
* **Decisions from the programme alone** (`IsOneSymbol`, `heightCheckOf`,
  `IsOneSymbol.heightCheckOf_iff`, `IsOneSymbol.decideSatisfiesHeight`; `IsShiftGradedOneSymbol`,
  `shiftGradedCheckOf`, `IsShiftGradedOneSymbol.shiftGradedCheckOf_iff`,
  `IsShiftGradedOneSymbol.decideSatisfiesH`): the checks `heightCheck` and `shiftGradedCheck` on
  the data read off the clauses. The decision of (H) takes the programme `P`, the set `R` with its
  membership decided, the proof that `P` is a shift-graded one-symbol programme on `R`, and a list
  `idx` of all the indices. When no index has a position on `R` there is no symbol to read, and
  `H_d` and (H) hold.

Uses, from the core: `Literal`, `Sign`, `Item.literal?`. From Lean's library: `List.find?`,
`List.find?_some`, `List.find?_eq_none`, `List.findSome?`, `List.exists_of_findSome?_eq_some`,
`List.findSome?_eq_none_iff`, `Option.any`. From this package: `Width/RouteFlows.lean`
(`OneSymbol`, `literalAt`, `PositionOn`, `HasPosition`, `OneSymbol.satisfiesH_iff_routes`),
`Width/GroundRoutes.lean` (`OneSymbol.satisfiesHeight_iff_valuePairs`),
`Width/HeightDecision.lean` (`heightCheck`, `OneSymbol.heightCheck_iff`),
`Width/ShiftGradedClauses.lean` (`ShiftGradedOn`) and `Width/ShiftGradedDecision.lean`
(`shiftGradedCheck`, `OneSymbol.shiftGradedCheck_iff`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourceInteraction FiniteUnification GroundBasis GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}

section OneSymbolData

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- **One-symbol data matter only at the indices with a position**: data that agree with the data
of a one-symbol programme at every index with a position on `R` are data of it too. -/
theorem OneSymbol.congr (hP : OneSymbol P R b E negAt posAt) {E' : ι → Term Symbol × Term Symbol}
    {negAt' posAt' : ι → Nat} (hE : ∀ i, HasPosition P R i → E' i = E i)
    (hn : ∀ i, HasPosition P R i → negAt' i = negAt i)
    (hp : ∀ i, HasPosition P R i → posAt' i = posAt i) :
    OneSymbol P R b E' negAt' posAt' where
  mem := hP.mem
  neg i hi := by
    rw [hE i hi, hn i hi]
    exact hP.neg i hi
  pos i hi := by
    rw [hE i hi, hp i hi]
    exact hP.pos i hi
  only i k hk := by
    rw [hn i ⟨k, hk⟩, hp i ⟨k, hk⟩]
    exact hP.only i k hk

/-- A position that holds a literal lies within the clause. -/
theorem lt_length_of_literalAt {i : ι} {k : Nat} {a : Literal Symbol}
    (h : literalAt P i k = some a) : k < (P i).length := by
  unfold literalAt at h
  cases hk : (P i)[k]? with
  | none =>
    rw [hk] at h
    cases h
  | some it => exact (List.getElem?_eq_some_iff.mp hk).1

variable [DecidablePred R]

/-! ## Positions, flows and the symbol, read off the clauses -/

/-- Whether the position `k` of the clause `P i` holds a literal of sign `s` whose symbol is in
`R`. -/
def signedOnB (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (s : Sign) (i : ι)
    (k : Nat) : Bool :=
  (literalAt P i k).any fun a => decide (a.sign = s) && decide (R a.symbol)

theorem signedOnB_iff {s : Sign} {i : ι} {k : Nat} :
    signedOnB P R s i k = true ↔ ∃ a, literalAt P i k = some a ∧ a.sign = s ∧ R a.symbol := by
  unfold signedOnB
  cases literalAt P i k with
  | none => simp
  | some a => simp

/-- The first position of the clause `P i` that holds a literal of sign `s` whose symbol is in
`R`, if there is one. -/
def firstPosition (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (s : Sign)
    (i : ι) : Option Nat :=
  (List.range (P i).length).find? (signedOnB P R s i)

/-- The negative position of the index `i`, read off its clause: the first position with a
negative literal on `R`, or `0` when there is none. -/
def negAtOf (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (i : ι) : Nat :=
  (firstPosition P R .neg i).getD 0

/-- The positive position of the index `i`, read off its clause: the first position with a
positive literal on `R`, or `0` when there is none. -/
def posAtOf (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (i : ι) : Nat :=
  (firstPosition P R .pos i).getD 0

/-- The argument of the literal at the position `k` of the clause `P i`, or the variable `0` when
the position holds no literal. -/
def argAt (P : ι → Clause Symbol) (i : ι) (k : Nat) : Term Symbol :=
  ((literalAt P i k).map Literal.arg).getD (.var 0)

/-- The flow of the index `i`, read off its clause: the arguments of the literals at `negAtOf` and
at `posAtOf`. -/
def flowOf (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (i : ι) :
    Term Symbol × Term Symbol :=
  (argAt P i (negAtOf P R i), argAt P i (posAtOf P R i))

/-- The symbol of the first negative literal on `R` of the clause `P i`, if there is one. -/
def symbolAt (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (i : ι) :
    Option Symbol :=
  (firstPosition P R .neg i).bind fun k => (literalAt P i k).map Literal.symbol

/-- The symbol of a one-symbol programme, read off its clauses: that of the first index of `idx`
with a negative literal on `R`, if there is one. -/
def symbolOf (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (idx : List ι) :
    Option Symbol :=
  idx.findSome? (symbolAt P R)

/-- The first position of sign `s` on `R` is `k` when `k` is one, and the only one. -/
theorem firstPosition_eq_some {s : Sign} {i : ι} {k : Nat} (hk : signedOnB P R s i k = true)
    (huniq : ∀ k', signedOnB P R s i k' = true → k' = k) : firstPosition P R s i = some k := by
  have hmem : k ∈ List.range (P i).length := by
    obtain ⟨a, ha, -⟩ := signedOnB_iff.mp hk
    exact List.mem_range.mpr (lt_length_of_literalAt ha)
  cases h : firstPosition P R s i with
  | none =>
    have h' : (List.range (P i).length).find? (signedOnB P R s i) = none := h
    rw [List.find?_eq_none] at h'
    exact absurd hk (h' k hmem)
  | some k' =>
    have h' : (List.range (P i).length).find? (signedOnB P R s i) = some k' := h
    rw [huniq k' (List.find?_some h')]

/-- An index with no position on `R` has no first position of either sign. -/
theorem firstPosition_eq_none {s : Sign} {i : ι} (h : ¬ HasPosition P R i) :
    firstPosition P R s i = none := by
  rw [firstPosition, List.find?_eq_none]
  intro k _ hk
  obtain ⟨a, ha, -, hR⟩ := signedOnB_iff.mp hk
  exact h ⟨k, a, ha, hR⟩

/-! ## The data read off the clauses are one-symbol data -/

/-- **The negative position is the first negative position on `R`**, at an index with a position
on `R` of a one-symbol programme. -/
theorem OneSymbol.firstPosition_neg (hP : OneSymbol P R b E negAt posAt) {i : ι}
    (hi : HasPosition P R i) : firstPosition P R .neg i = some (negAt i) := by
  refine firstPosition_eq_some (signedOnB_iff.mpr ⟨_, hP.neg i hi, rfl, hP.mem⟩) fun k hk => ?_
  obtain ⟨a, ha, hs, hR⟩ := signedOnB_iff.mp hk
  rcases hP.only i k ⟨a, ha, hR⟩ with h | h
  · exact h
  · rw [h, hP.pos i hi] at ha
    cases ha
    cases hs

/-- **The positive position is the first positive position on `R`**, at an index with a position
on `R` of a one-symbol programme. -/
theorem OneSymbol.firstPosition_pos (hP : OneSymbol P R b E negAt posAt) {i : ι}
    (hi : HasPosition P R i) : firstPosition P R .pos i = some (posAt i) := by
  refine firstPosition_eq_some (signedOnB_iff.mpr ⟨_, hP.pos i hi, rfl, hP.mem⟩) fun k hk => ?_
  obtain ⟨a, ha, hs, hR⟩ := signedOnB_iff.mp hk
  rcases hP.only i k ⟨a, ha, hR⟩ with h | h
  · rw [h, hP.neg i hi] at ha
    cases ha
    cases hs
  · exact h

theorem OneSymbol.negAtOf_eq (hP : OneSymbol P R b E negAt posAt) {i : ι}
    (hi : HasPosition P R i) : negAtOf P R i = negAt i := by
  simp only [negAtOf, hP.firstPosition_neg hi, Option.getD_some]

theorem OneSymbol.posAtOf_eq (hP : OneSymbol P R b E negAt posAt) {i : ι}
    (hi : HasPosition P R i) : posAtOf P R i = posAt i := by
  simp only [posAtOf, hP.firstPosition_pos hi, Option.getD_some]

/-- **The flow read off the clause is the flow**, at an index with a position on `R` of a
one-symbol programme. -/
theorem OneSymbol.flowOf_eq (hP : OneSymbol P R b E negAt posAt) {i : ι}
    (hi : HasPosition P R i) : flowOf P R i = E i := by
  simp only [flowOf, argAt, hP.negAtOf_eq hi, hP.posAtOf_eq hi, hP.neg i hi, hP.pos i hi,
    Option.map_some, Option.getD_some]

theorem OneSymbol.symbolAt_eq (hP : OneSymbol P R b E negAt posAt) {i : ι}
    (hi : HasPosition P R i) : symbolAt P R i = some b := by
  simp only [symbolAt, hP.firstPosition_neg hi, Option.bind_some, hP.neg i hi, Option.map_some]

theorem symbolAt_eq_none {i : ι} (hi : ¬ HasPosition P R i) : symbolAt P R i = none := by
  simp only [symbolAt, firstPosition_eq_none hi, Option.bind_none]

/-- **The symbol read off the clauses is the symbol**: it is `b` when an index of `idx` has a
position on `R`, and there is none otherwise. -/
theorem OneSymbol.symbolOf_eq (hP : OneSymbol P R b E negAt posAt) (idx : List ι) :
    symbolOf P R idx = some b ∨ (symbolOf P R idx = none ∧ ∀ i ∈ idx, ¬ HasPosition P R i) := by
  cases h : symbolOf P R idx with
  | none =>
    refine Or.inr ⟨rfl, fun i hi hpos => ?_⟩
    have h' := List.findSome?_eq_none_iff.mp h i hi
    rw [hP.symbolAt_eq hpos] at h'
    cases h'
  | some c =>
    left
    obtain ⟨i, -, hc⟩ := List.exists_of_findSome?_eq_some h
    by_cases hpos : HasPosition P R i
    · rw [hP.symbolAt_eq hpos] at hc
      rw [hc]
    · rw [symbolAt_eq_none hpos] at hc
      cases hc

/-- **A one-symbol programme is one with the data read off its clauses**: the flows `flowOf` and
the positions `negAtOf` and `posAtOf`. -/
theorem OneSymbol.ofClauses (hP : OneSymbol P R b E negAt posAt) :
    OneSymbol P R b (flowOf P R) (negAtOf P R) (posAtOf P R) :=
  hP.congr (fun _ hi => hP.flowOf_eq hi) (fun _ hi => hP.negAtOf_eq hi)
    (fun _ hi => hP.posAtOf_eq hi)

/-- **The data read off the clauses are one-symbol data whenever one-symbol data exist**: when
`symbolOf` finds a symbol `c`, the programme is a one-symbol programme on `R` with `c`, `flowOf`,
`negAtOf` and `posAtOf`. -/
theorem OneSymbol.ofSymbolOf (hP : OneSymbol P R b E negAt posAt) {idx : List ι} {c : Symbol}
    (hc : symbolOf P R idx = some c) :
    OneSymbol P R c (flowOf P R) (negAtOf P R) (posAtOf P R) := by
  rcases hP.symbolOf_eq idx with h | ⟨h, -⟩
  · rw [hc] at h
    cases h
    exact hP.ofClauses
  · rw [hc] at h
    cases h

/-- The flows read off the clauses of a one-symbol programme are shift-graded when its flows
are. -/
theorem OneSymbol.shiftGradedOn_flowOf (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E) : ShiftGradedOn P R (flowOf P R) := by
  intro j hj
  rw [hP.flowOf_eq hj]
  exact hsg j hj

/-! ## Decisions from the programme alone -/

/-- `P` is a **one-symbol programme on `R`**: it has one-symbol data. -/
def IsOneSymbol (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∃ (b : Symbol) (E : ι → Term Symbol × Term Symbol) (negAt posAt : ι → Nat),
    OneSymbol P R b E negAt posAt

/-- `P` is a **shift-graded one-symbol programme on `R`**: it has one-symbol data whose flows are
shift-graded. -/
def IsShiftGradedOneSymbol (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∃ (b : Symbol) (E : ι → Term Symbol × Term Symbol) (negAt posAt : ι → Nat),
    OneSymbol P R b E negAt posAt ∧ ShiftGradedOn P R E

variable [DecidableEq Symbol] [DecidableEq ι]

/-- **The check of `H_d` on the programme alone**: `heightCheck` on the data read off the clauses,
and `true` when no index of `idx` has a position on `R`. -/
def heightCheckOf (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (idx : List ι)
    (d : Nat) : Bool :=
  match symbolOf P R idx with
  | some c => heightCheck P c (flowOf P R) (negAtOf P R) idx d
  | none => true

/-- **The check of `H_d` on the programme alone is correct** (Proposition 7.5(2), RES-075, of
Paper IV at main 1bc4e5e9, for the one-symbol programmes being placed in Section 7.9): when `idx`
lists every index, `heightCheckOf` passes exactly when the programme satisfies `H_d` on `R`. -/
theorem IsOneSymbol.heightCheckOf_iff (h : IsOneSymbol P R) {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (d : Nat) : heightCheckOf P R idx d = true ↔ SatisfiesHeight P R d := by
  obtain ⟨b, E, negAt, posAt, hP⟩ := h
  rcases hP.symbolOf_eq idx with hs | ⟨hs, hno⟩
  · simp only [heightCheckOf, hs]
    exact hP.ofClauses.heightCheck_iff hidx d
  · simp only [heightCheckOf, hs, true_iff]
    rw [hP.satisfiesHeight_iff_valuePairs]
    exact ⟨fun j _ hj => absurd hj (hno j (hidx j)), fun j _ hj => absurd hj (hno j (hidx j))⟩

/-- **`H_d` is decidable** for a one-symbol programme with finitely many indices, listed in `idx`,
from the programme alone (Proposition 7.5(2), RES-075, of Paper IV at main 1bc4e5e9, read on these
programmes): by `heightCheckOf`, through `decidable_of_iff`. -/
def IsOneSymbol.decideSatisfiesHeight (h : IsOneSymbol P R) {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (d : Nat) : Decidable (SatisfiesHeight P R d) :=
  decidable_of_iff _ (h.heightCheckOf_iff hidx d)

/-- **The check of (H) on the programme alone**: `shiftGradedCheck` on the data read off the
clauses, and `true` when no index of `idx` has a position on `R`. -/
def shiftGradedCheckOf (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
    (idx : List ι) : Bool :=
  match symbolOf P R idx with
  | some c => shiftGradedCheck P c (flowOf P R) (negAtOf P R) idx
  | none => true

/-- **The check of (H) on the programme alone is correct** (Theorem "Shift-graded clauses"(1),
RES-139, being placed in Paper IV Section 7.9, the clause "(H) is decidable"): a shift-graded
one-symbol programme with finitely many indices, listed in `idx`, satisfies (H) on `R` exactly
when `shiftGradedCheckOf` passes. -/
theorem IsShiftGradedOneSymbol.shiftGradedCheckOf_iff (h : IsShiftGradedOneSymbol P R)
    {idx : List ι} (hidx : ∀ j, j ∈ idx) : shiftGradedCheckOf P R idx = true ↔ SatisfiesH P R := by
  obtain ⟨b, E, negAt, posAt, hP, hsg⟩ := h
  rcases hP.symbolOf_eq idx with hs | ⟨hs, hno⟩
  · simp only [shiftGradedCheckOf, hs]
    exact hP.ofClauses.shiftGradedCheck_iff (hP.shiftGradedOn_flowOf hsg) hidx
  · simp only [shiftGradedCheckOf, hs, true_iff]
    rw [hP.satisfiesH_iff_routes]
    exact ⟨fun j _ hj => absurd hj (hno j (hidx j)), fun j _ hj => absurd hj (hno j (hidx j))⟩

/-- **(H) is decidable** (Theorem "Shift-graded clauses"(1), RES-139, being placed in Paper IV
Section 7.9) for a shift-graded one-symbol programme with finitely many indices, listed in `idx`,
from the programme alone: by `shiftGradedCheckOf`, through `decidable_of_iff`. -/
def IsShiftGradedOneSymbol.decideSatisfiesH (h : IsShiftGradedOneSymbol P R) {idx : List ι}
    (hidx : ∀ j, j ∈ idx) : Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (h.shiftGradedCheckOf_iff hidx)

end OneSymbolData

end Matchings
end Contraction
