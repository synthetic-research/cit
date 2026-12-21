import TranscendentalSyntaxMathlib.Width.HeightDecision
import TranscendentalSyntaxMathlib.Width.ShiftGradedClauses
import TranscendentalSyntaxMathlib.Width.StateListLength

/-!
# Deciding (H) for shift-graded programmes

Theorem "Shift-graded clauses"(1) (RES-139, being placed in Paper IV (Resources) Section 7.9),
the clause "(H) is decidable", for the shift-graded one-symbol programmes with finitely many
indices, listed in `idx`. The proof of the theorem gives a `d` with (H) ⟺ `H_d`
(`OneSymbol.shiftGraded_satisfiesH_iff`); the decision computes such a `d` from the programme and
checks `H_d` by `heightCheck` (`Width/HeightDecision.lean`, Proposition 7.5(2), RES-075, of Paper IV
at main 1bc4e5e9).

* **A computable bound** (`flowHeightOf`, `natAbs_shiftOf_le_flowHeight`, `wordHeightBound`): the
  largest height `h'` of a flow bounds `h = hgt(P)`, and also `c`, since the shift of a
  shift-graded flow is at most its height; the length `ν'` of the explicit cover of the states
  (`stateList`, `Width/WordStates.lean`) bounds `ν`. That length is computed by the recurrence of
  the enumeration (`stateListLength`, `Width/StateListLength.lean`), without building the cover;
  it is the length of `stateList` (`wordHeightBound_eq_length`). Under (H) the flows of the words
  have arguments of height at most `h' + h' ν'` (`OneSymbol.word_heights_le_bound`, by
  `flow_heights_le_of_cover`).
* **(H) gives `H_d`** for `d = decisionHeight = 2^(h' + h' ν' + 2)`
  (`OneSymbol.satisfiesHeight_decisionHeight`, through
  `OneSymbol.satisfiesHeight_of_route_heights`). Its value is that of `ν'` read off the cover
  itself (`decisionHeight_eq_length`).
* **The check and the decision** (`shiftGradedCheck`, `OneSymbol.shiftGradedCheck_iff`,
  `OneSymbol.decideSatisfiesH`): (H) holds exactly when `heightCheck` passes at `decisionHeight`;
  the decision of (H) is `decidable_of_iff` of the check, with no classical instance. The number
  `decisionHeight` is very large, so the check decides in principle; it runs on small heights.
  It depends on the symbols of the flows as well as on their heights. For `idx = [j]` and the one
  flow `(x, x) → (x, x)`, of height `1` and with no symbol, `stateList` has `30 · 16 = 480`
  entries (`5` leaves, `30` terms of height at most `1`, `16` lists of variables), and
  `decisionHeight = 2^483`. For the identity flow `(x, a) → (x, a)`, also of height `1`,
  `flowSymbols` is `[b, a, a]`, as it keeps repeated occurrences: `7` leaves, `56` terms,
  `896` entries, and `decisionHeight = 2^899`. Both values are proved in
  `Width/DecisionExamples.lean`.
* **Not the sharper bound.** `decisionHeight` is a computable overestimate of a `d` with
  (H) ⟺ `H_d`. It does not give `H_(h + c ν)` of the statement of the theorem as revised since
  it was first placed, which is not formalised (`Width/ShiftGradedClauses.lean`).

The number `ν = stateCount` itself, the least length of a cover, is not computed here. The checks
take the one-symbol data with `P`; `Width/OneSymbolData.lean` reads them off the clauses, so that
the decision takes the programme alone (`IsShiftGradedOneSymbol.decideSatisfiesH`).

Uses, from the core: `ResourceOverlay.Disjoint`; `ProtectedFork.height`;
`ResourceInteraction.Item.literal?`. From Mathlib: `Fintype.ofList`. From this package:
`Width/HeightDecision.lean` (`heightCheck`, `OneSymbol.heightCheck_iff`, `positionIndices`,
`OneSymbol.mem_positionIndices`, `flowSymbols`, `over_flowSymbols`), `Width/ShiftGradedClauses.lean`
(`ShiftGradedOn`, `closes_of_routes`), `Width/RecordLows.lean` (`GradedLetters`,
`flow_heights_le_of_cover`), `Width/WordStates.lean` (`stateList`, `stateCover_stateList`),
`Width/StateListLength.lean` (`stateListLength`, `length_stateList`),
`Width/ShiftGradedFlows.lean` (`shiftOf`, `shiftOf_of_disjoint`,
`IsShiftGraded.shiftGraded_shiftOf`, `exists_common_of_not_disjoint`, `exists_placeAt`,
`placeAt_le`), `Width/GradedFlows.lean` (`flowHeight`), `Width/RouteFlows.lean`
(`OneSymbol.satisfiesH_iff_routes`, `literalAt`, `PositionOn`, `HasPosition`),
`Width/ProgrammeWords.lean` (`IsRoute`, `pathOfWord`), `Width/SharedValues.lean` (`FlowOf`),
`Width/RouteRelations.lean` (`isRoute_iff_isChain`), `Width/RouteHeights.lean`
(`OneSymbol.satisfiesHeight_of_route_heights`) and `Width/Matchings.lean` (`SatisfiesH`,
`SatisfiesHeight.mono`, `SatisfiesHeight.satisfiesH`, `hgt`, `hgt_le`, `le_foldr_max`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourceInteraction FiniteUnification GroundBasis ProtectedFork
  ResourceAlphabet GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Deciding (H) for shift-graded programmes -/

section ShiftGradedDecision

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- The shift of a shift-graded flow is at most its height. -/
theorem natAbs_shiftOf_le_flowHeight {a a' : Term Symbol} (h : IsShiftGraded a a') :
    (shiftOf a a').natAbs ≤ flowHeight a a' := by
  by_cases hd : ResourceOverlay.Disjoint a a'
  · rw [shiftOf_of_disjoint hd]
    exact Nat.zero_le _
  · obtain ⟨x, hxa, hxb⟩ := exists_common_of_not_disjoint hd
    obtain ⟨i, hi⟩ := exists_placeAt (d := 0) hxa
    obtain ⟨j, hj⟩ := exists_placeAt (d := 0) hxb
    have he := h.shiftGraded_shiftOf.2.2 x i j hi hj
    have hi' := placeAt_le hi
    have hj' := placeAt_le hj
    have hn : (shiftOf a a').natAbs ≤ height a ∨ (shiftOf a a').natAbs ≤ height a' := by omega
    unfold flowHeight
    rcases hn with hn | hn
    · exact hn.trans (Nat.le_max_left _ _)
    · exact hn.trans (Nat.le_max_right _ _)

/-- The largest height of the flows of the indices of `js`. -/
def flowHeightOf (E : ι → Term Symbol × Term Symbol) (js : List ι) : Nat :=
  (js.map fun j => flowHeight (E j).1 (E j).2).foldr max 0

/-- The height of the flow of an index of `js` is at most `flowHeightOf E js`. -/
theorem le_flowHeightOf {js : List ι} {j : ι} (hj : j ∈ js) :
    flowHeight (E j).1 (E j).2 ≤ flowHeightOf E js :=
  le_foldr_max (List.mem_map.mpr ⟨j, hj, rfl⟩)

variable [DecidableEq Symbol]

/-- The bound `h' + h' ν'` on the heights of the flows of the words, with `h'` the largest height
of a flow (a bound on `hgt(P)` and on the shifts) and `ν'` the length of the explicit cover of the
states (a bound on `ν`), computed by the recurrence of the enumeration (`stateListLength`). -/
def wordHeightBound (P : ι → Clause Symbol) (b : Symbol) (E : ι → Term Symbol × Term Symbol)
    (negAt : ι → Nat) (idx : List ι) : Nat :=
  flowHeightOf E (positionIndices P b E negAt idx) +
    flowHeightOf E (positionIndices P b E negAt idx) *
      stateListLength (flowHeightOf E (positionIndices P b E negAt idx))
        (flowSymbols b E (positionIndices P b E negAt idx)).length idx.length

/-- **The bound reads `ν'` off the cover itself**: computed by the recurrence, `ν'` is the length
of the explicit cover `stateList`, so `wordHeightBound` is `h' + h' |stateList|`. -/
theorem wordHeightBound_eq_length (P : ι → Clause Symbol) (b : Symbol)
    (E : ι → Term Symbol × Term Symbol) (negAt : ι → Nat) (idx : List ι) :
    wordHeightBound P b E negAt idx =
      flowHeightOf E (positionIndices P b E negAt idx) +
        flowHeightOf E (positionIndices P b E negAt idx) *
          (stateList (flowHeightOf E (positionIndices P b E negAt idx))
            (flowSymbols b E (positionIndices P b E negAt idx)) idx).length := by
  rw [wordHeightBound, length_stateList]

/-- The height `2^(h' + h' ν' + 2)` at which `H_d` decides (H). -/
def decisionHeight (P : ι → Clause Symbol) (b : Symbol) (E : ι → Term Symbol × Term Symbol)
    (negAt : ι → Nat) (idx : List ι) : Nat :=
  2 ^ (wordHeightBound P b E negAt idx + 2)

/-- **The decision height is unchanged** by reading the length of the cover off the recurrence:
it is `2^(h' + h' |stateList| + 2)`. -/
theorem decisionHeight_eq_length (P : ι → Clause Symbol) (b : Symbol)
    (E : ι → Term Symbol × Term Symbol) (negAt : ι → Nat) (idx : List ι) :
    decisionHeight P b E negAt idx =
      2 ^ (flowHeightOf E (positionIndices P b E negAt idx) +
        flowHeightOf E (positionIndices P b E negAt idx) *
          (stateList (flowHeightOf E (positionIndices P b E negAt idx))
            (flowSymbols b E (positionIndices P b E negAt idx)) idx).length + 2) := by
  rw [decisionHeight, wordHeightBound_eq_length]

/-- **The computable bound on the flows of the words**: in a shift-graded one-symbol programme
with finitely many indices that satisfies (H) on `R`, the arguments of the flow of every route
have height at most `h' + h' ν'` (Theorem "Shift-graded clauses"(1), RES-139, being placed in
Paper IV Section 7.9, with computable numbers in place of `h`, `c` and `ν`). -/
theorem OneSymbol.word_heights_le_bound (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E) {idx : List ι} (hidx : ∀ j, j ∈ idx) (hH : SatisfiesH P R) :
    ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
      ∀ u u', FlowOf (pathOfWord E j js) u u' →
        height u ≤ wordHeightBound P b E negAt idx ∧
          height u' ≤ wordHeightBound P b E negAt idx := by
  intro j js hj hjs hr u u' hf
  rw [wordHeightBound_eq_length]
  have hJ : ∀ i, HasPosition P R i → i ∈ positionIndices P b E negAt idx :=
    fun i hi => (hP.mem_positionIndices hidx).mpr hi
  have hG : GradedLetters E (HasPosition P R) shiftOf
      (flowHeightOf E (positionIndices P b E negAt idx))
      (flowHeightOf E (positionIndices P b E negAt idx))
      (flowSymbols b E (positionIndices P b E negAt idx)) :=
    { graded := fun i hi => (hsg i hi).shiftGraded_shiftOf
      heights := fun i hi => le_flowHeightOf (hJ i hi)
      shifts := fun i hi =>
        (natAbs_shiftOf_le_flowHeight (hsg i hi)).trans (le_flowHeightOf (hJ i hi))
      over := fun i hi => over_flowSymbols (hJ i hi)
      closes := closes_of_routes fun i is hi his hc _ =>
        (hP.satisfiesH_iff_routes.mp hH).2 i is hi his hc }
  exact flow_heights_le_of_cover hG
    (stateCover_stateList _ _ (HasPosition P R) idx fun i _ => hidx i)
    (fun i hi => (List.mem_cons.mp hi).elim (fun e => e ▸ hj) (hjs i))
    ((isRoute_iff_isChain E j js).mp hr) hf

/-- **(H) gives `H_d` at the computed height** (Theorem "Shift-graded clauses"(1), RES-139, being
placed in Paper IV Section 7.9): a shift-graded one-symbol programme with finitely many indices
that satisfies (H) on `R` satisfies `H_d` for `d = decisionHeight`. -/
theorem OneSymbol.satisfiesHeight_decisionHeight (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E) {idx : List ι} (hidx : ∀ j, j ∈ idx) (hH : SatisfiesH P R) :
    SatisfiesHeight P R (decisionHeight P b E negAt idx) := by
  classical
  let _ : Fintype ι := Fintype.ofList idx fun j => hidx j
  have hh : hgt P R ≤ wordHeightBound P b E negAt idx := by
    refine (hgt_le fun i a ha hR => ?_).trans (Nat.le_add_right _ _)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ha
    have hlit : literalAt P i k = some a := by simp [literalAt, hk, Item.literal?]
    have hpos : PositionOn P R i k := ⟨a, hlit, hR⟩
    have hi : HasPosition P R i := ⟨k, hpos⟩
    have hle := le_flowHeightOf (E := E) ((hP.mem_positionIndices hidx).mpr hi)
    rcases hP.only i k hpos with rfl | rfl
    · rw [hP.neg i hi] at hlit
      cases hlit
      exact le_trans (Nat.le_max_left _ _) hle
    · rw [hP.pos i hi] at hlit
      cases hlit
      exact le_trans (Nat.le_max_right _ _) hle
  refine (hP.satisfiesHeight_of_route_heights hH (hP.word_heights_le_bound hsg hidx hH)).mono
    (Nat.max_le.mpr ⟨?_, ?_⟩)
  · have := Nat.lt_two_pow_self (n := wordHeightBound P b E negAt idx + 2)
    unfold decisionHeight
    omega
  · unfold decisionHeight
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) (by omega))

variable [DecidableEq ι]

/-- **The check of (H)** for a shift-graded one-symbol programme: `heightCheck` at the height
`decisionHeight`. -/
def shiftGradedCheck (P : ι → Clause Symbol) (b : Symbol) (E : ι → Term Symbol × Term Symbol)
    (negAt : ι → Nat) (idx : List ι) : Bool :=
  heightCheck P b E negAt idx (decisionHeight P b E negAt idx)

/-- **The check of (H) is correct** (Theorem "Shift-graded clauses"(1), RES-139, being placed in
Paper IV Section 7.9, the clause "(H) is decidable"): a shift-graded one-symbol programme with
finitely many indices, listed in `idx`, satisfies (H) on `R` exactly when `shiftGradedCheck`
passes. -/
theorem OneSymbol.shiftGradedCheck_iff (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E) {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    shiftGradedCheck P b E negAt idx = true ↔ SatisfiesH P R := by
  rw [shiftGradedCheck, hP.heightCheck_iff hidx]
  exact ⟨SatisfiesHeight.satisfiesH, hP.satisfiesHeight_decisionHeight hsg hidx⟩

/-- **(H) is decidable** (Theorem "Shift-graded clauses"(1), RES-139, being placed in Paper IV
Section 7.9) for a shift-graded one-symbol programme with finitely many indices, listed in `idx`:
by `shiftGradedCheck`, through `decidable_of_iff`. -/
def OneSymbol.decideSatisfiesH (hP : OneSymbol P R b E negAt posAt) (hsg : ShiftGradedOn P R E)
    {idx : List ι} (hidx : ∀ j, j ∈ idx) : Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (hP.shiftGradedCheck_iff hsg hidx)

end ShiftGradedDecision

end Matchings
end Contraction
