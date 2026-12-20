import TranscendentalSyntaxMathlib.Width.RecordLows
import TranscendentalSyntaxMathlib.Width.RouteHeights

/-!
# Shift-graded clauses

Theorem "Shift-graded clauses" (RES-139, being placed in Paper IV (Resources) Section 7.9, "Two
positions per index"), parts (1) and (2), for the whole class of programmes it is stated for: a
finite programme that is shift-graded on `R` in the sense of row 15 of Theorem 7.12 (RES-082,
row 15 being placed with the theorem), that is, a one-symbol programme on `R` (`OneSymbol`,
`Width/RouteFlows.lean`) whose flows `E_j` are shift-graded (`ShiftGradedOn`), with finitely many
indices (`Fintype`). The numbers of the theorem are `h = hgt(P)`, `c = shiftBound` and
`ν = stateCount`, the least length of a list that covers the state triples (`StateCover`,
`Width/WordStates.lean`); `shiftGradedBound` is `h + c ν`.

* **The bound, as the proof gives it** (`OneSymbol.shiftGraded_flow_heights`): when the flow of
  every closed route that is defined closes, both arguments of the flow of every word that is
  defined have height at most `h + c ν`, by `flow_heights_le_of_cover` (`Width/RecordLows.lean`)
  in the setting `OneSymbol.gradedLetters`; a word whose flow is defined is a route.
* **Part (1)** (`OneSymbol.shiftGraded_word_heights`, `OneSymbol.shiftGraded_satisfiesHeight`,
  `OneSymbol.shiftGraded_satisfiesH_iff`): under (H) every closed route closes
  (`OneSymbol.satisfiesH_iff_routes`), so the bound holds; the programme satisfies `H_d` for
  `d = 2^(h + c ν + 2)` (Definition 7.2, RES-072, of Paper IV at main 1bc4e5e9), and so (H) holds
  exactly when `H_d` does. `OneSymbol.shiftGraded_satisfiesHeight_max` gives the smaller
  `d = max h (2^(h + c ν + 1) - 2)`, through `OneSymbol.satisfiesHeight_of_route_heights`.
  The clause "(H) is decidable" is `OneSymbol.decideSatisfiesH` (`Width/ShiftGradedDecision.lean`),
  which checks `H_d` by Proposition 7.5(2) (RES-075, of Paper IV at main 1bc4e5e9) for this class
  (`Width/HeightDecision.lean`) at a `d` computed from the programme.
* **Which heights are bounded.** Write `B = h + c ν`. The arguments of the flows of the words
  have height at most `B` (`OneSymbol.shiftGraded_word_heights`). `H_d` asks more: one ground
  unifier of a whole matching, with all its arguments within height `d`. For it the proof gives
  `d = max h (2^(B + 1) - 2)` (`OneSymbol.shiftGraded_satisfiesHeight_max`); the statement as
  first placed has `d = 2^(B + 2)` (`OneSymbol.shiftGraded_satisfiesHeight`). The statement as
  revised since has `H_B`, which is sharper: it does not follow from these declarations by
  monotonicity, and it is not formalised here.
* **Part (2)** (`OneSymbol.shiftGraded_word_flows_cover`): when the flow of every word that is
  defined closes, the flows of the words that are defined are finitely many, up to renaming,
  without the hypothesis of the theorem that every negative position be a partner of every
  positive one. It is `OneSymbol.shiftGraded_flows_cover`, the same finiteness when only the
  defined closed routes are assumed to close.
* **The numbers**: `stateCount` (`exists_stateCover_stateCount`, `stateCount_le`), `shiftBound`
  (`natAbs_shiftOf_le`, `shiftBound_le_iff`), `argumentSymbols` (`over_argumentSymbols`) and
  `OneSymbol.height_le_hgt`, with `mem_of_literalAt`.

Uses, from the core: `ResourceInteraction.Clause`, `Literal`, `Item`; `GroundBasis.Variant`,
`symbols`; `ResourceAlphabet.Over`, `enumerate`, `finite_variants`; `ProtectedFork.height`;
`ResourceOverlay.Disjoint`. From Mathlib: `Nat.find`, `Finset.sup`, `Finset.sup_le_iff`. From
this package: `Width/RecordLows.lean` (`GradedLetters`, `flow_heights_le_of_cover`,
`allRules_pathOfWord`), `Width/WordStates.lean` (`StateCover`, `exists_stateCover`,
`over_of_flowOf_rules`), `Width/ShiftGradedFlows.lean` (`shiftOf`, `shiftOf_of_disjoint`,
`IsShiftGraded.shiftGraded_shiftOf`), `Width/GradedFiniteness.lean` (`nodes_pair_le`),
`Width/RouteHeights.lean` (`OneSymbol.satisfiesHeight_of_route_heights`),
`Width/RouteFlows.lean` (`OneSymbol`, `literalAt`, `HasPosition`,
`OneSymbol.satisfiesH_iff_routes`), `Width/RouteRelations.lean` (`isRoute_iff_isChain`),
`Width/ProgrammeWords.lean` (`isRoute_of_realizes`), `Width/SharedValues.lean`
(`realizes_of_flowOf`), `Width/ClosingRotation.lean` (`FlowCloses`, `flowCloses_iff`) and
`Width/Matchings.lean` (`SatisfiesH`, `SatisfiesHeight`, `SatisfiesHeight.mono`,
`SatisfiesHeight.satisfiesH`, `hgt`, `height_le_hgt`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction FiniteUnification GroundBasis
  ProtectedFork ResourceAlphabet GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- A literal that a clause has at a place is an item of the clause. -/
theorem mem_of_literalAt {P : ι → Clause Symbol} {i : ι} {k : Nat} {a : Literal Symbol}
    (h : literalAt P i k = some a) : Item.literal a ∈ P i := by
  unfold literalAt at h
  cases hk : (P i)[k]? with
  | none =>
    rw [hk] at h
    cases h
  | some x =>
    rw [hk] at h
    cases x with
    | term t => cases h
    | literal a' =>
      cases h
      exact List.mem_of_getElem? hk

/-! ## The numbers `c` and `ν` -/

/-- The number `ν` of Theorem "Shift-graded clauses": the least length of a list that covers the
state triples (`StateCover`), that is, the number of the state triples counted up to renaming. -/
noncomputable def stateCount [Fintype ι] (h : Nat) (S : List Symbol) (Pos : ι → Prop) : Nat := by
  classical
  exact Nat.find (p := fun n => ∃ L, StateCover h S Pos L ∧ L.length = n) <| by
    obtain ⟨L, hL⟩ := exists_stateCover h S Pos (Finset.univ : Finset ι).toList
      fun j _ => Finset.mem_toList.mpr (Finset.mem_univ j)
    exact ⟨L.length, L, hL, rfl⟩

theorem exists_stateCover_stateCount [Fintype ι] (h : Nat) (S : List Symbol) (Pos : ι → Prop) :
    ∃ L, StateCover h S Pos L ∧ L.length = stateCount h S Pos := by
  classical
  unfold stateCount
  exact Nat.find_spec (p := fun n => ∃ L, StateCover h S Pos L ∧ L.length = n) _

theorem stateCount_le [Fintype ι] {h : Nat} {S : List Symbol} {Pos : ι → Prop}
    {L : List (Term Symbol × List Nat × ι)} (hL : StateCover h S Pos L) :
    stateCount h S Pos ≤ L.length := by
  classical
  unfold stateCount
  exact Nat.find_min' _ ⟨L, hL, rfl⟩

section OneSymbol

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- **A shift-graded programme** (row 15 of Theorem 7.12, being placed in Paper IV Section 7.9,
with Theorem "Shift-graded clauses", RES-139): with a one-symbol programme on `R`
(`OneSymbol`), the flows `E_j` of the indices `j` with a position on `R` are shift-graded: each
variable has one depth in each argument, and its depths in the two differ by a shift `sh_j`. -/
def ShiftGradedOn (P : ι → Clause Symbol) (R : Symbol → Prop)
    (E : ι → Term Symbol × Term Symbol) : Prop :=
  ∀ j, HasPosition P R j → IsShiftGraded (E j).1 (E j).2

open Classical in
/-- The symbols of the arguments on `R` of a one-symbol programme: those of the flows `E_j` of
its indices with a position on `R`. -/
noncomputable def argumentSymbols [Fintype ι] (P : ι → Clause Symbol) (R : Symbol → Prop)
    (E : ι → Term Symbol × Term Symbol) : List Symbol :=
  ((Finset.univ : Finset ι).toList.filter fun j => decide (HasPosition P R j)).flatMap
    fun j => symbols (E j).1 ++ symbols (E j).2

open Classical in
/-- The number `c` of Theorem "Shift-graded clauses": the largest `|sh(E_j)|` over the indices `j`
with a position on `R`. As `sh(E_j) = 0` when `E_j` is disjoint (`shiftOf_of_disjoint`), it is
the largest over the flows that are not disjoint, or `0` if there is none. -/
noncomputable def shiftBound [Fintype ι] (P : ι → Clause Symbol) (R : Symbol → Prop)
    (E : ι → Term Symbol × Term Symbol) : Nat :=
  (Finset.univ : Finset ι).sup fun j =>
    if HasPosition P R j then (shiftOf (E j).1 (E j).2).natAbs else 0

theorem over_argumentSymbols [Fintype ι] {j : ι} (hj : HasPosition P R j) :
    Over (argumentSymbols P R E) (E j).1 ∧ Over (argumentSymbols P R E) (E j).2 := by
  classical
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩ <;>
  · refine List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr
      ⟨Finset.mem_toList.mpr (Finset.mem_univ j), decide_eq_true hj⟩, ?_⟩
    simp [hs]

theorem natAbs_shiftOf_le [Fintype ι] {j : ι} (hj : HasPosition P R j) :
    (shiftOf (E j).1 (E j).2).natAbs ≤ shiftBound P R E := by
  classical
  have h := Finset.le_sup (f := fun j =>
    if HasPosition P R j then (shiftOf (E j).1 (E j).2).natAbs else 0) (Finset.mem_univ j)
  simp only [hj, ↓reduceIte] at h
  exact h

/-- `shiftBound` is the number `c` of Theorem "Shift-graded clauses" (RES-139): it is at most `n`
exactly when `|sh(E_j)|` is at most `n` for every index `j` with a position whose flow `E_j` is
not disjoint, so it is the largest of these numbers, or `0` if there is none. -/
theorem shiftBound_le_iff [Fintype ι] {n : Nat} :
    shiftBound P R E ≤ n ↔ ∀ j, HasPosition P R j →
      ¬ ResourceOverlay.Disjoint (E j).1 (E j).2 → (shiftOf (E j).1 (E j).2).natAbs ≤ n := by
  classical
  unfold shiftBound
  rw [Finset.sup_le_iff]
  constructor
  · intro h j hj _
    have h' := h j (Finset.mem_univ j)
    simp only [hj, ↓reduceIte] at h'
    exact h'
  · intro h j _
    by_cases hj : HasPosition P R j
    · simp only [hj, ↓reduceIte]
      by_cases hd : ResourceOverlay.Disjoint (E j).1 (E j).2
      · rw [shiftOf_of_disjoint hd]
        exact Nat.zero_le _
      · exact h j hj hd
    · simp only [hj, ↓reduceIte]
      exact Nat.zero_le _

theorem OneSymbol.height_le_hgt [Fintype ι] (hP : OneSymbol P R b E negAt posAt) {j : ι}
    (hj : HasPosition P R j) : flowHeight (E j).1 (E j).2 ≤ hgt P R := by
  have h₁ : height (E j).1 ≤ hgt P R :=
    Matchings.height_le_hgt j ⟨.neg, b, (E j).1⟩ (mem_of_literalAt (hP.neg j hj)) hP.mem
  have h₂ : height (E j).2 ≤ hgt P R :=
    Matchings.height_le_hgt j ⟨.pos, b, (E j).2⟩ (mem_of_literalAt (hP.pos j hj)) hP.mem
  exact Nat.max_le.mpr ⟨h₁, h₂⟩

/-- The closed routes of a programme close in the form of `GradedLetters`, when those whose
relation relates something have flows that close. -/
theorem closes_of_routes {Pos : ι → Prop}
    (h : ∀ j js, Pos j → (∀ j' ∈ js, Pos j') → IsClosedRoute E j js →
      (∃ x y, (pathOfWord E j js).realizes x y) → FlowCloses (pathOfWord E j js)) :
    ∀ w : List ι, (∀ i ∈ w, Pos i) → w.IsChain (Partners E) →
      (∀ i ∈ w.getLast?, ∀ i' ∈ w.head?, Partners E i i') → (∃ x y, wordPairs E w x y) →
        ∃ z, wordPairs E w z z
  | [], _, _, _, _ => ⟨.var 0, rfl⟩
  | j :: js, hpos, hchain, hclose, hdef => by
    have hc : IsClosedRoute E j js :=
      ⟨(isRoute_iff_isChain E j js).mpr hchain,
        hclose _ (List.getLast?_eq_some_getLast (List.cons_ne_nil j js)) j rfl⟩
    exact (flowCloses_iff _).mp (h j js (hpos j List.mem_cons_self)
      (fun j' hj' => hpos j' (List.mem_cons_of_mem _ hj')) hc hdef)

/-- The setting of the record lows for a shift-graded programme, with the numbers `h`, `c` and
the symbols of the theorem. -/
theorem OneSymbol.gradedLetters [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E)
    (hcl : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsClosedRoute E j js →
      (∃ x y, (pathOfWord E j js).realizes x y) → FlowCloses (pathOfWord E j js)) :
    GradedLetters E (HasPosition P R) shiftOf (hgt P R) (shiftBound P R E)
      (argumentSymbols P R E) where
  graded j hj := (hsg j hj).shiftGraded_shiftOf
  heights _ hj := hP.height_le_hgt hj
  shifts _ hj := natAbs_shiftOf_le hj
  over _ hj := over_argumentSymbols hj
  closes := closes_of_routes hcl

/-- The bound `h + c ν` of Theorem "Shift-graded clauses" (RES-139, being placed in Paper IV
Section 7.9): `h = hgt(P)`, `c = shiftBound P R E`, and `ν = stateCount` for the terms of height
at most `h` over the symbols of the arguments on `R` and the indices with a position on `R`. -/
noncomputable def shiftGradedBound [Fintype ι] (P : ι → Clause Symbol) (R : Symbol → Prop)
    (E : ι → Term Symbol × Term Symbol) : Nat :=
  hgt P R + shiftBound P R E * stateCount (hgt P R) (argumentSymbols P R E) (HasPosition P R)

/-- **Theorem "Shift-graded clauses", the bound, as its proof gives it** (RES-139, being placed
in Paper IV Section 7.9): in a shift-graded one-symbol programme with finitely many indices in
which the flow of every closed route that is defined closes, both arguments of the flow of every
word that is defined have height at most `h + c ν`. A word whose flow is defined is a route
(`isRoute_of_realizes`). Under (H) every closed route closes (part (1)); part (2) assumes it. -/
theorem OneSymbol.shiftGraded_flow_heights [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E)
    (hcl : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsClosedRoute E j js →
      (∃ x y, (pathOfWord E j js).realizes x y) → FlowCloses (pathOfWord E j js)) :
    ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      ∀ u u', FlowOf (pathOfWord E j js) u u' →
        height u ≤ shiftGradedBound P R E ∧ height u' ≤ shiftGradedBound P R E := by
  intro j js hj hjs u u' hf
  obtain ⟨L, hL, hlen⟩ := exists_stateCover_stateCount (hgt P R) (argumentSymbols P R E)
    (HasPosition P R)
  unfold shiftGradedBound
  rw [← hlen]
  exact flow_heights_le_of_cover (hP.gradedLetters hsg hcl) hL
    (fun i hi => (List.mem_cons.mp hi).elim (fun e => e ▸ hj) (hjs i))
    ((isRoute_iff_isChain E j js).mp (isRoute_of_realizes E j js u u' (realizes_of_flowOf hf)))
    hf

/-- **Theorem "Shift-graded clauses"(1), the bound** (RES-139, being placed in Paper IV
Section 7.9): in a shift-graded one-symbol programme with finitely many indices that satisfies
(H) on `R`, both arguments of the flow of every word have height at most `h + c ν`. -/
theorem OneSymbol.shiftGraded_word_heights [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E) (hH : SatisfiesH P R) :
    ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      ∀ u u', FlowOf (pathOfWord E j js) u u' →
        height u ≤ shiftGradedBound P R E ∧ height u' ≤ shiftGradedBound P R E :=
  hP.shiftGraded_flow_heights hsg fun j js hj hjs hc _ =>
    (hP.satisfiesH_iff_routes.mp hH).2 j js hj hjs hc

/-- **Theorem "Shift-graded clauses"(1), `H_d` with the smaller `d`** (RES-139, being placed in
Paper IV Section 7.9): a shift-graded one-symbol programme with finitely many indices that
satisfies (H) on `R` satisfies `H_d` for `d = max h (2^(h + c ν + 1) - 2)`, by
`OneSymbol.satisfiesHeight_of_route_heights`. -/
theorem OneSymbol.shiftGraded_satisfiesHeight_max [Fintype ι]
    (hP : OneSymbol P R b E negAt posAt) (hsg : ShiftGradedOn P R E) (hH : SatisfiesH P R) :
    SatisfiesHeight P R (max (hgt P R) (2 ^ (shiftGradedBound P R E + 1) - 2)) :=
  hP.satisfiesHeight_of_route_heights hH fun j js hj hjs _ =>
    hP.shiftGraded_word_heights hsg hH j js hj hjs

/-- **Theorem "Shift-graded clauses"(1), `H_d`** (RES-139, being placed in Paper IV
Section 7.9): a shift-graded one-symbol programme with finitely many indices that satisfies (H)
on `R` satisfies `H_d` (Definition 7.2, RES-072, of Paper IV at main 1bc4e5e9) for
`d = 2^(h + c ν + 2)`. -/
theorem OneSymbol.shiftGraded_satisfiesHeight [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E) (hH : SatisfiesH P R) :
    SatisfiesHeight P R (2 ^ (shiftGradedBound P R E + 2)) := by
  refine (hP.shiftGraded_satisfiesHeight_max hsg hH).mono (Nat.max_le.mpr ⟨?_, ?_⟩)
  · have h₁ := Nat.lt_two_pow_self (n := shiftGradedBound P R E + 2)
    have h₂ : hgt P R ≤ shiftGradedBound P R E := Nat.le_add_right _ _
    omega
  · exact Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Theorem "Shift-graded clauses"(1), the decision of (H)** (RES-139, being placed in Paper IV
Section 7.9): a shift-graded one-symbol programme with finitely many indices satisfies (H) on `R`
exactly when it satisfies `H_d` for `d = 2^(h + c ν + 2)`. The decision of (H), with a `d`
computed from the programme, is `OneSymbol.decideSatisfiesH` (`Width/ShiftGradedDecision.lean`).
-/
theorem OneSymbol.shiftGraded_satisfiesH_iff [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E) :
    SatisfiesH P R ↔ SatisfiesHeight P R (2 ^ (shiftGradedBound P R E + 2)) :=
  ⟨hP.shiftGraded_satisfiesHeight hsg, SatisfiesHeight.satisfiesH⟩

/-- **The defined flows of the words are finitely many, as the proof gives it** (Theorem
"Shift-graded clauses"(2), RES-139, being placed in Paper IV Section 7.9): in a shift-graded
one-symbol programme with finitely many indices in which the flow of every closed route that is
defined closes, the flows of the words that are defined are finitely many, up to renaming: their
arguments have height at most `h + c ν` and are over the symbols of the arguments on `R`. -/
theorem OneSymbol.shiftGraded_flows_cover [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E)
    (hcl : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsClosedRoute E j js →
      (∃ x y, (pathOfWord E j js).realizes x y) → FlowCloses (pathOfWord E j js)) :
    ∃ M : List (Term Symbol), ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      ∀ a a', FlowOf (pathOfWord E j js) a a' → ∃ G ∈ M, Variant (.pair a a') G := by
  refine ⟨enumerate (argumentSymbols P R E) (2 ^ (shiftGradedBound P R E + 2))
    (2 ^ (shiftGradedBound P R E + 2)), fun j js hj hjs a a' hf => ?_⟩
  have hpos : ∀ i ∈ j :: js, HasPosition P R i :=
    fun i hi => (List.mem_cons.mp hi).elim (fun e => e ▸ hj) (hjs i)
  obtain ⟨h₁, h₂⟩ := hP.shiftGraded_flow_heights hsg hcl j js hj hjs a a' hf
  have hover := over_of_flowOf_rules
    (allRules_pathOfWord (Q := fun a b => Over (argumentSymbols P R E) a ∧
      Over (argumentSymbols P R E) b) E j js fun i hi => over_argumentSymbols (hpos i hi)) hf
  refine finite_variants _ _ _ (fun s hs => ?_) (nodes_pair_le (Nat.max_le.mpr ⟨h₁, h₂⟩))
  rcases List.mem_append.mp hs with hs | hs
  · exact hover.1 s hs
  · exact hover.2 s hs

/-- **Theorem "Shift-graded clauses"(2)** (RES-139, being placed in Paper IV Section 7.9): in a
shift-graded one-symbol programme with finitely many indices in which the flow of every word that
is defined closes, the flows of the words that are defined are finitely many, up to renaming.
The theorem also asks that every negative position be a partner of every positive one, so that
every word is a closed route (`isClosedRoute_of_partners_on`); the proof does not need it, as a
word whose flow is defined is a route, and the closed routes it uses come from the states. -/
theorem OneSymbol.shiftGraded_word_flows_cover [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E)
    (hcl : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      (∃ x y, (pathOfWord E j js).realizes x y) → FlowCloses (pathOfWord E j js)) :
    ∃ M : List (Term Symbol), ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      ∀ a a', FlowOf (pathOfWord E j js) a a' → ∃ G ∈ M, Variant (.pair a a') G :=
  hP.shiftGraded_flows_cover hsg fun j js hj hjs _ hdef => hcl j js hj hjs hdef

end OneSymbol

end Matchings
end Contraction
