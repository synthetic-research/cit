import Mathlib.Data.FinEnum
import TranscendentalSyntaxMathlib.Width.OneSymbolData

/-!
# Deciding the hypothesis of the decision of (H)

The decision of (H) in Theorem "Shift-graded clauses"(1) (RES-139, being placed in Paper IV
(Resources) Section 7.9, the clause "(H) is decidable") takes, with the programme `P` and the set
`R`, the proof that `P` is a shift-graded one-symbol programme on `R`
(`IsShiftGradedOneSymbol.decideSatisfiesH`, `Width/OneSymbolData.lean`). Here that hypothesis is
decided from `P` on a list `idx` of all its indices, so that the decision of (H) needs only
decidable data: finitely many indices, listed in `idx`, and membership in `R` decided.

* **Shift-graded flows** (`placeList`, `mem_placeList`, `oneDepthB`, `oneDepthB_iff`,
  `shiftGradedB`, `shiftGradedB_iff`, `commonShifts`, `shiftCandidate`,
  `isShiftGraded_iff_candidate`, `isShiftGradedB`, `isShiftGradedB_iff`): the places of the
  variables of a term, with their depths, are a finite list, so "one depth per variable" is a
  check on pairs of places. A flow that is not disjoint has only one possible shift, the depth
  of a common variable on the right less its depth on the left; a disjoint flow is shift-graded
  with every shift. So a flow is shift-graded exactly when it is so with the shift read off its
  first common variable, or `0` when there is none (definition before Lemma "Shift-graded
  products", RES-138, being placed in Paper IV Section 7.9).
* **One-symbol programmes** (`positionOnB`, `hasPositionOnB`, `literalIsB`, `indexOneSymbolB`,
  `oneSymbolB`, `oneSymbolB_iff`): with the symbol read off the clauses (`symbolOf`), every index
  with a position on `R` has the negative literal of that symbol at its first negative position
  on `R`, the positive literal of that symbol at its first positive one, and no other position
  on `R`. The check passes exactly when `P` is a one-symbol programme on `R` or no index has a
  position on `R`.
* **The class of the decision** (`shiftGradedOneSymbolB`, `shiftGradedOneSymbolB_iff`): with
  the flows read off the clauses shift-graded, the check passes exactly when `P` is a
  shift-graded one-symbol programme on `R` or no index has a position on `R`; when `R` holds some
  symbol, exactly when `P` is a shift-graded one-symbol programme on `R`
  (`shiftGradedOneSymbolB_iff_of_mem`).
* **No position** (`symbolOf_eq_none`, `satisfiesH_of_forall_not_hasPosition`,
  `satisfiesHeight_of_forall_not_hasPosition`): when no index has a position on `R`, no
  matching on `R` has a link, so (H) holds, and `H_d` holds for every `d` when there is a
  symbol.
* **The decision of (H) from decidable data** (`shiftGradedCheckOf_iff_of_check`,
  `decideSatisfiesHOfCheck`, `hDecision`, `hDecision_eq_none_iff`, `hDecision_eq_some_iff`):
  on the programmes that pass the class check, `shiftGradedCheckOf` decides (H); `hDecision`
  returns `none` outside the class and the answer of the check inside it. The same check of the
  one-symbol shape makes the decision of `H_d` (Proposition 7.5(2), RES-075, of Paper IV at main
  1bc4e5e9) need only decidable data too (`heightCheckOf_iff_of_check`).
* **A list of every index** (`hDecision_nil`, `IndexList`, `IndexList.ofFinEnum`, `hDecisionOn`,
  `hDecisionOn_eq_none_iff`, `hDecisionOn_eq_some_iff`): the checks read only the clauses of the
  indices listed in `idx`, so their answers are correct when `idx` lists every index, as the
  lemmas above assume. `hDecision` itself takes any list, and on the empty list it answers
  `some true` for every programme. `hDecisionOn` takes the list with the proof that it lists
  every index (`IndexList`), so its answers are correct with no further hypothesis; a type with a
  `FinEnum` instance gives that list (`IndexList.ofFinEnum`).

`OneSymbol` asks `R b` of its symbol even when no index has a position on `R`; then whether `P`
is a one-symbol programme on `R` is whether `R` holds a symbol, which membership in `R` does not
decide. That case needs no decision: (H) holds. So the class decided here is that of the
programmes that are shift-graded one-symbol programmes on `R` or have no position on `R`.

Uses, from the core: `Literal`, `Sign`, `Item.literal?`, `Interaction.equations`,
`Interaction.literal`. From Lean's library: `List.all`, `List.any`, `List.range`,
`List.flatMap`, `List.filterMap`, `List.headD`, `List.findSome?`, `List.find?_some`,
`List.findSome?_eq_none_iff`, `List.exists_of_findSome?_eq_some`. From Mathlib: `FinEnum`,
`FinEnum.toList`, `FinEnum.mem_toList`. From this package:
`Width/ShiftGradedFlows.lean` (`PlaceAt`, `OneDepth`, `ShiftGraded`, `IsShiftGraded`),
`Width/RouteFlows.lean` (`OneSymbol`, `literalAt`, `PositionOn`, `HasPosition`,
`IsMatching.positionOn`, `exists_of_literal_eq_some`), `Width/Matchings.lean` (`IsMatching`,
`SatisfiesH`, `SatisfiesHeight`), `Width/ShiftGradedClauses.lean` (`ShiftGradedOn`) and
`Width/OneSymbolData.lean` (`signedOnB_iff`, `firstPosition`, `negAtOf`, `posAtOf`, `argAt`,
`flowOf`, `symbolAt`, `symbolOf`, `lt_length_of_literalAt`, `symbolAt_eq_none`,
`OneSymbol.negAtOf_eq`, `OneSymbol.posAtOf_eq`, `OneSymbol.flowOf_eq`, `OneSymbol.symbolOf_eq`,
`OneSymbol.ofClauses`, `IsOneSymbol`, `IsShiftGradedOneSymbol`, `shiftGradedCheckOf`,
`IsShiftGradedOneSymbol.shiftGradedCheckOf_iff`, `heightCheckOf`,
`IsOneSymbol.heightCheckOf_iff`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourceInteraction FiniteUnification GroundBasis GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Deciding shift-graded flows -/

section ShiftGradedFlows

/-- The places of the variables of `t`, each with its depth, when `t` sits at the depth `d`. -/
def placeList : Nat → Term Symbol → List (Nat × Nat)
  | d, .var y => [(y, d)]
  | _, .symbol _ => []
  | d, .pair a b => placeList (d + 1) a ++ placeList (d + 1) b

/-- **The list of places lists the places.** -/
theorem mem_placeList {x i : Nat} :
    ∀ {d : Nat} {t : Term Symbol}, (x, i) ∈ placeList d t ↔ PlaceAt x i d t
  | d, .var y => by
    change (x, i) ∈ [(y, d)] ↔ y = x ∧ d = i
    rw [List.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
  | _, .symbol _ => by
    change (x, i) ∈ ([] : List (Nat × Nat)) ↔ False
    simp
  | d, .pair a b => by
    change (x, i) ∈ placeList (d + 1) a ++ placeList (d + 1) b ↔
      PlaceAt x i (d + 1) a ∨ PlaceAt x i (d + 1) b
    rw [List.mem_append, mem_placeList, mem_placeList]

/-- Whether all the places of each variable of `t` have one depth. -/
def oneDepthB (t : Term Symbol) : Bool :=
  (placeList 0 t).all fun p => (placeList 0 t).all fun q => p.1 != q.1 || p.2 == q.2

/-- **One depth per variable is decided by the places.** -/
theorem oneDepthB_iff (t : Term Symbol) : oneDepthB t = true ↔ OneDepth t := by
  simp only [oneDepthB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · intro h x i j hi hj
    rcases h (x, i) (mem_placeList.mpr hi) (x, j) (mem_placeList.mpr hj) with h' | h'
    · exact absurd rfl h'
    · exact h'
  · rintro h ⟨x, i⟩ hp ⟨y, j⟩ hq
    by_cases hxy : x = y
    · subst hxy
      exact Or.inr (h x i j (mem_placeList.mp hp) (mem_placeList.mp hq))
    · exact Or.inl hxy

/-- Whether the flow `[a, b]` is shift-graded with the shift `k`. -/
def shiftGradedB (k : Int) (a b : Term Symbol) : Bool :=
  oneDepthB a && oneDepthB b && (placeList 0 a).all fun p => (placeList 0 b).all fun q =>
    p.1 != q.1 || decide ((q.2 : Int) = p.2 + k)

/-- **Being shift-graded with a given shift is decided by the places.** -/
theorem shiftGradedB_iff (k : Int) (a b : Term Symbol) :
    shiftGradedB k a b = true ↔ ShiftGraded k a b := by
  simp only [shiftGradedB, Bool.and_eq_true, oneDepthB_iff, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha, hb⟩, h⟩
    refine ⟨ha, hb, fun x i j hi hj => ?_⟩
    rcases h (x, i) (mem_placeList.mpr hi) (x, j) (mem_placeList.mpr hj) with h' | h'
    · exact absurd rfl h'
    · exact h'
  · rintro ⟨ha, hb, h⟩
    refine ⟨⟨ha, hb⟩, fun ⟨x, i⟩ hp ⟨y, j⟩ hq => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      exact Or.inr (h x i j (mem_placeList.mp hp) (mem_placeList.mp hq))
    · exact Or.inl hxy

/-- The differences `j - i` of the depths of the places of the common variables, at the depth
`i` in `a` and `j` in `b`. -/
def commonShifts (a b : Term Symbol) : List Int :=
  (placeList 0 a).flatMap fun p => (placeList 0 b).filterMap fun q =>
    if q.1 = p.1 then some ((q.2 : Int) - p.2) else none

theorem mem_commonShifts {a b : Term Symbol} {k : Int} :
    k ∈ commonShifts a b ↔ ∃ x i j, PlaceAt x i 0 a ∧ PlaceAt x j 0 b ∧ k = (j : Int) - i := by
  simp only [commonShifts, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨⟨x, i⟩, hp, ⟨y, j⟩, hq, hyx, hk⟩
    simp only at hyx hk
    subst hyx
    exact ⟨y, i, j, mem_placeList.mp hp, mem_placeList.mp hq, hk.symm⟩
  · rintro ⟨x, i, j, hi, hj, rfl⟩
    exact ⟨(x, i), mem_placeList.mpr hi, (x, j), mem_placeList.mpr hj, rfl, rfl⟩

/-- The shift read off the first common variable of `a` and `b`, or `0` when they share none. -/
def shiftCandidate (a b : Term Symbol) : Int :=
  (commonShifts a b).headD 0

/-- **A flow is shift-graded exactly when it is so with the shift read off its first common
variable**: a common variable fixes the shift, and with none every shift serves. -/
theorem isShiftGraded_iff_candidate (a b : Term Symbol) :
    IsShiftGraded a b ↔ ShiftGraded (shiftCandidate a b) a b := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨_, h⟩⟩
  unfold shiftCandidate
  cases hc : commonShifts a b with
  | nil =>
    refine ⟨hk.1, hk.2.1, fun x i j hi hj => ?_⟩
    have hmem : ((j : Int) - i) ∈ commonShifts a b := mem_commonShifts.mpr ⟨x, i, j, hi, hj, rfl⟩
    rw [hc] at hmem
    exact absurd hmem List.not_mem_nil
  | cons k' _ =>
    have hmem : k' ∈ commonShifts a b := by
      rw [hc]
      exact List.mem_cons_self
    obtain ⟨x, i, j, hi, hj, hk'⟩ := mem_commonShifts.mp hmem
    have he := hk.2.2 x i j hi hj
    have : k' = k := by omega
    rw [List.headD_cons, this]
    exact hk

/-- Whether the flow `[a, b]` is shift-graded. -/
def isShiftGradedB (a b : Term Symbol) : Bool :=
  shiftGradedB (shiftCandidate a b) a b

/-- **Shift-gradedness is decided** (the definition before Lemma "Shift-graded products", RES-138,
being placed in Paper IV Section 7.9): by the places, with the shift read off the first common
variable. -/
theorem isShiftGradedB_iff (a b : Term Symbol) : isShiftGradedB a b = true ↔ IsShiftGraded a b :=
  (shiftGradedB_iff _ a b).trans (isShiftGraded_iff_candidate a b).symm

instance decidableIsShiftGraded (a b : Term Symbol) : Decidable (IsShiftGraded a b) :=
  decidable_of_iff _ (isShiftGradedB_iff a b)

end ShiftGradedFlows

/-! ## Deciding one-symbol programmes -/

section OneSymbolCheck

variable {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R]

/-- Whether the position `k` of the clause `P i` holds a literal whose symbol is in `R`. -/
def positionOnB (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (i : ι)
    (k : Nat) : Bool :=
  (literalAt P i k).any fun a => decide (R a.symbol)

theorem positionOnB_iff {i : ι} {k : Nat} : positionOnB P R i k = true ↔ PositionOn P R i k := by
  unfold positionOnB PositionOn
  cases literalAt P i k with
  | none => simp
  | some a => simp

/-- Whether the index `i` has a position on `R`. -/
def hasPositionOnB (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (i : ι) : Bool :=
  (List.range (P i).length).any (positionOnB P R i)

theorem hasPositionOnB_iff {i : ι} : hasPositionOnB P R i = true ↔ HasPosition P R i := by
  unfold hasPositionOnB HasPosition
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, -, hk⟩
    exact ⟨k, positionOnB_iff.mp hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨a, ha, -⟩ := id hk
    exact ⟨k, List.mem_range.mpr (lt_length_of_literalAt ha), positionOnB_iff.mpr hk⟩

/-- With no position on `R` at any index, no symbol is read off the clauses. -/
theorem symbolOf_eq_none (h : ∀ i, ¬ HasPosition P R i) (idx : List ι) :
    symbolOf P R idx = none :=
  List.findSome?_eq_none_iff.mpr fun i _ => symbolAt_eq_none (h i)

/-- The symbol read off the clauses is in `R`: it is that of a literal on `R`. -/
theorem mem_of_symbolOf {idx : List ι} {c : Symbol} (h : symbolOf P R idx = some c) : R c := by
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  unfold symbolAt at hi
  cases hk : firstPosition P R .neg i with
  | none =>
    rw [hk] at hi
    cases hi
  | some k =>
    rw [hk, Option.bind_some] at hi
    have hk' : (List.range (P i).length).find? (signedOnB P R .neg i) = some k := hk
    obtain ⟨a, ha, -, hR⟩ := signedOnB_iff.mp (List.find?_some hk')
    rw [ha, Option.map_some, Option.some.injEq] at hi
    exact hi ▸ hR

variable [DecidableEq Symbol]

/-- Whether the position `k` of the clause `P i` holds a literal of sign `s` and symbol `c`. -/
def literalIsB (P : ι → Clause Symbol) (s : Sign) (c : Symbol) (i : ι) (k : Nat) : Bool :=
  (literalAt P i k).any fun a => decide (a.sign = s) && decide (a.symbol = c)

theorem literalIsB_iff {s : Sign} {c : Symbol} {i : ι} {k : Nat} :
    literalIsB P s c i k = true ↔ ∃ t, literalAt P i k = some ⟨s, c, t⟩ := by
  unfold literalIsB
  cases h : literalAt P i k with
  | none => simp
  | some a =>
    obtain ⟨s', c', t⟩ := a
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq,
      Literal.mk.injEq]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨t, h₁, h₂, rfl⟩, fun ⟨_, h₁, h₂, _⟩ => ⟨h₁, h₂⟩⟩

/-- Whether the index `i` has the shape of an index of a one-symbol programme with the symbol
`c`, with the positions read off its clause: it has no position on `R`, or it has the negative
literal of `c` at `negAtOf`, the positive literal of `c` at `posAtOf`, and no other position on
`R`. -/
def indexOneSymbolB (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (c : Symbol)
    (i : ι) : Bool :=
  !hasPositionOnB P R i ||
    (literalIsB P .neg c i (negAtOf P R i) && literalIsB P .pos c i (posAtOf P R i) &&
      (List.range (P i).length).all fun k =>
        !positionOnB P R i k || k == negAtOf P R i || k == posAtOf P R i)

theorem indexOneSymbolB_iff {c : Symbol} {i : ι} :
    indexOneSymbolB P R c i = true ↔ (HasPosition P R i →
      (∃ t, literalAt P i (negAtOf P R i) = some ⟨.neg, c, t⟩) ∧
      (∃ t', literalAt P i (posAtOf P R i) = some ⟨.pos, c, t'⟩) ∧
      ∀ k, PositionOn P R i k → k = negAtOf P R i ∨ k = posAtOf P R i) := by
  simp only [indexOneSymbolB, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    literalIsB_iff, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro (h | ⟨⟨hn, hp⟩, honly⟩) hi
    · rw [hasPositionOnB_iff.mpr hi] at h
      cases h
    · refine ⟨hn, hp, fun k hk => ?_⟩
      obtain ⟨a, ha, -⟩ := id hk
      rcases honly k (lt_length_of_literalAt ha) with (h | h) | h
      · rw [positionOnB_iff.mpr hk] at h
        cases h
      · exact Or.inl h
      · exact Or.inr h
  · intro h
    by_cases hi : HasPosition P R i
    · obtain ⟨hn, hp, honly⟩ := h hi
      refine Or.inr ⟨⟨hn, hp⟩, fun k _ => ?_⟩
      by_cases hk : PositionOn P R i k
      · rcases honly k hk with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
      · left
        left
        cases hb : positionOnB P R i k with
        | false => rfl
        | true => exact absurd (positionOnB_iff.mp hb) hk
    · left
      cases hb : hasPositionOnB P R i with
      | false => rfl
      | true => exact absurd (hasPositionOnB_iff.mp hb) hi

/-- **Indices of the right shape give a one-symbol programme**, with the symbol `c`, when `c` is
in `R`: the data read off the clauses are one-symbol data. -/
theorem oneSymbol_of_indexOneSymbolB {c : Symbol} (hR : R c)
    (h : ∀ i, indexOneSymbolB P R c i = true) :
    OneSymbol P R c (flowOf P R) (negAtOf P R) (posAtOf P R) where
  mem := hR
  neg i hi := by
    obtain ⟨⟨t, ht⟩, -, -⟩ := indexOneSymbolB_iff.mp (h i) hi
    rw [ht]
    simp only [flowOf, argAt, ht, Option.map_some, Option.getD_some]
  pos i hi := by
    obtain ⟨-, ⟨t, ht⟩, -⟩ := indexOneSymbolB_iff.mp (h i) hi
    rw [ht]
    simp only [flowOf, argAt, ht, Option.map_some, Option.getD_some]
  only i k hk := (indexOneSymbolB_iff.mp (h i) ⟨k, hk⟩).2.2 k hk

/-- **The indices of a one-symbol programme have the right shape.** -/
theorem OneSymbol.indexOneSymbolB_eq_true {b : Symbol} {E : ι → Term Symbol × Term Symbol}
    {negAt posAt : ι → Nat} (hP : OneSymbol P R b E negAt posAt) (i : ι) :
    indexOneSymbolB P R b i = true := by
  refine indexOneSymbolB_iff.mpr fun hi => ⟨⟨(E i).1, ?_⟩, ⟨(E i).2, ?_⟩, fun k hk => ?_⟩
  · rw [hP.negAtOf_eq hi]
    exact hP.neg i hi
  · rw [hP.posAtOf_eq hi]
    exact hP.pos i hi
  · rw [hP.negAtOf_eq hi, hP.posAtOf_eq hi]
    exact hP.only i k hk

/-- **The check that `P` is a one-symbol programme on `R`**, on the indices of `idx`: with the
symbol `c` read off the clauses, every index has the shape of an index of a one-symbol programme
with `c`; with none, no index has a position on `R`. -/
def oneSymbolB (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (idx : List ι) :
    Bool :=
  match symbolOf P R idx with
  | some c => idx.all (indexOneSymbolB P R c)
  | none => idx.all fun i => !hasPositionOnB P R i

/-- **Being a one-symbol programme is decided** (the class of Proposition "Route flows", RES-130,
being placed in Paper IV Section 7.9), when `idx` lists every index: the check passes exactly when
`P` is a one-symbol programme on `R` or no index has a position on `R`. -/
theorem oneSymbolB_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    oneSymbolB P R idx = true ↔ IsOneSymbol P R ∨ ∀ i, ¬ HasPosition P R i := by
  constructor
  · intro h
    unfold oneSymbolB at h
    split at h
    · rename_i c hc
      rw [List.all_eq_true] at h
      exact Or.inl ⟨c, _, _, _, oneSymbol_of_indexOneSymbolB (mem_of_symbolOf hc)
        fun i => h i (hidx i)⟩
    · rw [List.all_eq_true] at h
      refine Or.inr fun i hi => ?_
      have h' := h i (hidx i)
      rw [hasPositionOnB_iff.mpr hi] at h'
      cases h'
  · rintro (⟨b, E, negAt, posAt, hP⟩ | hno)
    · unfold oneSymbolB
      rcases hP.symbolOf_eq idx with hs | ⟨hs, hno⟩
      · rw [hs]
        exact List.all_eq_true.mpr fun i _ => hP.indexOneSymbolB_eq_true i
      · rw [hs]
        refine List.all_eq_true.mpr fun i hi => ?_
        cases hb : hasPositionOnB P R i with
        | false => rfl
        | true => exact absurd (hasPositionOnB_iff.mp hb) (hno i hi)
    · unfold oneSymbolB
      rw [symbolOf_eq_none hno]
      refine List.all_eq_true.mpr fun i _ => ?_
      cases hb : hasPositionOnB P R i with
      | false => rfl
      | true => exact absurd (hasPositionOnB_iff.mp hb) (hno i)

/-! ## The class of the decision of (H) -/

/-- **The check that `P` is a shift-graded one-symbol programme on `R`**, on the indices of
`idx`: it is a one-symbol programme, and the flow read off the clause of every index with a
position on `R` is shift-graded. -/
def shiftGradedOneSymbolB (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
    (idx : List ι) : Bool :=
  oneSymbolB P R idx &&
    idx.all fun i => !hasPositionOnB P R i || isShiftGradedB (flowOf P R i).1 (flowOf P R i).2

/-- **Being a shift-graded one-symbol programme is decided** (the class of Theorem
"Shift-graded clauses", RES-139, being placed in Paper IV Section 7.9), when `idx` lists every
index: the check passes exactly when `P` is a shift-graded one-symbol programme on `R` or no index
has a position on `R`. -/
theorem shiftGradedOneSymbolB_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    shiftGradedOneSymbolB P R idx = true ↔
      IsShiftGradedOneSymbol P R ∨ ∀ i, ¬ HasPosition P R i := by
  unfold shiftGradedOneSymbolB
  rw [Bool.and_eq_true, oneSymbolB_iff hidx, List.all_eq_true]
  constructor
  · rintro ⟨⟨b, E, negAt, posAt, hP⟩ | hno, hsg⟩
    · refine Or.inl ⟨b, _, _, _, hP.ofClauses, fun i hi => ?_⟩
      have h := hsg i (hidx i)
      rw [hasPositionOnB_iff.mpr hi, Bool.not_true, Bool.false_or] at h
      exact (isShiftGradedB_iff _ _).mp h
    · exact Or.inr hno
  · rintro (⟨b, E, negAt, posAt, hP, hsg⟩ | hno)
    · refine ⟨Or.inl ⟨b, E, negAt, posAt, hP⟩, fun i _ => ?_⟩
      by_cases hi : HasPosition P R i
      · rw [hP.flowOf_eq hi, (isShiftGradedB_iff _ _).mpr (hsg i hi), Bool.or_true]
      · cases hb : hasPositionOnB P R i with
        | false => rfl
        | true => exact absurd (hasPositionOnB_iff.mp hb) hi
    · refine ⟨Or.inr hno, fun i _ => ?_⟩
      cases hb : hasPositionOnB P R i with
      | false => rfl
      | true => exact absurd (hasPositionOnB_iff.mp hb) (hno i)

/-- When `R` holds a symbol, the check passes exactly when `P` is a shift-graded one-symbol
programme on `R`. -/
theorem shiftGradedOneSymbolB_iff_of_mem {idx : List ι} (hidx : ∀ j, j ∈ idx) {b₀ : Symbol}
    (hb₀ : R b₀) : shiftGradedOneSymbolB P R idx = true ↔ IsShiftGradedOneSymbol P R := by
  rw [shiftGradedOneSymbolB_iff hidx]
  refine ⟨fun h => h.elim id fun hno => ⟨b₀, fun _ => (.var 0, .var 0), fun _ => 0, fun _ => 1,
    ⟨hb₀, fun i hi => absurd hi (hno i), fun i hi => absurd hi (hno i),
      fun i k hk => absurd ⟨k, hk⟩ (hno i)⟩, fun i hi => absurd hi (hno i)⟩, Or.inl⟩

end OneSymbolCheck

/-! ## No position on `R` -/

section NoPosition

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

theorem links_eq_nil_of_forall_not_hasPosition (h : ∀ i, ¬ HasPosition P R i)
    {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) : Γ.links = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hl =>
    let ⟨⟨i, _, hp⟩, _⟩ := hΓ.positionOn hl
    h i ⟨_, hp⟩

/-- **With no position on `R`, (H) holds**: no matching on `R` has a link. -/
theorem satisfiesH_of_forall_not_hasPosition (h : ∀ i, ¬ HasPosition P R i) :
    SatisfiesH P R := fun Γ hΓ =>
  ⟨Term.var, fun q hq => by
    simp [Interaction.equations, links_eq_nil_of_forall_not_hasPosition h hΓ] at hq⟩

/-- **With no position on `R`, `H_d` holds for every `d`**, when there is a symbol: no matching
on `R` has a link, and no instance has an argument on `R`. -/
theorem satisfiesHeight_of_forall_not_hasPosition (h : ∀ i, ¬ HasPosition P R i) (c : Symbol)
    (d : Nat) : SatisfiesHeight P R d := fun Γ hΓ =>
  ⟨fun _ => .symbol c, fun q hq => by
    simp [Interaction.equations, links_eq_nil_of_forall_not_hasPosition h hΓ] at hq,
    fun _ _ => trivial, fun o a ho hR => by
      obtain ⟨i, -, hi⟩ := exists_of_literal_eq_some ho
      exact absurd ⟨o.pos, a, hi, hR⟩ (h i)⟩

end NoPosition

/-! ## The decision of (H) from decidable data -/

section Decision

variable {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] {idx : List ι}

/-- **The check of (H) is correct on the programmes that pass the class check** (Theorem
"Shift-graded clauses"(1), RES-139, being placed in Paper IV Section 7.9, the clause "(H) is
decidable"): when `idx` lists every index and `shiftGradedOneSymbolB` passes, `shiftGradedCheckOf`
passes exactly when `P` satisfies (H) on `R`. Both checks compute from `P`, `R` and `idx`. -/
theorem shiftGradedCheckOf_iff_of_check (hidx : ∀ j, j ∈ idx)
    (h : shiftGradedOneSymbolB P R idx = true) :
    shiftGradedCheckOf P R idx = true ↔ SatisfiesH P R := by
  rcases (shiftGradedOneSymbolB_iff hidx).mp h with hc | hno
  · exact hc.shiftGradedCheckOf_iff hidx
  · simp only [shiftGradedCheckOf, symbolOf_eq_none hno idx, true_iff]
    exact satisfiesH_of_forall_not_hasPosition hno

/-- **(H) is decidable from decidable data** (Theorem "Shift-graded clauses"(1), RES-139, being
placed in Paper IV Section 7.9): for a programme with finitely many indices, listed in `idx`, that
passes the computed class check `shiftGradedOneSymbolB`, by `shiftGradedCheckOf`, through
`decidable_of_iff`. -/
def decideSatisfiesHOfCheck (hidx : ∀ j, j ∈ idx) (h : shiftGradedOneSymbolB P R idx = true) :
    Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (shiftGradedCheckOf_iff_of_check hidx h)

/-- **The decision of (H) with its class decided**: `none` when `P` is not in the class of the
decision, and otherwise the answer of `shiftGradedCheckOf`. The answers mean this only when `idx`
lists every index, as `hDecision_eq_none_iff` and `hDecision_eq_some_iff` assume: the checks read
only the clauses of the indices listed, so on a shorter list `hDecision` may answer `some true`
for a programme that fails (H), and on the empty list it answers `some true` for every programme
(`hDecision_nil`). `hDecisionOn` takes the list with the proof that it lists every index. -/
def hDecision (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (idx : List ι) :
    Option Bool :=
  if shiftGradedOneSymbolB P R idx then some (shiftGradedCheckOf P R idx) else none

/-- **`hDecision` says when it does not apply**: it returns `none` exactly when `P` is neither a
shift-graded one-symbol programme on `R` nor without a position on `R`. -/
theorem hDecision_eq_none_iff (hidx : ∀ j, j ∈ idx) :
    hDecision P R idx = none ↔ ¬ (IsShiftGradedOneSymbol P R ∨ ∀ i, ¬ HasPosition P R i) := by
  rw [← shiftGradedOneSymbolB_iff hidx]
  unfold hDecision
  split <;> simp_all

/-- **`hDecision` decides (H) where it applies** (Theorem "Shift-graded clauses"(1), RES-139,
being placed in Paper IV Section 7.9): it returns `some v` exactly when `P` is in the class of the
decision and `v` says whether `P` satisfies (H) on `R`. -/
theorem hDecision_eq_some_iff (hidx : ∀ j, j ∈ idx) (v : Bool) :
    hDecision P R idx = some v ↔
      (IsShiftGradedOneSymbol P R ∨ ∀ i, ¬ HasPosition P R i) ∧ (v = true ↔ SatisfiesH P R) := by
  rw [← shiftGradedOneSymbolB_iff hidx]
  unfold hDecision
  split
  · rename_i h
    rw [Option.some.injEq, ← shiftGradedCheckOf_iff_of_check hidx h]
    constructor
    · rintro rfl
      exact ⟨h, Iff.rfl⟩
    · rintro ⟨-, hv⟩
      cases v <;> cases hc : shiftGradedCheckOf P R idx <;> simp_all
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    intro h'
    exact absurd h' h

/-- **On the empty list `hDecision` answers `some true`**, for every programme: with no index
listed, the class check and the check of (H) both pass. So an answer of `hDecision` means nothing
without the proof that its list holds every index. -/
theorem hDecision_nil (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] :
    hDecision P R [] = some true :=
  rfl

/-- **`H_d` is decided from decidable data** (Proposition 7.5(2), RES-075, of Paper IV at main
1bc4e5e9, for the one-symbol programmes being placed in Section 7.9): when `idx` lists every index,
`oneSymbolB` passes and there is a symbol, `heightCheckOf` passes exactly when `P` satisfies `H_d`
on `R`. -/
theorem heightCheckOf_iff_of_check (hidx : ∀ j, j ∈ idx) (h : oneSymbolB P R idx = true)
    (c : Symbol) (d : Nat) : heightCheckOf P R idx d = true ↔ SatisfiesHeight P R d := by
  rcases (oneSymbolB_iff hidx).mp h with hc | hno
  · exact hc.heightCheckOf_iff hidx d
  · simp only [heightCheckOf, symbolOf_eq_none hno idx, true_iff]
    exact satisfiesHeight_of_forall_not_hasPosition hno c d

end Decision

/-! ## The decision of (H) on a list of every index -/

/-- **A list of every index**, with the proof that every index is in it: the data on which the
answers of `hDecision` are correct. -/
structure IndexList (ι : Type u) where
  /-- The list. -/
  list : List ι
  /-- Every index is in the list. -/
  mem_list : ∀ j, j ∈ list

/-- **The list of every index of a type with a `FinEnum` instance**: `FinEnum.toList`. -/
def IndexList.ofFinEnum (ι : Type u) [FinEnum ι] : IndexList ι :=
  ⟨FinEnum.toList ι, FinEnum.mem_toList⟩

section DecisionOn

variable {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι]

/-- **The decision of (H) on a list of every index** (Theorem "Shift-graded clauses"(1), RES-139,
being placed in Paper IV Section 7.9, the clause "(H) is decidable"): `hDecision` on the list of
`idx`, whose answers need no further hypothesis (`hDecisionOn_eq_none_iff`,
`hDecisionOn_eq_some_iff`). -/
def hDecisionOn (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
    (idx : IndexList ι) : Option Bool :=
  hDecision P R idx.list

/-- **`hDecisionOn` says when it does not apply**: it returns `none` exactly when `P` is neither a
shift-graded one-symbol programme on `R` nor without a position on `R`. -/
theorem hDecisionOn_eq_none_iff (idx : IndexList ι) :
    hDecisionOn P R idx = none ↔ ¬ (IsShiftGradedOneSymbol P R ∨ ∀ i, ¬ HasPosition P R i) :=
  hDecision_eq_none_iff idx.mem_list

/-- **`hDecisionOn` decides (H) where it applies** (Theorem "Shift-graded clauses"(1), RES-139,
being placed in Paper IV Section 7.9): it returns `some v` exactly when `P` is in the class of the
decision and `v` says whether `P` satisfies (H) on `R`. -/
theorem hDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    hDecisionOn P R idx = some v ↔
      (IsShiftGradedOneSymbol P R ∨ ∀ i, ¬ HasPosition P R i) ∧ (v = true ↔ SatisfiesH P R) :=
  hDecision_eq_some_iff idx.mem_list v

end DecisionOn

end Matchings
end Contraction
