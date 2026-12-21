import TranscendentalSyntaxMathlib.Width.ClosingValues
import TranscendentalSyntaxMathlib.Width.ShiftGradedHypothesis

/-!
# A check of `H_d` on the routes alone

The check of `H_d` of `Width/HeightDecision.lean` (`heightCheck`) asks every route triple for a pair
of values, and every closed one for a pair `(g, g)`. The second test is redundant on the one-symbol
programmes: the closed routes close as soon as every route has values (`closing_of_routes`,
`Width/ClosingValues.lean`). Here the check drops it, and is proved correct from `H_d` on the routes
alone (`OneSymbol.satisfiesHeight_iff_routeValues`).

* **The check** (`routeHeightCheck`, `OneSymbol.routeHeightCheck_iff`,
  `OneSymbol.routeHeightCheck_eq_heightCheck`): every route triple of the indices with a position on
  `R`, over the ground values within height `d`, has a pair of values. On a one-symbol programme it
  passes exactly when `H_d` holds (Proposition 7.5(1)–(2), RES-075, of Paper IV at main 1bc4e5e9,
  read on the one-symbol programmes being placed in Section 7.9), so it agrees with `heightCheck`.
* **The check of (H)** (`shiftGradedRouteCheck`, `OneSymbol.shiftGradedRouteCheck_iff`): at the
  height `decisionHeight`, on a shift-graded one-symbol programme, it passes exactly when (H) holds
  (Theorem "Shift-graded clauses"(1), RES-139, being placed in Paper IV Section 7.9).
* **From the programme alone** (`routeHeightCheckOf`, `routeHeightCheckOf_eq_heightCheckOf`,
  `IsOneSymbol.routeHeightCheckOf_iff`, `shiftGradedRouteCheckOf`,
  `shiftGradedRouteCheckOf_eq_shiftGradedCheckOf`, `shiftGradedRouteCheckOf_iff_of_check`): on the
  data read off the clauses, and with the class check of `Width/ShiftGradedHypothesis.lean`, the
  route-only check decides (H) from decidable data.

The saving is one unification and one search through the ground values per route triple; the
saturation that builds the route triples is unchanged and remains the main cost.

Uses, from this package: `Width/HeightDecision.lean` (`groundValues`, `routePairs`,
`mem_routePairs`, `routeTriples`, `mem_routeTriples`, `exists_route_of_mem_routeTriples`,
`valuePairs_project`, `groundWithin_of_mem`, `project_mem_groundValues`, `flowSymbols`,
`over_flowSymbols`, `positionIndices`, `OneSymbol.mem_positionIndices`, `heightCheck`,
`OneSymbol.heightCheck_iff`), `Width/GroundRoutes.lean` (`valuePairs`, `valuePairs_mono`),
`Width/ClosingValues.lean` (`OneSymbol.satisfiesHeight_iff_routeValues`),
`Width/ShiftGradedDecision.lean` (`decisionHeight`, `shiftGradedCheck`,
`OneSymbol.shiftGradedCheck_iff`), `Width/OneSymbolData.lean` (`symbolOf`, `flowOf`, `negAtOf`,
`OneSymbol.ofSymbolOf`, `IsOneSymbol`, `heightCheckOf`, `IsOneSymbol.heightCheckOf_iff`,
`shiftGradedCheckOf`) and `Width/ShiftGradedHypothesis.lean` (`shiftGradedOneSymbolB`,
`shiftGradedOneSymbolB_iff`, `shiftGradedCheckOf_iff_of_check`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourceInteraction FiniteUnification GroundBasis

universe u v
variable {ι : Type u} {Symbol : Type v}

section RouteHeightCheck

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat} [DecidableEq Symbol] [DecidableEq ι]

/-- **The check of `H_d` on the routes alone**: every route triple of the indices with a position,
over the ground values within height `d` over `b` and the symbols of the flows, has a pair of
values. Unlike `heightCheck`, it tests no closed route. -/
def routeHeightCheck (P : ι → Clause Symbol) (b : Symbol) (E : ι → Term Symbol × Term Symbol)
    (negAt : ι → Nat) (idx : List ι) (d : Nat) : Bool :=
  decide (∀ t ∈ routeTriples E (groundValues (flowSymbols b E (positionIndices P b E negAt idx)) d)
    (positionIndices P b E negAt idx).toFinset, t.2.2.Nonempty)

/-- **The check of `H_d` on the routes alone is correct** (Proposition 7.5(1)–(2), RES-075, of
Paper IV at main 1bc4e5e9, for the one-symbol programmes being placed in Section 7.9): when `idx`
lists every index, `routeHeightCheck` passes exactly when the programme satisfies `H_d` on `R`. -/
theorem OneSymbol.routeHeightCheck_iff (hP : OneSymbol P R b E negAt posAt) {idx : List ι}
    (hidx : ∀ j, j ∈ idx) (d : Nat) :
    routeHeightCheck P b E negAt idx d = true ↔ SatisfiesHeight P R d := by
  have hJ : ∀ j, j ∈ (positionIndices P b E negAt idx).toFinset ↔ HasPosition P R j := fun j => by
    rw [List.mem_toFinset]
    exact hP.mem_positionIndices hidx
  have hG : ∀ g ∈ groundValues (flowSymbols b E (positionIndices P b E negAt idx)) d,
      ∀ y, Term.Absent y g := fun g hg => (groundWithin_of_mem hg).1
  have hroute : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      ((∃ g g', valuePairs E (GroundWithin d) (j :: js) g g') ↔
        (routePairs E (groundValues (flowSymbols b E (positionIndices P b E negAt idx)) d)
          j js).Nonempty) := by
    intro j js hj hjs
    constructor
    · rintro ⟨g, g', h⟩
      exact ⟨_, (mem_routePairs hG j js _ _).mpr
        (valuePairs_project (fun t ht => project_mem_groundValues List.mem_cons_self ht)
          (fun i hi => over_flowSymbols ((hP.mem_positionIndices hidx).mpr
            ((List.mem_cons.mp hi).elim (fun e => e ▸ hj) (hjs i)))) h)⟩
    · rintro ⟨⟨g, g'⟩, h⟩
      exact ⟨g, g', valuePairs_mono E (fun t ht => groundWithin_of_mem ht)
        ((mem_routePairs hG j js g g').mp h)⟩
  rw [hP.satisfiesHeight_iff_routeValues, routeHeightCheck, decide_eq_true_iff]
  constructor
  · intro hc j js hj hjs hr
    exact (hroute j js hj hjs).mpr
      (hc _ (mem_routeTriples j js ((hJ j).mpr hj) (fun j' h => (hJ j').mpr (hjs j' h)) hr))
  · intro h t ht
    obtain ⟨js, hj, hjs, hr, -, hpairs⟩ := exists_route_of_mem_routeTriples t ht
    have hjs' : ∀ j' ∈ js, HasPosition P R j' := fun j' h => (hJ j').mp (hjs j' h)
    rw [← hpairs]
    exact (hroute _ js ((hJ _).mp hj) hjs').mp (h _ js ((hJ _).mp hj) hjs' hr)

/-- On a one-symbol programme, the check on the routes alone agrees with `heightCheck`. -/
theorem OneSymbol.routeHeightCheck_eq_heightCheck (hP : OneSymbol P R b E negAt posAt)
    {idx : List ι} (hidx : ∀ j, j ∈ idx) (d : Nat) :
    routeHeightCheck P b E negAt idx d = heightCheck P b E negAt idx d :=
  Bool.eq_iff_iff.mpr ((hP.routeHeightCheck_iff hidx d).trans (hP.heightCheck_iff hidx d).symm)

/-- **The check of (H) on the routes alone**: `routeHeightCheck` at the height `decisionHeight`. -/
def shiftGradedRouteCheck (P : ι → Clause Symbol) (b : Symbol)
    (E : ι → Term Symbol × Term Symbol) (negAt : ι → Nat) (idx : List ι) : Bool :=
  routeHeightCheck P b E negAt idx (decisionHeight P b E negAt idx)

/-- **The check of (H) on the routes alone is correct** (Theorem "Shift-graded clauses"(1), RES-139,
being placed in Paper IV Section 7.9, the clause "(H) is decidable"): a shift-graded one-symbol
programme with finitely many indices, listed in `idx`, satisfies (H) on `R` exactly when
`shiftGradedRouteCheck` passes. -/
theorem OneSymbol.shiftGradedRouteCheck_iff (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E) {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    shiftGradedRouteCheck P b E negAt idx = true ↔ SatisfiesH P R := by
  rw [shiftGradedRouteCheck, hP.routeHeightCheck_eq_heightCheck hidx]
  exact hP.shiftGradedCheck_iff hsg hidx

end RouteHeightCheck

/-! ## From the programme alone -/

section FromClauses

variable {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] {idx : List ι}

/-- **The check of `H_d` on the routes alone, on the programme alone**: `routeHeightCheck` on the
data read off the clauses, and `true` when no index of `idx` has a position on `R`. -/
def routeHeightCheckOf (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
    (idx : List ι) (d : Nat) : Bool :=
  match symbolOf P R idx with
  | some c => routeHeightCheck P c (flowOf P R) (negAtOf P R) idx d
  | none => true

/-- On a one-symbol programme, the two checks of `H_d` on the programme alone agree. -/
theorem routeHeightCheckOf_eq_heightCheckOf (h : IsOneSymbol P R) (hidx : ∀ j, j ∈ idx)
    (d : Nat) : routeHeightCheckOf P R idx d = heightCheckOf P R idx d := by
  obtain ⟨b, E, negAt, posAt, hP⟩ := h
  cases hc : symbolOf P R idx with
  | none => simp only [routeHeightCheckOf, heightCheckOf, hc]
  | some c =>
    simp only [routeHeightCheckOf, heightCheckOf, hc]
    exact (hP.ofSymbolOf hc).routeHeightCheck_eq_heightCheck hidx d

/-- **The check of `H_d` on the routes alone, on the programme alone, is correct** (Proposition
7.5(1)–(2), RES-075, of Paper IV at main 1bc4e5e9, for the one-symbol programmes being placed in
Section 7.9). -/
theorem IsOneSymbol.routeHeightCheckOf_iff (h : IsOneSymbol P R) (hidx : ∀ j, j ∈ idx) (d : Nat) :
    routeHeightCheckOf P R idx d = true ↔ SatisfiesHeight P R d := by
  rw [routeHeightCheckOf_eq_heightCheckOf h hidx]
  exact h.heightCheckOf_iff hidx d

/-- **The check of (H) on the routes alone, on the programme alone**: `shiftGradedRouteCheck` on
the data read off the clauses, and `true` when no index of `idx` has a position on `R`. -/
def shiftGradedRouteCheckOf (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
    (idx : List ι) : Bool :=
  match symbolOf P R idx with
  | some c => shiftGradedRouteCheck P c (flowOf P R) (negAtOf P R) idx
  | none => true

/-- On a one-symbol programme, the two checks of (H) on the programme alone agree. -/
theorem shiftGradedRouteCheckOf_eq_shiftGradedCheckOf (h : IsOneSymbol P R)
    (hidx : ∀ j, j ∈ idx) : shiftGradedRouteCheckOf P R idx = shiftGradedCheckOf P R idx := by
  obtain ⟨b, E, negAt, posAt, hP⟩ := h
  cases hc : symbolOf P R idx with
  | none => simp only [shiftGradedRouteCheckOf, shiftGradedCheckOf, hc]
  | some c =>
    simp only [shiftGradedRouteCheckOf, shiftGradedCheckOf, hc, shiftGradedRouteCheck,
      shiftGradedCheck]
    exact (hP.ofSymbolOf hc).routeHeightCheck_eq_heightCheck hidx _

/-- **The check of (H) on the routes alone decides (H) from decidable data** (Theorem
"Shift-graded clauses"(1), RES-139, being placed in Paper IV Section 7.9): when `idx` lists every
index and the class check `shiftGradedOneSymbolB` passes, `shiftGradedRouteCheckOf` passes exactly
when `P` satisfies (H) on `R`. -/
theorem shiftGradedRouteCheckOf_iff_of_check (hidx : ∀ j, j ∈ idx)
    (h : shiftGradedOneSymbolB P R idx = true) :
    shiftGradedRouteCheckOf P R idx = true ↔ SatisfiesH P R := by
  rcases (shiftGradedOneSymbolB_iff hidx).mp h with ⟨b, E, negAt, posAt, hP, -⟩ | hno
  · rw [shiftGradedRouteCheckOf_eq_shiftGradedCheckOf ⟨b, E, negAt, posAt, hP⟩ hidx]
    exact shiftGradedCheckOf_iff_of_check hidx h
  · simp only [shiftGradedRouteCheckOf, symbolOf_eq_none hno idx, true_iff]
    exact satisfiesH_of_forall_not_hasPosition hno

end FromClauses

end Matchings
end Contraction
