import TranscendentalSyntaxMathlib.Width.ShiftGradedHypothesis

/-!
# Examples of the decision of (H): a negative test, its consequences and three decision heights

Theorem "Shift-graded clauses"(1) (RES-139, being placed in Paper IV (Resources) Section 7.9),
the clause "(H) is decidable", is decided for shift-graded one-symbol programmes by
`shiftGradedCheck` (`Width/ShiftGradedDecision.lean`) and, from the programme alone, by
`shiftGradedCheckOf` (`Width/OneSymbolData.lean`). This module gives a programme that the
decision must reject: the one index with the flow `(x, a) → (d, x)`, for two different symbols
`a` and `d`, as a clause `[b⁻((x, a)), b⁺((d, x))]` (`clashingFlow`, `clashingProgramme`).

* **It is in the class of the decision** (`clashing_oneSymbol`, `isShiftGraded_clashingFlow`,
  `isShiftGradedOneSymbol_clashing`): it is a one-symbol programme on every set of symbols that
  holds `b`, and its flow is shift-graded, with shift `0`, as `x` sits at depth `1` on both
  sides. So the most specific decision applies: `IsShiftGradedOneSymbol.decideSatisfiesH`.
* **(H) fails** (`not_satisfiesH_clashing`): the one letter is a closed route, its own partner,
  and its flow does not close, since `(x, a) ≐ (d, x)` asks `x = d` and `x = a`. This is the
  self-link of the instance, as Proposition "Route flows"(3) (RES-130, being placed in Paper IV
  Section 7.9) reads it (`OneSymbol.satisfiesH_iff_routes`). So `H_m` fails for every `m`
  (Definition 7.2, RES-072, of Paper IV at main 1bc4e5e9).
* **The decision rejects it** (`shiftGradedCheckOf_clashing`, `shiftGradedCheck_clashing`,
  `decideSatisfiesH_clashing`, `heightCheckOf_clashing`, `heightCheck_clashing`): the checks
  return `false`. The decision height is `2^899` here, so the checks are not evaluated; the
  rejection follows from the failure of (H) through the `_iff` lemmas of the checks.
* **With its class decided** (`shiftGradedOneSymbolB_clashing`, `hDecision_clashing`,
  `shiftGradedOneSymbolB_clashing_nat`, `decideSatisfiesHOfCheck_clashing_nat`): the class check
  of `Width/ShiftGradedHypothesis.lean` passes, `decide` evaluating it on the symbols `0`, `1`,
  `2`, and the decision `hDecision` answers `some false`.
* **The list must hold every index** (`hDecision_nil_clashing`, `hDecisionOn_clashing`): on the
  empty list `hDecision` answers `some true`, though (H) fails; `hDecisionOn`, which takes a list
  of every index with its proof, answers `some false` on every such list.
* **(H) cannot be dropped from the route-height step** (`clashing_route_heights`,
  `not_satisfiesHeight_clashing`): renamed apart, two copies of the flow compose to
  `(a, a) → (d, d)` and no third copy composes, so the flow of every route that is defined has
  arguments of height at most `1`, while `H_m` fails for every `m`. Without (H),
  `OneSymbol.satisfiesHeight_of_route_heights` (`Width/RouteHeights.lean`) would give `H_2`
  (`clashing_route_heights_without_H`).
* **(H) cannot be dropped from Proposition "Route flows"(1)** (RES-130, being placed in Paper IV
  Section 7.9; `clashing_route_variant`, `clashing_route_nodes`, `not_solvable_selfLink`,
  `clashing_uniformHeight_without_H`, `clashing_cycle_without_H`). The flows of the routes are
  `(x, a) → (d, x)` and `(a, a) → (d, d)`, up to renaming, so those of the closed routes are
  finitely many and have arguments of at most `3` nodes. Yet the programme has no uniform height,
  against `OneSymbol.uniformHeight_iff`; and the self-link, the matching of the closed route of
  one letter (`wordMatching () [] true`), is a connected matching that links every position on
  `R` of its instance but has no unifier, against `OneSymbol.cycle_height_le`.
* **Decision heights** (`decisionHeight_diagonal`, `decisionHeight_identity`,
  `decisionHeight_clashing`, with `length_stateList_diagonal` and `length_stateList_identity`):
  by the recurrence of `Width/StateListLength.lean`, the decision height is `2^483` for the flow
  `(x, x) → (x, x)` at `idx = [j]`, whose cover has `30 · 16 = 480` entries, and `2^899` for the
  identity flow `(x, a) → (x, a)` and for `(x, a) → (d, x)`, whose covers have `56 · 16 = 896`
  entries, as `flowSymbols` keeps repeated occurrences. These are the values of the module
  overview of `Width/ShiftGradedDecision.lean`. Lean's `decide` computes them, the cover length
  by the recurrence, as `stateList` is never built.

Uses, from the core: `ResourceInteraction.programme`, `Flow.clause`, `ResourceInteraction.neg`,
`ResourceInteraction.pos`; `Interaction.endpoints`, `Interaction.equations`, `Occurrence.eq_mk`;
`ResourcePath.Path` with `realizes` and `first`; `GroundBasis.Instance`, `Instance.refl`,
`GroundBasis.Variant`; `ProtectedFork.height`; `height_le_subst`; `ResourceOverlay.nodes`,
`ResourceOverlay.nodes_le_subst`; `Term.subst_pair`, `Term.subst_id`. From this package:
`Width/WordMatchings.lean` (`flowsOn`, `wordMatching`, `wordLinks`, `admissible_wordMatching`,
`cycle_solvable_iff`), `Width/RouteFlows.lean` (`OneSymbol`, `oneSymbol_flowsOn`,
`hasPosition_flowsOn`, `literalAt_flowsOn_zero`, `literalAt_flowsOn_eq_some`,
`exists_of_literal_eq_some`, `OneSymbol.satisfiesH_iff_routes`, `HasPosition`),
`Width/ProgrammeWords.lean` (`Partners`, `IsRoute`, `IsClosedRoute`, `pathOfWord`),
`Width/SharedValues.lean` (`FlowOf`, `pathOf`, `realizes_of_flowOf`), `Width/ClosingRotation.lean`
(`FlowCloses`, `flowCloses_iff`), `Width/ShiftGradedFlows.lean` (`IsShiftGraded`, `PlaceAt`),
`Width/ShiftGradedClauses.lean` (`ShiftGradedOn`), `Width/Matchings.lean` (`IsMatching`,
`Connected`, `admissible_iff`, `SatisfiesH`, `SatisfiesHeight`, `SatisfiesHeight.satisfiesH`,
`UniformHeight`, `hgt`), `Width/HeightDecision.lean` (`heightCheck`, `OneSymbol.heightCheck_iff`,
`positionIndices`, `flowSymbols`), `Width/WordStates.lean` (`stateList`),
`Width/StateListLength.lean` (`stateListLength`, `length_stateList`),
`Width/ShiftGradedDecision.lean` (`shiftGradedCheck`, `OneSymbol.shiftGradedCheck_iff`,
`wordHeightBound`, `decisionHeight`, `flowHeightOf`), `Width/OneSymbolData.lean`
(`IsShiftGradedOneSymbol`, `shiftGradedCheckOf`, `IsShiftGradedOneSymbol.shiftGradedCheckOf_iff`,
`IsShiftGradedOneSymbol.decideSatisfiesH`, `heightCheckOf`, `IsOneSymbol.heightCheckOf_iff`) and
`Width/ShiftGradedHypothesis.lean` (`shiftGradedOneSymbolB`, `shiftGradedOneSymbolB_iff`,
`hDecision`, `hDecision_eq_some_iff`, `decideSatisfiesHOfCheck`, `hDecision_nil`, `IndexList`,
`hDecisionOn`, `hDecisionOn_eq_some_iff`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourceInteraction ResourcePath FiniteUnification GroundBasis
  ProtectedFork GradedFlows

universe v
variable {Symbol : Type v}

/-! ## The programme -/

section Clashing

variable (b a d : Symbol)

/-- The flow `(x, a) → (d, x)`, with `x` the variable `0`. -/
def clashingFlow : Term Symbol × Term Symbol :=
  (.pair (.var 0) (.symbol a), .pair (.symbol d) (.var 0))

/-- The programme of one index whose clause is `[b⁻((x, a)), b⁺((d, x))]`: the core's two-literal
programme of the flow `clashingFlow a d`. -/
def clashingProgramme : Unit → Clause Symbol :=
  programme (flowsOn b fun _ : Unit => clashingFlow a d)

variable {b a d} {R : Symbol → Prop}

/-- **The programme is a one-symbol programme** on every set of symbols that holds `b`, with its
negative position at `0` and its positive one at `1`. -/
theorem clashing_oneSymbol (hR : R b) :
    OneSymbol (clashingProgramme b a d) R b (fun _ => clashingFlow a d) (fun _ => 0)
      (fun _ => 1) :=
  oneSymbol_flowsOn hR _

theorem placeAt_clashing_left {x i : Nat} (h : PlaceAt x i 0 (clashingFlow a d).1) :
    x = 0 ∧ i = 1 := by
  rcases h with ⟨hx, hi⟩ | h
  · exact ⟨hx.symm, hi.symm⟩
  · exact h.elim

theorem placeAt_clashing_right {x i : Nat} (h : PlaceAt x i 0 (clashingFlow a d).2) :
    x = 0 ∧ i = 1 := by
  rcases h with h | ⟨hx, hi⟩
  · exact h.elim
  · exact ⟨hx.symm, hi.symm⟩

/-- **The flow is shift-graded**, with shift `0`: the variable `x` sits at depth `1` on both
sides. -/
theorem isShiftGraded_clashingFlow : IsShiftGraded (clashingFlow a d).1 (clashingFlow a d).2 := by
  refine ⟨0, fun x i j hi hj => ?_, fun x i j hi hj => ?_, fun x i j hi hj => ?_⟩
  · rw [(placeAt_clashing_left hi).2, (placeAt_clashing_left hj).2]
  · rw [(placeAt_clashing_right hi).2, (placeAt_clashing_right hj).2]
  · rw [(placeAt_clashing_left hi).2, (placeAt_clashing_right hj).2]
    rfl

/-- **The programme is in the class of the decision of (H)**: a shift-graded one-symbol
programme on every set of symbols that holds `b`. -/
theorem isShiftGradedOneSymbol_clashing (hR : R b) :
    IsShiftGradedOneSymbol (clashingProgramme b a d) R :=
  ⟨b, _, _, _, clashing_oneSymbol hR, fun _ _ => isShiftGraded_clashingFlow⟩

/-- The one letter is its own partner: `(d, a)` is an instance of both arguments. -/
theorem partners_clashing : Partners (fun _ : Unit => clashingFlow a d) () () :=
  ⟨.pair (.symbol d) (.symbol a), ⟨fun _ => .symbol a, rfl⟩, ⟨fun _ => .symbol d, rfl⟩⟩

/-! ## (H) fails -/

/-- **The flow of the closed route of one letter does not close**, for `a ≠ d`: `(x, a) ≐ (d, x)`
asks `x = d` and `x = a`. -/
theorem not_flowCloses_clashing (had : a ≠ d) :
    ¬ FlowCloses (pathOfWord (fun _ : Unit => clashingFlow a d) () []) := by
  intro hc
  obtain ⟨z, ρ, h₁, h₂⟩ := (flowCloses_iff _).mp hc
  have h := h₁.trans h₂.symm
  simp only [clashingFlow, Term.subst_pair, Term.subst_var, Term.subst_symbol,
    Term.pair.injEq] at h
  obtain ⟨e₁, e₂⟩ := h
  rw [e₁] at e₂
  exact had (Term.symbol.inj e₂)

/-- **(H) fails** (the negative test of the decision of Theorem "Shift-graded clauses"(1),
RES-139, being placed in Paper IV Section 7.9): for `a ≠ d`, the self-link of the one instance
is a matching on `R` with no solution. Read on routes (Proposition "Route flows"(3), RES-130,
being placed in Paper IV Section 7.9, `OneSymbol.satisfiesH_iff_routes`), the one letter is a
closed route whose flow `(x, a) → (d, x)` does not close, as `x` would equal both `a` and `d`. -/
theorem not_satisfiesH_clashing (hR : R b) (had : a ≠ d) :
    ¬ SatisfiesH (clashingProgramme b a d) R := fun hH =>
  not_flowCloses_clashing had
    (((clashing_oneSymbol (a := a) (d := d) hR).satisfiesH_iff_routes.mp hH).2 () []
      (hasPosition_flowsOn hR _ ()) (fun _ h => absurd h List.not_mem_nil)
      ⟨trivial, partners_clashing⟩)

/-- **`H_m` fails for every `m`** (Definition 7.2, RES-072, of Paper IV at main 1bc4e5e9), as
`H_m` implies (H). -/
theorem not_satisfiesHeight_clashing (hR : R b) (had : a ≠ d) (m : Nat) :
    ¬ SatisfiesHeight (clashingProgramme b a d) R m :=
  fun h => not_satisfiesH_clashing hR had h.satisfiesH

/-! ## The decision rejects it -/

theorem mem_unit_list (j : Unit) : j ∈ [()] :=
  List.mem_singleton.mpr rfl

variable [DecidableEq Symbol]

/-- **The check of (H) with the data of the programme rejects it**
(`OneSymbol.shiftGradedCheck_iff`): `shiftGradedCheck` returns `false`. -/
theorem shiftGradedCheck_clashing (hR : R b) (had : a ≠ d) :
    shiftGradedCheck (clashingProgramme b a d) b (fun _ => clashingFlow a d) (fun _ => 0) [()] =
      false := by
  rw [Bool.eq_false_iff]
  intro h
  exact not_satisfiesH_clashing hR had (((clashing_oneSymbol hR).shiftGradedCheck_iff
    (fun _ _ => isShiftGraded_clashingFlow) mem_unit_list).mp h)

/-- **The check of `H_m` with the data of the programme rejects it at every height `m`**
(`OneSymbol.heightCheck_iff`, Proposition 7.5(2), RES-075, of Paper IV at main 1bc4e5e9). -/
theorem heightCheck_clashing (hR : R b) (had : a ≠ d) (m : Nat) :
    heightCheck (clashingProgramme b a d) b (fun _ => clashingFlow a d) (fun _ => 0) [()] m =
      false := by
  rw [Bool.eq_false_iff]
  intro h
  exact not_satisfiesHeight_clashing hR had m
    (((clashing_oneSymbol hR).heightCheck_iff mem_unit_list m).mp h)

variable [DecidablePred R]

/-- **The decision of (H) from the programme alone rejects the programme**
(`IsShiftGradedOneSymbol.shiftGradedCheckOf_iff`, Theorem "Shift-graded clauses"(1), RES-139,
being placed in Paper IV Section 7.9): `shiftGradedCheckOf` returns `false`. The proof does not
run the check, whose height is `2^899`; it goes through the `_iff` lemma and the failure of
(H). -/
theorem shiftGradedCheckOf_clashing (hR : R b) (had : a ≠ d) :
    shiftGradedCheckOf (clashingProgramme b a d) R [()] = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact not_satisfiesH_clashing hR had
    (((isShiftGradedOneSymbol_clashing hR).shiftGradedCheckOf_iff mem_unit_list).mp h)

/-- **The decision `IsShiftGradedOneSymbol.decideSatisfiesH` returns `false`** on the
programme. -/
theorem decideSatisfiesH_clashing (hR : R b) (had : a ≠ d) :
    @decide (SatisfiesH (clashingProgramme b a d) R)
      ((isShiftGradedOneSymbol_clashing hR).decideSatisfiesH mem_unit_list) = false :=
  @decide_eq_false _ ((isShiftGradedOneSymbol_clashing hR).decideSatisfiesH mem_unit_list)
    (not_satisfiesH_clashing hR had)

/-- **The class check passes on the programme** (`shiftGradedOneSymbolB_iff`): the hypothesis of
the decision of (H) is decided, and holds. -/
theorem shiftGradedOneSymbolB_clashing (hR : R b) :
    shiftGradedOneSymbolB (clashingProgramme b a d) R [()] = true :=
  (shiftGradedOneSymbolB_iff mem_unit_list).mpr (Or.inl (isShiftGradedOneSymbol_clashing hR))

/-- **The decision of (H) from decidable data rejects the programme** (`hDecision_eq_some_iff`,
Theorem "Shift-graded clauses"(1), RES-139, being placed in Paper IV Section 7.9): `hDecision`
finds the programme in its class and answers `false`. -/
theorem hDecision_clashing (hR : R b) (had : a ≠ d) :
    hDecision (clashingProgramme b a d) R [()] = some false :=
  (hDecision_eq_some_iff mem_unit_list false).mpr
    ⟨Or.inl (isShiftGradedOneSymbol_clashing hR),
      iff_of_false Bool.false_ne_true (not_satisfiesH_clashing hR had)⟩

/-- **On the empty list, `hDecision` accepts the programme, which fails (H)** (`hDecision_nil`,
`not_satisfiesH_clashing`): an answer of `hDecision` needs a list of every index. -/
theorem hDecision_nil_clashing (hR : R b) (had : a ≠ d) :
    hDecision (clashingProgramme b a d) R [] = some true ∧
      ¬ SatisfiesH (clashingProgramme b a d) R :=
  ⟨hDecision_nil _ _, not_satisfiesH_clashing hR had⟩

/-- **On a list of every index, the decision rejects the programme** (`hDecisionOn_eq_some_iff`,
Theorem "Shift-graded clauses"(1), RES-139, being placed in Paper IV Section 7.9): whatever list of
every index it is given, `[()]` or `IndexList.ofFinEnum Unit` among them, `hDecisionOn` answers
`some false`. -/
theorem hDecisionOn_clashing (hR : R b) (had : a ≠ d) (idx : IndexList Unit) :
    hDecisionOn (clashingProgramme b a d) R idx = some false :=
  (hDecisionOn_eq_some_iff idx false).mpr
    ⟨Or.inl (isShiftGradedOneSymbol_clashing hR),
      iff_of_false Bool.false_ne_true (not_satisfiesH_clashing hR had)⟩

/-- **The check of `H_m` from the programme alone rejects it at every height `m`**
(`IsOneSymbol.heightCheckOf_iff`, Proposition 7.5(2), RES-075, of Paper IV at main 1bc4e5e9). -/
theorem heightCheckOf_clashing (hR : R b) (had : a ≠ d) (m : Nat) :
    heightCheckOf (clashingProgramme b a d) R [()] m = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact not_satisfiesHeight_clashing hR had m
    ((IsOneSymbol.heightCheckOf_iff ⟨b, _, _, _, clashing_oneSymbol hR⟩ mem_unit_list m).mp h)

end Clashing

/-- **The class check computes**: Lean's `decide` evaluates it on the programme with the symbols
`b = 0`, `a = 1` and `d = 2`, and `R = {0}`. So the decision of (H) applies to it with a
hypothesis that a computation discharges (`decideSatisfiesHOfCheck`). -/
theorem shiftGradedOneSymbolB_clashing_nat :
    shiftGradedOneSymbolB (clashingProgramme (0 : Nat) 1 2) (· = 0) [()] = true := by
  decide

/-- The decision of (H) from decidable data on the programme with the symbols `0`, `1` and `2`,
whose class check `decide` discharges; it decides that (H) fails. -/
theorem decideSatisfiesHOfCheck_clashing_nat :
    @decide (SatisfiesH (clashingProgramme (0 : Nat) 1 2) (· = 0))
      (decideSatisfiesHOfCheck mem_unit_list shiftGradedOneSymbolB_clashing_nat) = false :=
  @decide_eq_false _ (decideSatisfiesHOfCheck mem_unit_list shiftGradedOneSymbolB_clashing_nat)
    (not_satisfiesH_clashing rfl (by decide))

/-! ## (H) cannot be dropped from the route-height step -/

section RouteHeights

variable {b a d : Symbol}

/-- The first value of a pair that a path realizes is an instance of its first argument. -/
theorem instance_first_of_realizes {p : Path Symbol} {x y : Term Symbol} (h : p.realizes x y) :
    Instance x p.first := by
  cases p with
  | one _ _ =>
    obtain ⟨ρ, hρ, -⟩ := h
    exact ⟨ρ, hρ⟩
  | cons _ _ _ =>
    obtain ⟨ρ, hρ, -⟩ := h
    exact ⟨ρ, hρ⟩

/-- Both arguments of a flow of a path that realizes `(x, y)` are no higher than `x` and `y`. -/
theorem heights_le_of_flowOf {p : Path Symbol} {u u' x y : Term Symbol} (hf : FlowOf p u u')
    (h : p.realizes x y) : height u ≤ height x ∧ height u' ≤ height y := by
  obtain ⟨ρ, hρ⟩ := (hf x y).mpr h
  rw [Term.subst_pair] at hρ
  obtain ⟨e₁, e₂⟩ := Term.pair.inj hρ
  exact ⟨e₁ ▸ height_le_subst ρ u, e₂ ▸ height_le_subst ρ u'⟩

/-- No path of three copies of the flow or more realizes a pair, when `a ≠ d`: renamed apart, two
copies compose to `(a, a) → (d, d)`, and `(d, d)` is no instance of `(x, a)`. -/
theorem not_realizes_clashing (had : a ≠ d) (js : List Unit) (x y : Term Symbol) :
    ¬ (pathOfWord (fun _ : Unit => clashingFlow a d) () (() :: () :: js)).realizes x y := by
  rintro ⟨ρ₁, -, ρ₂, h₁, h₂⟩
  obtain ⟨ρ₃, h₃⟩ := instance_first_of_realizes h₂
  have hf : (pathOf (clashingFlow a d) (js.map fun _ => clashingFlow a d)).first =
      (clashingFlow a d).1 := by
    cases js <;> rfl
  rw [hf] at h₃
  simp only [clashingFlow, Term.subst_pair, Term.subst_var, Term.subst_symbol,
    Term.pair.injEq] at h₁ h₃
  exact had (Term.symbol.inj (h₃.2.trans h₁.1))

/-- **The flow of every route that is defined has arguments of height at most `1`**, when
`a ≠ d`: the routes of one and two letters have the flows `(x, a) → (d, x)` and
`(a, a) → (d, d)`, up to renaming, and the longer ones have none. This is the hypothesis of
`OneSymbol.satisfiesHeight_of_route_heights` with `H = 1`, whose conclusion, `H_2`, fails
(`not_satisfiesHeight_clashing`): that step needs (H). -/
theorem clashing_route_heights (had : a ≠ d) :
    ∀ (j : Unit) (js : List Unit) (u u' : Term Symbol),
      FlowOf (pathOfWord (fun _ : Unit => clashingFlow a d) j js) u u' →
        height u ≤ 1 ∧ height u' ≤ 1
  | (), [], _, _, hf =>
    heights_le_of_flowOf hf (x := (clashingFlow a d).1) (y := (clashingFlow a d).2)
      ⟨Term.var, Term.subst_id _, Term.subst_id _⟩
  | (), [()], _, _, hf =>
    heights_le_of_flowOf hf (x := .pair (.symbol a) (.symbol a))
      (y := .pair (.symbol d) (.symbol d)) ⟨fun _ => .symbol a, rfl, fun _ => .symbol d, rfl, rfl⟩
  | (), () :: () :: js, u, u', hf =>
    absurd (realizes_of_flowOf hf) (not_realizes_clashing had js u u')

/-- **(H) cannot be dropped from `OneSymbol.satisfiesHeight_of_route_heights`**: for `a ≠ d`, the
programme satisfies its hypothesis with `H = 1`, the flow of every route that is defined having
arguments of height at most `1`, but not its conclusion, `H_d` for
`d = max hgt(P) (2^(H+1) - 2)`. -/
theorem clashing_route_heights_without_H {R : Symbol → Prop} (hR : R b) (had : a ≠ d) :
    (∀ j js, HasPosition (clashingProgramme b a d) R j →
      (∀ j' ∈ js, HasPosition (clashingProgramme b a d) R j') →
        IsRoute (fun _ : Unit => clashingFlow a d) j js →
          ∀ u u', FlowOf (pathOfWord (fun _ : Unit => clashingFlow a d) j js) u u' →
            height u ≤ 1 ∧ height u' ≤ 1) ∧
      ¬ SatisfiesHeight (clashingProgramme b a d) R
        (max (hgt (clashingProgramme b a d) R) (2 ^ (1 + 1) - 2)) :=
  ⟨fun j js _ _ _ u u' hf => clashing_route_heights had j js u u' hf,
    not_satisfiesHeight_clashing hR had _⟩

/-- Both arguments of a flow of a path that realizes `(x, y)` have no more nodes than `x` and
`y`. -/
theorem nodes_le_of_flowOf {p : Path Symbol} {u u' x y : Term Symbol} (hf : FlowOf p u u')
    (h : p.realizes x y) :
    ResourceOverlay.nodes u ≤ ResourceOverlay.nodes x ∧
      ResourceOverlay.nodes u' ≤ ResourceOverlay.nodes y := by
  obtain ⟨ρ, hρ⟩ := (hf x y).mpr h
  rw [Term.subst_pair] at hρ
  obtain ⟨e₁, e₂⟩ := Term.pair.inj hρ
  exact ⟨e₁ ▸ ResourceOverlay.nodes_le_subst ρ u, e₂ ▸ ResourceOverlay.nodes_le_subst ρ u'⟩

/-- **The flow of every route that is defined has arguments of at most `3` nodes**, when
`a ≠ d`, as `(x, a)`, `(d, x)`, `(a, a)` and `(d, d)` have. -/
theorem clashing_route_nodes (had : a ≠ d) :
    ∀ (j : Unit) (js : List Unit) (u u' : Term Symbol),
      FlowOf (pathOfWord (fun _ : Unit => clashingFlow a d) j js) u u' →
        ResourceOverlay.nodes u ≤ 3 ∧ ResourceOverlay.nodes u' ≤ 3
  | (), [], _, _, hf =>
    nodes_le_of_flowOf hf (x := (clashingFlow a d).1) (y := (clashingFlow a d).2)
      ⟨Term.var, Term.subst_id _, Term.subst_id _⟩
  | (), [()], _, _, hf =>
    nodes_le_of_flowOf hf (x := .pair (.symbol a) (.symbol a))
      (y := .pair (.symbol d) (.symbol d)) ⟨fun _ => .symbol a, rfl, fun _ => .symbol d, rfl, rfl⟩
  | (), () :: () :: js, u, u', hf =>
    absurd (realizes_of_flowOf hf) (not_realizes_clashing had js u u')

/-- The route of two letters realizes only `(a, a) → (d, d)`: renamed apart, the right argument
`(d, x)` of the first copy meets the left argument `(x', a)` of the second only at `x = a` and
`x' = d`. -/
theorem eq_of_realizes_two {u u' : Term Symbol}
    (h : (pathOfWord (fun _ : Unit => clashingFlow a d) () [()]).realizes u u') :
    u = .pair (.symbol a) (.symbol a) ∧ u' = .pair (.symbol d) (.symbol d) := by
  obtain ⟨ρ, h₁, τ, h₂, h₃⟩ := h
  simp only [clashingFlow, Term.subst_pair, Term.subst_var, Term.subst_symbol,
    Term.pair.injEq] at h₁ h₂ h₃
  obtain ⟨e₁, e₂⟩ := h₂
  rw [← h₁, ← h₃, e₁, ← e₂]
  exact ⟨rfl, rfl⟩

/-- **The flows of the routes are two, up to renaming**, when `a ≠ d`: `(x, a) → (d, x)` for the
route of one letter and `(a, a) → (d, d)` for the route of two; the longer words have none. -/
theorem clashing_route_variant (had : a ≠ d) :
    ∀ (j : Unit) (js : List Unit) (u u' : Term Symbol),
      FlowOf (pathOfWord (fun _ : Unit => clashingFlow a d) j js) u u' →
        Variant (.pair u u') (.pair (clashingFlow a d).1 (clashingFlow a d).2) ∨
          Variant (.pair u u')
            (.pair (.pair (.symbol a) (.symbol a)) (.pair (.symbol d) (.symbol d)))
  | (), [], u, u', hf => by
    obtain ⟨ρ, h₁, h₂⟩ := realizes_of_flowOf hf
    exact Or.inl ⟨⟨ρ, by rw [Term.subst_pair]; exact congrArg₂ Term.pair h₁ h₂⟩,
      (hf _ _).mpr ⟨Term.var, Term.subst_id _, Term.subst_id _⟩⟩
  | (), [()], u, u', hf => by
    obtain ⟨rfl, rfl⟩ := eq_of_realizes_two (realizes_of_flowOf hf)
    exact Or.inr ⟨Instance.refl _, Instance.refl _⟩
  | (), () :: () :: js, u, u', hf =>
    absurd (realizes_of_flowOf hf) (not_realizes_clashing had js u u')

/-- **(H) cannot be dropped from Proposition "Route flows"(1)** (RES-130, being placed in Paper IV
Section 7.9; `OneSymbol.uniformHeight_iff`): for `a ≠ d`, the flows of the closed routes are
finitely many up to renaming, two of them, but the programme has no uniform height, as `H_m`
fails for every `m`. -/
theorem clashing_uniformHeight_without_H {R : Symbol → Prop} (hR : R b) (had : a ≠ d) :
    (∃ M : List (Term Symbol), ∀ j js, HasPosition (clashingProgramme b a d) R j →
      (∀ j' ∈ js, HasPosition (clashingProgramme b a d) R j') →
        IsClosedRoute (fun _ : Unit => clashingFlow a d) j js → ∀ u u',
          FlowOf (pathOfWord (fun _ : Unit => clashingFlow a d) j js) u u' →
            ∃ G ∈ M, Variant (.pair u u') G) ∧
      ¬ UniformHeight (clashingProgramme b a d) R :=
  ⟨⟨[.pair (clashingFlow a d).1 (clashingFlow a d).2,
      .pair (.pair (.symbol a) (.symbol a)) (.pair (.symbol d) (.symbol d))],
    fun j js _ _ _ u u' hf => (clashing_route_variant had j js u u' hf).elim
      (fun h => ⟨_, List.mem_cons_self, h⟩)
      (fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)⟩,
    fun ⟨m, hm⟩ => not_satisfiesHeight_clashing hR had m hm⟩

/-- **The self-link of the one instance has no unifier**, for `a ≠ d`: it is the matching of the
closed route of one letter (`wordMatching () [] true`), whose flow does not close
(`cycle_solvable_iff`). -/
theorem not_solvable_selfLink {R : Symbol → Prop} (hR : R b) (had : a ≠ d) :
    ¬ (wordMatching () [] true).Solvable (clashingProgramme b a d) := fun h =>
  not_flowCloses_clashing had ((cycle_solvable_iff (A := R) hR
    (E := fun _ : Unit => clashingFlow a d) (j := ()) (js := []) ⟨trivial, partners_clashing⟩).mp h)

/-- **(H) cannot be dropped from Proposition "Route flows"(1), cycles** (RES-130, being placed in
Paper IV Section 7.9; `OneSymbol.cycle_height_le`): for `a ≠ d`, the flows of the closed routes
have arguments of at most `3` nodes, and the self-link of the one instance is a connected matching
that links every position on `R` of its instance; but it has no unifier, so for no `m` does it
have the ground unifier of the conclusion. -/
theorem clashing_cycle_without_H {R : Symbol → Prop} (hR : R b) (had : a ≠ d) :
    (∀ j js, HasPosition (clashingProgramme b a d) R j →
      (∀ j' ∈ js, HasPosition (clashingProgramme b a d) R j') →
        IsClosedRoute (fun _ : Unit => clashingFlow a d) j js →
          ∀ u u', FlowOf (pathOfWord (fun _ : Unit => clashingFlow a d) j js) u u' →
            ResourceOverlay.nodes u ≤ 3 ∧ ResourceOverlay.nodes u' ≤ 3) ∧
      ∃ Γ : TranscendentalSyntax.Interaction Unit, IsMatching (clashingProgramme b a d) R Γ ∧
        Connected Γ ∧
        (∀ o x, Γ.literal (clashingProgramme b a d) o = some x → R x.symbol →
          o ∈ Γ.endpoints) ∧
        ∀ m : Nat, ¬ ∃ σ : Nat → Term Symbol,
          Solves (Γ.equations (clashingProgramme b a d)) σ ∧ (∀ z y, Term.Absent y (σ z)) ∧
            ∀ o x, Γ.literal (clashingProgramme b a d) o = some x → R x.symbol →
              height ((x.arg.rename (slot o.inst)).subst σ) ≤ m - 1 := by
  obtain ⟨hmat, hcon⟩ := admissible_iff.mp (admissible_wordMatching (A := R) hR
    (E := fun _ : Unit => clashingFlow a d) (j := ()) (js := []) (closed := true) trivial
    fun _ => partners_clashing)
  refine ⟨fun j js _ _ _ u u' hf => clashing_route_nodes had j js u u' hf,
    wordMatching () [] true, hmat, hcon, fun o x hx _ => ?_,
    fun _ ⟨σ, hσ, _⟩ => not_solvable_selfLink hR had ⟨σ, hσ⟩⟩
  obtain ⟨i, hi, hlit⟩ := exists_of_literal_eq_some hx
  have hinst : o.inst = 0 := by
    cases h : o.inst with
    | zero => rfl
    | succ n => simp [wordMatching, h] at hi
  rcases literalAt_flowsOn_eq_some (b := b) (E := fun _ : Unit => clashingFlow a d) hlit with
    ⟨hk, -⟩ | ⟨hk, -⟩
  · rw [Occurrence.eq_mk hinst hk]
    simp [Interaction.endpoints, wordMatching, wordLinks, neg, pos]
  · rw [Occurrence.eq_mk hinst hk]
    simp [Interaction.endpoints, wordMatching, wordLinks, neg, pos]

end RouteHeights

/-! ## The decision heights of three programmes of one index -/

section DecisionHeights

/-- The flow `(x, x) → (x, x)`. -/
def diagonalFlow : Term Symbol × Term Symbol :=
  (.pair (.var 0) (.var 0), .pair (.var 0) (.var 0))

/-- The identity flow `(x, a) → (x, a)`. -/
def identityFlow (a : Symbol) : Term Symbol × Term Symbol :=
  (.pair (.var 0) (.symbol a), .pair (.var 0) (.symbol a))

/-- **The cover of the flow `(x, x) → (x, x)` has `30 · 16 = 480` entries**: `5` leaves over the
one symbol `b` and the `4` variables less than `2^2`, `30` terms of height at most `1`, `16`
lists of variables, and one index. -/
theorem length_stateList_diagonal (b : Symbol) : (stateList 1 [b] [()]).length = 480 := by
  rw [length_stateList]
  show stateListLength 1 1 1 = 480
  decide

/-- **The cover of the flow `(x, a) → (x, a)` has `56 · 16 = 896` entries**: `flowSymbols` is
`[b, a, a]`, as it keeps repeated occurrences, which gives `7` leaves and `56` terms of height at
most `1`. -/
theorem length_stateList_identity (b a : Symbol) :
    (stateList 1 [b, a, a] [()]).length = 896 := by
  rw [length_stateList]
  show stateListLength 1 3 1 = 896
  decide

variable [DecidableEq Symbol] {ι : Type*}

/-- Every index of the core's two-literal programme of the flows `E` has its negative position at
`0`, so `positionIndices` keeps every index of `idx`. -/
theorem positionIndices_flowsOn (b : Symbol) (E : ι → Term Symbol × Term Symbol) (idx : List ι) :
    positionIndices (programme (flowsOn b E)) b E (fun _ => 0) idx = idx :=
  List.filter_eq_self.mpr fun j _ => decide_eq_true (literalAt_flowsOn_zero b E j)

/-- The bound `h' + h' ν'` of the flow `(x, x) → (x, x)` at `idx = [j]` is `1 + 480`. -/
theorem wordHeightBound_diagonal (b : Symbol) :
    wordHeightBound (programme (flowsOn b fun _ : Unit => diagonalFlow)) b
      (fun _ => diagonalFlow) (fun _ => 0) [()] = 481 := by
  rw [wordHeightBound, positionIndices_flowsOn]
  show 1 + 1 * stateListLength 1 1 1 = 481
  decide

/-- **The decision height of the flow `(x, x) → (x, x)`** (the module overview of
`Width/ShiftGradedDecision.lean`): for `idx = [j]`, the flow has height `1` and no symbol, and
`decisionHeight = 2^483`. -/
theorem decisionHeight_diagonal (b : Symbol) :
    decisionHeight (programme (flowsOn b fun _ : Unit => diagonalFlow)) b
      (fun _ => diagonalFlow) (fun _ => 0) [()] = 2 ^ 483 := by
  rw [decisionHeight, wordHeightBound_diagonal]

/-- The bound `h' + h' ν'` of the identity flow `(x, a) → (x, a)` is `1 + 896`. -/
theorem wordHeightBound_identity (b a : Symbol) :
    wordHeightBound (programme (flowsOn b fun _ : Unit => identityFlow a)) b
      (fun _ => identityFlow a) (fun _ => 0) [()] = 897 := by
  rw [wordHeightBound, positionIndices_flowsOn]
  show 1 + 1 * stateListLength 1 3 1 = 897
  decide

/-- **The decision height of the identity flow `(x, a) → (x, a)`** (the module overview of
`Width/ShiftGradedDecision.lean`): `decisionHeight = 2^899`. -/
theorem decisionHeight_identity (b a : Symbol) :
    decisionHeight (programme (flowsOn b fun _ : Unit => identityFlow a)) b
      (fun _ => identityFlow a) (fun _ => 0) [()] = 2 ^ 899 := by
  rw [decisionHeight, wordHeightBound_identity]

/-- The bound `h' + h' ν'` of the negative test `(x, a) → (d, x)` is `1 + 896`, as its
`flowSymbols` is `[b, a, d]`. -/
theorem wordHeightBound_clashing (b a d : Symbol) :
    wordHeightBound (clashingProgramme b a d) b (fun _ => clashingFlow a d) (fun _ => 0) [()] =
      897 := by
  rw [wordHeightBound, clashingProgramme, positionIndices_flowsOn]
  show 1 + 1 * stateListLength 1 3 1 = 897
  decide

/-- **The decision height of the negative test `(x, a) → (d, x)`** is `2^899`, the height at
which `shiftGradedCheck` would look for ground values. -/
theorem decisionHeight_clashing (b a d : Symbol) :
    decisionHeight (clashingProgramme b a d) b (fun _ => clashingFlow a d) (fun _ => 0) [()] =
      2 ^ 899 := by
  rw [decisionHeight, wordHeightBound_clashing]

end DecisionHeights

end Matchings
end Contraction
