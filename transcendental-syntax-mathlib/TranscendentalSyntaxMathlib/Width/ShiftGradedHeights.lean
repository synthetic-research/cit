import Mathlib.Order.Lattice.Nat
import TranscendentalSyntaxMathlib.Width.ClosingValues
import TranscendentalSyntaxMathlib.Width.GradedRounds
import TranscendentalSyntaxMathlib.Width.GradedUnifiers
import TranscendentalSyntaxMathlib.Width.RouteHeights
import TranscendentalSyntaxMathlib.Width.ShiftGradedClauses

/-!
# `H_d` at the heights of the flows of the words

Theorem "Shift-graded clauses"(2) (RES-139) of Paper IV (Resources), Section 7.9 ("Two positions
per index"), and row 15 of Table 5 in Theorem "Decidable fragments" (RES-082): if a shift-graded
programme satisfies (H) on `R`, it satisfies `H_d` on `R` for `d := h + c ν`, and the least such
`d` is the largest height of an argument of the flow of a word; so it satisfies (H) exactly when
it satisfies `H_(h + c ν)`. The proof in the paper: "Proposition [Fixed height](1) leaves only
the paths, and the unification at a link relates only nodes of one depth, as each variable of an
argument has one depth; so its value is no higher than the higher of the two arguments". This
module follows it, for the one-symbol programmes of `Width/RouteFlows.lean`, which row 15 is
about:

* **The value at a link of one-depth arguments** (`height_link_le_of_oneDepth`): under a
  principal unifier of a path `q` followed by a path `r`, with fresh scopes, the value at the
  link is no higher than the higher of the right argument of a flow of `q` and the left argument
  of a flow of `r`, when each variable has one depth in each of them. Renamed apart, the two
  arguments are served by one depth map, so their equation has a common value within that height
  (`graded_ground_unifier`), which bounds the value at the link (`height_link_le_of_value`).
* **`H_d` from the flows of the routes** (`OneSymbol.satisfiesHeight_of_word_heights`): if a
  shift-graded one-symbol programme satisfies (H) on `R` and the arguments of the flows of its
  routes have height at most `d`, it satisfies `H_d`. Only the routes count
  (`OneSymbol.satisfiesHeight_iff_routeValues`). Under a principal unifier of the matching of a
  route, the ends take values no higher than the arguments of its flow, and each link a value no
  higher than the arguments of the flows of the routes before and after it
  (`path_values_le_of_links`), which are shift-graded (Lemma "Shift-graded products"(1),
  `shiftGraded_of_flowOf`); sending every variable to `b` makes these values ground.
* **The least `d`** (`OneSymbol.shiftGraded_satisfiesHeight_iff_words`, `wordHeights`,
  `OneSymbol.shiftGraded_isLeast_wordHeights`): under (H), `H_d` holds exactly when the arguments
  of the flows of the words have height at most `d` (one way is
  `OneSymbol.route_flows_height_le`), so the least such `d` is the largest of their heights, or
  `0` when no index has a position on `R`.
* **(H) exactly when `H_(h + c ν)`** (`OneSymbol.shiftGraded_satisfiesHeight_bound`,
  `OneSymbol.shiftGraded_satisfiesH_iff_bound`), with `h`, `c` and `ν` as `hgt`, `shiftBound` and
  `stateCount` (`shiftGradedBound`, `Width/ShiftGradedClauses.lean`), by the bound of part (1),
  `OneSymbol.shiftGraded_word_heights`. The decision of (H) checks `H_d` at a computable bound on
  the same heights (`Width/ShiftGradedDecision.lean`).

(H) cannot be dropped: the programme of the one clause `[b⁻((x, a)), b⁺((d, x))]` has routes whose
flows have arguments of height at most `1`, and `H_d` fails for every `d`
(`Width/DecisionExamples.lean`). The proof uses (H) only for the solvability of the matchings of
the routes.

Uses, from the core: `ResourceInteraction.programme`, `Edge`, `leftArg`, `rightArg`,
`leftArg_eq`, `rightArg_eq`, `readPath`, `read_equations`, `read_solves_iff`;
`ResourceClosure.principal_exists`; `ResourcePath.Path`, `freshScopes`, `first`, `depthOK`;
`FiniteUnification.Solves`, `Principal`; `GroundBasis.Instance`; `ProtectedFork.height`; `slot`,
`unslot`, `unslot_slot`; `Term.subst_comp`, `Term.subst_pair`, `Term.subst_rename`. From
Mathlib: `le_csSup`, `csSup_le'`. From this package: `Width/PathValues.lean` (`closes_link`,
`height_link_le_of_value`), `Width/GradedUnifiers.lean` (`graded_ground_unifier`),
`Width/GradedRounds.lean` (`depthOK_rename`), `Width/Rounds.lean` (`height_rename`),
`Width/ShiftGradedFlows.lean` (`OneDepth`, `OneDepth.depthOK`,
`IsShiftGraded.shiftGraded_shiftOf`, `shiftOf`), `Width/ShiftGradedPaths.lean`
(`shiftGraded_of_flowOf`), `Width/RecordLows.lean` (`allRules_pathOfWord`),
`Width/OrderValues.lean` (`path_values_le_of_links`, `route_of_read`),
`Width/WordMatchings.lean` (`wordMatching`, `admissible_wordMatching`, `order_wordMatching`,
`edge_wordMatching_iff`, `wordMatching_getElem?`, `flowsOn`, `flowPairs_flowsOn`),
`Width/RouteFlows.lean` (`OneSymbol`, `HasPosition`, `hasPosition_wordMatching`,
`OneSymbol.isMatching_fromTwo`, `OneSymbol.equations_fromTwo`), `Width/ClosingValues.lean`
(`OneSymbol.satisfiesHeight_iff_routeValues`), `Width/GroundRoutes.lean` (`GroundWithin`,
`ValueStep`, `valuePairs_of_values`), `Width/RouteHeights.lean`
(`OneSymbol.route_flows_height_le`), `Width/ShiftGradedClauses.lean` (`ShiftGradedOn`,
`shiftGradedBound`, `OneSymbol.shiftGraded_word_heights`), `Width/ProgrammeWords.lean`
(`IsRoute`, `pathOfWord`, `isRoute_of_realizes`), `Width/SharedValues.lean` (`FlowOf`,
`realizes_of_flowOf`), `Unification/UnifierHeight.lean` (`height_subst_symbol`,
`absent_subst_symbol`) and `Width/Matchings.lean` (`SatisfiesH`, `SatisfiesHeight`,
`SatisfiesHeight.satisfiesH`, `admissible_iff`).
-/

universe u v

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ProtectedFork FiniteUnification GroundBasis

variable {Symbol : Type u}

/-- **The value at a link of one-depth arguments** (Paper IV Section 7.9, proof of Theorem
"Shift-graded clauses"(2), RES-139): under a principal unifier of the equations of a path `q`
followed by a path `r`, with fresh scopes, the first term of `r` takes a value no higher than the
higher of the right argument `b` of a flow `[a, b]` of `q` and the left argument `c` of a flow
`[c, e]` of `r`, when all the places of each variable have one depth in `b`, and likewise in `c`.
As placed, "the unification at a link relates only nodes of one depth, as each variable of an
argument has one depth; so its value is no higher than the higher of the two arguments". -/
theorem height_link_le_of_oneDepth (s : Symbol) {q r : Path Symbol}
    (hs : (appendPath q r).freshScopes) {θ : Nat → Term Symbol}
    (hθ : Principal (appendPath q r).equations θ) {a b c e : Term Symbol} (hq : FlowOf q a b)
    (hr : FlowOf r c e) (hb : OneDepth b) (hc : OneDepth c) :
    height (r.first.subst θ) ≤ max (height b) (height c) := by
  obtain ⟨τ, hτ⟩ := closes_link hθ.1 hq hr
  obtain ⟨δ₁, hδ₁⟩ := hb.depthOK
  obtain ⟨δ₂, hδ₂⟩ := hc.depthOK
  let δ : Nat → Nat := fun z => match unslot z with
    | some (n, y) => if n = 0 then δ₁ y else δ₂ y
    | none => 0
  have hb' : depthOK δ 0 (b.rename (slot 0)) := by
    rw [Matchings.depthOK_rename]
    have hδ : (fun y => δ (slot 0 y)) = δ₁ := funext fun y => by simp [δ, unslot_slot]
    rw [hδ]
    exact hδ₁
  have hc' : depthOK δ 0 (c.rename (slot 1)) := by
    rw [Matchings.depthOK_rename]
    have hδ : (fun y => δ (slot 1 y)) = δ₂ := funext fun y => by simp [δ, unslot_slot]
    rw [hδ]
    exact hδ₂
  have hts : ∀ t ∈ [b.rename (slot 0), c.rename (slot 1)],
      depthOK δ 0 t ∧ height t ≤ max (height b) (height c) := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨hb', by rw [Matchings.height_rename]; exact Nat.le_max_left _ _⟩
    · exact ⟨hc', by rw [Matchings.height_rename]; exact Nat.le_max_right _ _⟩
  obtain ⟨σ, hσ, -, hσh⟩ := graded_ground_unifier s (max (height b) (height c)) δ _ hts
    [(b.rename (slot 0), c.rename (slot 1))] (by simp)
    (ρ := τ) fun e he => by
      rw [List.mem_singleton.mp he]
      exact hτ
  have he : (b.rename (slot 0)).subst σ = (c.rename (slot 1)).subst σ :=
    hσ _ (List.mem_singleton_self _)
  have hv : Instance (.pair ((b.rename (slot 0)).subst σ) ((b.rename (slot 0)).subst σ))
      (.pair (b.rename (slot 0)) (c.rename (slot 1))) :=
    ⟨σ, by rw [Term.subst_pair, ← he]⟩
  exact (height_link_le_of_value hs hθ hq hr hv).trans (hσh _ List.mem_cons_self)

end GradedFlows

namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction FiniteUnification GroundBasis
  ProtectedFork GradedFlows

variable {ι : Type v} {Symbol : Type u}

section OneSymbol

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- The flow of a word of indices with positions on `R`, in a shift-graded programme, is
shift-graded (Lemma "Shift-graded products"(1), RES-138): all the places of each variable have
one depth in each of its two arguments. -/
theorem oneDepth_of_flowOf (hsg : ShiftGradedOn P R E) {j : ι} {js : List ι}
    (hj : HasPosition P R j) (hjs : ∀ j' ∈ js, HasPosition P R j') {u u' : Term Symbol}
    (hf : FlowOf (pathOfWord E j js) u u') : OneDepth u ∧ OneDepth u' := by
  have h := shiftGraded_of_flowOf shiftOf (pathOfWord E j js)
    (allRules_pathOfWord E j js fun i hi =>
      (hsg i ((List.mem_cons.mp hi).elim (fun e => e ▸ hj) (hjs i))).shiftGraded_shiftOf) hf
  exact ⟨h.1, h.2.1⟩

/-- **Theorem "Shift-graded clauses"(2): `H_d` from the heights of the flows of the routes**
(RES-139, Paper IV Section 7.9). A shift-graded one-symbol programme that satisfies (H) on `R`,
and whose routes of indices with a position on `R` have flows with arguments of height at most
`d`, satisfies `H_d` on `R`. -/
theorem OneSymbol.satisfiesHeight_of_word_heights (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E) (hH : SatisfiesH P R) {d : Nat}
    (hd : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
      ∀ u u', FlowOf (pathOfWord E j js) u u' → height u ≤ d ∧ height u' ≤ d) :
    SatisfiesHeight P R d := by
  rw [hP.satisfiesHeight_iff_routeValues]
  intro j js hj hjs hr
  have ha := admissible_wordMatching (A := R) (closed := false) hP.mem hr
    (fun h => absurd h Bool.false_ne_true)
  have hm := (admissible_iff.1 ha).1
  have hpos := hasPosition_wordMatching (closed := false) hj hjs
  have hx := order_wordMatching j js false
  have hnc : ¬ Edge (wordMatching j js false) (id js.length) (id 0) := fun he => by
    simpa using edge_wordMatching_iff.mp he
  obtain ⟨σ₀, hσ₀⟩ := hH _ (hP.isMatching_fromTwo hpos hm)
  rw [hP.equations_fromTwo hpos hm] at hσ₀
  obtain ⟨θ, hθ⟩ := ResourceClosure.principal_exists ⟨σ₀, hσ₀⟩
  have hparts : ∀ s e, s + e ≤ js.length → ∀ c c', FlowOf
      (readPath (leftArg (flowsOn b E) (wordMatching j js false))
        (rightArg (flowsOn b E) (wordMatching j js false)) id s e) c c' →
      OneDepth c ∧ OneDepth c' ∧ height c ≤ d ∧ height c' ≤ d := by
    intro s e hse c c' hf
    obtain ⟨j', js', hj', hjs', hr', hf'⟩ := route_of_read hpos ha hx hse hf
    rw [flowPairs_flowsOn] at hr' hf'
    exact ⟨(oneDepth_of_flowOf hsg hj' hjs' hf').1, (oneDepth_of_flowOf hsg hj' hjs' hf').2,
      hd j' js' hj' hjs' hr' c c' hf'⟩
  have hv := path_values_le_of_links hx ha hnc hθ
    (fun b' c' => OneDepth b' ∧ OneDepth c' ∧ height b' ≤ d ∧ height c' ≤ d)
    (fun _ _ _ _ _ _ _ hs hp hab hce hB =>
      (height_link_le_of_oneDepth b hs hp hab hce hB.1 hB.2.1).trans
        (Nat.max_le.mpr ⟨hB.2.2.1, hB.2.2.2⟩))
    (fun u u' hf => (hparts 0 js.length (by omega) u u' hf).2.2)
    (fun k hk _ _ _ _ hab hce =>
      have h₁ := hparts 0 k (by omega) _ _ hab
      have h₂ := hparts (k + 1) (js.length - k - 1) (by omega) _ _ hce
      ⟨h₁.2.1, h₂.1, h₁.2.2.2, h₂.2.2.1⟩)
  have hs := (read_solves_iff hx ha hnc θ).mp hθ.1
  let κ : Nat → Term Symbol := fun _ => .symbol b
  have hsteps : ∀ k i, (j :: js)[k]? = some i → ValueStep E (GroundWithin d) i
      (((leftArg (flowsOn b E) (wordMatching j js false) k).subst θ).subst κ)
      (((rightArg (flowsOn b E) (wordMatching j js false) k).subst θ).subst κ) := by
    intro k i hk
    have hi : (wordMatching j js false).instances[k]? = some i := by
      rw [wordMatching_getElem?, hk]
    have hkl : k ≤ js.length := by
      have h := (List.getElem?_eq_some_iff.mp hk).1
      rw [List.length_cons] at h
      omega
    obtain ⟨h₁, h₂⟩ := hv k hkl
    refine ⟨⟨fun y => Unifiers.absent_subst_symbol b y _, ?_⟩,
      ⟨fun y => Unifiers.absent_subst_symbol b y _, ?_⟩, fun y => (θ (slot k y)).subst κ, ?_, ?_⟩
    · rw [Unifiers.height_subst_symbol]
      exact h₁
    · rw [Unifiers.height_subst_symbol]
      exact h₂
    · rw [leftArg_eq hi, Term.subst_rename, Term.subst_comp]
      rfl
    · rw [rightArg_eq hi, Term.subst_rename, Term.subst_comp]
      rfl
  have hlinks : ∀ k < js.length,
      ((rightArg (flowsOn b E) (wordMatching j js false) k).subst θ).subst κ =
        ((leftArg (flowsOn b E) (wordMatching j js false) (k + 1)).subst θ).subst κ :=
    fun k hk => congrArg (fun t => t.subst κ)
      (hs _ ((read_equations _ _ id 0 js.length _).mpr ⟨k, by omega, by omega, rfl⟩))
  exact ⟨_, _, valuePairs_of_values E (GroundWithin d) j js _ _ hsteps hlinks⟩

/-- **Theorem "Shift-graded clauses"(2), the least `d`** (RES-139, Paper IV Section 7.9): a
shift-graded one-symbol programme that satisfies (H) on `R` satisfies `H_d` on `R` exactly when
both arguments of the flow of every word of indices with a position on `R` have height at most
`d`. -/
theorem OneSymbol.shiftGraded_satisfiesHeight_iff_words (hP : OneSymbol P R b E negAt posAt)
    (hsg : ShiftGradedOn P R E) (hH : SatisfiesH P R) {d : Nat} :
    SatisfiesHeight P R d ↔
      ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
        ∀ u u', FlowOf (pathOfWord E j js) u u' → height u ≤ d ∧ height u' ≤ d :=
  ⟨fun hd j js hj hjs u u' hf => hP.route_flows_height_le hd hj hjs
      (isRoute_of_realizes E j js u u' (realizes_of_flowOf hf)) hf,
    fun h => hP.satisfiesHeight_of_word_heights hsg hH fun j js hj hjs _ => h j js hj hjs⟩

/-- The heights of the arguments of the flows of the words of indices with a position on `R`. -/
def wordHeights (P : ι → Clause Symbol) (R : Symbol → Prop) (E : ι → Term Symbol × Term Symbol) :
    Set Nat :=
  {n | ∃ j js u u', HasPosition P R j ∧ (∀ j' ∈ js, HasPosition P R j') ∧
    FlowOf (pathOfWord E j js) u u' ∧ (n = height u ∨ n = height u')}

/-- **Theorem "Shift-graded clauses"(2): the least `d` is the largest height of an argument of
the flow of a word** (RES-139, Paper IV Section 7.9). In a shift-graded one-symbol programme with
finitely many indices that satisfies (H) on `R`, the heights of the arguments of the flows of the
words are bounded (by `h + c ν`), and the least `d` with `H_d` on `R` is the largest of them, or
`0` if there is none. -/
theorem OneSymbol.shiftGraded_isLeast_wordHeights [Fintype ι]
    (hP : OneSymbol P R b E negAt posAt) (hsg : ShiftGradedOn P R E) (hH : SatisfiesH P R) :
    IsLeast {d | SatisfiesHeight P R d} (sSup (wordHeights P R E)) := by
  have hle : ∀ {d : Nat}, (∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      ∀ u u', FlowOf (pathOfWord E j js) u u' → height u ≤ d ∧ height u' ≤ d) →
      d ∈ upperBounds (wordHeights P R E) := by
    rintro d h n ⟨j, js, u, u', hj, hjs, hf, rfl | rfl⟩
    · exact (h j js hj hjs u u' hf).1
    · exact (h j js hj hjs u u' hf).2
  have hbdd : BddAbove (wordHeights P R E) :=
    ⟨shiftGradedBound P R E, hle (hP.shiftGraded_word_heights hsg hH)⟩
  refine ⟨(hP.shiftGraded_satisfiesHeight_iff_words hsg hH).2 fun j js hj hjs u u' hf =>
      ⟨le_csSup hbdd ⟨j, js, u, u', hj, hjs, hf, Or.inl rfl⟩,
        le_csSup hbdd ⟨j, js, u, u', hj, hjs, hf, Or.inr rfl⟩⟩, fun d hd => ?_⟩
  exact csSup_le' (hle ((hP.shiftGraded_satisfiesHeight_iff_words hsg hH).1 hd))

/-- **Theorem "Shift-graded clauses"(2), `H_(h + c ν)`** (RES-139, Paper IV Section 7.9): a
shift-graded one-symbol programme with finitely many indices that satisfies (H) on `R` satisfies
`H_d` on `R` for `d = h + c ν`, with `h`, `c` and `ν` as `hgt`, `shiftBound` and `stateCount`. -/
theorem OneSymbol.shiftGraded_satisfiesHeight_bound [Fintype ι]
    (hP : OneSymbol P R b E negAt posAt) (hsg : ShiftGradedOn P R E) (hH : SatisfiesH P R) :
    SatisfiesHeight P R (shiftGradedBound P R E) :=
  hP.satisfiesHeight_of_word_heights hsg hH fun j js hj hjs _ =>
    hP.shiftGraded_word_heights hsg hH j js hj hjs

/-- **Theorem "Shift-graded clauses"(2) and row 15 of Theorem "Decidable fragments"** (RES-139,
RES-082, Paper IV Section 7.9 and Table 5): a shift-graded one-symbol programme with finitely
many indices satisfies (H) on `R` exactly when it satisfies `H_(h + c ν)` on `R`. -/
theorem OneSymbol.shiftGraded_satisfiesH_iff_bound [Fintype ι]
    (hP : OneSymbol P R b E negAt posAt) (hsg : ShiftGradedOn P R E) :
    SatisfiesH P R ↔ SatisfiesHeight P R (shiftGradedBound P R E) :=
  ⟨hP.shiftGraded_satisfiesHeight_bound hsg, SatisfiesHeight.satisfiesH⟩

end OneSymbol

end Matchings
end Contraction
