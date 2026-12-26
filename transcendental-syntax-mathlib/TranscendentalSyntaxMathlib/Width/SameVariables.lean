import TranscendentalSyntaxMathlib.Width.TransferFolding

/-!
# Row 9: same variables

Row 9 ("same variables") of Table 5 of Theorem 7.12, "Decidable fragments" (RES-082), of Paper IV
(Resources), Section 7.7: within each index, the arguments on `R` have the same set of variables.
Then (H) holds exactly when `H_d` does for the computed `d = transferBoundOf P R idx`, and both
whether `P` lies in the row and, when it does, whether it satisfies (H) are decided from the
clauses (the proof of row 9 in Appendix A.6, "Rows 9 and 12: transfers").

* **The row** (`SameVariables`): every position on `R` is full (`SameVariables.fullPosition`), so
  every turn of a route is composed.
* **Every instance is reached** (`SameVariables.reached`): under (H), from an end of a link of a
  connected matching, a route reaches every instance, at a position on `R`. A set of instances
  closed under links contains them all (the core's `Interaction.mem_of_closed`): from an instance
  with an occurrence reached, one is entered (`ReachedTransfer.exists_down`); a route turns from it
  to the end of a link, or that end is the start or was entered along the link
  (`ReachedTransfer.eq_or_linked_of_down`), and so is left, or its partner already is; either way
  the other end of the link is reached.
* **(H) and `H_d`** (`sameVariables_satisfiesH_iff`): under (H), folding along the routes gives
  `H_d` for `d = transferBoundOf P R idx` (`satisfiesHeight_of_reached`); `H_d` gives (H).
* **The decisions**: `sameVariablesB`, with `sameVariablesB_iff`, decides whether `P` lies in the
  row, and `sameVariables_summaryCheck_iff` (H) in the row, by the check of `H_d` of Proposition
  7.5(2) at that `d`; `sameVariablesDecision`, with `sameVariablesDecision_eq_none_iff` and
  `sameVariablesDecision_eq_some_iff`, and `sameVariablesDecisionOn` on a list of every index, with
  `sameVariablesDecisionOn_eq_none_iff` and `sameVariablesDecisionOn_eq_some_iff`, return `none`
  outside row 9 and otherwise whether `P` satisfies (H).

The paper's route is a shortest one, through links and turns; here a route is a derivation of
`ReachedTransfer`, and every instance is reached by closure under links. The bound is not the
paper's `d_9(P)`: folding, the identification of the instances of one class (not the paper's
Folding of Section 7.4), takes the place of the part *Compression* of the proof
(`Width/TransferFolding.lean`), and `d = transferBoundOf P R idx` is the largest height of an
argument on `R` plus the number of pairs of the folded equations.

Uses, from the core: `Interaction` with `Linked`, `argument`; `Interaction.mem_of_closed`,
`Interaction.Linked.eq_of_linked`, `Term.vars`. From this package: `Width/TransferFolding.lean`
(`FullPosition`, `ReachedTransfer.exists_turn`, `ReachedTransfer.exists_down`,
`ReachedTransfer.eq_or_linked_of_down`, `transferBoundOf`, `satisfiesHeight_of_reached`),
`Width/TransferRuns.lean` (`ReachedTransfer`, `ReachedTransfer.positionOn`),
`Width/AddressAutomaton.lean` (`argument_of_literalAt`), `Width/TreeSummaries.lean`
(`summaryCheck`, `summaryCheck_iff`), `Width/StepCycleDecision.lean` (`positionList`,
`mem_positionList`), `Width/WalkMatchings.lean` (`IsMatching.partners_of_linked`),
`Width/Matchings.lean` (`IsMatching`, `Connected`, `SatisfiesH`, `SatisfiesHeight`,
`SatisfiesHeight.satisfiesH`), `Width/RouteFlows.lean` (`argAt`, `PositionOn`,
`IsMatching.positionOn`, `exists_of_literal_eq_some`) and `Width/ShiftGradedHypothesis.lean`
(`IndexList`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification
open AddressAutomaton

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## The row -/

section Row

variable (P : ι → Clause Symbol) (R : Symbol → Prop)

/-- **Row 9 of Table 5, same variables** (Theorem 7.12, RES-082): within each index, the arguments
on `R` have the same set of variables. -/
def SameVariables : Prop :=
  ∀ (j : ι) (p q : Nat), PositionOn P R j p → PositionOn P R j q →
    ∀ y, y ∈ (argAt P j p).vars ↔ y ∈ (argAt P j q).vars

variable {P R}

/-- **In row 9, every position on `R` is full**: its argument holds every variable of the
arguments on `R` of its index. -/
theorem SameVariables.fullPosition (h : SameVariables P R) {j : ι} {p : Nat}
    (hp : PositionOn P R j p) : FullPosition P R j p :=
  ⟨hp, fun q hq y hy => (h j p q hp hq y).mpr hy⟩

end Row

/-! ## Every instance is reached -/

section Routes

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}

/-- **Row 9: every instance is reached** (the proof of row 9 in Appendix A.6): in row 9, under
(H), from the first end `l.1` of a link `l` of a connected matching, a route reaches every instance
with a position on `R`, at a full position. The instances with an occurrence reached are closed
under links: from such an instance a route enters an occurrence, and turns from it to the end of a
link, or that end is the start, or it was entered along the link, whose other end is then left;
so the route crosses the link, or has crossed it the other way. -/
theorem SameVariables.reached (hS : SameVariables P R) (hH : SatisfiesH P R)
    (hΓ : IsMatching P R Γ) (hc : Connected Γ) {l : Link} (hl : l ∈ Γ.links) :
    ∀ n j, Γ.instances[n]? = some j → (∀ p, ¬ PositionOn P R j p) ∨
      ∃ p d F, FullPosition P R j p ∧ ReachedTransfer P R Γ l.1 d ⟨n, p⟩ F := by
  obtain ⟨⟨j₀, hj₀, hp₀⟩, -⟩ := hΓ.positionOn hl
  have h₀ : ∃ j, Γ.instances[l.1.inst]? = some j ∧ PositionOn P R j l.1.pos := ⟨j₀, hj₀, hp₀⟩
  obtain ⟨θ, hθ⟩ := hH Γ hΓ
  obtain ⟨a₀, ha₀, -⟩ := id hp₀
  have hv₀ : (Γ.argument P l.1).map (·.subst θ) =
      some ((a₀.arg.rename (slot l.1.inst)).subst θ) := by
    rw [argument_of_literalAt hj₀ ha₀]
    rfl
  -- Along a link, from an instance with an occurrence reached to the instance at the other end.
  have hstep : ∀ o o', Γ.Linked o o' → (∃ p d F, ReachedTransfer P R Γ l.1 d ⟨o.inst, p⟩ F) →
      ∃ p d F, ReachedTransfer P R Γ l.1 d ⟨o'.inst, p⟩ F := by
    rintro o o' hoo' ⟨p, d, F, h⟩
    obtain ⟨p₁, F₁, h₁⟩ := h.exists_down
    obtain ⟨a, _, ha, -, hR, -⟩ := hΓ.partners_of_linked hoo'
    obtain ⟨j, hj, hja⟩ := exists_of_literal_eq_some ha
    have hq : PositionOn P R j o.pos := ⟨a, hja, hR⟩
    -- The occurrence `o` is left, or entered along its link.
    have hout : (∃ G, ReachedTransfer P R Γ l.1 .up o G) ∨
        ∃ o'' G, Γ.Linked o'' o ∧ ReachedTransfer P R Γ l.1 .up o'' G := by
      by_cases hqp : o.pos = p₁
      · have h₁' : ReachedTransfer P R Γ l.1 .down o F₁ := by
          subst hqp
          exact h₁
        rcases h₁'.eq_or_linked_of_down with h' | h'
        · exact Or.inl ⟨Transfer.read [], by rw [h']; exact .start .up⟩
        · exact Or.inr h'
      · obtain ⟨j', hj', hp₁⟩ := h₁.positionOn hΓ h₀
        obtain rfl : j' = j := Option.some.inj (hj'.symm.trans hj)
        exact Or.inl (h₁.exists_turn hΓ h₀ hθ hv₀ hj hq hqp fun y hy =>
          (hS _ p₁ o.pos hp₁ hq y).mpr hy)
    rcases hout with ⟨G, hG⟩ | ⟨o'', G, hl'', hG⟩
    · exact ⟨o'.pos, .down, G, .link hG hoo'⟩
    · have e : o'' = o' := Interaction.Linked.eq_of_linked hΓ.disjoint hl''.symm hoo'
      rw [e] at hG
      exact ⟨o'.pos, .up, G, hG⟩
  have hclosed : ∀ m < Γ.instances.length, ∃ p d F, ReachedTransfer P R Γ l.1 d ⟨m, p⟩ F :=
    fun m hm => Interaction.mem_of_closed hc.2
      (S := fun n => ∃ p d F, ReachedTransfer P R Γ l.1 d ⟨n, p⟩ F)
      (fun l' hl' => ⟨hstep l'.1 l'.2 (Or.inl hl'), hstep l'.2 l'.1 (Or.inr hl')⟩)
      (List.getElem?_eq_some_iff.mp hj₀).1 ⟨l.1.pos, .down, _, .start .down⟩ hm
  intro n j hj
  right
  obtain ⟨p, d, F, h⟩ := hclosed n (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨j', hj', hp⟩ := h.positionOn hΓ h₀
  obtain rfl : j' = j := Option.some.inj (hj'.symm.trans hj)
  exact ⟨p, d, F, hS.fullPosition hp, h⟩

end Routes

/-! ## (H) and `H_d` -/

section Bound

variable [DecidableEq ι] [DecidableEq Symbol] {P : ι → Clause Symbol} {R : Symbol → Prop}
  [DecidablePred R] {idx : List ι}

/-- **Row 9 of Theorem 7.12 in a computed bound** (RES-082; the proof of row 9 in Appendix A.6):
a finite programme in row 9, with its indices listed in `idx`, satisfies (H) on `R` exactly when
it satisfies `H_d` for `d = transferBoundOf P R idx`, the largest height of an argument on `R`
plus the number of pairs of the folded equations. This `d` is computed from the clauses; it is not
the paper's `d_9(P)`. The symbol `z` plays the paper's `nil`. -/
theorem sameVariables_satisfiesH_iff (hidx : ∀ j, j ∈ idx) (z : Symbol)
    (h : SameVariables P R) : SatisfiesH P R ↔ SatisfiesHeight P R (transferBoundOf P R idx) := by
  refine ⟨fun hH => satisfiesHeight_of_reached hH hidx z fun Γ hΓ hc hl => ?_,
    SatisfiesHeight.satisfiesH⟩
  obtain ⟨l, hl'⟩ := List.exists_mem_of_ne_nil _ hl
  obtain ⟨⟨j₀, hj₀, hp₀⟩, -⟩ := hΓ.positionOn hl'
  exact ⟨l.1, j₀, hj₀, hp₀, h.reached hH hΓ hc hl'⟩

end Bound

/-! ## The decisions -/

section Clauses

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (idx : List ι)

/-- **Whether `P` lies in row 9**, read from the clauses of the indices in `idx`: for each index
and any two positions on `R` of it, every variable of the argument at the second is a variable of
the argument at the first. -/
def sameVariablesB : Bool :=
  idx.all fun j => (positionList P R j).all fun p => (positionList P R j).all fun q =>
    (argAt P j q).vars.all fun y => decide (y ∈ (argAt P j p).vars)

variable {P R idx}

/-- **The check of row 9 is correct**: when `idx` lists every index, `sameVariablesB` passes
exactly when `P` lies in row 9. -/
theorem sameVariablesB_iff (hidx : ∀ j, j ∈ idx) :
    sameVariablesB P R idx = true ↔ SameVariables P R := by
  simp only [sameVariablesB, List.all_eq_true, decide_eq_true_eq, mem_positionList]
  constructor
  · intro h j p q hp hq y
    exact ⟨fun hy => h j (hidx j) q hq p hp y hy, fun hy => h j (hidx j) p hp q hq y hy⟩
  · intro h j _ p hp q hq y hy
    exact (h j p q hp hq y).mpr hy

/-- **Whether `P` lies in row 9 is decidable**, for a programme with finitely many indices,
listed in `idx`: by `sameVariablesB`, through `decidable_of_iff`. -/
def decideSameVariables (hidx : ∀ j, j ∈ idx) : Decidable (SameVariables P R) :=
  decidable_of_iff _ (sameVariablesB_iff hidx)

end Clauses

section Decision

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (z : Symbol)

variable {P R} in
/-- **(H) in row 9 is a check of `H_d`** (Theorem 7.12, RES-082): for a programme of row 9 with
its indices listed in `idx`, the check of Proposition 7.5(2) at `d = transferBoundOf P R idx`
passes exactly when `P` satisfies (H) on `R`. The symbol `z` plays the paper's `nil`. -/
theorem sameVariables_summaryCheck_iff {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (h : SameVariables P R) :
    summaryCheck P R z idx (transferBoundOf P R idx) = true ↔ SatisfiesH P R :=
  (summaryCheck_iff P R z hidx _).trans (sameVariables_satisfiesH_iff hidx z h).symm

variable {P R} in
/-- **(H) is decidable in row 9**, for a programme with finitely many indices, listed in `idx`: by
the check of `H_d` for `d = transferBoundOf P R idx`. -/
def decideSatisfiesHOfSameVariables {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (h : SameVariables P R) : Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (sameVariables_summaryCheck_iff z hidx h)

/-- **The decision of (H) in row 9**: `none` when `P` does not lie in row 9, and otherwise the
check of `H_d` for the computed `d = transferBoundOf P R idx`. The symbol `z` plays the paper's
`nil`. The answers mean this only when `idx` lists every index; `sameVariablesDecisionOn` takes
the list with the proof that it lists every index. -/
def sameVariablesDecision (idx : List ι) : Option Bool :=
  if sameVariablesB P R idx then some (summaryCheck P R z idx (transferBoundOf P R idx))
  else none

variable {P R}

/-- **`sameVariablesDecision` says when it does not apply**: it returns `none` exactly when `P`
does not lie in row 9. -/
theorem sameVariablesDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    sameVariablesDecision P R z idx = none ↔ ¬ SameVariables P R := by
  unfold sameVariablesDecision
  split
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun h' => absurd ((sameVariablesB_iff hidx).mp h) h'⟩
  · rename_i h
    exact ⟨fun _ hr => h ((sameVariablesB_iff hidx).mpr hr), fun _ => rfl⟩

/-- **`sameVariablesDecision` decides (H) in row 9**: when `idx` lists every index, it returns
`some v` exactly when `P` lies in row 9 and `v` says whether `P` satisfies (H) on `R`. -/
theorem sameVariablesDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    sameVariablesDecision P R z idx = some v ↔
      SameVariables P R ∧ (v = true ↔ SatisfiesH P R) := by
  unfold sameVariablesDecision
  split
  · rename_i h
    have hr := (sameVariablesB_iff hidx).mp h
    rw [Option.some.injEq, ← sameVariables_summaryCheck_iff z hidx hr]
    exact ⟨fun hv => ⟨hr, by rw [hv]⟩, fun ⟨_, hv⟩ => Bool.eq_iff_iff.mpr hv.symm⟩
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun ⟨hr, _⟩ => absurd ((sameVariablesB_iff hidx).mpr hr) h⟩

variable (P R)

/-- **The decision of (H) in row 9 on a list of every index**: `sameVariablesDecision` on the list
of `idx`, whose answers need no further hypothesis (`sameVariablesDecisionOn_eq_none_iff`,
`sameVariablesDecisionOn_eq_some_iff`). -/
def sameVariablesDecisionOn (idx : IndexList ι) : Option Bool :=
  sameVariablesDecision P R z idx.list

variable {P R}

/-- **`sameVariablesDecisionOn` says when it does not apply**: it returns `none` exactly when `P`
does not lie in row 9. -/
theorem sameVariablesDecisionOn_eq_none_iff (idx : IndexList ι) :
    sameVariablesDecisionOn P R z idx = none ↔ ¬ SameVariables P R :=
  sameVariablesDecision_eq_none_iff z idx.mem_list

/-- **`sameVariablesDecisionOn` decides (H) in row 9** (Theorem 7.12, RES-082, row 9 of its
Table 5): it returns `some v` exactly when `P` lies in row 9 and `v` says whether `P` satisfies
(H) on `R`. -/
theorem sameVariablesDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    sameVariablesDecisionOn P R z idx = some v ↔
      SameVariables P R ∧ (v = true ↔ SatisfiesH P R) :=
  sameVariablesDecision_eq_some_iff z idx.mem_list v

end Decision

end Matchings
end Contraction
