import TranscendentalSyntaxMathlib.Width.MarkedContexts
import TranscendentalSyntaxMathlib.Width.StableBounds
import TranscendentalSyntaxMathlib.Width.StableWalks
import TranscendentalSyntaxMathlib.Width.TreeCoverings
import TranscendentalSyntaxMathlib.Width.TreeSummaries

/-!
# Row 8: stable after `k` rounds

Row 8 of Theorem 7.12 (RES-082) of Paper IV (Resources), with the proof of Appendix A.6, "Rows 7
and 8: marked contexts": when `P` is stable after `k` rounds on `R`, it satisfies (H) on `R`
exactly when it satisfies `H_d` on `R`, for `d = d_8(P, k) = η_8 (1 + δ + ⋯ + δ^{n_8})`; then
(H) is decided by the check of `H_d` of Proposition 7.5(2). And, under (H), stability after some
number of rounds gives `UH`, the direction of Proposition 7.16 (RES-084) that row 8 proves.

* **Gains of a marked tree** (`AddressTree.natAbs_markedGain_stable_le`): an address of a tree
  marked in the scheme of row 8 gains at most `η_8`, computed.
* **Row 8** (`stable_satisfiesH_iff`, `stable_satisfiesH_iff_printed`): the equivalence, with the
  computed bound `stableBoundOf` and with `d_8(P, k)` as printed.
* **The decision** (`stable_summaryCheck_iff`, `decideSatisfiesHOfStable`): under stability after
  `k` rounds, the check of `H_d` at the bound of row 8 passes exactly when `P` satisfies (H).
* **Uniform heights** (`uniformHeight_of_stableAfter`): under (H), stability after some `k`
  rounds gives `UH`.

**The proof.** If `H_d` fails, Proposition 7.5(1) gives a well-formed tree whose links join
partners and on whose interaction, a tree matching, no family is within `d`
(`exists_treeCovering_of_not_satisfiesHeight`). Under (H) there is no clash, so Lemma 7.1(2)
gives a walk of `d + 1` edges of the cell graph from the place of an argument. Stability after
`k` rounds joins two related places in the `k`-graph from the empty stack
(`StableAfter.stackJoined`), and the walk gives a path, each step of which is a placed edge of
the scheme of row 8 in its direction, with `d + 1` strict edges (`exists_stablePath`). The path
is a valid marking with one source and one sink (`exists_walkMarking_valid`) whose gain is
`d + 1`. Closings have gain `0` under (H) (`gainOf_closingEdges_stable`), so Lemma 7.10(4) gives
a tree of at most `1 + δ + ⋯ + δ^{n_8}` addresses with the same gain (`markedContexts_four`), the
profiles lying among the `n_8` of `stableProfilesOf`. Each address gains at most `η_8`, so
`d + 1 ≤ d`.

**Departures.** The proof differs from the printed one at four places. First, the path lies in
a tree matching from the start, through Proposition 7.5(1), where the paper lifts a path of a
matching into a tree matching; so the paragraph of the paper that turns stability into
`≡_k = ∼` on every matching, by lifting, is not used. Second, the closed parts of the walk are
not deleted: each edge of the cell walk gives a path of gain-`0` edges and a strict edge, and
the vertices of the later parts have lower values, so the parts do not meet. Third, closings
have gain `0` by a potential, minus the height of the value of a vertex, `0` at the vertices
without a value (`Width/StableValues.lean`), where the paper splits the chosen edges of a
closing into closed walks. Fourth, three readings. Values come from any family that solves the
links, not only from a ground unifier: the heights of values that are not ground serve as well.
Nodes are places, with the places of one variable of an instance joined from the start as one
local vertex, the shared variable nodes of the paper's unification. Stacks are stored with the
last step first, as addresses are, so that the paper's `ιω` is `ω ++ [ι]` and the value of
`(ξ, ω)` is `subtermAt (ξ[θ]) ω`.

The profiles range over all ordered pairs of positions on `R`, as the count `4|pos|^2` does.

Uses, from the core: `Clause`. From this package: `Width/AddressTrees.lean` (`AddressTree` with
`addresses`, `toInteraction`, `WellFormed.hasGroundUnifier_iff`, `WellFormed.isTreeMatching` and
`WellFormed.nodup`), `Width/Cells.lean` (`Clash.not_solvable`, `hasGroundUnifier_iff` and
`WalkFrom`), `Width/CycleRankOne.lean` (`maxPositionsOnR`), `Width/MarkedChains.lean`
(`AddressTree.exists_walkMarking_valid`, `AddressTree.natAbs_markedGain_le_of_own`,
`AddressTree.natAbs_ownGain_le` and `gainOf_eq_sum_of_ends`), `Width/MarkedContexts.lean`
(`AddressTree.markedContexts_four`), `Width/MarkedTrees.lean` (`AddressTree.markedGain`,
`AddressTree.pairEdges`, `gainOf` and `Marking`), `Width/Matchings.lean` (`SatisfiesH`,
`SatisfiesHeight`, `SatisfiesHeight.satisfiesH` and `UniformHeight`), `Width/MonadicGains.lean`
(`AddressTree.cut_invariant` and `AddressTree.profile_mem`), `Width/Rounds.lean` (`IsPlace`, `OnR`
and `StableAfter`), `Width/StableBounds.lean` (`length_stableProfilesOf`, `mem_stableProfilesOf`,
`stableBound`, `stableBoundOf`, `stableBoundOf_eq`, `stableEta`, `stableEtaOf`, `stableN`,
`stableProfilesOf` and `sum_edgeBound_localEdges_le`), `Width/StableScheme.lean`
(`length_linkEdges_stable`, `placedEdge_gain`, `stableGain`, `stableScheme` and
`sum_edgeBound_linkEdges_stable`), `Width/StableValues.lean`
(`AddressTree.gainOf_closingEdges_stable`), `Width/StableWalks.lean`
(`AddressTree.exists_stablePath`), `Width/StackRounds.lean` (`StableAfter.stackJoined`),
`Width/StepCycleDecision.lean` (`maxPositionsOnROf_eq`), `Width/TreeCoverings.lean`
(`exists_treeCovering_of_not_satisfiesHeight`), `Width/TreeParts.lean`
(`AddressTree.solvable_equationsAt` and `AddressTree.solves_equationsAt_iff`) and
`Width/TreeSummaries.lean` (`summaryCheck` and `summaryCheck_iff`). From Mathlib: `Eq.le`,
`Fintype`, `Fintype.ofList`, `LE.le.trans`, `List.mem_toFinset`, `List.toFinset`,
`List.toFinset_card_le`; `Finset` with `mem_toList`, `mem_univ`, `range`, `toList` and `univ`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v w

variable {ι : Type u} {Symbol : Type v} {P : ι → Clause Symbol} {R : Symbol → Prop}
  [DecidablePred R]

namespace AddressTree

variable {α : Type w} {T : AddressTree ι α} {m : Marking α}

/-- **A tree marked in the scheme of row 8 gains at most `η_8` at each address**, computed, when
`idx` lists every index; so at most `η_8` times its number of addresses. -/
theorem natAbs_markedGain_stable_le {idx : List ι} (hidx : ∀ j, j ∈ idx)
    {k : Nat} (hT : T.addresses.Nodup) :
    (T.markedGain (stableScheme P R k) m).natAbs ≤ T.addresses.length * stableEtaOf P R idx := by
  refine natAbs_markedGain_le_of_own hT fun a _ => (natAbs_ownGain_le a).trans ?_
  rw [pairEdges, sum_edgeBound_linkEdges_stable, Nat.add_zero]
  exact sum_edgeBound_localEdges_le hidx k _

end AddressTree

/-! ## Row 8 -/

/-- **Row 8, stable after `k` rounds** (Theorem 7.12, RES-082, row 8 of its Table 5; Paper IV,
Appendix A.6, row 8): when `P` is stable after `k` rounds on `R`, it satisfies (H) on `R` exactly
when it satisfies `H_d` on `R`, for `d` the bound computed from the clauses of the indices in
`idx`, `η_8 (1 + δ + ⋯ + δ^{n_8})` (`stableBoundOf`). The symbol `z` plays the paper's `nil`. -/
theorem stable_satisfiesH_iff [DecidableEq ι] {idx : List ι} (hidx : ∀ j, j ∈ idx) (z : Symbol)
    {k : Nat} (hS : StableAfter P R k) :
    SatisfiesH P R ↔ SatisfiesHeight P R (stableBoundOf P R idx k) := by
  refine ⟨fun hH => Classical.byContradiction fun h => ?_, SatisfiesHeight.satisfiesH⟩
  let _ : Fintype ι := Fintype.ofList idx hidx
  obtain ⟨T, hT, hp, hno⟩ := exists_treeCovering_of_not_satisfiesHeight z h
  have hΓ := hT.isTreeMatching hp
  rw [← hT.hasGroundUnifier_iff, hasGroundUnifier_iff z hΓ.1] at hno
  obtain ⟨o, ho, hw⟩ : ∃ o, OnR P R T.toInteraction o ∧
      WalkFrom P R T.toInteraction ⟨o, []⟩ (stableBoundOf P R idx k + 1) :=
    Classical.byContradiction fun hc =>
      hno ⟨fun hc' => hc'.not_solvable (hH _ hΓ.1), fun o ho hw => hc ⟨o, ho, hw⟩⟩
  obtain ⟨ρ, hρ⟩ := AddressTree.solvable_equationsAt hT hp hH (as := T.addresses) fun _ h => h
  have hplace : IsPlace P R T.toInteraction ⟨o, []⟩ := by
    obtain ⟨a, ha, hR⟩ := ho
    exact ⟨_, a, ha, hR, rfl⟩
  obtain ⟨y, Q, -, hQp, hQd, hQg, -, -⟩ := AddressTree.exists_stablePath (k := k) hT hp
    (AddressTree.solves_equationsAt_iff.mp hρ) (fun q q' h => hS.stackJoined hΓ h) _ _ hplace hw
  obtain ⟨m, l, hm, hs, hlen, hg, hl, hlp⟩ :=
    AddressTree.exists_walkMarking_valid hT Q hQp fun dd hdd => hQd _ (List.mem_map_of_mem hdd)
  have hgl : gainOf l = ((stableBoundOf P R idx k + 1 : Nat) : Int) := by
    rw [gainOf_eq_sum_of_ends stableGain fun E hE => (placedEdge_gain (hlp E hE)).1, hl, hQg]
  obtain ⟨T₁, m₁, -, -, hT₁, -, -, -, hg₁, -, hlen₁⟩ :=
    AddressTree.markedContexts_four hT hp hm hs (Q := (stableProfilesOf P R idx k).toFinset)
      ((List.toFinset_card_le _).trans (length_stableProfilesOf k).le)
      (fun a ha ha₀ => AddressTree.profile_mem hp hlen hs
        (fun q r s₀ s₁ hq hr h₀ h₁ => List.mem_toFinset.mpr
          (mem_stableProfilesOf hidx hq (hr.trans (length_linkEdges_stable _ _ _ _)) h₀ h₁)) ha ha₀)
      (fun q hq g c₀ x' hr => by
        obtain ⟨hT', hp', hm'⟩ := AddressTree.cut_invariant hT hp hm hq
        exact AddressTree.gainOf_closingEdges_stable hH hT' hp' hm' hr)
  have hb := AddressTree.natAbs_markedGain_stable_le (P := P) (R := R) (m := m₁) hidx (k := k)
    hT₁.nodup
  rw [hg₁, hg, hgl, Int.natAbs_natCast] at hb
  have hb' := hb.trans (Nat.mul_le_mul_right (stableEtaOf P R idx) hlen₁)
  rw [← maxPositionsOnROf_eq hidx, Nat.mul_comm] at hb'
  exact absurd hb' (by unfold stableBoundOf; omega)

omit [DecidablePred R] in
/-- **Row 8 with the printed bound**: for a finite set of indices, when `P` is stable after `k`
rounds on `R`, it satisfies (H) on `R` exactly when it satisfies `H_d` on `R` for
`d = d_8(P, k) := η_8 (1 + δ + ⋯ + δ^{n_8})`, as Paper IV, Appendix A.6, prints it: `η_8` twice
the largest number of pair nodes in the arguments on `R` of one index (`stableEta`),
`n_8 = 4|pos|^2 3^{2^{k+1}-1}` (`stableN`), and `δ` the largest number of positions on `R` of an
index. -/
theorem stable_satisfiesH_iff_printed [Fintype ι] (z : Symbol) {k : Nat} (hS : StableAfter P R k) :
    SatisfiesH P R ↔ SatisfiesHeight P R
      (stableEta P R * ∑ i ∈ Finset.range (stableN P R k + 1), maxPositionsOnR P R ^ i) := by
  classical
  have hidx : ∀ j, j ∈ (Finset.univ : Finset ι).toList :=
    fun j => Finset.mem_toList.mpr (Finset.mem_univ j)
  rw [← stableBound, ← stableBoundOf_eq hidx]
  exact stable_satisfiesH_iff hidx z hS

/-! ## The decision -/

section Decision

variable [DecidableEq Symbol] [DecidableEq ι] (z : Symbol)

/-- **(H) in row 8 is a check of `H_d`**: for a programme stable after `k` rounds, with its
indices listed in `idx`, the check of Proposition 7.5(2) at the bound of row 8 passes exactly
when `P` satisfies (H) on `R`. Whether `P` is stable after `k` rounds is a hypothesis here. -/
theorem stable_summaryCheck_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) {k : Nat}
    (hS : StableAfter P R k) :
    summaryCheck P R z idx (stableBoundOf P R idx k) = true ↔ SatisfiesH P R := by
  rw [summaryCheck_iff P R z hidx]
  exact (stable_satisfiesH_iff hidx z hS).symm

/-- **(H) is decidable in row 8**, for a programme with finitely many indices, listed in `idx`,
stable after `k` rounds: by the check of `H_d` at the bound of row 8. -/
def decideSatisfiesHOfStable {idx : List ι} (hidx : ∀ j, j ∈ idx) {k : Nat}
    (hS : StableAfter P R k) : Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (stable_summaryCheck_iff z hidx hS)

end Decision

/-! ## Uniform heights -/

omit [DecidablePred R] in
/-- **Stability gives uniform heights under (H)** (Proposition 7.16, RES-084, the direction from
stability, through row 8): for a finite set of indices, when `P` satisfies (H) on `R` and is
stable after `k` rounds, it satisfies `UH`, at `d_8(P, k)`. The symbol `z` plays the paper's
`nil`. -/
theorem uniformHeight_of_stableAfter [Fintype ι] (z : Symbol) {k : Nat} (hS : StableAfter P R k)
    (hH : SatisfiesH P R) : UniformHeight P R :=
  ⟨_, (stable_satisfiesH_iff_printed z hS).mp hH⟩

end Matchings
end Contraction
