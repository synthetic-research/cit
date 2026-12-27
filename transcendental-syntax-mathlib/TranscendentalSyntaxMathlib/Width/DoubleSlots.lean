import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TranscendentalSyntaxMathlib.Width.DoublingMachines

/-!
# A bound on the largest level from the doubles

Corollary 7.36 ("Check-and-double flows") of Paper IV (Resources) at main 895134e0, Section 7.10
("Slots and doubling"), in part: `L ≤ 1 + q 2^(n-1)` and `H_{r + q 2^(n-1) + 2}`, for `n = 2^r`
and `q` the number of the slots at which a flow other than `S` has a double. Both hold for every
doubling machine `P` without halving slots whose levels are bounded, not only for the machines of
check-and-double flows of the corollary (`Width/CheckAndDoubleFlows.lean`).

* **The vertices at a double** (`doubleSlots`, `mem_doubleSlots`, `doubleVertices`,
  `card_doubleVertices_le`, `TokenEdge.mem_doubleVertices`): an edge of weight `1` of the token
  graph `G(P)` comes from a piece slot and ends at a vertex `(Ω, o)` with a double at `o` and
  `o ∈ Ω`, and there are at most `q 2^(n-1)` such pairs.
* **Walks** (`heavyTargets`, `mem_heavyTargets`, `TokenWalk.add_card_heavyTargets_le`,
  `TokenWalk.weight_le_doubleSlots`): under (e) of Theorem 7.35(1), the targets of the edges of
  weight `1` from the vertices that `y` reaches are among those for `x`, along an edge from `x` to
  `y`; when the edge weighs `1`, `y` is such a target for `x` but not for `y`, as it would close a
  cycle with an edge of weight `1`. So a walk weighs at most `q 2^(n-1)`. The paper counts the
  edges of weight `1` of a walk instead: no two of them enter one vertex.
* **The bounds** (`DoublingMachine.largestLevel_le_doubleSlots`,
  `DoublingMachine.satisfiesHeight_doubleSlots`,
  `DoublingMachine.satisfiesH_iff_height_doubleSlots`): each positive level is `1` plus
  the weight of a walk (Theorem 7.35(2)), so `L ≤ 1 + q 2^(n-1)`, and `H_{r+L+1}` gives
  `H_{r + q 2^(n-1) + 2}`; so (H) holds exactly when `H_d` does at `d = r + q 2^(n-1) + 2`, the
  bound of row 18 of Table 5 of Theorem 7.12 ("Decidable fragments").

Uses, from the core: `ResourceInteraction.programme`; `Term`. From this package:
`Width/MachineFlows.lean` (`DoublingMachine`, `DoublingMachine.NoHalving`, `pairBit`, `slotAt`),
`Width/MachineLevels.lean` (`wordLevels`, `levels`, `largestLevel`), `Width/TokenGraph.lean`
(`TokenEdge`, `TokenEdge.weight_le_one`, `TokenWalk`, `flowTokens`, `mem_flowTokens`,
`flowTokens_subset`), `Width/TokenWalks.lean` (`TokenReach`, `TokenReach.refl`,
`TokenReach.trans`, `TokenReach.vertex_right`, `TokenEdge.reach`, `NoHeavyCycle`,
`isGreatest_largestLevel`, `DoublingMachine.exists_walk_of_level`,
`DoublingMachine.bddAbove_levels_iff`), `Width/MachineHeights.lean`
(`DoublingMachine.satisfiesHeight_of_bddAbove`), `Width/DoublingMachines.lean`
(`DoublingMachine.bddAbove_levels_of_satisfiesH`), `Width/WordMatchings.lean` (`flowsOn`) and
`Width/Matchings.lean` (`SatisfiesH`, `SatisfiesHeight`, `SatisfiesHeight.mono`,
`SatisfiesHeight.satisfiesH`). From Mathlib: `Finset.card_biUnion_le_card_mul`,
`Finset.card_image_le`, `Finset.card_powerset`, `Finset.card_erase_of_mem`, `Finset.mem_biUnion`,
`Finset.mem_image`, `Finset.erase_subset_erase`, `Finset.insert_erase`, `Finset.card_le_card`,
`Finset.card_lt_card` and `Finset.ssubset_iff_of_subset`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourceInteraction

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## The vertices at a double -/

/-- **The slots at which a flow other than `S` has a double**, as a finite set; `q` is their
number. -/
noncomputable def doubleSlots (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) :
    Finset Nat := by
  classical
  exact (Finset.range (2 ^ r)).filter fun j => ∃ i, i ≠ sw ∧ pairBit (slotAt r (E i).2 j) = 1

/-- **The vertices at a double**: the pairs `(Ω, o)` of a slot `o` of `doubleSlots` and a set `Ω`
of slots with `o ∈ Ω`. The edges of weight `1` of `G(P)` end at such vertices. -/
noncomputable def doubleVertices (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) :
    Finset (Finset Nat × Nat) :=
  (doubleSlots r E sw).biUnion fun o =>
    ((Finset.range (2 ^ r)).erase o).powerset.image fun Ω => (insert o Ω, o)

section Doubles

variable {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- The slots of `doubleSlots`. -/
theorem mem_doubleSlots {j : Nat} :
    j ∈ doubleSlots r E sw ↔ j < 2 ^ r ∧ ∃ i, i ≠ sw ∧ pairBit (slotAt r (E i).2 j) = 1 := by
  classical
  unfold doubleSlots
  rw [Finset.mem_filter, Finset.mem_range]

/-- **At most `q 2^(n-1)` vertices at a double**, for `n = 2^r`: at each of the `q` slots `o`, the
sets `Ω ∋ o` of slots are those of `o` and a set of the other `n - 1` slots. -/
theorem card_doubleVertices_le :
    (doubleVertices r E sw).card ≤ (doubleSlots r E sw).card * 2 ^ (2 ^ r - 1) := by
  unfold doubleVertices
  refine Finset.card_biUnion_le_card_mul _ _ _ fun o ho =>
    Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_range.mpr (mem_doubleSlots.mp ho).1), Finset.card_range]

/-- **An edge of weight `1` ends at a vertex at a double**: it comes from a piece slot and ends at
`(Φ_{E i}(Ω), j)` for a double at the slot `j` of `E i`, and `j ∈ Φ_{E i}(Ω)`. -/
theorem TokenEdge.mem_doubleVertices {i : ι} {x y : Finset Nat × Nat} {c : Nat}
    (he : TokenEdge r E sw i x y c) (hc : c = 1) : y ∈ doubleVertices r E sw := by
  cases he with
  | move => exact absurd hc Nat.zero_ne_one
  | swap => exact absurd hc Nat.zero_ne_one
  | @piece i Ω s j hi _ hj hd _ =>
    unfold doubleVertices
    refine Finset.mem_biUnion.mpr ⟨j, mem_doubleSlots.mpr ⟨hj, i, hi, hd⟩,
      Finset.mem_image.mpr ⟨(flowTokens r (E i) Ω).erase j, ?_, ?_⟩⟩
    · exact Finset.mem_powerset.mpr (Finset.erase_subset_erase j (flowTokens_subset r (E i) Ω))
    · rw [Finset.insert_erase (mem_flowTokens.mpr ⟨hj, Or.inl hd⟩)]

end Doubles

/-! ## Walks -/

/-- **The targets of the edges of weight `1` from the vertices that `x` reaches.** -/
noncomputable def heavyTargets [DecidableEq ι] (r : Nat) (E : ι → Term Symbol × Term Symbol)
    (sw : ι) (x : Finset Nat × Nat) : Finset (Finset Nat × Nat) := by
  classical
  exact (doubleVertices r E sw).filter fun b =>
    ∃ (i : ι) (a : Finset Nat × Nat), TokenReach r E sw x a ∧ TokenEdge r E sw i a b 1

section Walks

variable [DecidableEq ι] {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- The targets of the edges of weight `1` from the vertices that `x` reaches. -/
theorem mem_heavyTargets {x b : Finset Nat × Nat} :
    b ∈ heavyTargets r E sw x ↔
      ∃ (i : ι) (a : Finset Nat × Nat), TokenReach r E sw x a ∧ TokenEdge r E sw i a b 1 := by
  classical
  unfold heavyTargets
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨_, _, _, hab⟩ := h
  exact hab.mem_doubleVertices rfl

/-- **Along a walk, the targets for its start outnumber those for its end by at least its
weight**, when no cycle has an edge of weight `1`: along an edge from a vertex `x` to `y`, the
targets for `y` are targets for `x`, and when the edge weighs `1`, `y` is a target for `x` but not
for `y`. -/
theorem TokenWalk.add_card_heavyTargets_le (hn : NoHeavyCycle r E sw) {w : List ι}
    {x z : Finset Nat × Nat} {c : Nat} (h : TokenWalk r E sw w x z c) :
    c + (heavyTargets r E sw z).card ≤ (heavyTargets r E sw x).card := by
  induction h with
  | nil _ => exact Nat.le_of_eq (Nat.zero_add _)
  | @cons i x y z c c' w hx he _ ih =>
    have hsub : heavyTargets r E sw y ⊆ heavyTargets r E sw x := fun b hb => by
      obtain ⟨i', a, hya, hab⟩ := mem_heavyTargets.mp hb
      exact mem_heavyTargets.mpr ⟨i', a, (he.reach hx).trans hya, hab⟩
    have hc := he.weight_le_one
    by_cases h0 : c = 0
    · subst h0
      have := Finset.card_le_card hsub
      omega
    · have h1 : c = 1 := by omega
      subst h1
      have hlt : (heavyTargets r E sw y).card < (heavyTargets r E sw x).card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
          ⟨y, mem_heavyTargets.mpr ⟨i, x, .refl hx, he⟩, fun hy => ?_⟩)
        obtain ⟨i', a, hya, hay⟩ := mem_heavyTargets.mp hy
        exact hn i' a y hya.vertex_right hay hya
      omega

/-- **A walk weighs at most `q 2^(n-1)`**, for `n = 2^r`, when no cycle has an edge of weight
`1`. -/
theorem TokenWalk.weight_le_doubleSlots (hn : NoHeavyCycle r E sw) {w : List ι}
    {x z : Finset Nat × Nat} {c : Nat} (h : TokenWalk r E sw w x z c) :
    c ≤ (doubleSlots r E sw).card * 2 ^ (2 ^ r - 1) := by
  have h1 := h.add_card_heavyTargets_le hn
  have h2 : (heavyTargets r E sw x).card ≤ (doubleVertices r E sw).card :=
    Finset.card_le_card fun b hb => by
      obtain ⟨_, _, _, hab⟩ := mem_heavyTargets.mp hb
      exact hab.mem_doubleVertices rfl
  have h3 : (doubleVertices r E sw).card ≤ (doubleSlots r E sw).card * 2 ^ (2 ^ r - 1) :=
    card_doubleVertices_le
  omega

/-! ## The bounds -/

/-- **`L ≤ 1 + q 2^(n-1)`** for a doubling machine without halving slots whose levels are
bounded, with `n = 2^r` and `q` the number of the slots at which a flow other than `S` has a
double: each positive level is `1` plus the weight of a walk of `G(P)`. -/
theorem DoublingMachine.largestLevel_le_doubleSlots (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (hb : BddAbove (levels r E sw)) :
    largestLevel r E sw ≤ 1 + (doubleSlots r E sw).card * 2 ^ (2 ^ r - 1) := by
  obtain ⟨w, s, hs, hws⟩ := (isGreatest_largestLevel hb).1
  rw [← hws]
  by_cases h0 : wordLevels r E sw w (fun _ => 0) s = 0
  · rw [h0]
    exact Nat.zero_le _
  · obtain ⟨_, _, c, hw, hc⟩ := hP.exists_walk_of_level hH w s hs h0
    have := hw.weight_le_doubleSlots ((hP.bddAbove_levels_iff hH).mp hb)
    omega

/-- **`H_{r + q 2^(n-1) + 2}`** for a doubling machine without halving slots whose levels are
bounded: `H_{r+L+1}` (Theorem 7.35(2)), with `L ≤ 1 + q 2^(n-1)`. -/
theorem DoublingMachine.satisfiesHeight_doubleSlots (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (b : Symbol) (hb : BddAbove (levels r E sw)) :
    Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b)
      (r + (doubleSlots r E sw).card * 2 ^ (2 ^ r - 1) + 2) := by
  have := hP.largestLevel_le_doubleSlots hH hb
  exact (hP.satisfiesHeight_of_bddAbove hH b hb).mono (by omega)

end Walks

section Row

variable {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- **(H) exactly when `H_d` for `d = r + q 2^(n-1) + 2`**, with `n = 2^r` and `q` the number of
the slots at which a flow other than `S` has a double, for a doubling machine without halving
slots: the bound of row 18 of Table 5 of Theorem 7.12 ("Decidable fragments"), here for every
such machine. -/
theorem DoublingMachine.satisfiesH_iff_height_doubleSlots (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (b : Symbol) :
    Matchings.SatisfiesH (programme (flowsOn b E)) (· = b) ↔
      Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b)
        (r + (doubleSlots r E sw).card * 2 ^ (2 ^ r - 1) + 2) := by
  classical
  exact ⟨fun h => hP.satisfiesHeight_doubleSlots hH b (hP.bddAbove_levels_of_satisfiesH hH b h),
    fun h => h.satisfiesH⟩

end Row

end GradedFlows
end Contraction
