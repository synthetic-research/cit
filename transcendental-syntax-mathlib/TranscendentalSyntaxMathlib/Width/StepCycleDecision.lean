import TranscendentalSyntaxMathlib.Width.ShiftGradedHypothesis
import TranscendentalSyntaxMathlib.Width.StepCycles
import TranscendentalSyntaxMathlib.Width.TreeSummaries

/-!
# Deciding row 10: disjoint cycles of steps

Row 10 ("disjoint cycles of steps") of Table 5 of Theorem 7.12 "Decidable fragments" (RES-082) of
Paper IV (Resources) at main 556a49f3, Section 7.7, with the proof of Appendix A.6 ("Cycle rank
one", proof of row 10): whether a finite programme lies in row 10, and, when it does, whether it
satisfies (H), are decided from its clauses and a list of its indices.

* **Least heights** (`leastHeight`, `hasGroundUnifier_iff_leastHeight_le`,
  `leastHeight_eq_none_iff`, `decideHasGroundUnifier`): the least height of a solvable matching is
  the largest height of an argument on `R` under the principal unifier that the core's certified
  unifier finds (`Interaction.unifier`). Every unifier is that one followed by a substitution,
  which lowers no height (`Principal.height_subst_le`), and that one with its variables sent to `z`,
  the paper's `nil`, is a ground unifier with the same heights (`height_subst_symbol`). This is the
  fact "Least heights" of Appendix A.6 ("Cycle rank one"), which the proof of row 10 uses, proved
  for the principal unifier of the certified unifier; the cells of Lemma 7.1 ("Clashes and
  cycles", RES-071) are not used.
* **The measures, from the clauses** (`positionList`, `sizeOnROf`, `maxPositionsOnROf`,
  `positionCountOf`, `cycleRankBoundOf`, `cycleRankBoundOf_eq`): `|P|`, `δ`, `|pos|` and the `d`
  of Proposition 7.17(1) ("Cycle rank one", RES-120), computed from a list of the indices; they
  are `sizeOnR`, `maxPositionsOnR`, `positionCount` and `cycleRankBound` of
  `Width/CycleRankOne.lean`. The positions on `R`, each with its index, are listed once each by
  `positionsOnRList` (`mem_positionsOnRList`, `nodup_positionsOnRList`), `|pos|` of them
  (`length_positionsOnRList`).
* **The steps and the cycles of the step graph, listed** (`isStepB`, `stepEdgeB`, `stepsOf`,
  `mem_stepsOf`, `cyclesOf`, `mem_cyclesOf`): a cycle is a list of different steps that is a closed
  walk (`isStepCycle_coe_iff`), so the cycles are found among the permutations of the sublists of
  the list of steps; each appears as each of its rotations. The edges of the step graph and the
  closed walks are decided (`decidableStepEdge`, `decidableIsClosedWalk`); steps derive decidable
  equality where they are defined, in `Width/WalkMatchings.lean`.
* **`D_P` and `d_10(P)`, computed** (`cycleHeightOf`, `cycleHeightOf_eq`, `disjointCyclesBoundOf`,
  `disjointCyclesBoundOf_eq`): the largest least height of the solvable matchings of the cycles,
  or `0`, and the `d` of Proposition 7.17(1) for `D := D_P`. They are `cycleHeight` and
  `disjointCyclesBound` of `Width/StepCycles.lean`.
* **Row 10, decided** (`disjointStepCyclesB`, `disjointStepCyclesB_iff`,
  `decideDisjointStepCycles`): each index has at most two positions on `R`, and two listed cycles
  that share a step are one cycle.
* **The decision** (`disjointCyclesDecision`, `disjointCyclesDecision_eq_none_iff`,
  `disjointCyclesDecision_eq_some_iff`, and `disjointCyclesDecisionOn` on a list of every index):
  in row 10, (H) holds exactly when `H_d` does for `d = d_10(P)`
  (`DisjointStepCycles.satisfiesH_iff`, `satisfiesH_iff_disjointCyclesBoundOf`), and `H_d` is
  decided by the summaries of the trees (`summaryCheck_iff`, Proposition 7.5(2), RES-075).

The costs are not formalised: the cycles are found among all the permutations of the sublists of
the steps, and `d_10(P)` is far too large for the check of `H_d` to be evaluated on examples.

Uses, from the core: `Interaction.unifier`, `Interaction.unifier_principal`,
`Interaction.solvable_iff_unifier`, `Interaction.occurrences`, `Interaction.mem_occurrences_iff`,
`Interaction.literal_eq_some`; `FiniteUnification.compose`, `Solves.compose`; `Term.subst_comp`;
`ProtectedFork.height`; `ResourceOverlay.nodes`; `slot`. From Mathlib: `Cycle` with
`Cycle.chain_coe_cons` and `Cycle.mem_coe_iff`; `List.IsChain`; `List.sublists`,
`List.permutations`, `List.subperm_of_subset`; `List.dedup`, `List.mem_dedup`, `List.nodup_dedup`,
`List.Nodup.map`, `List.nodup_flatMap`, `List.Nodup.pairwise_of_forall_ne`, `List.sum_toFinset`,
`List.toFinset_card_of_nodup`; `Finset.sup`; `Fintype.ofList`. From this package:
`Width/StepCycles.lean` (`IsStepCycle`, `isStepCycle_coe_iff`, `DisjointStepCycles`,
`DisjointStepCycles.satisfiesH_iff`, `cycleHeight`, `cycleHeight_spec`, `cycleHeight_le`,
`disjointCyclesBound`), `Width/WalkMatchings.lean` (`Step`, `IsStep`, `StepEdge`, `IsClosedWalk`,
`IsClosedWalk.isStep`, `walkMatching`), `Width/CycleRankOne.lean` (`positionsOnR`,
`mem_positionsOnR`, `sizeOnR`, `maxPositionsOnR`, `positionCount`, `instanceBound`, `keyBound`,
`cycleRankBound`), `Width/TreeSummaries.lean` (`linkB`, `linkB_iff`, `summaryCheck`,
`summaryCheck_iff`), `Width/ShiftGradedHypothesis.lean` (`positionOnB`, `positionOnB_iff`,
`IndexList`), `Width/RouteFlows.lean` (`argAt`, `PositionOn`, `lt_length_of_literalAt`),
`Width/Cells.lean` (`HasGroundUnifier`), `Width/Matchings.lean` (`SatisfiesH`, `SatisfiesHeight`,
`le_foldr_max`, `foldr_max_le`), `Unification/CutHeights.lean` (`Principal.height_subst_le`) and
`Unification/UnifierHeight.lean` (`height_subst_symbol`, `absent_subst_symbol`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork ResourceOverlay FiniteUnification

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Least heights -/

section LeastHeights

variable [DecidableEq Symbol] (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]

/-- The height under `μ` of the argument at the occurrence `o` of `Γ`, when `o` holds a literal
whose symbol is in `R`, and `0` otherwise. -/
def heightOnRAt (Γ : TranscendentalSyntax.Interaction ι) (μ : Nat → Term Symbol) (o : Occurrence) :
    Nat :=
  match Γ.literal P o with
  | some a => if R a.symbol then height ((a.arg.rename (slot o.inst)).subst μ) else 0
  | none => 0

/-- The largest height under `μ` of an argument on `R` of an instance of `Γ`, linked or not. -/
def maxHeightOnR (Γ : TranscendentalSyntax.Interaction ι) (μ : Nat → Term Symbol) : Nat :=
  ((Γ.occurrences P).map (heightOnRAt P R Γ μ)).foldr max 0

/-- **The least height of a matching** (Paper IV (Resources) at main 556a49f3, Section 7.1): the
largest height of an argument on `R` under the principal unifier that the core's certified unifier
finds, and `none` when the matching is not solvable. -/
def leastHeight (Γ : TranscendentalSyntax.Interaction ι) : Option Nat :=
  (Γ.unifier P).map (maxHeightOnR P R Γ)

variable {P R}

omit [DecidableEq Symbol] in
/-- At an occurrence of a literal on `R`, `heightOnRAt` is the height of its argument under `μ`. -/
theorem heightOnRAt_of_literal {Γ : TranscendentalSyntax.Interaction ι} {μ : Nat → Term Symbol}
    {o : Occurrence} {a : Literal Symbol} (ha : Γ.literal P o = some a) (hR : R a.symbol) :
    heightOnRAt P R Γ μ o = height ((a.arg.rename (slot o.inst)).subst μ) := by
  simp [heightOnRAt, ha, hR]

/-- **`leastHeight` is `none` exactly on the matchings that are not solvable.** -/
theorem leastHeight_eq_none_iff {Γ : TranscendentalSyntax.Interaction ι} :
    leastHeight P R Γ = none ↔ ¬ Γ.Solvable P := by
  rw [leastHeight, Option.map_eq_none_iff, Interaction.solvable_iff_unifier]
  constructor
  · rintro h ⟨μ, hμ⟩
    rw [h] at hμ
    cases hμ
  · intro h
    cases hμ : Γ.unifier P with
    | none => rfl
    | some μ => exact absurd ⟨μ, hμ⟩ h

/-- **A solvable matching has a least height**: `leastHeight` gives a number. -/
theorem exists_leastHeight_eq_some {Γ : TranscendentalSyntax.Interaction ι} (hs : Γ.Solvable P) :
    ∃ n, leastHeight P R Γ = some n := by
  cases h : leastHeight P R Γ with
  | none => exact absurd hs (leastHeight_eq_none_iff.mp h)
  | some n => exact ⟨n, rfl⟩

/-- **Least heights** (Paper IV (Resources) at main 556a49f3, Section 7.1, and the fact "Least
heights" of Appendix A.6, "Cycle rank one"): if `leastHeight` gives `n`, the matching has a ground
unifier within height `d` exactly when `n ≤ d`, so `n` is its least height. The fact is proved for
the principal unifier of the certified unifier; the cells of Lemma 7.1(2) (RES-071) are not used.
The symbol `z` plays the paper's `nil`. -/
theorem hasGroundUnifier_iff_leastHeight_le (z : Symbol) {Γ : TranscendentalSyntax.Interaction ι}
    {n : Nat} (h : leastHeight P R Γ = some n) {d : Nat} :
    HasGroundUnifier P R Γ d ↔ n ≤ d := by
  obtain ⟨μ, hμ, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp := Interaction.unifier_principal hμ
  constructor
  · rintro ⟨σ, hσ, -, hh⟩
    refine foldr_max_le fun k hk => ?_
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hk
    unfold heightOnRAt
    split
    · rename_i a ha
      split
      · rename_i hR
        exact (Unifiers.Principal.height_subst_le hp hσ _).trans (hh o a ha hR)
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · intro hn
    refine ⟨compose μ fun _ => .symbol z, hp.1.compose _,
      fun x y => Unifiers.absent_subst_symbol z y (μ x), fun o a ha hR => ?_⟩
    have e : height ((a.arg.rename (slot o.inst)).subst (compose μ fun _ => .symbol z)) =
        heightOnRAt P R Γ μ o := by
      rw [heightOnRAt_of_literal ha hR]
      show height (Term.subst (fun x => Term.subst (fun _ => Term.symbol z) (μ x)) _) = _
      rw [← Term.subst_comp, Unifiers.height_subst_symbol]
    rw [e]
    refine le_trans (le_foldr_max (List.mem_map.mpr ⟨o, ?_, rfl⟩)) hn
    exact Interaction.mem_occurrences_iff.mpr ⟨_, Interaction.literal_eq_some.mp ha⟩

/-- **A ground unifier within a height is decidable** for one matching (the condition of
Lemma 7.1(2), RES-071): by `leastHeight`. -/
def decideHasGroundUnifier (z : Symbol) (Γ : TranscendentalSyntax.Interaction ι) (d : Nat) :
    Decidable (HasGroundUnifier P R Γ d) :=
  match h : leastHeight P R Γ with
  | some _ => decidable_of_iff _ (hasGroundUnifier_iff_leastHeight_le z h).symm
  | none => isFalse fun ⟨σ, hσ, _⟩ => leastHeight_eq_none_iff.mp h ⟨σ, hσ⟩

end LeastHeights

/-! ## The measures, from the clauses -/

section Measures

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]

/-- **The positions on `R` of `j`, listed** from its clause. -/
def positionList (j : ι) : List Nat :=
  (List.range (P j).length).filter (positionOnB P R j)

variable {P R}

/-- The positions listed by `positionList` are the positions on `R` of `j`. -/
theorem mem_positionList {j : ι} {p : Nat} : p ∈ positionList P R j ↔ PositionOn P R j p := by
  unfold positionList
  rw [List.mem_filter, List.mem_range, positionOnB_iff]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨a, ha, -⟩ := id h
    exact ⟨lt_length_of_literalAt ha, h⟩

/-- `positionList` lists each position once. -/
theorem nodup_positionList (j : ι) : (positionList P R j).Nodup :=
  List.nodup_range.filter _

/-- As a set, `positionList` is `positionsOnR` of `Width/CycleRankOne.lean`. -/
theorem toFinset_positionList (j : ι) : (positionList P R j).toFinset = positionsOnR P R j := by
  ext p
  rw [List.mem_toFinset, mem_positionList, mem_positionsOnR]

/-- `positionList` has as many entries as `positionsOnR` has members. -/
theorem length_positionList (j : ι) :
    (positionList P R j).length = (positionsOnR P R j).card := by
  rw [← toFinset_positionList, List.toFinset_card_of_nodup (nodup_positionList j)]

variable (P R) [DecidableEq ι] (idx : List ι)

/-- **`|P|`, computed** from the clauses of the indices in `idx`: the sum of the sizes of the
arguments on `R`. -/
def sizeOnROf : Nat :=
  (idx.dedup.map fun j => ((positionList P R j).map fun p => nodes (argAt P j p)).sum).sum

/-- **`δ`, computed** from the clauses of the indices in `idx`: the largest number of positions on
`R` of an index. -/
def maxPositionsOnROf : Nat :=
  (idx.map fun j => (positionList P R j).length).foldr max 0

/-- **`|pos|`, computed** from the clauses of the indices in `idx`: the number of positions on
`R`. -/
def positionCountOf : Nat :=
  (idx.dedup.map fun j => (positionList P R j).length).sum

/-- **The positions on `R`** of the indices in `idx`: the pairs of an index, taken once, and a
position on `R` of its clause. -/
def positionsOnRList : List (ι × Nat) :=
  idx.dedup.flatMap fun j => (positionList P R j).map ((j, ·))

/-- **The height of Proposition 7.17(1), computed** from the clauses of the indices in `idx` and
from `D`: `e'_{|pos|+1}`. -/
def cycleRankBoundOf (D : Nat) : Nat :=
  instanceBound (sizeOnROf P R idx) (maxPositionsOnROf P R idx)
    (keyBound (sizeOnROf P R idx) (maxPositionsOnROf P R idx) D (positionCountOf P R idx))

variable {P R}

/-- **The positions on `R` of the list** are those of the indices in it. -/
theorem mem_positionsOnRList {idx : List ι} {q : ι × Nat} :
    q ∈ positionsOnRList P R idx ↔ q.1 ∈ idx ∧ PositionOn P R q.1 q.2 := by
  obtain ⟨j, p⟩ := q
  simp only [positionsOnRList, List.mem_flatMap, List.mem_map, List.mem_dedup, mem_positionList,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', p', hp', rfl, rfl⟩
    exact ⟨hj', hp'⟩
  · rintro ⟨hj, hp⟩
    exact ⟨j, hj, p, hp, rfl, rfl⟩

/-- **Each position on `R` is listed once**, however often `idx` repeats its index. -/
theorem nodup_positionsOnRList : (positionsOnRList P R idx).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun j _ => (nodup_positionList j).map fun p p' h =>
    (Prod.mk.inj h).2, (List.nodup_dedup idx).pairwise_of_forall_ne fun j _ j' _ hjj => ?_⟩
  intro q hq hq'
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
  obtain ⟨p', -, h⟩ := List.mem_map.mp hq'
  exact hjj (Prod.mk.inj h).1.symm

/-- **`positionsOnRList` has `|pos|` entries**, as `positionCountOf` computes it. -/
theorem length_positionsOnRList :
    (positionsOnRList P R idx).length = positionCountOf P R idx := by
  simp only [positionsOnRList, positionCountOf, List.length_flatMap, List.length_map]

variable {idx} [Fintype ι]

omit [DecidablePred R] in
/-- A list of every index, without its repeats, is every index as a set. -/
theorem dedup_toFinset_eq_univ (hidx : ∀ j, j ∈ idx) : idx.dedup.toFinset = Finset.univ :=
  Finset.eq_univ_of_forall fun j => List.mem_toFinset.mpr (List.mem_dedup.mpr (hidx j))

/-- **`|P|` is computed**: `sizeOnROf` is `sizeOnR`. -/
theorem sizeOnROf_eq (hidx : ∀ j, j ∈ idx) : sizeOnROf P R idx = sizeOnR P R := by
  unfold sizeOnROf sizeOnR
  rw [← dedup_toFinset_eq_univ hidx, List.sum_toFinset _ (List.nodup_dedup idx)]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [← toFinset_positionList, List.sum_toFinset _ (nodup_positionList j)]

omit [DecidableEq ι] in
/-- **`δ` is computed**: `maxPositionsOnROf` is `maxPositionsOnR`. -/
theorem maxPositionsOnROf_eq (hidx : ∀ j, j ∈ idx) :
    maxPositionsOnROf P R idx = maxPositionsOnR P R := by
  unfold maxPositionsOnROf maxPositionsOnR
  apply le_antisymm
  · refine foldr_max_le fun n hn => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hn
    rw [length_positionList]
    exact Finset.le_sup (f := fun j => (positionsOnR P R j).card) (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    rw [← length_positionList]
    exact le_foldr_max (List.mem_map.mpr ⟨j, hidx j, rfl⟩)

/-- **`|pos|` is computed**: `positionCountOf` is `positionCount`. -/
theorem positionCountOf_eq (hidx : ∀ j, j ∈ idx) : positionCountOf P R idx = positionCount P R := by
  unfold positionCountOf positionCount
  rw [← dedup_toFinset_eq_univ hidx, List.sum_toFinset _ (List.nodup_dedup idx)]
  congr 1
  exact List.map_congr_left fun j _ => length_positionList j

/-- **The height of Proposition 7.17(1) is computed**: `cycleRankBoundOf` is `cycleRankBound`. -/
theorem cycleRankBoundOf_eq (hidx : ∀ j, j ∈ idx) (D : Nat) :
    cycleRankBoundOf P R idx D = cycleRankBound P R D := by
  rw [cycleRankBoundOf, cycleRankBound, sizeOnROf_eq hidx, maxPositionsOnROf_eq hidx,
    positionCountOf_eq hidx]

end Measures

/-! ## The steps and the cycles of the step graph, listed -/

section Steps

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]

/-- Whether `s` is a step of `P` on `R`. -/
def isStepB (s : Step ι) : Bool :=
  positionOnB P R s.index s.entry && positionOnB P R s.index s.exit && s.entry != s.exit

variable {P R}

/-- `isStepB` decides `IsStep`. -/
theorem isStepB_iff {s : Step ι} : isStepB P R s = true ↔ IsStep P R s := by
  simp only [isStepB, Bool.and_eq_true, positionOnB_iff, bne_iff_ne, IsStep, and_assoc]

variable (P R) [DecidableEq ι] (idx : List ι)

/-- **The steps of `P` on `R`, listed** from the clauses of the indices in `idx`: for each index,
the pairs of different positions on `R`. -/
def stepsOf : List (Step ι) :=
  idx.dedup.flatMap fun j => (positionList P R j).flatMap fun p =>
    ((positionList P R j).filter fun q => p != q).map fun q => ⟨j, p, q⟩

variable {P R idx}

/-- **The steps are listed**: with every index in `idx`, `stepsOf` lists exactly the steps. -/
theorem mem_stepsOf (hidx : ∀ j, j ∈ idx) {s : Step ι} :
    s ∈ stepsOf P R idx ↔ IsStep P R s := by
  simp only [stepsOf, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_dedup,
    mem_positionList, bne_iff_ne]
  constructor
  · rintro ⟨j, -, p, hp, q, ⟨hq, hpq⟩, rfl⟩
    exact ⟨hp, hq, hpq⟩
  · intro h
    exact ⟨s.index, hidx _, s.entry, h.1, s.exit, ⟨h.2.1, h.2.2⟩, rfl⟩

end Steps

section Cycles

variable [DecidableEq Symbol] (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]

/-- Whether the step graph has an edge from `s` to `s'`: both are steps, and the position at which
`s` is left and the position at which `s'` is entered hold partners on `R`. -/
def stepEdgeB (s s' : Step ι) : Bool :=
  isStepB P R s && isStepB P R s' && linkB P R s.index s.exit s'.index s'.entry

variable {P R}

/-- `stepEdgeB` decides `StepEdge`. -/
theorem stepEdgeB_iff {s s' : Step ι} : stepEdgeB P R s s' = true ↔ StepEdge P R s s' := by
  simp only [stepEdgeB, Bool.and_eq_true, isStepB_iff, linkB_iff, StepEdge, and_assoc]

/-- The edges of the step graph are decided by `stepEdgeB`. -/
instance decidableStepEdge : DecidableRel (StepEdge P R) :=
  fun _ _ => decidable_of_iff _ stepEdgeB_iff

omit [DecidableEq Symbol] [DecidablePred R] in
/-- A nonempty list is a closed walk exactly when it is a chain of the step graph from its first
step around to its first step again. -/
theorem isClosedWalk_cons_iff {a : Step ι} {t : List (Step ι)} :
    IsClosedWalk P R (a :: t) ↔ List.IsChain (StepEdge P R) (a :: (t ++ [a])) := by
  unfold IsClosedWalk
  rw [Cycle.chain_coe_cons]
  exact ⟨fun h => h.2, fun h => ⟨List.cons_ne_nil a t, h⟩⟩

/-- Whether a list of steps is a closed walk is decided by the edges of the step graph. -/
instance decidableIsClosedWalk : (W : List (Step ι)) → Decidable (IsClosedWalk P R W)
  | [] => isFalse fun h => h.1 rfl
  | _ :: _ => decidable_of_iff _ isClosedWalk_cons_iff.symm

variable (P R) [DecidableEq ι] (idx : List ι)

/-- **The cycles of the step graph, listed** (Appendix A.6, proof of row 10: "The cycles of the
step graph are finitely many, and are listed from it"): the lists of different steps that are
closed walks, among the permutations of the sublists of the list of steps. Each cycle appears as
each of its rotations. -/
def cyclesOf : List (List (Step ι)) :=
  ((stepsOf P R idx).sublists.flatMap List.permutations).filter fun W =>
    decide (W.Nodup ∧ IsClosedWalk P R W)

variable {P R idx}

/-- **The listed cycles are the cycles**: a list is in `cyclesOf` exactly when it stands for a
cycle of the step graph. -/
theorem mem_cyclesOf (hidx : ∀ j, j ∈ idx) {W : List (Step ι)} :
    W ∈ cyclesOf P R idx ↔ IsStepCycle P R (W : Cycle (Step ι)) := by
  rw [isStepCycle_coe_iff, cyclesOf, List.mem_filter, decide_eq_true_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hsub : W ⊆ stepsOf P R idx := fun s hs => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
    exact (mem_stepsOf hidx).mpr (h.2.isStep hi)
  obtain ⟨l, hperm, hl⟩ := List.subperm_of_subset h.1 hsub
  exact List.mem_flatMap.mpr ⟨l, List.mem_sublists.mpr hl, List.mem_permutations.mpr hperm.symm⟩

variable (P R idx)

/-- **`D_P`, computed** (Appendix A.6, proof of row 10): the largest least height of the solvable
matchings of the cycles of the step graph, and `0` if none is solvable. -/
def cycleHeightOf : Nat :=
  ((cyclesOf P R idx).map fun W => (leastHeight P R (walkMatching W)).getD 0).foldr max 0

/-- **`d_10(P)`, computed** (Appendix A.6, proof of row 10): the `d` of Proposition 7.17(1) for
`D := D_P`. -/
def disjointCyclesBoundOf : Nat :=
  cycleRankBoundOf P R idx (cycleHeightOf P R idx)

variable {P R idx}

/-- **`D_P` is computed**: `cycleHeightOf` is `cycleHeight`, the least `D` within which the
matching of every cycle of the step graph has a ground unifier when it is solvable. The symbol `z`
plays the paper's `nil`. -/
theorem cycleHeightOf_eq [Fintype ι] (z : Symbol) (hidx : ∀ j, j ∈ idx) :
    cycleHeightOf P R idx = cycleHeight P R := by
  apply le_antisymm
  · refine foldr_max_le fun n hn => ?_
    obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hn
    cases h : leastHeight P R (walkMatching W) with
    | none => exact Nat.zero_le _
    | some m =>
      have hs : (walkMatching W).Solvable P := by
        by_contra hs
        rw [leastHeight_eq_none_iff.mpr hs] at h
        cases h
      exact (hasGroundUnifier_iff_leastHeight_le z h).mp
        (cycleHeight_spec z ((mem_cyclesOf hidx).mp hW) hs)
  · refine cycleHeight_le fun W hW hs => ?_
    obtain ⟨m, h⟩ := exists_leastHeight_eq_some (R := R) hs
    refine (hasGroundUnifier_iff_leastHeight_le z h).mpr
      (le_foldr_max (List.mem_map.mpr ⟨W, (mem_cyclesOf hidx).mpr hW, ?_⟩))
    rw [h]
    rfl

/-- **`d_10(P)` is computed**: `disjointCyclesBoundOf` is `disjointCyclesBound`. -/
theorem disjointCyclesBoundOf_eq [Fintype ι] (z : Symbol) (hidx : ∀ j, j ∈ idx) :
    disjointCyclesBoundOf P R idx = disjointCyclesBound P R := by
  rw [disjointCyclesBoundOf, cycleHeightOf_eq z hidx, cycleRankBoundOf_eq hidx,
    disjointCyclesBound]

/-- **Row 10 in the computed bound**: in row 10, `P` satisfies (H) on `R` exactly when it
satisfies `H_d` for the computed `d = d_10(P)`. -/
theorem satisfiesH_iff_disjointCyclesBoundOf [Nonempty Symbol] (hidx : ∀ j, j ∈ idx)
    (h : DisjointStepCycles P R) :
    SatisfiesH P R ↔ SatisfiesHeight P R (disjointCyclesBoundOf P R idx) := by
  let _ : Fintype ι := Fintype.ofList idx hidx
  obtain ⟨z⟩ := ‹Nonempty Symbol›
  rw [disjointCyclesBoundOf_eq z hidx]
  exact h.satisfiesH_iff

variable (P R idx)

/-- **Whether `P` lies in row 10**, read from the clauses of the indices in `idx`: each index has
at most two positions on `R`, and two listed cycles that share a step are one cycle. -/
def disjointStepCyclesB : Bool :=
  idx.all (fun j => decide ((positionList P R j).length ≤ 2)) &&
    (cyclesOf P R idx).all fun W => (cyclesOf P R idx).all fun W' =>
      !(W.any fun s => decide (s ∈ W')) || decide ((W : Cycle (Step ι)) = W')

variable {P R idx}

/-- **The check of row 10 is correct**: when `idx` lists every index, `disjointStepCyclesB` passes
exactly when `P` lies in row 10 (Theorem 7.12, RES-082). -/
theorem disjointStepCyclesB_iff (hidx : ∀ j, j ∈ idx) :
    disjointStepCyclesB P R idx = true ↔ DisjointStepCycles P R := by
  unfold disjointStepCyclesB
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h2, hc⟩
    refine ⟨fun j => ?_, fun c c' hc₁ hc₂ ⟨s, hs, hs'⟩ => ?_⟩
    · rw [← length_positionList]
      exact of_decide_eq_true (h2 j (hidx j))
    · obtain ⟨W, rfl⟩ := Quot.exists_rep c
      obtain ⟨W', rfl⟩ := Quot.exists_rep c'
      have hW : W ∈ cyclesOf P R idx := (mem_cyclesOf hidx).mpr hc₁
      have hW' : W' ∈ cyclesOf P R idx := (mem_cyclesOf hidx).mpr hc₂
      have h := List.all_eq_true.mp (hc W hW) W' hW'
      have hany : (W.any fun s => decide (s ∈ W')) = true :=
        List.any_eq_true.mpr ⟨s, Cycle.mem_coe_iff.mp hs, decide_eq_true (Cycle.mem_coe_iff.mp hs')⟩
      rw [hany] at h
      show (W : Cycle (Step ι)) = (W' : Cycle (Step ι))
      exact of_decide_eq_true h
  · rintro ⟨h2, hc⟩
    refine ⟨fun j _ => decide_eq_true ((length_positionList j).trans_le (h2 j)),
      fun W hW => List.all_eq_true.mpr fun W' hW' => ?_⟩
    cases hany : W.any fun s => decide (s ∈ W') with
    | false => rfl
    | true =>
      obtain ⟨s, hs, hs'⟩ := List.any_eq_true.mp hany
      exact decide_eq_true (hc _ _ ((mem_cyclesOf hidx).mp hW) ((mem_cyclesOf hidx).mp hW')
        ⟨s, Cycle.mem_coe_iff.mpr hs, Cycle.mem_coe_iff.mpr (of_decide_eq_true hs')⟩)

/-- **Whether `P` lies in row 10 is decidable**, for a programme with finitely many indices,
listed in `idx`: by `disjointStepCyclesB`, through `decidable_of_iff`. -/
def decideDisjointStepCycles (hidx : ∀ j, j ∈ idx) : Decidable (DisjointStepCycles P R) :=
  decidable_of_iff _ (disjointStepCyclesB_iff hidx)

end Cycles

/-! ## The decision -/

section Decision

variable [DecidableEq Symbol] (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
  [DecidableEq ι] (z : Symbol)

/-- **The decision of (H) in row 10**: `none` when `P` does not lie in row 10, and otherwise the
check of `H_d` for the computed `d = d_10(P)`. The symbol `z` plays the paper's `nil`. The answers
mean this only when `idx` lists every index; `disjointCyclesDecisionOn` takes the list with the
proof that it lists every index. -/
def disjointCyclesDecision (idx : List ι) : Option Bool :=
  if disjointStepCyclesB P R idx then some (summaryCheck P R z idx (disjointCyclesBoundOf P R idx))
  else none

variable {P R}

/-- **`disjointCyclesDecision` says when it does not apply**: it returns `none` exactly when `P`
does not lie in row 10. -/
theorem disjointCyclesDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    disjointCyclesDecision P R z idx = none ↔ ¬ DisjointStepCycles P R := by
  rw [← disjointStepCyclesB_iff hidx]
  unfold disjointCyclesDecision
  split <;> simp_all

/-- **`disjointCyclesDecision` decides (H) in row 10** (Theorem 7.12, RES-082, row 10 of its
Table 5, the decision of (H) and of whether `P` lies in the row): it returns `some v` exactly when
`P` lies in row 10 and `v` says whether `P` satisfies (H) on `R`. -/
theorem disjointCyclesDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    disjointCyclesDecision P R z idx = some v ↔
      DisjointStepCycles P R ∧ (v = true ↔ SatisfiesH P R) := by
  have : Nonempty Symbol := ⟨z⟩
  unfold disjointCyclesDecision
  split
  · rename_i h
    have hd := (disjointStepCyclesB_iff hidx).mp h
    have hc : summaryCheck P R z idx (disjointCyclesBoundOf P R idx) = true ↔ SatisfiesH P R :=
      (summaryCheck_iff P R z hidx _).trans (satisfiesH_iff_disjointCyclesBoundOf hidx hd).symm
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨hd, hc⟩
    · rintro ⟨-, hv⟩
      cases v <;> cases e : summaryCheck P R z idx (disjointCyclesBoundOf P R idx) <;> simp_all
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    intro hd
    exact absurd ((disjointStepCyclesB_iff hidx).mpr hd) h

/-- **(H) is decidable in row 10** for a programme with finitely many indices, listed in `idx`
(row 10 of Table 5 of Theorem 7.12, RES-082): by the check of `H_d` for the computed
`d = d_10(P)`. -/
def decideSatisfiesHOfDisjointStepCycles {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (h : DisjointStepCycles P R) : Decidable (SatisfiesH P R) :=
  haveI : Nonempty Symbol := ⟨z⟩
  decidable_of_iff _ ((summaryCheck_iff P R z hidx (disjointCyclesBoundOf P R idx)).trans
    (satisfiesH_iff_disjointCyclesBoundOf hidx h).symm)

variable (P R)

/-- **The decision of (H) in row 10 on a list of every index**: `disjointCyclesDecision` on the
list of `idx`, whose answers need no further hypothesis (`disjointCyclesDecisionOn_eq_none_iff`,
`disjointCyclesDecisionOn_eq_some_iff`). -/
def disjointCyclesDecisionOn (idx : IndexList ι) : Option Bool :=
  disjointCyclesDecision P R z idx.list

variable {P R}

/-- **`disjointCyclesDecisionOn` says when it does not apply**: it returns `none` exactly when `P`
does not lie in row 10. -/
theorem disjointCyclesDecisionOn_eq_none_iff (idx : IndexList ι) :
    disjointCyclesDecisionOn P R z idx = none ↔ ¬ DisjointStepCycles P R :=
  disjointCyclesDecision_eq_none_iff z idx.mem_list

/-- **`disjointCyclesDecisionOn` decides (H) in row 10** (Theorem 7.12, RES-082, row 10 of its
Table 5): it returns `some v` exactly when `P` lies in row 10 and `v` says whether `P` satisfies
(H) on `R`. -/
theorem disjointCyclesDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    disjointCyclesDecisionOn P R z idx = some v ↔
      DisjointStepCycles P R ∧ (v = true ↔ SatisfiesH P R) :=
  disjointCyclesDecision_eq_some_iff z idx.mem_list v

end Decision

end Matchings
end Contraction
