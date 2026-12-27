import TranscendentalSyntaxMathlib.Width.MonadicBounds
import TranscendentalSyntaxMathlib.Width.StableScheme

/-!
# The bound of row 8

The parts of the bound `d_8(P, k) = η_8 (1 + δ + ⋯ + δ^{n_8})` of row 8 of Theorem 7.12
(RES-082) of Paper IV (Resources), Appendix A.6, "Rows 7 and 8: marked contexts", proof of row 8.

* **The printed parts** (`maxPairNodesOnR`, `stableEta`, `stableN`, `stableBound`): `η_8`, twice
  the largest number of pair nodes in the arguments on `R` of one index; `n_8 = 4|pos|^2
  3^{2^{k+1}-1}`; and `d_8(P, k) = η_8 (1 + δ + ⋯ + δ^{n_8})`, for `δ` the largest number of
  positions on `R` of an index.
* **The computed bound** (`maxPairNodesOnROf`, `stableEtaOf`, `stableNOf`, `stableBoundOf`): the
  same parts computed from the clauses of the indices in a list `idx`; with every index listed,
  `stableBoundOf` is `d_8(P, k)` with the printed parts (`stableBoundOf_eq`).
* **The gains of an index** (`sum_edgeBound_localEdges_le`): the largest gains of the local edges
  of the scheme of row 8 at an index add up to at most `η_8`, computed.
* **The profiles** (`stableProfilesOf`): the profiles of two positions on `R` with records of
  `2^{k+1} - 1` link edges and at most one source and one sink, `n_8` of them
  (`length_stableProfilesOf`, `mem_stableProfilesOf`).

**Readings.** The pair nodes are counted with their places, as in `Unifiers.pairNodes`. The
profiles range over all ordered pairs of positions on `R`, as the count `4|pos|^2` does.

Uses, from the core: `Clause`. From this package: `Unification/UnifierHeight.lean`
(`Unifiers.pairNodes`), `Width/CycleRankOne.lean` (`maxPositionsOnR`, `positionCount` and
`positionsOnR`), `Width/MarkedPaths.lean` (`edgeBound`), `Width/MarkedTrees.lean`
(`MarkingScheme.localEdges`), `Width/Matchings.lean` (`le_foldr_max`), `Width/MonadicBounds.lean`
(`foldr_max_map_eq_sup`, `length_flatMap_profiles`, `length_recordsOfLength`, `mem_recordsOfLength`
and `recordsOfLength`), `Width/MonadicGains.lean` (`PartnerKey`), `Width/RouteFlows.lean` (`argAt`),
`Width/StableScheme.lean` (`stableScheme` and `sum_edgeBound_localEdges_stable`) and
`Width/StepCycleDecision.lean` (`length_positionsOnRList`, `maxPositionsOnROf`,
`maxPositionsOnROf_eq`, `mem_positionsOnRList`, `nodup_positionList`, `positionCountOf`,
`positionCountOf_eq`, `positionList`, `positionsOnRList` and `toFinset_positionList`). From Mathlib:
`Finset.eq_univ_of_forall`, `Finset.range`, `Finset.sup`, `Finset.sup_congr`, `Finset.univ`,
`Fintype`, `List.mem_toFinset` and `List.sum_toFinset`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## The printed parts -/

section Printed

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [Fintype ι]

/-- **The largest number of pair nodes in the arguments on `R` of one index.** -/
noncomputable def maxPairNodesOnR : Nat :=
  Finset.univ.sup fun j => ∑ p ∈ positionsOnR P R j, (Unifiers.pairNodes (argAt P j p)).length

/-- **`η_8`**: twice the largest number of pair nodes in the arguments on `R` of one index. -/
noncomputable def stableEta : Nat :=
  2 * maxPairNodesOnR P R

/-- **`n_8 = 4|pos|^2 3^{2^{k+1}-1}`**, for `|pos|` the number of positions on `R`. -/
noncomputable def stableN (k : Nat) : Nat :=
  4 * positionCount P R ^ 2 * 3 ^ (2 ^ (k + 1) - 1)

/-- **`d_8(P, k) = η_8 (1 + δ + ⋯ + δ^{n_8})`**, for `δ` the largest number of positions on `R`
of an index. -/
noncomputable def stableBound (k : Nat) : Nat :=
  stableEta P R * ∑ i ∈ Finset.range (stableN P R k + 1), maxPositionsOnR P R ^ i

end Printed

/-! ## The computed bound -/

section Computed

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq ι]
  (idx : List ι)

/-- **The largest number of pair nodes in the arguments on `R` of one index, computed** from the
clauses of the indices in `idx`. -/
def maxPairNodesOnROf : Nat :=
  (idx.map fun j => ((positionList P R j).map fun p =>
    (Unifiers.pairNodes (argAt P j p)).length).sum).foldr max 0

/-- **`η_8`, computed** from the clauses of the indices in `idx`. -/
def stableEtaOf : Nat :=
  2 * maxPairNodesOnROf P R idx

/-- **`n_8`, computed** from the clauses of the indices in `idx`. -/
def stableNOf (k : Nat) : Nat :=
  4 * positionCountOf P R idx ^ 2 * 3 ^ (2 ^ (k + 1) - 1)

/-- **The bound of row 8**, computed from the clauses of the indices in `idx`:
`η_8 (1 + δ + ⋯ + δ^{n_8})`. -/
def stableBoundOf (k : Nat) : Nat :=
  stableEtaOf P R idx * ∑ i ∈ Finset.range (stableNOf P R idx k + 1), maxPositionsOnROf P R idx ^ i

variable {P R idx}

omit [DecidableEq ι] in
/-- The pair nodes of the arguments on `R` of an index, listed, are those of its positions. -/
theorem sum_pairNodes_positionList (j : ι) :
    ((positionList P R j).map fun p => (Unifiers.pairNodes (argAt P j p)).length).sum =
      ∑ p ∈ positionsOnR P R j, (Unifiers.pairNodes (argAt P j p)).length := by
  rw [← toFinset_positionList, List.sum_toFinset _ (nodup_positionList j)]

variable [Fintype ι]

omit [DecidableEq ι] in
/-- The largest number of pair nodes of an index is computed. -/
theorem maxPairNodesOnROf_eq (hidx : ∀ j, j ∈ idx) :
    maxPairNodesOnROf P R idx = maxPairNodesOnR P R := by
  classical
  unfold maxPairNodesOnROf maxPairNodesOnR
  rw [foldr_max_map_eq_sup,
    Finset.eq_univ_of_forall fun j => List.mem_toFinset.mpr (hidx j)]
  exact Finset.sup_congr rfl fun j _ => sum_pairNodes_positionList j

omit [DecidableEq ι] in
/-- `η_8` is computed. -/
theorem stableEtaOf_eq (hidx : ∀ j, j ∈ idx) : stableEtaOf P R idx = stableEta P R := by
  rw [stableEtaOf, stableEta, maxPairNodesOnROf_eq hidx]

/-- `n_8` is computed. -/
theorem stableNOf_eq (hidx : ∀ j, j ∈ idx) (k : Nat) : stableNOf P R idx k = stableN P R k := by
  rw [stableNOf, stableN, positionCountOf_eq hidx]

/-- **The bound of row 8 is the printed one** (Paper IV, Appendix A.6, row 8): when `idx` lists
every index, `stableBoundOf` is `d_8(P, k) = η_8 (1 + δ + ⋯ + δ^{n_8})` with the printed parts,
an equality of natural numbers. -/
theorem stableBoundOf_eq (hidx : ∀ j, j ∈ idx) (k : Nat) :
    stableBoundOf P R idx k = stableBound P R k := by
  rw [stableBoundOf, stableBound, stableEtaOf_eq hidx, stableNOf_eq hidx, maxPositionsOnROf_eq hidx]

end Computed

/-! ## Gains of an index -/

variable {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R] [DecidableEq ι]
  {idx : List ι}

omit [DecidableEq ι] in
/-- **The local edges of an index gain at most `η_8`**: their largest gains add up to twice the
pair nodes of its arguments on `R`, at most `η_8`, computed, when `idx` lists every index. -/
theorem sum_edgeBound_localEdges_le (hidx : ∀ j, j ∈ idx) (k : Nat) (j : ι) :
    (((stableScheme P R k).localEdges j).map edgeBound).sum ≤ stableEtaOf P R idx := by
  rw [sum_edgeBound_localEdges_stable, stableEtaOf]
  exact Nat.mul_le_mul_left 2 (le_foldr_max (List.mem_map_of_mem (hidx j)))

/-! ## Profiles -/

section Profiles

variable (P R idx) in
/-- **The profiles of row 8**, from the clauses of the indices in `idx`: two positions on `R`, a
record of `2^{k+1} - 1` link edges, and at most one source and at most one sink. -/
def stableProfilesOf (k : Nat) : List ((ι × Nat × ι × Nat) × List (Option Bool) × Nat × Nat) :=
  (positionsOnRList P R idx).flatMap fun q => (positionsOnRList P R idx).flatMap fun q' =>
    (recordsOfLength (2 ^ (k + 1) - 1)).flatMap fun r =>
      [((q.1, q.2, q'.1, q'.2), r, 0, 0), ((q.1, q.2, q'.1, q'.2), r, 0, 1),
        ((q.1, q.2, q'.1, q'.2), r, 1, 0), ((q.1, q.2, q'.1, q'.2), r, 1, 1)]

omit [DecidableEq ι] in
/-- A list of lists of one length `n` joins into a list of its length times `n`. -/
theorem length_flatMap_const {β γ : Type*} (f : β → List γ) {n : Nat} :
    ∀ {l : List β}, (∀ b ∈ l, (f b).length = n) → (l.flatMap f).length = l.length * n
  | [], _ => by simp
  | b :: l, h => by
    rw [List.flatMap_cons, List.length_append, h b List.mem_cons_self,
      length_flatMap_const f fun b' hb' => h b' (List.mem_cons_of_mem _ hb'), List.length_cons]
    ring

/-- **There are `n_8` profiles**, as `stableNOf` computes it. -/
theorem length_stableProfilesOf (k : Nat) :
    (stableProfilesOf P R idx k).length = stableNOf P R idx k := by
  unfold stableProfilesOf stableNOf
  rw [length_flatMap_const _ fun q _ => length_flatMap_const _ fun q' _ =>
    (length_flatMap_profiles _ _).trans (by rw [length_recordsOfLength]),
    length_positionsOnRList]
  ring

/-- **Every profile of two partners is listed**, when `idx` lists every index. -/
theorem mem_stableProfilesOf (hidx : ∀ j, j ∈ idx) {k : Nat} {q : ι × Nat × ι × Nat}
    {r : List (Option Bool)} {s₀ s₁ : Nat} (hq : PartnerKey P R q)
    (hr : r.length = 2 ^ (k + 1) - 1) (h₀ : s₀ ≤ 1) (h₁ : s₁ ≤ 1) :
    (q, r, s₀, s₁) ∈ stableProfilesOf P R idx k := by
  obtain ⟨b, b', hb, hb', hR, hc⟩ := hq
  refine List.mem_flatMap.mpr ⟨(q.1, q.2.1), mem_positionsOnRList.mpr ⟨hidx _, b, hb, hR⟩,
    List.mem_flatMap.mpr ⟨(q.2.2.1, q.2.2.2),
      mem_positionsOnRList.mpr ⟨hidx _, b', hb', hc.2.1 ▸ hR⟩,
      List.mem_flatMap.mpr ⟨r, hr ▸ mem_recordsOfLength r, ?_⟩⟩⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₀ with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₁ with rfl | rfl <;> simp

end Profiles

end Matchings
end Contraction
