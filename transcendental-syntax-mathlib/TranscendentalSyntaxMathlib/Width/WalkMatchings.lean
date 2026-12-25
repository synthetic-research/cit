import Mathlib.Data.List.Cycle
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic
import TranscendentalSyntax.Execution.Covers
import TranscendentalSyntax.Execution.Degree
import TranscendentalSyntaxMathlib.Width.CycleRankOne

/-!
# Matchings of closed walks of steps

Proposition 7.17(3), "Cycle rank one" (RES-120), of Paper IV (Resources) at main 556a49f3,
Section 7.8 ("Reductions"), with the steps, the step graph and the matchings of closed walks that
Section 7.7 ("The decidable fragments") defines for row 10 of Table 5, before the table:

* **Steps and closed walks** (`Step`, `IsStep`, `StepEdge`, `IsClosedWalk`): a step `(r, r')` is a
  pair of different positions on `R` of one index, read as an instance entered at `r` and left at
  `r'`; the step graph has an edge from `(r₁, r'₁)` to `(r₂, r'₂)` when `r'₁` and `r₂` are partners;
  a closed walk of positive length is a nonempty list of steps whose cycle, the list up to rotation
  (Mathlib's `Cycle`), is a chain of the step graph (`cycle_chain_iff`).
* **The matching of a closed walk** (`walkMatching`): one instance of the index of each step, with a
  link from each instance to the next and from the last to the first, at the positions that the
  steps give. It is a matching, as these links join partners and are disjoint, the two positions of
  a step being different (`isMatching_walkMatching`), connected, of cycle rank `1`
  (`connected_walkMatching`, `cycleRank_walkMatching`).
* **Proposition 7.17(3), first sentence** (`connected_cycleRank_one_iff`): if each index has at most
  two positions on `R`, the connected matchings of cycle rank `1` are, up to isomorphism, the
  matchings of the closed walks of steps. A matching of cycle rank `1` has as many links as
  instances, so its linked occurrences, two per link and all different, take up the at most two
  positions on `R` of each instance (`IsMatching.endpoints_of_cycleRank`). On them, going to the
  occurrence linked to one and going to the other occurrence of its instance are two involutions
  without fixed points, and their composite `s` is a permutation (Mathlib's `Equiv.Perm`). The
  second involution conjugates `s` to its inverse, so no occurrence lies in the cycle of `s` of the
  other occurrence of its instance (`Equiv.Perm.SameCycle`). The cycle of `s` through an
  occurrence of the first instance thus meets each instance, as the matching is connected, exactly
  once; read in order, up to the least period of `s` there (`Function.minimalPeriod`), it is a
  closed walk whose matching is isomorphic to the given one, by the core's
  `Interaction.isomorphic_of_instances`.
* **Repetition** (`HasGroundUnifier.walkMatching_replicate`): a ground unifier of the matching of a
  closed walk, repeated, is one of the matching of several copies of the walk, within the same
  height: the variable `x` of instance `i` takes the value of the variable `x` of instance `i % m`,
  the substitution `coverSubst` of the core's cyclic covers.
* **Proposition 7.17(3), second sentence** (`satisfiesHeight_of_closedWalks`,
  `uniformHeight_iff_closedWalks`): in (1) and (2) it suffices to consider the matchings of the
  closed walks that are not several copies of a shorter closed walk, since every nonempty list is
  several copies of one that is not (`exists_flatten_replicate_primitive`), and isomorphic matchings
  have the same ground unifiers up to renaming (`HasGroundUnifier.of_iso`).

Section 7.7 reads a matching whose graph is a cycle, in one direction, as a closed walk of steps,
and a closed walk as the matching it gives; the first sentence of (3) is stated here in that
reading, for the matchings isomorphic to that of a closed walk. The core's interactions carry no
graph of their own, and the package's `Graphs/Walks.lean` is not reachable from this folder.

Uses, from the core: `Interaction` with `instances`, `links`, `endpoints`, `literal`, `argument`,
`equations`, `Linked`, `Adjacent`, `Reaches`, `Iso`, `Isomorphic`, `isomorphic_of_instances`,
`listMap`, `listMap_of_lt`, `Iso.reaches`, `Iso.instances_length_eq`,
`Iso.endpoints_perm_of_admissible`, `Iso.literal_relabel`, `Iso.solves_rename`, `coverSubst`,
`coverSubst_slot`, `length_endpoints`, `endpoints_nodup_iff`, `exists_linked_of_mem_endpoints`,
`Linked.eq_of_linked`, `Linked.left_mem_endpoints`, `Linked.right_mem_endpoints`,
`argument_eq_some`, `inst_lt_of_literal_eq_some`, `solves_equations_iff`; `Occurrence.eq_mk`,
`Occurrence.relabel`; `Literal.Complementary.symm`; `slot`, `renameSlots_slot`,
`Term.subst_rename`. From Mathlib: `Cycle`, `Cycle.Chain`, `Cycle.chain_coe_cons`,
`List.isChain_iff_getElem`, `Equiv.Perm`, `Function.Involutive.toPerm`, `Equiv.Perm.SameCycle`
with `exists_nat_pow_eq`, `sameCycle_apply_right` and `sameCycle_pow_right`, `conj_zpow`,
`Function.minimalPeriod` with `iterate_mod_minimalPeriod_eq`, `iterate_injOn_Iio_minimalPeriod`,
`minimalPeriod_pos_of_mem_periodicPts`, `Function.Injective.mem_periodicPts`;
`Finset.card_eq_sum_card_fiberwise`, `Finset.sum_eq_sum_iff_of_le`; `Nat.find`. From this package:
`Width/RouteFlows.lean` (`literalAt`, `PositionOn`, `literal_eq_literalAt`,
`IsMatching.positionOn_of_mem_endpoints`), `Width/Matchings.lean` (`IsMatching`, `Connected`,
`admissible_iff`, `cycleRank`, `SatisfiesH`, `SatisfiesHeight`, `UniformHeight`), `Width/Cells.lean`
(`HasGroundUnifier`) and `Width/CycleRankOne.lean` (`positionsOnR`, `mem_positionsOnR`,
`cycleRankBound`, `satisfiesHeight_of_cycleRankOne`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Lists around and their copies -/

section Lists

variable {α : Type*}

/-- **A list is a chain around**, read as a cycle, exactly when each element is related to the next,
and the last to the first. -/
theorem cycle_chain_iff {r : α → α → Prop} {l : List α} (hl : l ≠ []) :
    (l : Cycle α).Chain r ↔ ∀ i < l.length, ∀ x y, l[i]? = some x →
      l[(i + 1) % l.length]? = some y → r x y := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [Cycle.chain_coe_cons, List.isChain_iff_getElem]
  have e : a :: (t ++ [a]) = (a :: t) ++ [a] := rfl
  have hlen : (a :: (t ++ [a])).length = (a :: t).length + 1 := by simp
  have h₁ : ∀ i < (a :: t).length, (a :: (t ++ [a]))[i]? = (a :: t)[i]? := fun i hi => by
    rw [e, List.getElem?_append_left hi]
  have h₂ : ∀ i < (a :: t).length,
      (a :: (t ++ [a]))[i + 1]? = (a :: t)[(i + 1) % (a :: t).length]? := fun i hi => by
    rw [e]
    by_cases h : i + 1 < (a :: t).length
    · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
    · have h' : i + 1 = (a :: t).length := by omega
      rw [List.getElem?_append_right (by omega), h', Nat.sub_self, Nat.mod_self]
      rfl
  constructor
  · intro h i hi x y hx hy
    have hi' : i + 1 < (a :: (t ++ [a])).length := by omega
    rw [← h₁ i hi, List.getElem?_eq_some_iff] at hx
    rw [← h₂ i hi, List.getElem?_eq_some_iff] at hy
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, rfl⟩ := hy
    exact h i hi'
  · intro h i hi
    have hi' : i < (a :: t).length := by omega
    exact h i hi' _ _ ((h₁ i hi').symm.trans (List.getElem?_eq_getElem (by omega)))
      ((h₂ i hi').symm.trans (List.getElem?_eq_getElem hi))

/-- `k` copies of a list of length `m` have length `k * m`. -/
theorem length_flatten_replicate (V : List α) (k : Nat) :
    (List.replicate k V).flatten.length = k * V.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]

/-- The element at `i` of `k` copies of `V` is the element at `i % |V|` of `V`. -/
theorem getElem?_flatten_replicate (V : List α) {k i : Nat} (hi : i < k * V.length) :
    (List.replicate k V).flatten[i]? = V[i % V.length]? := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul] at hi
    rw [List.replicate_succ, List.flatten_cons]
    by_cases h : i < V.length
    · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
    · rw [List.getElem?_append_right (by omega), ih (by omega), ← Nat.mod_eq_sub_mod (by omega)]

/-- `k` copies of `k'` copies of `V` are `k * k'` copies of `V`. -/
theorem flatten_replicate_flatten_replicate (V : List α) (k k' : Nat) :
    (List.replicate k (List.replicate k' V).flatten).flatten =
      (List.replicate (k * k') V).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm,
      List.replicate_add, List.flatten_append]

/-- **Every nonempty list is several copies of a list that is not several copies of a shorter
one**: take a shortest list of which it is copies. -/
theorem exists_flatten_replicate_primitive {W : List α} (hW : W ≠ []) :
    ∃ V k, 0 < k ∧ (List.replicate k V).flatten = W ∧
      ∀ V' k', (List.replicate k' V').flatten = V → k' = 1 := by
  classical
  have hex : ∃ n, ∃ V k, V.length = n ∧ (List.replicate k V).flatten = W :=
    ⟨W.length, W, 1, rfl, by simp⟩
  obtain ⟨V, k, hV, hVW⟩ := Nat.find_spec hex
  have hVne : V ≠ [] := by
    rintro rfl
    exact hW (by rw [← hVW, List.flatten_replicate_nil])
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      exact absurd (by simpa using hVW.symm : W = []) hW
    · exact h
  refine ⟨V, k, hk, hVW, fun V' k' h => ?_⟩
  rcases k' with _ | _ | k'
  · exact absurd (by simpa using h.symm : V = []) hVne
  · rfl
  · exfalso
    have hlen : V.length = (k' + 1 + 1) * V'.length := by rw [← h, length_flatten_replicate]
    have hV'ne : V'.length ≠ 0 := fun h0 =>
      hVne (List.length_eq_zero_iff.mp (by rw [hlen, h0, Nat.mul_zero]))
    have hmin := Nat.find_min' hex ⟨V', k * (k' + 1 + 1), rfl, by
      rw [← flatten_replicate_flatten_replicate, h, hVW]⟩
    rw [← hV, hlen] at hmin
    simp only [Nat.add_mul, Nat.one_mul] at hmin
    omega

end Lists

/-! ## Steps and closed walks -/

/-- **A step** (Paper IV (Resources) at main 556a49f3, Section 7.7, before Table 5): an index, read
as an instance entered at the position `entry` and left at the position `exit`. -/
structure Step (ι : Type u) where
  /-- The index. -/
  index : ι
  /-- The position at which the instance is entered. -/
  entry : Nat
  /-- The position at which the instance is left. -/
  exit : Nat

section Steps

variable (P : ι → Clause Symbol) (R : Symbol → Prop)

/-- **The steps of `P` on `R`** (Section 7.7): the pairs `(r, r')` of different positions on `R` of
one index. -/
def IsStep (s : Step ι) : Prop :=
  PositionOn P R s.index s.entry ∧ PositionOn P R s.index s.exit ∧ s.entry ≠ s.exit

/-- **The step graph of `P`** (Section 7.7): the steps, with an edge from `(r₁, r'₁)` to
`(r₂, r'₂)` when `r'₁` and `r₂` are partners, of complementary literals of a symbol in `R`. -/
def StepEdge (s s' : Step ι) : Prop :=
  IsStep P R s ∧ IsStep P R s' ∧ ∃ a b, literalAt P s.index s.exit = some a ∧
    literalAt P s'.index s'.entry = some b ∧ R a.symbol ∧ a.Complementary b

/-- **A closed walk of steps** of positive length (Section 7.7): a nonempty list of steps with an
edge of the step graph from each to the next and from the last to the first; that is, its cycle,
the list up to rotation (Mathlib's `Cycle`), is a chain of the step graph. -/
def IsClosedWalk (W : List (Step ι)) : Prop :=
  W ≠ [] ∧ (W : Cycle (Step ι)).Chain (StepEdge P R)

end Steps

/-! ## The matching of a closed walk -/

/-- The exit of the step at `i` of `W`, and `0` past its end. -/
def exitAt (W : List (Step ι)) (i : Nat) : Nat :=
  (W[i]?.map Step.exit).getD 0

/-- The entry of the step at `i` of `W`, and `0` past its end. -/
def entryAt (W : List (Step ι)) (i : Nat) : Nat :=
  (W[i]?.map Step.entry).getD 0

/-- The link of the matching of `W` from instance `i` to the next, cyclically: from the exit of the
step at `i` to the entry of the next step. -/
def walkLink (W : List (Step ι)) (i : Nat) : Link :=
  (⟨i, exitAt W i⟩, ⟨(i + 1) % W.length, entryAt W ((i + 1) % W.length)⟩)

/-- **The matching of a closed walk** (Section 7.7) of `n` steps: `n` instances, one of the index of
each step, with a link from each instance to the next, and from the last to the first, at the
positions that the steps give. -/
def walkMatching (W : List (Step ι)) : TranscendentalSyntax.Interaction ι where
  instances := W.map Step.index
  links := (List.range W.length).map (walkLink W)

section WalkMatchings

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {W : List (Step ι)}

/-- At a place `i` of `W` that holds the step `s`, `exitAt` is the exit of `s`. -/
theorem exitAt_eq {i : Nat} {s : Step ι} (h : W[i]? = some s) : exitAt W i = s.exit := by
  simp [exitAt, h]

/-- At a place `i` of `W` that holds the step `s`, `entryAt` is the entry of `s`. -/
theorem entryAt_eq {i : Nat} {s : Step ι} (h : W[i]? = some s) : entryAt W i = s.entry := by
  simp [entryAt, h]

/-- The links of the matching of `W` are the links `walkLink W i` for `i < W.length`. -/
theorem mem_walkMatching_links {l : Link} :
    l ∈ (walkMatching W).links ↔ ∃ i < W.length, walkLink W i = l := by
  simp [walkMatching]

/-- The matching of `W` has one instance for each step of `W`. -/
@[simp] theorem length_walkMatching_instances (W : List (Step ι)) :
    (walkMatching W).instances.length = W.length := by
  simp [walkMatching]

/-- Instance `i` of the matching of `W` is an instance of the index of the step at `i` of `W`. -/
theorem getElem?_walkMatching_instances (W : List (Step ι)) (i : Nat) :
    (walkMatching W).instances[i]? = W[i]?.map Step.index := by
  simp [walkMatching]

/-- The literal at an occurrence of the matching of `W` is that of the index of its step. -/
theorem literal_walkMatching (P : ι → Clause Symbol) {i : Nat} {s : Step ι} (h : W[i]? = some s)
    (p : Nat) : (walkMatching W).literal P ⟨i, p⟩ = literalAt P s.index p :=
  literal_eq_literalAt (by simp [walkMatching, h])

/-- In a closed walk, the step graph has an edge from the step at `i` to the next one around. -/
theorem IsClosedWalk.edge (hW : IsClosedWalk P R W) {i : Nat} (hi : i < W.length)
    {s s' : Step ι} (hs : W[i]? = some s) (hs' : W[(i + 1) % W.length]? = some s') :
    StepEdge P R s s' :=
  (cycle_chain_iff hW.1).mp hW.2 i hi s s' hs hs'

/-- Each element of a closed walk is a step of `P` on `R`. -/
theorem IsClosedWalk.isStep (hW : IsClosedWalk P R W) {i : Nat} {s : Step ι}
    (hs : W[i]? = some s) : IsStep P R s := by
  have hi := (List.getElem?_eq_some_iff.mp hs).1
  exact (hW.edge hi hs (List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)))).1

/-- **Copies of a closed walk** form a closed walk. -/
theorem IsClosedWalk.replicate (hW : IsClosedWalk P R W) {k : Nat} (hk : 0 < k) :
    IsClosedWalk P R (List.replicate k W).flatten := by
  have hn : 0 < W.length := List.length_pos_iff.mpr hW.1
  have hkn : 0 < k * W.length := Nat.mul_pos hk hn
  have hne : (List.replicate k W).flatten ≠ [] := by
    rw [← List.length_pos_iff, length_flatten_replicate]
    exact hkn
  refine ⟨hne, (cycle_chain_iff hne).mpr fun i hi x y hx hy => ?_⟩
  rw [length_flatten_replicate] at hi hy
  rw [getElem?_flatten_replicate W hi] at hx
  rw [getElem?_flatten_replicate W (Nat.mod_lt _ hkn), Nat.mod_mod_of_dvd _ (Dvd.intro_left k rfl),
    ← Nat.mod_add_mod] at hy
  exact hW.edge (Nat.mod_lt _ hn) hx hy

/-- **A closed walk of copies** is copies of a closed walk. -/
theorem IsClosedWalk.of_replicate {V : List (Step ι)} {k : Nat} (hk : 0 < k)
    (h : IsClosedWalk P R (List.replicate k V).flatten) : IsClosedWalk P R V := by
  have hV : V ≠ [] := by
    rintro rfl
    exact h.1 List.flatten_replicate_nil
  have hn : 0 < V.length := List.length_pos_iff.mpr hV
  have hkn : 0 < k * V.length := Nat.mul_pos hk hn
  refine ⟨hV, (cycle_chain_iff hV).mpr fun i hi x y hx hy => ?_⟩
  have hi' : i < k * V.length := lt_of_lt_of_le hi (Nat.le_mul_of_pos_left _ hk)
  have hx' : (List.replicate k V).flatten[i]? = some x := by
    rw [getElem?_flatten_replicate V hi', Nat.mod_eq_of_lt hi]
    exact hx
  have hy' : (List.replicate k V).flatten[(i + 1) % (List.replicate k V).flatten.length]? =
      some y := by
    rw [length_flatten_replicate, getElem?_flatten_replicate V (Nat.mod_lt _ hkn),
      Nat.mod_mod_of_dvd _ (Dvd.intro_left k rfl)]
    exact hy
  exact h.edge (by rw [length_flatten_replicate]; exact hi') hx' hy'

/-- **The matching of a closed walk is a matching** (Section 7.7): its links join partners, and they
are disjoint, as the two positions of a step differ. -/
theorem isMatching_walkMatching (hW : IsClosedWalk P R W) : IsMatching P R (walkMatching W) := by
  have hn : 0 < W.length := List.length_pos_iff.mpr hW.1
  have hget : ∀ i < W.length, ∃ s, W[i]? = some s := fun i hi =>
    ⟨_, List.getElem?_eq_getElem hi⟩
  have hne : ∀ i < W.length, entryAt W i ≠ exitAt W i := by
    intro i hi
    obtain ⟨s, hs⟩ := hget i hi
    rw [entryAt_eq hs, exitAt_eq hs]
    exact (hW.isStep hs).2.2
  constructor
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_walkMatching_links.mp hl
    obtain ⟨s, hs⟩ := hget i hi
    obtain ⟨s', hs'⟩ := hget _ (Nat.mod_lt (i + 1) hn)
    obtain ⟨-, -, a, b, ha, hb, hR, hab⟩ := hW.edge hi hs hs'
    refine ⟨a, b, ?_, ?_, hR, hab⟩
    · rw [walkLink, literal_walkMatching P hs, exitAt_eq hs]
      exact ha
    · rw [walkLink, literal_walkMatching P hs', entryAt_eq hs']
      exact hb
  · rw [Interaction.endpoints_nodup_iff]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_walkMatching_links.mp hl
      intro h
      have h₁ : i = (i + 1) % W.length := congrArg Occurrence.inst h
      have h₂ : exitAt W i = entryAt W ((i + 1) % W.length) := congrArg Occurrence.pos h
      rw [← h₁] at h₂
      exact hne i hi h₂.symm
    · show List.Pairwise _ ((List.range W.length).map (walkLink W))
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro i i' hi hi' hlt
      rw [List.mem_range] at hi hi'
      have e₁ : (i + 1) % W.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have h₁ : i = i' := congrArg Occurrence.inst h
        omega
      · have h₁ : i = (i' + 1) % W.length := congrArg Occurrence.inst h
        have h₂ : exitAt W i = entryAt W ((i' + 1) % W.length) := congrArg Occurrence.pos h
        rw [← h₁] at h₂
        exact hne i hi h₂.symm
      · have h₁ : (i + 1) % W.length = i' := congrArg Occurrence.inst h
        have h₂ : entryAt W ((i + 1) % W.length) = exitAt W i' := congrArg Occurrence.pos h
        rw [h₁] at h₂
        exact hne i' hi' h₂
      · have h₁ : (i + 1) % W.length = (i' + 1) % W.length := congrArg Occurrence.inst h
        rw [e₁] at h₁
        rcases Nat.lt_or_ge (i' + 1) W.length with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h₁
          omega
        · rw [show i' + 1 = W.length by omega, Nat.mod_self] at h₁
          omega

/-- **The matching of a closed walk is connected**: each instance is linked to the next. -/
theorem connected_walkMatching (hW : W ≠ []) : Connected (walkMatching W) := by
  refine ⟨by simpa [walkMatching] using hW, fun n hn => ?_⟩
  rw [length_walkMatching_instances] at hn
  induction n with
  | zero => exact .refl 0
  | succ n ih =>
    refine .tail (ih (by omega))
      ⟨walkLink W n, mem_walkMatching_links.mpr ⟨n, by omega, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
    exact Nat.mod_eq_of_lt hn

/-- **The matching of a closed walk has cycle rank `1`**: as many links as instances. -/
theorem cycleRank_walkMatching (W : List (Step ι)) : cycleRank (walkMatching W) = 1 := by
  simp [cycleRank, walkMatching]

end WalkMatchings

/-! ## Rotations -/

/-- A rotation by `r` read back: `((i + r) % n + (n - r % n)) % n = i` for `i < n`. -/
theorem add_mod_add_sub_mod {n r i : Nat} (hn : 0 < n) (hi : i < n) :
    ((i + r) % n + (n - r % n)) % n = i := by
  have hr := Nat.mod_add_div r n
  have hr' := Nat.mod_lt r hn
  rw [Nat.mod_add_mod, show i + r + (n - r % n) = i + n + n * (r / n) by omega,
    Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- A rotation by `r` reaches every place: every `j < n` is `(i + r) % n` for
`i = (j + (n - r % n)) % n`. -/
theorem add_sub_mod_add_mod {n r j : Nat} (hn : 0 < n) (hj : j < n) :
    ((j + (n - r % n)) % n + r) % n = j := by
  have hr := Nat.mod_add_div r n
  have hr' := Nat.mod_lt r hn
  rw [Nat.mod_add_mod, show j + (n - r % n) + r = j + n + n * (r / n) by omega,
    Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- **The matching of a closed walk read from another step**: the matchings of a list and of its
rotations are isomorphic, instance `i` of the rotation by `r` going to instance `(i + r) % n` of
the list. So the matching of a cycle of the step graph, a closed walk taken up to rotation, is
defined up to isomorphism. -/
theorem isomorphic_walkMatching_rotate (W : List (Step ι)) (r : Nat) :
    (walkMatching (W.rotate r)).Isomorphic (walkMatching W) := by
  rcases Nat.eq_zero_or_pos W.length with h0 | hn
  · rw [List.length_eq_zero_iff.mp h0, List.rotate_nil]
    exact Interaction.Isomorphic.refl _
  have hrot : ∀ i < W.length, (W.rotate r)[i]? = W[(i + r) % W.length]? := fun i hi =>
    List.getElem?_rotate hi
  have hinv : ∀ i < W.length, ((i + r) % W.length + (W.length - r % W.length)) % W.length = i :=
    fun _ hi => add_mod_add_sub_mod hn hi
  let xs : List Nat := (List.range W.length).map fun i => (i + r) % W.length
  have hxslen : xs.length = W.length := by simp [xs]
  have hxs : ∀ i < W.length, Interaction.listMap xs i = (i + r) % W.length := fun i hi => by
    simp [Interaction.listMap, xs, List.getElem?_range hi]
  have hlink : ∀ i < W.length,
      (walkLink (W.rotate r) i).1.relabel (Interaction.listMap xs) =
          (walkLink W ((i + r) % W.length)).1 ∧
        (walkLink (W.rotate r) i).2.relabel (Interaction.listMap xs) =
          (walkLink W ((i + r) % W.length)).2 := by
    intro i hi
    have hi₂ : (i + 1) % W.length < W.length := Nat.mod_lt _ hn
    have e₁ : ((i + 1) % W.length + r) % W.length = ((i + r) % W.length + 1) % W.length := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
    refine ⟨Occurrence.eq_mk ?_ ?_, Occurrence.eq_mk ?_ ?_⟩
    · simp only [walkLink, Occurrence.relabel_inst]
      exact hxs i hi
    · simp only [walkLink, Occurrence.relabel_pos, exitAt, hrot i hi]
    · simp only [walkLink, Occurrence.relabel_inst, List.length_rotate]
      rw [hxs _ hi₂, e₁]
    · simp only [walkLink, Occurrence.relabel_pos, entryAt, List.length_rotate, hrot _ hi₂, e₁]
  refine Interaction.isomorphic_of_instances xs (by simp [xs, walkMatching]) ?_ ?_ ?_ ?_ ?_ ?_
  · refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    rw [← hinv i hi, ← hinv j hj, h]
  · intro m hm
    rw [length_walkMatching_instances] at hm
    refine List.mem_map.mpr ⟨(m + (W.length - r % W.length)) % W.length,
      List.mem_range.mpr (Nat.mod_lt _ hn), add_sub_mod_add_mod hn hm⟩
  · intro i hi
    rw [hxslen] at hi
    rw [hxs i hi, getElem?_walkMatching_instances, getElem?_walkMatching_instances, hrot i hi]
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_walkMatching_links.mp hl
    rw [List.length_rotate] at hi
    simp only [walkLink, hxslen, List.length_rotate]
    exact ⟨hi, Nat.mod_lt _ hn⟩
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_walkMatching_links.mp hl
    rw [List.length_rotate] at hi
    rw [(hlink i hi).1, (hlink i hi).2]
    exact Or.inl (mem_walkMatching_links.mpr ⟨_, Nat.mod_lt _ hn, rfl⟩)
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := mem_walkMatching_links.mp hl
    have hi : (j + (W.length - r % W.length)) % W.length < W.length := Nat.mod_lt _ hn
    refine ⟨walkLink (W.rotate r) ((j + (W.length - r % W.length)) % W.length),
      mem_walkMatching_links.mpr ⟨_, by rw [List.length_rotate]; exact hi, rfl⟩, Or.inl ?_⟩
    rw [(hlink _ hi).1, (hlink _ hi).2, add_sub_mod_add_mod hn hj]
    exact ⟨rfl, rfl⟩

/-! ## Ground unifiers along isomorphisms and around copies -/

section GroundUnifiers

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- **Isomorphic matchings have the same ground unifiers**, up to the renaming of the variables of
each instance to those of its image, within the same height. -/
theorem HasGroundUnifier.of_iso {Γ Γ' : TranscendentalSyntax.Interaction ι}
    (e : Interaction.Iso Γ Γ') {d : Nat} (h : HasGroundUnifier P R Γ' d) :
    HasGroundUnifier P R Γ d := by
  obtain ⟨σ, hσ, hg, hh⟩ := h
  refine ⟨fun v => σ (renameSlots e.toFun v), e.solves_rename P hσ, fun x y => hg _ y, ?_⟩
  intro o a ha hR
  have hlt := Interaction.inst_lt_of_literal_eq_some ha
  have h' := hh (o.relabel e.toFun) a (by rw [e.literal_relabel P hlt]; exact ha) hR
  rw [Term.subst_rename] at h' ⊢
  simpa only [renameSlots_slot, Occurrence.relabel_inst] using h'

/-- The matchings of a list and of its rotations have the same ground unifiers up to renaming,
within the same heights. -/
theorem hasGroundUnifier_walkMatching_rotate_iff {W : List (Step ι)} {r d : Nat} :
    HasGroundUnifier P R (walkMatching (W.rotate r)) d ↔ HasGroundUnifier P R (walkMatching W) d :=
  (isomorphic_walkMatching_rotate W r).elim fun e => ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

/-- The matchings of a list and of its rotations are solvable together. -/
theorem solvable_walkMatching_rotate_iff {W : List (Step ι)} {r : Nat} :
    (walkMatching (W.rotate r)).Solvable P ↔ (walkMatching W).Solvable P :=
  (isomorphic_walkMatching_rotate W r).elim fun e => e.solvable_iff P

/-- **Repetition** (Proposition 7.17(3)): a ground unifier of the matching of `W`, repeated, is a
ground unifier of the matching of `k` copies of `W` within the same height. The variable `x` of
instance `i` takes the value of the variable `x` of instance `i % |W|`, the core's `coverSubst`. -/
theorem HasGroundUnifier.walkMatching_replicate {W : List (Step ι)} {d k : Nat}
    (h : HasGroundUnifier P R (walkMatching W) d) :
    HasGroundUnifier P R (walkMatching (List.replicate k W).flatten) d := by
  obtain ⟨σ, hσ, hg, hh⟩ := h
  set m := W.length with hm
  set W' := (List.replicate k W).flatten with hW'
  have hlen : W'.length = k * m := length_flatten_replicate W k
  have hget : ∀ i < k * m, W'[i]? = W[i % m]? := fun i hi => getElem?_flatten_replicate W hi
  have hlit : ∀ o : Occurrence, o.inst < k * m →
      (walkMatching W').literal P o = (walkMatching W).literal P ⟨o.inst % m, o.pos⟩ := by
    intro o ho
    simp only [Interaction.literal, Interaction.item, getElem?_walkMatching_instances,
      hget o.inst ho]
  have hterm : ∀ (t : Term Symbol) (i : Nat),
      (t.rename (slot i)).subst (Interaction.coverSubst m σ) = (t.rename (slot (i % m))).subst σ :=
    fun t i => by simp only [Term.subst_rename, Interaction.coverSubst_slot]
  have harg : ∀ o : Occurrence, o.inst < k * m → ∀ s, (walkMatching W').argument P o = some s →
      ∃ s₀, (walkMatching W).argument P ⟨o.inst % m, o.pos⟩ = some s₀ ∧
        s.subst (Interaction.coverSubst m σ) = s₀.subst σ := by
    intro o ho s hs
    obtain ⟨a, ha, rfl⟩ := Interaction.argument_eq_some.mp hs
    refine ⟨a.arg.rename (slot (o.inst % m)), ?_, hterm _ _⟩
    rw [hlit o ho] at ha
    simp [Interaction.argument, ha]
  refine ⟨Interaction.coverSubst m σ, ?_, fun x y => hg _ y, ?_⟩
  · rw [Interaction.solves_equations_iff] at hσ ⊢
    intro l hl s t hs ht
    obtain ⟨i, hi, rfl⟩ := mem_walkMatching_links.mp hl
    rw [hlen] at hi
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hi; omega
    have hi₂ : (i + 1) % (k * m) < k * m := Nat.mod_lt _ (by omega)
    obtain ⟨s₀, hs₀, es⟩ := harg _ hi s hs
    obtain ⟨t₀, ht₀, et⟩ := harg _ (by simp only [walkLink, hlen]; exact hi₂) t ht
    rw [es, et]
    refine hσ (walkLink W (i % m)) (mem_walkMatching_links.mpr ⟨i % m, Nat.mod_lt _ hm0, rfl⟩)
      s₀ t₀ ?_ ?_
    · have hx : exitAt W' i = exitAt W (i % m) := by simp only [exitAt, hget i hi]
      simpa only [walkLink, hlen, hx] using hs₀
    · have hmod : (i + 1) % (k * m) % m = (i % m + 1) % m := by
        rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left k rfl), Nat.mod_add_mod]
      have hx : entryAt W' ((i + 1) % (k * m)) = entryAt W ((i % m + 1) % m) := by
        simp only [entryAt, hget _ hi₂, hmod]
      simpa only [walkLink, hlen, hx, hmod, ← hm] using ht₀
  · intro o a ha hR
    have ho : o.inst < k * m := by
      have := Interaction.inst_lt_of_literal_eq_some ha
      rwa [length_walkMatching_instances, hlen] at this
    rw [hterm]
    exact hh ⟨o.inst % m, o.pos⟩ a (by rw [← hlit o ho]; exact ha) hR

end GroundUnifiers

/-! ## The connected matchings of cycle rank one -/

section CycleRankOne

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}

/-- The two ends of a link are partners, in either order. -/
theorem IsMatching.partners_of_linked (hΓ : IsMatching P R Γ) {o o' : Occurrence}
    (h : Γ.Linked o o') :
    ∃ a b, Γ.literal P o = some a ∧ Γ.literal P o' = some b ∧ R a.symbol ∧ a.Complementary b := by
  rcases h with h | h
  · exact hΓ.partners _ h
  · obtain ⟨a, b, ha, hb, hR, hab⟩ := hΓ.partners _ h
    exact ⟨b, a, hb, ha, hab.2.1 ▸ hR, hab.symm⟩

/-- **At most two linked occurrences per instance**, when each index has at most two positions on
`R`: two linked occurrences of the instance of a third, both different from it, are equal. -/
theorem IsMatching.eq_of_mem_endpoints (h2 : ∀ j, (positionsOnR P R j).card ≤ 2)
    (hΓ : IsMatching P R Γ) {o o' o'' : Occurrence} (ho : o ∈ Γ.endpoints)
    (ho' : o' ∈ Γ.endpoints) (ho'' : o'' ∈ Γ.endpoints) (h' : o'.inst = o.inst)
    (h'' : o''.inst = o.inst) (hne' : o' ≠ o) (hne'' : o'' ≠ o) : o'' = o' := by
  classical
  obtain ⟨j, hj, hp⟩ := hΓ.positionOn_of_mem_endpoints ho
  obtain ⟨j', hj', hp'⟩ := hΓ.positionOn_of_mem_endpoints ho'
  obtain ⟨j'', hj'', hp''⟩ := hΓ.positionOn_of_mem_endpoints ho''
  rw [h', hj, Option.some.injEq] at hj'
  rw [h'', hj, Option.some.injEq] at hj''
  rw [← hj'] at hp'
  rw [← hj''] at hp''
  by_contra hne
  have d₁ : o.pos ≠ o'.pos := fun e => hne' (Occurrence.eq_mk h' e.symm)
  have d₂ : o.pos ≠ o''.pos := fun e => hne'' (Occurrence.eq_mk h'' e.symm)
  have d₃ : o'.pos ≠ o''.pos := fun e => hne (Occurrence.eq_mk (h''.trans h'.symm) e.symm)
  have hsub : ({o.pos, o'.pos, o''.pos} : Finset Nat) ⊆ positionsOnR P R j := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem_positionsOnR.mpr hp
    · exact mem_positionsOnR.mpr hp'
    · exact mem_positionsOnR.mpr hp''
  have hcard : ({o.pos, o'.pos, o''.pos} : Finset Nat).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [d₁, d₂]), Finset.card_pair d₃]
  have h₁ := Finset.card_le_card hsub
  have h₂ := h2 j
  omega

/-- **Counting the linked occurrences** (the proof of Proposition 7.17(3)): when each index has at
most two positions on `R`, a matching of cycle rank `1` has two linked occurrences at each instance,
and every occurrence on `R` of an instance is linked. Its links are as many as its instances, so
its linked occurrences, all different, are twice as many, and each instance has at most two. -/
theorem IsMatching.endpoints_of_cycleRank (h2 : ∀ j, (positionsOnR P R j).card ≤ 2)
    (hΓ : IsMatching P R Γ) (hr : cycleRank Γ = 1) :
    (∀ n < Γ.instances.length, ∃ o ∈ Γ.endpoints, o.inst = n) ∧
      (∀ o ∈ Γ.endpoints, ∃ o' ∈ Γ.endpoints, o'.inst = o.inst ∧ o' ≠ o) ∧
      ∀ o a, Γ.literal P o = some a → R a.symbol → o ∈ Γ.endpoints := by
  classical
  have hlen : Γ.links.length = Γ.instances.length := by
    unfold cycleRank at hr
    omega
  set S := Γ.endpoints.toFinset with hS
  have hmem : ∀ o, o ∈ S ↔ o ∈ Γ.endpoints := fun o => List.mem_toFinset
  have hcard : S.card = 2 * Γ.instances.length := by
    rw [hS, List.toFinset_card_of_nodup hΓ.disjoint, Interaction.length_endpoints, hlen]
  have hlt : ∀ o ∈ Γ.endpoints, o.inst < Γ.instances.length := fun o ho => by
    obtain ⟨j, hj, -⟩ := hΓ.positionOn_of_mem_endpoints ho
    exact (List.getElem?_eq_some_iff.mp hj).1
  have hpos : ∀ n (hn : n < Γ.instances.length), ∀ o ∈ S.filter (fun o => o.inst = n),
      o.pos ∈ positionsOnR P R Γ.instances[n] := by
    intro n hn o ho
    rw [Finset.mem_filter, hmem] at ho
    obtain ⟨j, hj, hp⟩ := hΓ.positionOn_of_mem_endpoints ho.1
    rw [ho.2, List.getElem?_eq_getElem hn, Option.some.injEq] at hj
    rw [mem_positionsOnR, hj]
    exact hp
  have hinj : ∀ n, Set.InjOn Occurrence.pos ↑(S.filter fun o => o.inst = n) := by
    intro n o ho o' ho' he
    rw [Finset.mem_coe, Finset.mem_filter] at ho ho'
    exact Occurrence.eq_mk (ho.2.trans ho'.2.symm) he
  have hle : ∀ n ∈ Finset.range Γ.instances.length, (S.filter fun o => o.inst = n).card ≤ 2 := by
    intro n hn
    have hn' := Finset.mem_range.mp hn
    exact (Finset.card_le_card_of_injOn Occurrence.pos (fun o ho => hpos n hn' o ho)
      (hinj n)).trans (h2 _)
  have hsum : ∑ n ∈ Finset.range Γ.instances.length, (S.filter fun o => o.inst = n).card =
      ∑ _n ∈ Finset.range Γ.instances.length, 2 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := Occurrence.inst)
        (t := Finset.range Γ.instances.length) (fun o ho =>
        Finset.mem_range.mpr (hlt o ((hmem o).mp ho))), hcard, Finset.sum_const,
      Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have htwo := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  refine ⟨fun n hn => ?_, fun o ho => ?_, fun o a ha hR => ?_⟩
  · have h₂ := htwo n (Finset.mem_range.mpr hn)
    obtain ⟨o, ho⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun o => o.inst = n).card)
    rw [Finset.mem_filter, hmem] at ho
    exact ⟨o, ho.1, ho.2⟩
  · have h₂ := htwo o.inst (Finset.mem_range.mpr (hlt o ho))
    obtain ⟨o', ho', hne⟩ :=
      Finset.exists_mem_ne (s := S.filter fun o' => o'.inst = o.inst) (by omega) o
    rw [Finset.mem_filter, hmem] at ho'
    exact ⟨o', ho'.1, ho'.2, hne⟩
  · have hn := Interaction.inst_lt_of_literal_eq_some ha
    have h₂ := htwo o.inst (Finset.mem_range.mpr hn)
    have hp : o.pos ∈ positionsOnR P R Γ.instances[o.inst] := by
      rw [mem_positionsOnR]
      refine ⟨a, ?_, hR⟩
      rw [← literal_eq_literalAt (List.getElem?_eq_getElem hn)]
      exact ha
    have himg : (S.filter fun o' => o'.inst = o.inst).image Occurrence.pos =
        positionsOnR P R Γ.instances[o.inst] := by
      refine Finset.eq_of_subset_of_card_le (fun p hp' => ?_) ?_
      · obtain ⟨o', ho', rfl⟩ := Finset.mem_image.mp hp'
        exact hpos _ hn o' ho'
      · rw [Finset.card_image_of_injOn (hinj _), h₂]
        exact h2 _
    rw [← himg] at hp
    obtain ⟨o', ho', he⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_filter, hmem] at ho'
    have e : o' = o := Occurrence.eq_mk ho'.2 he
    rw [← e]
    exact ho'.1

/-- **The matching of a cycle, read as a closed walk** (Proposition 7.17(3)): when each index has at
most two positions on `R`, a connected matching of cycle rank `1` is isomorphic to the matching of
a closed walk of steps. Its linked occurrences carry two involutions without fixed points: to the
occurrence linked to one, and to the other occurrence of its instance; the walk is read off the
cycle of their composite, a permutation, through an occurrence of the first instance. -/
theorem exists_closedWalk_of_cycleRank (h2 : ∀ j, (positionsOnR P R j).card ≤ 2)
    (hΓ : IsMatching P R Γ) (hc : Connected Γ) (hr : cycleRank Γ = 1) :
    ∃ W, IsClosedWalk P R W ∧ (walkMatching W).Isomorphic Γ := by
  classical
  obtain ⟨hex, hoth, -⟩ := hΓ.endpoints_of_cycleRank h2 hr
  have hlt : ∀ o ∈ Γ.endpoints, o.inst < Γ.instances.length := fun o ho => by
    obtain ⟨j, hj, -⟩ := hΓ.positionOn_of_mem_endpoints ho
    exact (List.getElem?_eq_some_iff.mp hj).1
  have : Nonempty Occurrence := ⟨⟨0, 0⟩⟩
  have hlinked : ∀ o ∈ Γ.endpoints, ∃ o', Γ.Linked o o' := fun o ho =>
    Interaction.exists_linked_of_mem_endpoints ho
  choose! partner hpartner using hlinked
  choose! other hother_mem hother_inst hother_ne using hoth
  -- the occurrence linked to one
  have hp_mem : ∀ o ∈ Γ.endpoints, partner o ∈ Γ.endpoints := fun o ho =>
    (hpartner o ho).right_mem_endpoints
  have hp_eq : ∀ o ∈ Γ.endpoints, ∀ o', Γ.Linked o o' → o' = partner o := fun o ho o' h =>
    Interaction.Linked.eq_of_linked hΓ.disjoint h (hpartner o ho)
  have hp_inv : ∀ o ∈ Γ.endpoints, partner (partner o) = o := fun o ho =>
    (hp_eq _ (hp_mem o ho) o (hpartner o ho).symm).symm
  have hp_ne : ∀ o ∈ Γ.endpoints, partner o ≠ o := fun o ho h => by
    have hl := hpartner o ho
    rw [h] at hl
    rcases hl with hl | hl <;>
      exact (Interaction.endpoints_nodup_iff.mp hΓ.disjoint).1 _ hl rfl
  -- the other occurrence of its instance
  have ho_eq : ∀ o ∈ Γ.endpoints, ∀ o' ∈ Γ.endpoints, o'.inst = o.inst → o' = o ∨ o' = other o := by
    intro o ho o' ho' hi
    by_cases h : o' = o
    · exact Or.inl h
    · exact Or.inr (hΓ.eq_of_mem_endpoints h2 ho (hother_mem o ho) ho' (hother_inst o ho) hi
        (hother_ne o ho) h)
  have ho_inv : ∀ o ∈ Γ.endpoints, other (other o) = o := by
    intro o ho
    have h₁ := hother_mem o ho
    rcases ho_eq o ho _ (hother_mem _ h₁) ((hother_inst _ h₁).trans (hother_inst o ho)) with
      h | h
    · exact h
    · exact absurd h (hother_ne _ h₁)
  -- the two involutions and their composite, on the linked occurrences
  let E := {o : Occurrence // o ∈ Γ.endpoints}
  let pf : E → E := fun x => ⟨partner x.1, hp_mem x.1 x.2⟩
  let of : E → E := fun x => ⟨other x.1, hother_mem x.1 x.2⟩
  have pf_inv : Function.Involutive pf := fun x => Subtype.ext (hp_inv x.1 x.2)
  have of_inv : Function.Involutive of := fun x => Subtype.ext (ho_inv x.1 x.2)
  let π : Equiv.Perm E := pf_inv.toPerm
  let τ : Equiv.Perm E := of_inv.toPerm
  let s : Equiv.Perm E := τ * π
  have hτ_inv : τ⁻¹ = τ := Function.Involutive.toPerm_symm of_inv
  have hπ_inv : π⁻¹ = π := Function.Involutive.toPerm_symm pf_inv
  have hs_inv : s⁻¹ = π * τ := by
    show (τ * π)⁻¹ = π * τ
    rw [mul_inv_rev, hτ_inv, hπ_inv]
  -- the other occurrence conjugates `s` to its inverse
  have hconj : τ * s * τ⁻¹ = s⁻¹ := by
    rw [hτ_inv, hs_inv]
    exact Equiv.ext fun x => of_inv (pf (of x))
  have hz : ∀ (k : ℤ) (x : E), τ ((s ^ k) x) = (s ^ (-k)) (τ x) := by
    intro k x
    have h := congrArg (· ^ k) hconj
    simp only [conj_zpow, inv_zpow'] at h
    have h' := mul_inv_eq_iff_eq_mul.mp h
    exact DFunLike.congr_fun h' x
  have hpow : ∀ (a b : ℤ) (x : E), (s ^ a) ((s ^ b) x) = (s ^ (a + b)) x := fun a b x => by
    rw [zpow_add, Equiv.Perm.mul_apply]
  -- no linked occurrence lies in the cycle of `s` of the other occurrence of its instance
  have hnot : ∀ x : E, ¬ s.SameCycle x (τ x) := by
    rintro x ⟨k, hk⟩
    obtain ⟨t, rfl | rfl⟩ := Int.even_or_odd' k
    · apply hother_ne ((s ^ t) x).1 ((s ^ t) x).2
      have e : τ ((s ^ t) x) = (s ^ t) x := by
        rw [hz, ← hk, hpow, show -t + 2 * t = t by omega]
      exact congrArg Subtype.val e
    · apply hp_ne ((s ^ t) x).1 ((s ^ t) x).2
      have e : τ ((s ^ t) x) = τ (π ((s ^ t) x)) := by
        rw [hz, ← hk, hpow, show -t + (2 * t + 1) = 1 + t by omega, ← hpow, zpow_one]
        rfl
      exact (congrArg Subtype.val (τ.injective e)).symm
  -- the cycle of `s` through an occurrence of the first instance
  have hL : 0 < Γ.instances.length := List.length_pos_iff.mpr hc.1
  obtain ⟨o₀, ho₀, ho₀i⟩ := hex 0 hL
  let q₀ : E := ⟨o₀, ho₀⟩
  have hs_apply : ∀ x : E, (s x).1 = other (partner x.1) := fun _ => rfl
  have hs_inv_apply : ∀ x : E, (s⁻¹ x).1 = partner (other x.1) := fun x => by
    rw [hs_inv]
    rfl
  have hclosed' : ∀ a n, Γ.Reaches a n → (∃ q : E, s.SameCycle q₀ q ∧ q.1.inst = a) →
      ∃ q : E, s.SameCycle q₀ q ∧ q.1.inst = n := by
    intro a n hn
    induction hn with
    | refl => exact id
    | tail _ hadj ih =>
      intro ha
      obtain ⟨q, hq, hqi⟩ := ih ha
      have key : ∀ e₁ e₂, Γ.Linked e₁ e₂ → e₁.inst = q.1.inst →
          ∃ q' : E, s.SameCycle q₀ q' ∧ q'.1.inst = e₂.inst := by
        intro e₁ e₂ hlink he₁
        have he₁m : e₁ ∈ Γ.endpoints := hlink.left_mem_endpoints
        rw [hp_eq e₁ he₁m e₂ hlink]
        rcases ho_eq q.1 q.2 e₁ he₁m he₁ with h | h
        · refine ⟨s q, Equiv.Perm.sameCycle_apply_right.mpr hq, ?_⟩
          rw [hs_apply, h]
          exact hother_inst _ (hp_mem _ q.2)
        · refine ⟨s⁻¹ q, ?_, ?_⟩
          · refine Equiv.Perm.sameCycle_apply_right.mp ?_
            rwa [show s (s⁻¹ q) = q from Equiv.apply_symm_apply s q]
          · rw [hs_inv_apply, h]
      obtain ⟨l, hl, hl'⟩ := hadj
      rcases hl' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨q', hq', hq'i⟩ := key l.1 l.2 (Or.inl hl) (h₁.trans hqi.symm)
        exact ⟨q', hq', hq'i.trans h₂⟩
      · obtain ⟨q', hq', hq'i⟩ := key l.2 l.1 (Or.inr hl) (h₂.trans hqi.symm)
        exact ⟨q', hq', hq'i.trans h₁⟩
  have hclosed : ∀ n, Γ.Reaches 0 n → ∃ q : E, s.SameCycle q₀ q ∧ q.1.inst = n := fun n hn =>
    hclosed' 0 n hn ⟨q₀, Equiv.Perm.SameCycle.refl _ _, ho₀i⟩
  have huniq : ∀ q q' : E, s.SameCycle q₀ q → s.SameCycle q₀ q' → q.1.inst = q'.1.inst →
      q = q' := by
    intro q q' hq hq' he
    rcases ho_eq q.1 q.2 q'.1 q'.2 he.symm with h | h
    · exact (Subtype.ext h).symm
    · exfalso
      have e : q' = τ q := Subtype.ext h
      exact hnot q (e ▸ hq.symm.trans hq')
  -- its least period
  obtain ⟨m, hm_def⟩ : ∃ m, m = Function.minimalPeriod s q₀ := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hm_def]
    exact Function.minimalPeriod_pos_of_mem_periodicPts (s.injective.mem_periodicPts q₀)
  have hiter : ∀ i : ℕ, (s ^ i) q₀ = (⇑s)^[i] q₀ := fun i => by
    rw [Equiv.Perm.iterate_eq_pow]
  have hmod : ∀ i : ℕ, (s ^ (i % m)) q₀ = (s ^ i) q₀ := fun i => by
    rw [hiter, hiter, hm_def, Function.iterate_mod_minimalPeriod_eq]
  have hinj : ∀ i < m, ∀ j < m, (s ^ i) q₀ = (s ^ j) q₀ → i = j := fun i hi j hj h =>
    Function.iterate_injOn_Iio_minimalPeriod (by rw [Set.mem_Iio, ← hm_def]; exact hi)
      (by rw [Set.mem_Iio, ← hm_def]; exact hj) (by
        show (⇑s)^[i] q₀ = (⇑s)^[j] q₀
        rw [← hiter, ← hiter]
        exact h)
  have hcyc : ∀ q : E, s.SameCycle q₀ q → ∃ i < m, (s ^ i) q₀ = q := by
    intro q hq
    obtain ⟨i, hi⟩ := hq.exists_nat_pow_eq
    exact ⟨i % m, Nat.mod_lt _ hm, (hmod i).trans hi⟩
  have hsucc : ∀ i : ℕ, (s ^ (i + 1)) q₀ = s ((s ^ i) q₀) := fun i => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  -- the walk
  let stepAt : E → Step ι := fun q => ⟨Γ.instances[q.1.inst]'(hlt _ q.2), (other q.1).pos, q.1.pos⟩
  let W : List (Step ι) := (List.range m).map fun i => stepAt ((s ^ i) q₀)
  let xs : List Nat := (List.range m).map fun i => ((s ^ i) q₀).1.inst
  have hWlen : W.length = m := by simp [W]
  have hWget : ∀ i < m, W[i]? = some (stepAt ((s ^ i) q₀)) := fun i hi => by
    simp [W, List.getElem?_range hi]
  have hxsget : ∀ i < m, xs[i]? = some ((s ^ i) q₀).1.inst := fun i hi => by
    simp [xs, List.getElem?_range hi]
  have hlit : ∀ q : E,
      literalAt P (Γ.instances[q.1.inst]'(hlt _ q.2)) q.1.pos = Γ.literal P q.1 := fun q =>
    (literal_eq_literalAt (List.getElem?_eq_getElem (hlt _ q.2))).symm
  have hstep : ∀ q : E, IsStep P R (stepAt q) := by
    intro q
    have hon : ∀ o (ho : o ∈ Γ.endpoints), o.inst = q.1.inst →
        PositionOn P R (Γ.instances[q.1.inst]'(hlt _ q.2)) o.pos := by
      intro o ho he
      obtain ⟨j, hj, hp⟩ := hΓ.positionOn_of_mem_endpoints ho
      rw [he, List.getElem?_eq_getElem (hlt _ q.2), Option.some.injEq] at hj
      rw [hj]
      exact hp
    refine ⟨hon _ (hother_mem _ q.2) (hother_inst _ q.2), hon _ q.2 rfl, fun e => ?_⟩
    exact hother_ne _ q.2 (Occurrence.eq_mk (hother_inst _ q.2) e)
  have hedge : ∀ q : E, StepEdge P R (stepAt q) (stepAt (s q)) := by
    intro q
    refine ⟨hstep q, hstep (s q), ?_⟩
    obtain ⟨a, b, ha, hb, hR, hab⟩ := hΓ.partners_of_linked (hpartner _ q.2)
    have e₁ : other (s q).1 = partner q.1 := by
      rw [hs_apply]
      exact ho_inv _ (hp_mem _ q.2)
    have hj : Γ.instances[(other (s q).1).inst]? = some (stepAt (s q)).index := by
      rw [hother_inst _ (s q).2]
      exact List.getElem?_eq_getElem _
    refine ⟨a, b, ?_, ?_, hR, hab⟩
    · show literalAt P (Γ.instances[q.1.inst]'(hlt _ q.2)) q.1.pos = some a
      rw [hlit q]
      exact ha
    · show literalAt P (stepAt (s q)).index (other (s q).1).pos = some b
      rw [← literal_eq_literalAt hj, e₁]
      exact hb
  have hstep_mod : ∀ i : ℕ, stepAt ((s ^ ((i + 1) % m)) q₀) = stepAt (s ((s ^ i) q₀)) := fun i => by
    rw [hmod, hsucc]
  have hW : IsClosedWalk P R W := by
    have hne : W ≠ [] := by
      rw [← List.length_pos_iff, hWlen]
      exact hm
    refine ⟨hne, (cycle_chain_iff hne).mpr fun i hi x y hx hy => ?_⟩
    rw [hWlen] at hi hy
    rw [hWget i hi, Option.some.injEq] at hx
    rw [hWget _ (Nat.mod_lt _ hm), Option.some.injEq, hstep_mod] at hy
    subst hx hy
    exact hedge _
  -- the ends of the links of the walk's matching, renumbered
  have hrel : ∀ i < m,
      (walkLink W i).1.relabel (Interaction.listMap xs) = ((s ^ i) q₀).1 ∧
        (walkLink W i).2.relabel (Interaction.listMap xs) = partner ((s ^ i) q₀).1 := by
    intro i hi
    have hxs : ∀ i < m, Interaction.listMap xs i = ((s ^ i) q₀).1.inst := fun i hi => by
      simp [Interaction.listMap, hxsget i hi]
    have hi₂ : (i + 1) % m < m := Nat.mod_lt _ hm
    refine ⟨?_, ?_⟩
    · refine Occurrence.eq_mk ?_ ?_
      · simp only [walkLink, Occurrence.relabel_inst]
        exact hxs i hi
      · simp only [walkLink, Occurrence.relabel_pos]
        rw [exitAt_eq (hWget i hi)]
    · have e₁ : (s ^ ((i + 1) % m)) q₀ = s ((s ^ i) q₀) := by rw [hmod, hsucc]
      refine Occurrence.eq_mk ?_ ?_
      · simp only [walkLink, Occurrence.relabel_inst, hWlen]
        rw [hxs _ hi₂, e₁, hs_apply]
        exact hother_inst _ (hp_mem _ ((s ^ i) q₀).2)
      · simp only [walkLink, Occurrence.relabel_pos, hWlen]
        rw [entryAt_eq (hWget _ hi₂), e₁]
        show (other (s ((s ^ i) q₀)).1).pos = (partner ((s ^ i) q₀).1).pos
        rw [hs_apply, ho_inv _ (hp_mem _ ((s ^ i) q₀).2)]
  -- every linked occurrence is on the cycle, or the other occurrence of an instance on it
  have hon : ∀ o ∈ Γ.endpoints, ∃ i < m, o = ((s ^ i) q₀).1 ∨ o = other ((s ^ i) q₀).1 := by
    intro o ho
    obtain ⟨q, hq, hqi⟩ := hclosed o.inst (hc.2 _ (hlt o ho))
    obtain ⟨i, hi, rfl⟩ := hcyc q hq
    exact ⟨i, hi, ho_eq _ ((s ^ i) q₀).2 o ho hqi.symm⟩
  refine ⟨W, hW, Interaction.isomorphic_of_instances xs (by simp [xs, W]) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    exact hinj i hi j hj (huniq _ _ ((Equiv.Perm.sameCycle_pow_right).mpr (.refl _ _))
      ((Equiv.Perm.sameCycle_pow_right).mpr (.refl _ _)) h)
  · intro n hn
    obtain ⟨q, hq, hqn⟩ := hclosed n (hc.2 n hn)
    obtain ⟨i, hi, rfl⟩ := hcyc q hq
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hqn⟩
  · intro i hi
    have hi' : i < m := by simpa [xs] using hi
    rw [Interaction.listMap_of_lt hi, getElem?_walkMatching_instances, hWget i hi',
      Option.map_some]
    have hx : xs[i] = ((s ^ i) q₀).1.inst := by simp [xs]
    rw [hx]
    exact List.getElem?_eq_getElem _
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_walkMatching_links.mp hl
    have hlen : xs.length = m := by simp [xs]
    rw [hWlen] at hi
    simp only [walkLink, hlen, hWlen]
    exact ⟨hi, Nat.mod_lt _ hm⟩
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_walkMatching_links.mp hl
    rw [hWlen] at hi
    rw [(hrel i hi).1, (hrel i hi).2]
    exact hpartner _ ((s ^ i) q₀).2
  · intro l hl
    have h₁ : l.1 ∈ Γ.endpoints := Interaction.mem_endpoints.mpr ⟨l, hl, Or.inl rfl⟩
    have hlink : Γ.Linked l.1 l.2 := Or.inl hl
    obtain ⟨i, hi, h | h⟩ := hon l.1 h₁
    · refine ⟨walkLink W i, mem_walkMatching_links.mpr ⟨i, by rw [hWlen]; exact hi, rfl⟩,
        Or.inl ⟨by rw [(hrel i hi).1, h], ?_⟩⟩
      rw [(hrel i hi).2, hp_eq _ h₁ _ hlink, h]
    · -- `l.1` is the other occurrence of the instance at `i`; `l.2` is on the cycle before it
      have hi' : (i + m - 1) % m < m := Nat.mod_lt _ hm
      have e₁ : s ((s ^ ((i + m - 1) % m)) q₀) = (s ^ i) q₀ := by
        rw [hmod (i + m - 1), ← hsucc, show i + m - 1 + 1 = i + m by omega, ← hmod (i + m),
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have e₂ : partner ((s ^ ((i + m - 1) % m)) q₀).1 = other ((s ^ i) q₀).1 := by
        rw [← e₁, hs_apply, ho_inv _ (hp_mem _ ((s ^ ((i + m - 1) % m)) q₀).2)]
      have e₃ : l.2 = ((s ^ ((i + m - 1) % m)) q₀).1 := by
        rw [hp_eq _ h₁ _ hlink, h, ← e₂, hp_inv _ ((s ^ ((i + m - 1) % m)) q₀).2]
      refine ⟨walkLink W ((i + m - 1) % m),
        mem_walkMatching_links.mpr ⟨_, by rw [hWlen]; exact hi', rfl⟩, Or.inr ⟨?_, ?_⟩⟩
      · rw [(hrel _ hi').2, e₂, h]
      · rw [(hrel _ hi').1, e₃]

/-- The matchings of closed walks are connected matchings of cycle rank `1`, and so are the
matchings isomorphic to them. -/
theorem connected_cycleRank_of_iso {W : List (Step ι)} (hΓ : IsMatching P R Γ)
    (hW : IsClosedWalk P R W) (e : Interaction.Iso (walkMatching W) Γ) :
    Connected Γ ∧ cycleRank Γ = 1 := by
  have hc := connected_walkMatching hW.1
  have hlen := e.instances_length_eq
  have hn : 0 < Γ.instances.length := by
    rw [← hlen, length_walkMatching_instances]
    exact List.length_pos_iff.mpr hW.1
  have hcon : Connected Γ := by
    refine ⟨List.length_pos_iff.mp hn, fun n hn' => ?_⟩
    have h₁ := (hc.2 _ (e.invFun_lt 0 hn)).symm.trans (hc.2 _ (e.invFun_lt n hn'))
    have h₂ := e.reaches h₁
    rwa [e.right_inv 0 hn, e.right_inv n hn'] at h₂
  refine ⟨hcon, ?_⟩
  have hp := e.endpoints_perm_of_admissible (P := P) (A := R)
    (admissible_iff.mpr ⟨isMatching_walkMatching hW, hc⟩) (admissible_iff.mpr ⟨hΓ, hcon⟩)
  have hl := hp.length_eq
  rw [List.length_map, Interaction.length_endpoints, Interaction.length_endpoints] at hl
  have hr := cycleRank_walkMatching W
  unfold cycleRank at hr ⊢
  omega

/-- **Proposition 7.17(3), first sentence** (RES-120): if each index has at most two positions on
`R`, the connected matchings of cycle rank `1` are the matchings whose graphs are cycles, read, as
in Section 7.7, as the matchings of closed walks of steps: a matching is connected of cycle rank `1`
exactly when it is isomorphic to the matching of a closed walk. -/
theorem connected_cycleRank_one_iff (h2 : ∀ j, (positionsOnR P R j).card ≤ 2)
    (hΓ : IsMatching P R Γ) :
    Connected Γ ∧ cycleRank Γ = 1 ↔ ∃ W, IsClosedWalk P R W ∧ Γ.Isomorphic (walkMatching W) := by
  constructor
  · rintro ⟨hc, hr⟩
    obtain ⟨W, hW, hiso⟩ := exists_closedWalk_of_cycleRank h2 hΓ hc hr
    exact ⟨W, hW, hiso.symm⟩
  · rintro ⟨W, hW, ⟨e⟩⟩
    exact connected_cycleRank_of_iso hΓ hW e.symm

/-- **Proposition 7.17(3) for (1)** (RES-120): let each index have at most two positions on `R`, let
`P` satisfy (H) on `R`, and let the matching of every closed walk of steps that is not several
copies of a shorter closed walk have a ground unifier within height `D`. Then `P` satisfies `H_d`
on `R` for `d = cycleRankBound P R D`, the `d` of Proposition 7.17(1). The symbol `z` plays the
paper's `nil`. -/
theorem satisfiesHeight_of_closedWalks [Fintype ι] (z : Symbol)
    (h2 : ∀ j, (positionsOnR P R j).card ≤ 2) (hH : SatisfiesH P R) {D : Nat}
    (hD : ∀ W, IsClosedWalk P R W → (∀ V k, (List.replicate k V).flatten = W → k = 1) →
      HasGroundUnifier P R (walkMatching W) D) :
    SatisfiesHeight P R (cycleRankBound P R D) := by
  refine satisfiesHeight_of_cycleRankOne z hH fun Γ hΓ hc hr => ?_
  obtain ⟨W, hW, ⟨e⟩⟩ := (connected_cycleRank_one_iff h2 hΓ).mp ⟨hc, hr⟩
  obtain ⟨V, k, hk, rfl, hV⟩ := exists_flatten_replicate_primitive hW.1
  exact ((hD V (hW.of_replicate hk) hV).walkMatching_replicate).of_iso e

/-- **Proposition 7.17(3) for (2)** (RES-120): if each index has at most two positions on `R`, a
finite programme satisfies `UH` on `R` exactly when it satisfies (H) on `R` and the least heights of
the matchings of the closed walks of steps that are not several copies of a shorter closed walk are
bounded. -/
theorem uniformHeight_iff_closedWalks [Fintype ι] [Nonempty Symbol]
    (h2 : ∀ j, (positionsOnR P R j).card ≤ 2) :
    UniformHeight P R ↔ SatisfiesH P R ∧ ∃ D, ∀ W, IsClosedWalk P R W →
      (∀ V k, (List.replicate k V).flatten = W → k = 1) →
        HasGroundUnifier P R (walkMatching W) D := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨hd.satisfiesH, d, fun W hW _ => hd _ (isMatching_walkMatching hW)⟩
  · rintro ⟨hH, D, hD⟩
    exact ⟨_, satisfiesHeight_of_closedWalks (Classical.arbitrary Symbol) h2 hH hD⟩

end CycleRankOne

end Matchings
end Contraction
