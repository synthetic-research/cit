import TranscendentalSyntaxMathlib.Width.WalkMatchings

/-!
# Disjoint cycles of steps

Row 10 of Table 5 of Theorem 7.12, "Decidable fragments" (RES-082), of Paper IV (Resources) at
main 556a49f3, Section 7.7, with the proof of Appendix A.6 ("Cycle rank one", proof of row 10):
(H) holds on `R` exactly when `H_d` does, for the `d = d_10(P)` of the proof.

* **Cycles of the step graph** (`IsStepCycle`, Section 7.7): closed walks of positive length that
  visit no step twice, taken up to rotation (Mathlib's `Cycle`). A list stands for a cycle exactly
  when it is a closed walk that visits no step twice (`isStepCycle_coe_iff`).
* **Row 10** (`DisjointStepCycles`): each index has at most two positions on `R`, and two different
  cycles of the step graph share no step.
* **Unique successors** (`DisjointStepCycles.eq_of_returns`): then a step has at most one successor
  from which a walk returns to it. From two, `u₁ ≠ u₂`, walks back to the step that visit no step
  twice (`exists_nodup_isChain`) give two cycles through it (`exists_cycle_through`), with
  different steps after it (`List.next`), against row 10.
* **Closed walks are copies of cycles** (`DisjointStepCycles.exists_replicate`): so a closed walk
  goes from each step to that successor, a map of the steps; read from its first step, it repeats
  with the least period `m` of that step under the map (Mathlib's `Function.minimalPeriod`), whose
  `m` steps are different, and it is `n / m` copies of the cycle they form.
* **The height `D_P`** (`cycleHeight`): the least `D` within which the matching of each cycle has
  a ground unifier, when it is solvable. The cycles are finitely many: the lists that stand for
  them are among the permutations of the sublists of the steps (`cycleList`, `mem_cycleList`).
  Each solvable matching has a ground unifier within some height
  (`exists_hasGroundUnifier_of_solvable`), so these matchings have ground unifiers within `D_P`
  (`cycleHeight_spec`); `D_P` is the largest of their least heights, or `0` if none is solvable
  (`cycleHeight_le`, `exists_cycleHeight_eq`).
  The matchings of the rotations of a list are isomorphic (`isomorphic_walkMatching_rotate`), so
  these heights belong to the cycles.
* **Row 10 of Theorem 7.12** (`DisjointStepCycles.satisfiesH_iff`): under row 10, (H) holds
  exactly when `H_d` does, for `d = d_10(P)`, the `d` of Proposition 7.17(1) for `D := D_P`
  (`disjointCyclesBound`). By Proposition 7.17(3) it suffices to bound the matchings of the closed
  walks that are not several copies of a shorter one, and these are cycles.

The decisions of membership in row 10 and of (H) on it, with `D_P` and `d_10(P)` computed from the
clauses, are in `Width/StepCycleDecision.lean`.

Uses, from the core: `Interaction.Solvable`, `occurrences`, `mem_occurrences_iff`,
`literal_eq_some`; `compose`, `Solves.compose`. From Mathlib: `Cycle` with `Cycle.Chain`,
`Cycle.Nodup`, `Cycle.coe_eq_coe`, `Cycle.chain_coe_cons`; `List.next` with
`List.isRotated_next_eq`, `List.next_cons_cons_eq`, `List.next_singleton`;
`Relation.ReflTransGen.head_induction_on`; `Classical.epsilon`; `Function.minimalPeriod` with
`IsPeriodicPt.minimalPeriod_pos`, `IsPeriodicPt.minimalPeriod_dvd`,
`iterate_mod_minimalPeriod_eq`, `iterate_injOn_Iio_minimalPeriod`; `List.subperm_of_subset`,
`List.sublists`, `List.permutations`; `Nat.sInf_mem`, `Nat.sInf_le`, `Nat.notMem_of_lt_sInf`. From
this package: `Width/WalkMatchings.lean` (`Step`, `IsStep`, `StepEdge`, `IsClosedWalk`,
`walkMatching`, `cycle_chain_iff`, `getElem?_flatten_replicate`, `length_flatten_replicate`,
`isMatching_walkMatching`, `satisfiesHeight_of_closedWalks`), `Width/CycleRankOne.lean`
(`positionsOnR`, `mem_positionsOnR`, `cycleRankBound`), `Width/Cells.lean` (`HasGroundUnifier`),
`Width/Matchings.lean` (`SatisfiesH`, `SatisfiesHeight`, `le_foldr_max`) and
`Unification/UnifierHeight.lean` (`absent_subst_symbol`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Walks that visit no vertex twice -/

section Walks

variable {α : Type*} {r : α → α → Prop}

/-- **A walk can be shortened to one that visits no vertex twice**: from a walk from `a` to `b`,
cut out the part between two visits of a vertex. -/
theorem exists_nodup_isChain {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ l : List α, (a :: l).IsChain r ∧ (a :: l).getLast (List.cons_ne_nil a l) = b ∧
      (a :: l).Nodup := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.isChain_singleton _, rfl, List.nodup_singleton _⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hch, hlast, hnd⟩ := ih
    by_cases ha : a ∈ c :: l
    · obtain ⟨s, t, hst⟩ := List.append_of_mem ha
      have key : ∀ (L : List α) (hL : L ≠ []), L = s ++ a :: t →
          L.getLast hL = (a :: t).getLast (List.cons_ne_nil a t) := by
        rintro L hL rfl
        exact List.getLast_append_of_ne_nil _ _
      refine ⟨t, ?_, ?_, ?_⟩
      · rw [hst] at hch
        exact hch.right_of_append
      · rw [← key (c :: l) (List.cons_ne_nil c l) hst]
        exact hlast
      · rw [hst] at hnd
        exact hnd.of_append_right
    · refine ⟨c :: l, List.isChain_cons_cons.mpr ⟨hac, hch⟩, ?_, List.nodup_cons.mpr ⟨ha, hnd⟩⟩
      rw [List.getLast_cons (List.cons_ne_nil c l)]
      exact hlast

/-- **A cycle through an edge that a walk closes**: from an edge from `u` to `v` and a walk back
from `v` to `u`, a list `u :: L` that visits no vertex twice, whose cycle is a chain of `r`, and in
which `v` comes after `u`. -/
theorem exists_cycle_through [DecidableEq α] {u v : α} (huv : r u v)
    (hvu : Relation.ReflTransGen r v u) :
    ∃ L : List α, (u :: L).Nodup ∧ (↑(u :: L) : Cycle α).Chain r ∧
      (u :: L).next u (List.mem_cons_self ..) = v := by
  obtain ⟨l, hch, hlast, hnd⟩ := exists_nodup_isChain hvu
  have hL : (v :: l).dropLast ++ [u] = v :: l := by
    have := List.dropLast_append_getLast (List.cons_ne_nil v l)
    rwa [hlast] at this
  refine ⟨(v :: l).dropLast, ?_, ?_, ?_⟩
  · have h' : ((v :: l).dropLast ++ [u]).Nodup := by
      rw [hL]
      exact hnd
    exact List.nodup_append_comm.mp h'
  · rw [Cycle.chain_coe_cons, hL]
    exact List.isChain_cons_cons.mpr ⟨huv, hch⟩
  · rcases l with _ | ⟨x, l'⟩
    · have e : v = u := hlast
      subst e
      exact List.next_singleton _ _ _
    · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil x l')]
      exact List.next_cons_cons_eq _ _ _ _

end Walks

/-! ## Cycles of the step graph and row 10 -/

section Cycles

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

variable (P R) in
/-- **A cycle of the step graph** (Paper IV (Resources) at main 556a49f3, Section 7.7, before
Table 5): a closed walk of positive length that visits no step twice, taken up to rotation
(Mathlib's `Cycle`); a loop is a cycle of one step. -/
def IsStepCycle (c : Cycle (Step ι)) : Prop :=
  c ≠ Cycle.nil ∧ c.Nodup ∧ c.Chain (StepEdge P R)

variable (P R) in
/-- **Row 10 of Table 5** (Theorem 7.12, RES-082, of Paper IV (Resources) at main 556a49f3): each
index has at most two positions on `R`, and two different cycles of the step graph share no
step. -/
def DisjointStepCycles : Prop :=
  (∀ j, (positionsOnR P R j).card ≤ 2) ∧
    ∀ c c' : Cycle (Step ι), IsStepCycle P R c → IsStepCycle P R c' →
      (∃ s, s ∈ c ∧ s ∈ c') → c = c'

/-- A list stands for a cycle of the step graph exactly when it is a closed walk that visits no
step twice. -/
theorem isStepCycle_coe_iff {W : List (Step ι)} :
    IsStepCycle P R (W : Cycle (Step ι)) ↔ W.Nodup ∧ IsClosedWalk P R W := by
  unfold IsStepCycle IsClosedWalk
  rw [Ne, Cycle.coe_eq_nil, Cycle.nodup_coe_iff]
  tauto

/-- **Unique successors** (Appendix A.6, proof of row 10): under row 10, a step has at most one
successor from which a walk returns to it. Two would give two cycles through the step, with
different steps after it. -/
theorem DisjointStepCycles.eq_of_returns (h : DisjointStepCycles P R) {u v v' : Step ι}
    (huv : StepEdge P R u v) (hvu : Relation.ReflTransGen (StepEdge P R) v u)
    (huv' : StepEdge P R u v') (hv'u : Relation.ReflTransGen (StepEdge P R) v' u) : v = v' := by
  classical
  obtain ⟨L, hnd, hch, hnext⟩ := exists_cycle_through huv hvu
  obtain ⟨L', hnd', hch', hnext'⟩ := exists_cycle_through huv' hv'u
  have hc : IsStepCycle P R (u :: L : List (Step ι)) :=
    ⟨by simp, Cycle.nodup_coe_iff.mpr hnd, hch⟩
  have hc' : IsStepCycle P R (u :: L' : List (Step ι)) :=
    ⟨by simp, Cycle.nodup_coe_iff.mpr hnd', hch'⟩
  have heq := h.2 _ _ hc hc' ⟨u, by simp, by simp⟩
  rw [← hnext, ← hnext']
  exact List.isRotated_next_eq (Cycle.coe_eq_coe.mp heq) hnd _

/-- **A closed walk is copies of a cycle** (Appendix A.6, proof of row 10): under row 10, every
closed walk of steps is `k ≥ 1` copies of a closed walk that visits no step twice. The walk goes
from each step to its unique successor, a map `f` of the steps; its first step is a periodic point
of `f`, and the walk is `n / m` copies of the first `m` steps, for `m` the least period. -/
theorem DisjointStepCycles.exists_replicate (h : DisjointStepCycles P R) {W : List (Step ι)}
    (hW : IsClosedWalk P R W) :
    ∃ c k, 0 < k ∧ c.Nodup ∧ IsClosedWalk P R c ∧ (List.replicate k c).flatten = W := by
  have hn : 0 < W.length := List.length_pos_iff.mpr hW.1
  -- the steps of the walk, read around it
  let w : Nat → Step ι := fun i => (W[i % W.length]?).getD (W.head hW.1)
  have hw : ∀ i, W[i % W.length]? = some (w i) := fun i => by
    show W[i % W.length]? = some ((W[i % W.length]?).getD (W.head hW.1))
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn), Option.getD_some]
  have hwmod : ∀ i j, i % W.length = j % W.length → w i = w j := fun i j e => by
    show (W[i % W.length]?).getD (W.head hW.1) = (W[j % W.length]?).getD (W.head hW.1)
    rw [e]
  have hedge : ∀ i, StepEdge P R (w i) (w (i + 1)) := by
    intro i
    refine hW.edge (Nat.mod_lt _ hn) (hw i) ?_
    rw [Nat.mod_add_mod]
    exact hw (i + 1)
  have hreach : ∀ i t, Relation.ReflTransGen (StepEdge P R) (w i) (w (i + t)) := by
    intro i t
    induction t with
    | zero => exact .refl
    | succ t ih => exact ih.tail (hedge (i + t))
  have hback : ∀ i, Relation.ReflTransGen (StepEdge P R) (w (i + 1)) (w i) := by
    intro i
    have e : w (i + 1 + (W.length - 1)) = w i := hwmod _ _ (by
      rw [show i + 1 + (W.length - 1) = i + W.length by omega, Nat.add_mod_right])
    rw [← e]
    exact hreach (i + 1) (W.length - 1)
  -- the successor of a step, from which a walk returns to it
  let f : Step ι → Step ι := fun x =>
    @Classical.epsilon _ ⟨x⟩ fun y => StepEdge P R x y ∧ Relation.ReflTransGen (StepEdge P R) y x
  have hf : ∀ i, f (w i) = w (i + 1) := by
    intro i
    have hspec := @Classical.epsilon_spec _
      (fun y => StepEdge P R (w i) y ∧ Relation.ReflTransGen (StepEdge P R) y (w i))
      ⟨w (i + 1), hedge i, hback i⟩
    exact h.eq_of_returns hspec.1 hspec.2 (hedge i) (hback i)
  have hiter : ∀ i, f^[i] (w 0) = w i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, hf]
  have hper : Function.IsPeriodicPt f W.length (w 0) := by
    show f^[W.length] (w 0) = w 0
    rw [hiter]
    exact hwmod _ _ (by rw [Nat.mod_self, Nat.zero_mod])
  -- its least period
  obtain ⟨m, hm_def⟩ : ∃ m, m = Function.minimalPeriod f (w 0) := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hm_def]
    exact hper.minimalPeriod_pos hn
  have hdvd : m ∣ W.length := by
    rw [hm_def]
    exact hper.minimalPeriod_dvd
  have hmod : ∀ i, f^[i % m] (w 0) = f^[i] (w 0) := fun i => by
    rw [hm_def]
    exact Function.iterate_mod_minimalPeriod_eq
  -- the cycle
  let c : List (Step ι) := (List.range m).map fun i => f^[i] (w 0)
  have hclen : c.length = m := by simp [c]
  have hcget : ∀ i < m, c[i]? = some (f^[i] (w 0)) := fun i hi => by
    simp [c, List.getElem?_range hi]
  have hlen : W.length / m * c.length = W.length := by
    rw [hclen, Nat.div_mul_cancel hdvd]
  refine ⟨c, W.length / m, Nat.div_pos (Nat.le_of_dvd hn hdvd) hm, ?_, ?_, ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    exact Function.iterate_injOn_Iio_minimalPeriod (by rw [Set.mem_Iio, ← hm_def]; exact hi)
      (by rw [Set.mem_Iio, ← hm_def]; exact hj) hij
  · have hne : c ≠ [] := by
      rw [← List.length_pos_iff, hclen]
      exact hm
    refine ⟨hne, (cycle_chain_iff hne).mpr fun i hi x y hx hy => ?_⟩
    rw [hclen] at hi hy
    rw [hcget i hi, Option.some.injEq] at hx
    rw [hcget _ (Nat.mod_lt _ hm), Option.some.injEq, hmod] at hy
    subst hx hy
    rw [Function.iterate_succ_apply', hiter, hf]
    exact hedge i
  · refine List.ext_getElem? fun i => ?_
    by_cases hi : i < W.length
    · rw [getElem?_flatten_replicate c (by rw [hlen]; exact hi), hclen,
        hcget _ (Nat.mod_lt _ hm), hmod, hiter, ← hw i, Nat.mod_eq_of_lt hi]
    · rw [List.getElem?_eq_none (by rw [length_flatten_replicate, hlen]; omega),
        List.getElem?_eq_none (by omega)]

end Cycles

/-! ## The height `D_P` and the bound `d_10(P)` -/

section Heights

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- A ground unifier within a height is one within every larger height. -/
theorem HasGroundUnifier.mono {Γ : TranscendentalSyntax.Interaction ι} {d d' : Nat}
    (h : HasGroundUnifier P R Γ d) (hd : d ≤ d') : HasGroundUnifier P R Γ d' :=
  let ⟨σ, hσ, hg, hh⟩ := h
  ⟨σ, hσ, hg, fun o a ho hR => Nat.le_trans (hh o a ho hR) hd⟩

/-- **A solvable matching has a ground unifier within some height**: send every variable of the
values of a unifier to the symbol `z`, and take the largest height of an argument on `R`. -/
theorem exists_hasGroundUnifier_of_solvable (z : Symbol) {Γ : TranscendentalSyntax.Interaction ι}
    (hs : Γ.Solvable P) : ∃ d, HasGroundUnifier P R Γ d := by
  obtain ⟨θ, hθ⟩ := hs
  let σ : Nat → Term Symbol := compose θ fun _ => .symbol z
  let hts : List Nat := (Γ.occurrences P).map fun o =>
    ((Γ.literal P o).map fun a => height ((a.arg.rename (slot o.inst)).subst σ)).getD 0
  refine ⟨hts.foldr max 0, σ, hθ.compose _, fun x y => Unifiers.absent_subst_symbol z y (θ x), ?_⟩
  intro o a ha _
  refine le_foldr_max (List.mem_map.mpr ⟨o, ?_, by simp [ha]⟩)
  exact Interaction.mem_occurrences_iff.mpr ⟨_, Interaction.literal_eq_some.mp ha⟩

variable (P R) in
/-- The steps of `P` on `R`, listed: for each index, the pairs of its positions on `R`. -/
noncomputable def stepList [Fintype ι] : List (Step ι) :=
  (Finset.univ : Finset ι).toList.flatMap fun j =>
    (positionsOnR P R j).toList.flatMap fun p => (positionsOnR P R j).toList.map fun q => ⟨j, p, q⟩

/-- Every step of `P` on `R` is in `stepList P R`. -/
theorem mem_stepList [Fintype ι] {s : Step ι} (hs : IsStep P R s) : s ∈ stepList P R := by
  simp only [stepList, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and]
  exact ⟨s.index, s.entry, mem_positionsOnR.mpr hs.1, s.exit, mem_positionsOnR.mpr hs.2.1, rfl⟩

variable (P R) in
/-- The permutations of the sublists of the list of steps: among them are the lists that stand
for the cycles of the step graph (`mem_cycleList`). -/
noncomputable def cycleList [Fintype ι] : List (List (Step ι)) :=
  (stepList P R).sublists.flatMap List.permutations

/-- **The cycles of the step graph are finitely many** (Appendix A.6, proof of row 10): the lists
that stand for them are in `cycleList P R`, the permutations of sublists of the list of steps. -/
theorem mem_cycleList [Fintype ι] {W : List (Step ι)} (hW : IsStepCycle P R (W : Cycle (Step ι))) :
    W ∈ cycleList P R := by
  obtain ⟨hnd, hW⟩ := isStepCycle_coe_iff.mp hW
  have hsub : W ⊆ stepList P R := fun s hs => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
    exact mem_stepList (hW.isStep hi)
  obtain ⟨l, hperm, hl⟩ := List.subperm_of_subset hnd hsub
  unfold cycleList
  exact List.mem_flatMap.mpr ⟨l, List.mem_sublists.mpr hl, List.mem_permutations.mpr hperm.symm⟩

variable (P R) in
/-- **The height `D_P` of row 10** (Appendix A.6, proof of row 10): the least `D` such that the
matching of every cycle of the step graph, when it is solvable, has a ground unifier within height
`D`; by `cycleHeight_spec`, `cycleHeight_le` and `exists_cycleHeight_eq`, the largest least height
of these matchings, or `0` if none of them is solvable. The cycles are given by the lists that
stand for them; the lists of one cycle, its rotations, have isomorphic matchings
(`isomorphic_walkMatching_rotate`), so the same least heights. -/
noncomputable def cycleHeight : Nat :=
  sInf {D | ∀ W : List (Step ι), IsStepCycle P R (W : Cycle (Step ι)) →
    (walkMatching W).Solvable P → HasGroundUnifier P R (walkMatching W) D}

/-- Some `D` bounds the least heights of the solvable matchings of the cycles, as these are
finitely many. -/
theorem exists_cycleHeight_bound [Fintype ι] (z : Symbol) :
    ∃ D, ∀ W : List (Step ι), IsStepCycle P R (W : Cycle (Step ι)) →
      (walkMatching W).Solvable P → HasGroundUnifier P R (walkMatching W) D := by
  classical
  have key : ∀ L : List (List (Step ι)), ∃ D, ∀ W ∈ L, (walkMatching W).Solvable P →
      HasGroundUnifier P R (walkMatching W) D := by
    intro L
    induction L with
    | nil => exact ⟨0, fun W hW => by simp at hW⟩
    | cons W L ih =>
      obtain ⟨D, hD⟩ := ih
      by_cases hs : (walkMatching W).Solvable P
      · obtain ⟨d, hd⟩ := exists_hasGroundUnifier_of_solvable (R := R) z hs
        refine ⟨max D d, fun W' hW' hs' => ?_⟩
        rcases List.mem_cons.mp hW' with rfl | hW'
        · exact hd.mono (le_max_right _ _)
        · exact (hD W' hW' hs').mono (le_max_left _ _)
      · refine ⟨D, fun W' hW' hs' => ?_⟩
        rcases List.mem_cons.mp hW' with rfl | hW'
        · exact absurd hs' hs
        · exact hD W' hW' hs'
  obtain ⟨D, hD⟩ := key (cycleList P R)
  exact ⟨D, fun W hW hs => hD W (mem_cycleList hW) hs⟩

/-- **The matching of every cycle, when solvable, has a ground unifier within `D_P`.** The symbol
`z` plays the paper's `nil`. -/
theorem cycleHeight_spec [Fintype ι] (z : Symbol) {W : List (Step ι)}
    (hW : IsStepCycle P R (W : Cycle (Step ι))) (hs : (walkMatching W).Solvable P) :
    HasGroundUnifier P R (walkMatching W) (cycleHeight P R) :=
  have hne : Set.Nonempty {D | ∀ W : List (Step ι), IsStepCycle P R (W : Cycle (Step ι)) →
      (walkMatching W).Solvable P → HasGroundUnifier P R (walkMatching W) D} :=
    exists_cycleHeight_bound z
  Nat.sInf_mem hne W hW hs

/-- `D_P` is at most every bound of the least heights of the solvable matchings of the cycles. -/
theorem cycleHeight_le {D : Nat}
    (hD : ∀ W : List (Step ι), IsStepCycle P R (W : Cycle (Step ι)) →
      (walkMatching W).Solvable P → HasGroundUnifier P R (walkMatching W) D) :
    cycleHeight P R ≤ D :=
  Nat.sInf_le hD

/-- **`D_P` is a least height**: when it is positive, the matching of some cycle is solvable and
has no ground unifier within height `D_P - 1`. -/
theorem exists_cycleHeight_eq (hpos : 0 < cycleHeight P R) :
    ∃ W : List (Step ι), IsStepCycle P R (W : Cycle (Step ι)) ∧ (walkMatching W).Solvable P ∧
      ¬ HasGroundUnifier P R (walkMatching W) (cycleHeight P R - 1) := by
  have h : ¬ ∀ W : List (Step ι), IsStepCycle P R (W : Cycle (Step ι)) →
      (walkMatching W).Solvable P → HasGroundUnifier P R (walkMatching W) (cycleHeight P R - 1) :=
    Nat.notMem_of_lt_sInf (Nat.sub_lt hpos Nat.one_pos)
  by_contra hne
  refine h fun W hW hs => ?_
  by_contra hg
  exact hne ⟨W, hW, hs, hg⟩

variable (P R) in
/-- **The bound `d_10(P)` of row 10** (Appendix A.6, proof of row 10): the `d` of the proof of
Proposition 7.17(1) for `D := D_P`, the `e'_{|pos|+1}` of `cycleRankBound`. -/
noncomputable def disjointCyclesBound [Fintype ι] : Nat :=
  cycleRankBound P R (cycleHeight P R)

/-- **Row 10 of Theorem 7.12** (RES-082, Appendix A.6, proof of row 10): if each index has at most
two positions on `R` and two different cycles of the step graph share no step, then `P` satisfies
(H) on `R` exactly when it satisfies `H_d` on `R` for `d = d_10(P)`. Under (H) the matchings of
the cycles are solvable, so they have ground unifiers within `D_P`; every closed walk that is not
several copies of a shorter one is a cycle; and Proposition 7.17(3) and (1) give `H_d`. -/
theorem DisjointStepCycles.satisfiesH_iff [Fintype ι] [Nonempty Symbol]
    (h : DisjointStepCycles P R) :
    SatisfiesH P R ↔ SatisfiesHeight P R (disjointCyclesBound P R) := by
  refine ⟨fun hH => ?_, SatisfiesHeight.satisfiesH⟩
  obtain ⟨z⟩ := ‹Nonempty Symbol›
  refine satisfiesHeight_of_closedWalks z h.1 hH fun W hW hprim => ?_
  obtain ⟨c, k, -, hnd, hc, rfl⟩ := h.exists_replicate hW
  obtain rfl := hprim c k rfl
  rw [List.replicate_one, List.flatten_singleton]
  exact cycleHeight_spec z (isStepCycle_coe_iff.mpr ⟨hnd, hc⟩) (hH _ (isMatching_walkMatching hc))

end Heights

end Matchings
end Contraction
