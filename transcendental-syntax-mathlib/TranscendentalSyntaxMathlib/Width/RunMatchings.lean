import Mathlib.Data.Nat.Count
import TranscendentalSyntaxMathlib.Width.AddressAutomaton
import TranscendentalSyntaxMathlib.Width.WalkMatchings

/-!
# The matchings that realise the runs of the address automaton

Lemma 7.7(2), "Address pumping" (RES-077), of Paper IV (Resources) at main 67ceca11, Section 7.3
("Address pumping"), for the address automaton of `Width/AddressAutomaton.lean`:

* **A run without internal switches is realised by a matching whose graph is a path**
  (`IsRun.exists_pathMatching`). The matching is that of a path of steps (`pathMatching`,
  `IsPathWalk`): one instance of each visit, and a link for each crossing. It is a matching
  (`isMatching_pathMatching`), connected (`connected_pathMatching`), of cycle rank `0`
  (`cycleRank_pathMatching`).
* **A closed run of positive length without internal switches is realised by a matching whose graph
  is a cycle**, in which its first and last visits have one instance (`IsRun.exists_closedWalk`).
  The matching is that of a closed walk of steps (`walkMatching` of `Width/WalkMatchings.lean`),
  connected, of cycle rank `1` (`connected_walkMatching`, `cycleRank_walkMatching`): one instance
  with a link between two of its occurrences, two instances with two links between them, or a
  longer cycle. Each of its links joins the two positions of a crossing of the run
  (`LinksFollowCrossings`, `IsRun.linksFollowCrossings_closedSteps`), so a matching for a partner
  set realises the run only through links of pairs of the set (`Width/PartnerSetPumping.lean`).

**The proof**, as in the paper.
* The visits are counted by the crossings before them (`visitOf`). Each visit has one index
  (`IsRun.index_eq_of_visitOf_eq`).
* In a visit, the direction changes from `↓` to `↑` only at a switch, and never back. So a visit
  entered at a position `r` by a crossing is at `r` while it is `↓`, and it has left `r` once it is
  `↑`, as its switch is external (`VisitInv`, `IsRun.visitInv`). A visit between two crossings is
  thus left at another position than the one at which it is entered.
* So the links that the crossings follow are disjoint.
* A closed run of positive length has a crossing (`IsRun.pos_visitOf_of_closed`). From a state `↓`
  it cannot come back to that state without one, and from a state `↑` it can only ascend. Its first
  and last visits are the two halves of one visit, cut at the common state, which is again left at
  another position than the one at which it is entered.

Uses, from the core: `Interaction` with `instances`, `links`, `literal`, `endpoints`, `Linked`,
`Adjacent` and `Reaches`; `Interaction.endpoints_nodup_iff`; `Occurrence` with `inst` and `pos`.
From this package:
`Width/AddressAutomaton.lean` (the automaton, `Realises`), `Width/WalkMatchings.lean` (`Step`,
`IsStep`, `StepEdge`, `IsClosedWalk`, `walkMatching`, `walkLink`, `exitAt`, `entryAt`,
`cycle_chain_iff`, `mem_walkMatching_links`, `getElem?_walkMatching_instances`,
`isMatching_walkMatching`, `connected_walkMatching`, `cycleRank_walkMatching`),
`Width/RouteFlows.lean` (`literalAt`, `PositionOn`, `literal_eq_literalAt`) and
`Width/Matchings.lean` (`IsMatching`, `Connected`, `cycleRank`). From Mathlib: `Nat.count` with
`count_zero`, `count_succ` and `count_monotone`; `Nat.find` with `find_spec` and `find_min'`;
`List.pairwise_map`, `List.pairwise_lt_range`, `List.getElem?_range`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## The matching of a path of steps -/

/-- **The matching of a path of steps**: one instance of the index of each step, with a link from
each instance to the next, from the exit of its step to the entry of the next one. The entry of the
first step and the exit of the last one are not used. -/
def pathMatching (W : List (Step ι)) : TranscendentalSyntax.Interaction ι where
  instances := W.map Step.index
  links := (List.range (W.length - 1)).map fun i => (⟨i, exitAt W i⟩, ⟨i + 1, entryAt W (i + 1)⟩)

/-- **A path of steps** of `P` on `R`: the exit of each step is a partner of the entry of the next
one, and each step between two others is entered and left at different positions. -/
structure IsPathWalk (P : ι → Clause Symbol) (R : Symbol → Prop) (W : List (Step ι)) : Prop where
  /-- The exit of each step is a partner of the entry of the next one. -/
  partners : ∀ i s s', W[i]? = some s → W[i + 1]? = some s' →
    ∃ a b, literalAt P s.index s.exit = some a ∧ literalAt P s'.index s'.entry = some b ∧
      R a.symbol ∧ a.Complementary b
  /-- A step between two others is entered and left at different positions. -/
  inner : ∀ i s, 0 < i → i + 1 < W.length → W[i]? = some s → s.entry ≠ s.exit

section PathMatchings

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {W : List (Step ι)}

/-- The links of the matching of a path `W` go from `i` to `i + 1`, for `i + 1 < |W|`. -/
theorem mem_pathMatching_links {l : Link} :
    l ∈ (pathMatching W).links ↔
      ∃ i, i + 1 < W.length ∧ (⟨i, exitAt W i⟩, ⟨i + 1, entryAt W (i + 1)⟩) = l := by
  simp only [pathMatching, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩

/-- Instance `i` of the matching of a path is an instance of the index of the step at `i`. -/
theorem getElem?_pathMatching_instances (W : List (Step ι)) (i : Nat) :
    (pathMatching W).instances[i]? = W[i]?.map Step.index := by
  simp [pathMatching]

/-- **The matching of a path of steps is a matching**: its links join partners, and they are
disjoint, as each step between two others is entered and left at different positions. -/
theorem isMatching_pathMatching (hW : IsPathWalk P R W) : IsMatching P R (pathMatching W) := by
  have hget : ∀ i < W.length, ∃ s, W[i]? = some s := fun i hi =>
    ⟨_, List.getElem?_eq_getElem hi⟩
  have hlit : ∀ {i : Nat} {s : Step ι}, W[i]? = some s → ∀ p : Nat,
      (pathMatching W).literal P ⟨i, p⟩ = literalAt P s.index p := fun h _ =>
    literal_eq_literalAt (by rw [getElem?_pathMatching_instances, h]; rfl)
  constructor
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_pathMatching_links.mp hl
    obtain ⟨s, hs⟩ := hget i (by omega)
    obtain ⟨s', hs'⟩ := hget (i + 1) hi
    obtain ⟨a, b, ha, hb, hR, hab⟩ := hW.partners i s s' hs hs'
    refine ⟨a, b, ?_, ?_, hR, hab⟩
    · rw [hlit hs, exitAt_eq hs]
      exact ha
    · rw [hlit hs', entryAt_eq hs']
      exact hb
  · rw [Interaction.endpoints_nodup_iff]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_pathMatching_links.mp hl
      intro h
      have h₁ : i = i + 1 := congrArg Occurrence.inst h
      omega
    · show List.Pairwise _ ((List.range (W.length - 1)).map _)
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro i i' _ hi' hlt
      rw [List.mem_range] at hi'
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have h₁ : i = i' := congrArg Occurrence.inst h
        omega
      · have h₁ : i = i' + 1 := congrArg Occurrence.inst h
        omega
      · have h₁ : i + 1 = i' := congrArg Occurrence.inst h
        have h₂ : entryAt W (i + 1) = exitAt W i' := congrArg Occurrence.pos h
        subst h₁
        obtain ⟨s, hs⟩ := hget (i + 1) (by omega)
        rw [entryAt_eq hs, exitAt_eq hs] at h₂
        exact hW.inner (i + 1) s (by omega) (by omega) hs h₂
      · have h₁ : i + 1 = i' + 1 := congrArg Occurrence.inst h
        omega

/-- **The matching of a nonempty path of steps is connected**: each instance is linked to the
next. -/
theorem connected_pathMatching (hW : W ≠ []) : Connected (pathMatching W) := by
  refine ⟨by simpa [pathMatching] using hW, fun k hk => ?_⟩
  simp only [pathMatching, List.length_map] at hk
  induction k with
  | zero => exact .refl 0
  | succ k ih =>
    exact .tail (ih (by omega))
      ⟨_, mem_pathMatching_links.mpr ⟨k, hk, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- **The matching of a nonempty path of steps has cycle rank `0`**: it has one link fewer than
instances. -/
theorem cycleRank_pathMatching (hW : W ≠ []) : cycleRank (pathMatching W) = 0 := by
  have := List.length_pos_iff.mpr hW
  simp only [cycleRank, pathMatching, List.length_map, List.length_range]
  omega

end PathMatchings

namespace AddressAutomaton

/-! ## Visits -/

section Visits

variable {s : Nat → Situation ι}

/-- **The visit of a situation**: the number of crossings before it. The visits of a run are its
maximal segments without crossings, numbered from `0`. -/
def visitOf (s : Nat → Situation ι) (i : Nat) : Nat :=
  Nat.count (fun k => IsCrossing (s k) (s (k + 1))) i

/-- The first situation is in visit `0`. -/
@[simp] theorem visitOf_zero : visitOf s 0 = 0 :=
  Nat.count_zero _

/-- A crossing begins the next visit. -/
theorem visitOf_succ_of_crossing {i : Nat} (h : IsCrossing (s i) (s (i + 1))) :
    visitOf s (i + 1) = visitOf s i + 1 := by
  rw [visitOf, Nat.count_succ, ite_eq_left h]
  rfl

/-- A transition that is not a crossing stays in its visit. -/
theorem visitOf_succ_of_not_crossing {i : Nat} (h : ¬ IsCrossing (s i) (s (i + 1))) :
    visitOf s (i + 1) = visitOf s i := by
  rw [visitOf, Nat.count_succ, ite_eq_right h]
  rfl

/-- A transition goes to the next visit at most. -/
theorem visitOf_succ_le (i : Nat) : visitOf s (i + 1) ≤ visitOf s i + 1 := by
  by_cases h : IsCrossing (s i) (s (i + 1))
  · rw [visitOf_succ_of_crossing h]
  · rw [visitOf_succ_of_not_crossing h]
    omega

/-- Later situations are in later visits, or in the same one. -/
theorem visitOf_mono {i i' : Nat} (h : i ≤ i') : visitOf s i ≤ visitOf s i' :=
  Nat.count_monotone _ h

/-- Every visit up to that of the last situation has a situation. -/
theorem exists_visitOf_eq {n k : Nat} (hk : k ≤ visitOf s n) : ∃ i ≤ n, visitOf s i = k := by
  induction n with
  | zero => exact ⟨0, le_rfl, by rw [visitOf_zero] at hk ⊢; omega⟩
  | succ n ih =>
    by_cases h : k ≤ visitOf s n
    · obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i, by omega, e⟩
    · exact ⟨n + 1, le_rfl, by have := visitOf_succ_le (s := s) n; omega⟩

/-- No crossing lies within a visit. -/
theorem not_crossing_of_visitOf_eq {i i' k : Nat} (hik : i ≤ k) (hki : k < i')
    (hv : visitOf s i' = visitOf s i) : ¬ IsCrossing (s k) (s (k + 1)) := fun hc => by
  have h₁ := visitOf_succ_of_crossing hc
  have h₂ : visitOf s i ≤ visitOf s k := visitOf_mono hik
  have h₃ : visitOf s (k + 1) ≤ visitOf s i' := visitOf_mono hki
  omega

/-- **Along a visit**: a property that every transition within the visit keeps holds from a
situation to every later one of its visit. -/
theorem visit_induction {Q : Nat → Prop} {i i' : Nat} (hii : i ≤ i')
    (hv : visitOf s i' = visitOf s i) (hq : Q i)
    (hstep : ∀ k, i ≤ k → k < i' → ¬ IsCrossing (s k) (s (k + 1)) → Q k → Q (k + 1)) : Q i' := by
  have key : ∀ d, i + d ≤ i' → Q (i + d) := by
    intro d
    induction d with
    | zero => exact fun _ => hq
    | succ d ih =>
      intro hd
      exact hstep (i + d) (by omega) (by omega)
        (not_crossing_of_visitOf_eq (by omega) (by omega) hv) (ih (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hii
  exact key d le_rfl

open Classical in
/-- **The first situation of visit `k`**: the least `i` with `visitOf s i = k`, when there is
one. -/
noncomputable def firstOf (s : Nat → Situation ι) (k : Nat) : Nat :=
  if h : ∃ i, visitOf s i = k then Nat.find h else 0

/-- The first situation of a visit that has one is in that visit. -/
theorem visitOf_firstOf {k : Nat} (h : ∃ i, visitOf s i = k) : visitOf s (firstOf s k) = k := by
  unfold firstOf
  rw [dite_eq_left h]
  exact Nat.find_spec h

/-- The first situation of a visit comes before its other situations. -/
theorem firstOf_le {i k : Nat} (h : visitOf s i = k) : firstOf s k ≤ i := by
  unfold firstOf
  rw [dite_eq_left ⟨i, h⟩]
  exact Nat.find_min' _ h

/-- Visit `0` begins with the first situation. -/
theorem firstOf_zero : firstOf s 0 = 0 :=
  Nat.le_zero.mp (firstOf_le visitOf_zero)

/-- The visits up to that of situation `n` begin by situation `n`. -/
theorem firstOf_spec {n k : Nat} (hk : k ≤ visitOf s n) :
    firstOf s k ≤ n ∧ visitOf s (firstOf s k) = k := by
  obtain ⟨i, hi, e⟩ := exists_visitOf_eq hk
  exact ⟨(firstOf_le e).trans hi, visitOf_firstOf ⟨i, e⟩⟩

/-- **The crossing into a visit**: for `0 < k`, the transition into the first situation of visit
`k` is a crossing, from the last situation of visit `k - 1`. -/
theorem crossing_into_firstOf {n k : Nat} (h0 : 0 < k) (hk : k ≤ visitOf s n) :
    ∃ c, c + 1 = firstOf s k ∧ c < n ∧ IsCrossing (s c) (s (c + 1)) ∧ visitOf s c + 1 = k := by
  obtain ⟨hle, hv⟩ := firstOf_spec hk
  have hpos : 0 < firstOf s k := by
    rcases Nat.eq_zero_or_pos (firstOf s k) with h | h
    · rw [h, visitOf_zero] at hv
      omega
    · exact h
  have hc₁ : firstOf s k - 1 + 1 = firstOf s k := by omega
  have hne : visitOf s (firstOf s k - 1) ≠ k := fun e => by
    have := firstOf_le e
    omega
  have hv₁ : visitOf s (firstOf s k - 1 + 1) = k := by rw [hc₁]; exact hv
  have hcross : IsCrossing (s (firstOf s k - 1)) (s (firstOf s k - 1 + 1)) := by
    by_contra hnc
    rw [visitOf_succ_of_not_crossing hnc] at hv₁
    exact hne hv₁
  have h₁ := visitOf_succ_of_crossing hcross
  exact ⟨firstOf s k - 1, hc₁, by omega, hcross, by omega⟩

/-- **After a crossing, the next visit begins.** -/
theorem firstOf_of_crossing {i : Nat} (hc : IsCrossing (s i) (s (i + 1))) :
    firstOf s (visitOf s i + 1) = i + 1 := by
  have hv := visitOf_succ_of_crossing hc
  refine le_antisymm (firstOf_le hv) (Nat.not_lt.mp fun hlt => ?_)
  have h₁ := visitOf_firstOf ⟨i + 1, hv⟩
  have h₂ : visitOf s (firstOf s (visitOf s i + 1)) ≤ visitOf s i := visitOf_mono (by omega)
  omega

end Visits

/-! ## Runs along their visits -/

section Runs

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {s : Nat → Situation ι} {n : Nat}

/-- **A visit has one index**: the transitions within it are not crossings. -/
theorem IsRun.index_eq_of_visitOf_eq (hs : IsRun P R s n) {i i' : Nat} (hii : i ≤ i')
    (hi' : i' ≤ n) (hv : visitOf s i' = visitOf s i) :
    (s i').state.index = (s i).state.index :=
  visit_induction (Q := fun k => (s k).state.index = (s i).state.index) hii hv rfl
    fun k _ hk hc h => ((hs.2 k (by omega)).index_eq hc).trans h

/-- The index of a situation is that of the first situation of its visit. -/
theorem IsRun.index_eq_firstOf (hs : IsRun P R s n) {i : Nat} (hi : i ≤ n) :
    (s i).state.index = (s (firstOf s (visitOf s i))).state.index :=
  hs.index_eq_of_visitOf_eq (firstOf_le rfl) hi (visitOf_firstOf ⟨i, rfl⟩).symm

/-- **The invariant of a visit** entered at the position `e`: at a state `↓` it is still at `e`;
at a state `↑` it has left `e`. -/
def VisitInv (e : Nat) (x : State ι) : Prop :=
  (x.dir = .down → x.pos = e) ∧ (x.dir = .up → x.pos ≠ e)

/-- The invariant of a visit holds where the visit is entered by a crossing, at a state `↓`. -/
theorem visitInv_self {x : State ι} (hx : x.dir = .down) : VisitInv x.pos x :=
  ⟨fun _ => rfl, fun h => by rw [hx] at h; cases h⟩

/-- **Each transition within a visit keeps its invariant**, when it is not an internal switch: a
descent stays at its position, at a state `↓`; an ascent stays at its position, at a state `↑`; and
a switch from `↓` to `↑` that is not internal moves to another position. -/
theorem Transition.visitInv {x y : Situation ι} (h : Transition P R x y) (hc : ¬ IsCrossing x y)
    (hi : ¬ IsInternalSwitch x y) {e : Nat} (hx : VisitInv e x.state) : VisitInv e y.state := by
  cases hxd : x.state.dir with
  | up =>
    have hyd := dir_up_of_not_crossing hc hxd
    have hpos := (h.of_dir_eq (hyd.trans hxd.symm)).2.1
    refine ⟨fun h' => (by rw [hyd] at h'; cases h'), fun _ => ?_⟩
    rw [hpos]
    exact hx.2 hxd
  | down =>
    cases hyd : y.state.dir with
    | down =>
      have hpos := (h.of_dir_eq (hyd.trans hxd.symm)).2.1
      exact ⟨fun _ => hpos.trans (hx.1 hxd), fun h' => (by rw [hyd] at h'; cases h')⟩
    | up =>
      have hne := (h.switch_spec hxd hyd).2 hi
      refine ⟨fun h' => (by rw [hyd] at h'; cases h'), fun _ => ?_⟩
      rw [← hx.1 hxd]
      exact hne

/-- **Along a visit without internal switches, the invariant holds.** -/
theorem IsRun.visitInv (hs : IsRun P R s n) (hsw : NoInternalSwitch s n) {i i' : Nat}
    (hii : i ≤ i') (hi' : i' ≤ n) (hv : visitOf s i' = visitOf s i) {e : Nat}
    (he : VisitInv e (s i).state) : VisitInv e (s i').state :=
  visit_induction (Q := fun k => VisitInv e (s k).state) hii hv he
    fun k _ hk hc h => (hs.2 k (by omega)).visitInv hc (hsw k (by omega)) h

/-- **The crossing out of a visit**: for `k` below the visit of situation `n`, visit `k` is left by
a crossing from its last situation, just before the first one of visit `k + 1`. -/
theorem crossing_out_of_visit {k : Nat} (hk : k < visitOf s n) :
    ∃ c, c + 1 = firstOf s (k + 1) ∧ c < n ∧ IsCrossing (s c) (s (c + 1)) ∧ visitOf s c = k := by
  obtain ⟨c, hc, hcn, hcross, hv⟩ := crossing_into_firstOf (s := s) (Nat.succ_pos k) hk
  exact ⟨c, hc, hcn, hcross, by omega⟩

/-- **A visit between two crossings is left at another position than the one at which it is
entered**, in a run without internal switches. -/
theorem IsRun.pos_ne_of_visit (hs : IsRun P R s n) (hsw : NoInternalSwitch s n) {k : Nat}
    (h0 : 0 < k) (hk : k < visitOf s n) :
    (s (firstOf s (k + 1) - 1)).state.pos ≠ (s (firstOf s k)).state.pos := by
  obtain ⟨c₀, hc₀, -, hcross₀, -⟩ := crossing_into_firstOf (s := s) h0 hk.le
  obtain ⟨c, hc, hcn, hcross, hv⟩ := crossing_out_of_visit (s := s) hk
  have hdown : (s (firstOf s k)).state.dir = .down := by rw [← hc₀]; exact hcross₀.2
  have hinv := hs.visitInv hsw (firstOf_le hv) hcn.le
    (by rw [hv, (firstOf_spec hk.le).2]) (visitInv_self hdown)
  rw [show firstOf s (k + 1) - 1 = c by omega]
  exact hinv.2 hcross.1

/-- **A closed run of positive length has a crossing.** Without one, from a state `↓` the run goes
down until it switches, and it stays `↑` after the switch; from a state `↑` it can only ascend. So
it cannot come back to its first state. -/
theorem IsRun.pos_visitOf_of_closed (hs : IsRun P R s n) (hc : IsClosed s n) (hn : 0 < n) :
    0 < visitOf s n := by
  by_contra h₀
  have hnc : ∀ k < n, ¬ IsCrossing (s k) (s (k + 1)) := fun k hk =>
    not_crossing_of_visitOf_eq (Nat.zero_le k) hk (by rw [visitOf_zero]; omega)
  have key : ∀ i ≤ n, ((s 0).state.dir = .up → (s i).state.dir = .up ∧
        (s i).state.addr.length + i = (s 0).state.addr.length) ∧
      ((s 0).state.dir = .down → (s i).state.dir = .down →
        (s i).state.addr.length = (s 0).state.addr.length + i) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨fun h => ⟨h, rfl⟩, fun _ _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨ihu, ihd⟩ := ih (by omega)
      have ht := hs.2 i (by omega)
      have hci := hnc i (by omega)
      refine ⟨fun h => ?_, fun h hd => ?_⟩
      · obtain ⟨hu, hl⟩ := ihu h
        have hu' := dir_up_of_not_crossing hci hu
        have := (ht.of_dir_eq (hu'.trans hu.symm)).2.2.2 hu
        exact ⟨hu', by omega⟩
      · have hdi : (s i).state.dir = .down := by
          cases hd' : (s i).state.dir with
          | down => rfl
          | up =>
            have := dir_up_of_not_crossing hci hd'
            rw [hd] at this
            cases this
        have h₁ := (ht.of_dir_eq (hd.trans hdi.symm)).2.2.1 hdi
        have h₂ := ihd h hdi
        omega
  obtain ⟨hu, hd⟩ := key n le_rfl
  have hstate : (s n).state = (s 0).state := hc
  cases h0d : (s 0).state.dir with
  | up =>
    have := (hu h0d).2
    rw [hstate] at this
    omega
  | down =>
    have hnd : (s n).state.dir = .down := by rw [hstate]; exact h0d
    have := hd h0d hnd
    rw [hstate] at this
    omega

end Runs

/-! ## Lemma 7.7(2): the path of the visits -/

section Paths

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {s : Nat → Situation ι} {n : Nat}

/-- **The step of visit `k`** of the run `s`: of the index of its positions, entered at the position
of its first situation, and left at that of its last one, just before the first situation of visit
`k + 1`. -/
noncomputable def visitStep (s : Nat → Situation ι) (k : Nat) : Step ι where
  index := (s (firstOf s k)).state.index
  entry := (s (firstOf s k)).state.pos
  exit := (s (firstOf s (k + 1) - 1)).state.pos

/-- **The steps of the visits** of a run of length `n`, in order. -/
noncomputable def visitSteps (s : Nat → Situation ι) (n : Nat) : List (Step ι) :=
  (List.range (visitOf s n + 1)).map (visitStep s)

/-- A run has one visit more than crossings. -/
theorem length_visitSteps : (visitSteps s n).length = visitOf s n + 1 := by
  simp [visitSteps]

/-- A run has a visit. -/
theorem visitSteps_ne_nil : visitSteps s n ≠ [] :=
  List.length_pos_iff.mp (by rw [length_visitSteps]; omega)

/-- The step at `k` of the path of the visits is the step of visit `k`. -/
theorem getElem?_visitSteps {k : Nat} (hk : k ≤ visitOf s n) :
    (visitSteps s n)[k]? = some (visitStep s k) := by
  rw [visitSteps, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- The steps of the path of the visits are the steps of the visits. -/
theorem eq_of_getElem?_visitSteps {k : Nat} {st : Step ι} (h : (visitSteps s n)[k]? = some st) :
    k ≤ visitOf s n ∧ st = visitStep s k := by
  have hk : k ≤ visitOf s n := by
    have := (List.getElem?_eq_some_iff.mp h).1
    rw [length_visitSteps] at this
    omega
  rw [getElem?_visitSteps hk] at h
  exact ⟨hk, (Option.some.inj h).symm⟩

/-- At a crossing, the visit before it is left at the position of the crossing, of the index of
its visit, and the next visit is entered at the position after it. -/
theorem IsRun.visitStep_crossing (hs : IsRun P R s n) {c : Nat} (hcn : c < n)
    (hcross : IsCrossing (s c) (s (c + 1))) :
    (visitStep s (visitOf s c)).index = (s c).state.index ∧
      (visitStep s (visitOf s c)).exit = (s c).state.pos ∧
      (visitStep s (visitOf s c + 1)).index = (s (c + 1)).state.index ∧
      (visitStep s (visitOf s c + 1)).entry = (s (c + 1)).state.pos := by
  have hf := firstOf_of_crossing hcross
  refine ⟨(hs.index_eq_firstOf hcn.le).symm, ?_, ?_, ?_⟩
  · simp only [visitStep, hf, Nat.add_sub_cancel]
  · simp only [visitStep, hf]
  · simp only [visitStep, hf]

/-- **The steps of the visits of a run without internal switches form a path of steps**: each
crossing joins partners, and each visit between two crossings is left at another position than the
one at which it is entered. -/
theorem IsRun.isPathWalk_visitSteps (hs : IsRun P R s n) (hsw : NoInternalSwitch s n) :
    IsPathWalk P R (visitSteps s n) where
  partners k st st' h h' := by
    obtain ⟨hk, rfl⟩ := eq_of_getElem?_visitSteps h
    obtain ⟨hk', rfl⟩ := eq_of_getElem?_visitSteps h'
    obtain ⟨c, hc, hcn, hcross, hv⟩ :=
      crossing_out_of_visit (s := s) (show k < visitOf s n by omega)
    obtain ⟨hi₁, he₁, hi₂, he₂⟩ := hs.visitStep_crossing hcn hcross
    rw [hv] at hi₁ he₁ hi₂ he₂
    obtain ⟨-, -, -, a, a', ha, ha', hR, hco⟩ := (hs.2 c hcn).crossing_spec hcross
    exact ⟨a, a', by rw [hi₁, he₁]; exact ha, by rw [hi₂, he₂]; exact ha', hR, hco⟩
  inner k st h0 hk h := by
    obtain ⟨-, rfl⟩ := eq_of_getElem?_visitSteps h
    rw [length_visitSteps] at hk
    exact (hs.pos_ne_of_visit hsw h0 (by omega)).symm

/-- **The matching of the path of the visits realises the run**, each situation given the instance
of its visit. -/
theorem IsRun.realises_visitSteps (hs : IsRun P R s n) :
    Realises (pathMatching (visitSteps s n)) s n (visitOf s) where
  index i hi := by
    rw [getElem?_pathMatching_instances, getElem?_visitSteps (visitOf_mono hi)]
    exact congrArg some (hs.index_eq_firstOf hi).symm
  visit _ _ hc := visitOf_succ_of_not_crossing hc
  link i hi hc := by
    have hv := visitOf_succ_of_crossing hc
    have hle : visitOf s (i + 1) ≤ visitOf s n := visitOf_mono (by omega)
    obtain ⟨-, he₁, -, he₂⟩ := hs.visitStep_crossing hi hc
    refine Or.inl (mem_pathMatching_links.mpr ⟨visitOf s i, by rw [length_visitSteps]; omega, ?_⟩)
    rw [exitAt_eq (getElem?_visitSteps (by omega)), entryAt_eq (getElem?_visitSteps (by omega)),
      he₁, he₂, hv]

/-- **Lemma 7.7(2), first sentence** ("Address pumping", RES-077): a run without internal switches
is realised by a matching whose graph is a path: the matching of the path of its visits, which has
an instance for each visit and a link for each crossing, from each instance to the next. That
matching is connected, of cycle rank `0`. -/
theorem IsRun.exists_pathMatching (hs : IsRun P R s n) (hsw : NoInternalSwitch s n) :
    ∃ W γ, IsPathWalk P R W ∧ IsMatching P R (pathMatching W) ∧ Connected (pathMatching W) ∧
      cycleRank (pathMatching W) = 0 ∧ Realises (pathMatching W) s n γ :=
  ⟨visitSteps s n, visitOf s, hs.isPathWalk_visitSteps hsw,
    isMatching_pathMatching (hs.isPathWalk_visitSteps hsw),
    connected_pathMatching visitSteps_ne_nil, cycleRank_pathMatching visitSteps_ne_nil,
    hs.realises_visitSteps⟩

end Paths

/-! ## Lemma 7.7(2): the cycle of the visits of a closed run -/

section Cycles

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {s : Nat → Situation ι} {n : Nat}

/-- **The step of visit `k`** of a closed run with `m` crossings, its visits `0` and `m` joined into
one: as `visitStep`, except that the joined visit is entered where visit `m` begins. -/
noncomputable def closedStep (s : Nat → Situation ι) (m k : Nat) : Step ι where
  index := (s (firstOf s k)).state.index
  entry := (s (firstOf s (if k = 0 then m else k))).state.pos
  exit := (s (firstOf s (k + 1) - 1)).state.pos

/-- **The steps of the visits** of a closed run of length `n`, its first and last visits joined. -/
noncomputable def closedSteps (s : Nat → Situation ι) (n : Nat) : List (Step ι) :=
  (List.range (visitOf s n)).map (closedStep s (visitOf s n))

/-- A closed run has as many joined visits as crossings. -/
theorem length_closedSteps : (closedSteps s n).length = visitOf s n := by
  simp [closedSteps]

/-- The step at `k` of the closed walk of the visits is the step of visit `k`. -/
theorem getElem?_closedSteps {k : Nat} (hk : k < visitOf s n) :
    (closedSteps s n)[k]? = some (closedStep s (visitOf s n) k) := by
  rw [closedSteps, List.getElem?_map, List.getElem?_range hk]
  rfl

/-- The first and last visits of a closed run have one index. -/
theorem IsRun.index_firstOf_last (hs : IsRun P R s n) (hc : IsClosed s n) :
    (s (firstOf s (visitOf s n))).state.index = (s 0).state.index := by
  obtain ⟨hle, hv⟩ := firstOf_spec (s := s) (le_refl (visitOf s n))
  rw [← hs.index_eq_of_visitOf_eq hle le_rfl hv.symm]
  exact congrArg State.index hc

/-- In a closed run, the step after that of visit `k` is entered at the first situation of visit
`k + 1`, of its index: for `k + 1 = m` it is the joined visit, of the index of the first one. -/
theorem IsRun.closedStep_next (hs : IsRun P R s n) (hc : IsClosed s n) {k : Nat}
    (hk : k < visitOf s n) :
    (closedStep s (visitOf s n) ((k + 1) % visitOf s n)).index =
        (s (firstOf s (k + 1))).state.index ∧
      (closedStep s (visitOf s n) ((k + 1) % visitOf s n)).entry =
        (s (firstOf s (k + 1))).state.pos := by
  rcases Nat.lt_or_ge (k + 1) (visitOf s n) with h | h
  · rw [Nat.mod_eq_of_lt h]
    exact ⟨rfl, by simp [closedStep]⟩
  · have e : k + 1 = visitOf s n := by omega
    rw [e, Nat.mod_self]
    refine ⟨?_, by simp [closedStep]⟩
    simp only [closedStep, firstOf_zero]
    exact (hs.index_firstOf_last hc).symm

/-- **The steps of the visits of a closed run of positive length without internal switches form a
closed walk of steps**: each is a step, entered and left at different positions, and each crossing
joins the exit of a step to the entry of the next, cyclically. -/
theorem IsRun.isClosedWalk_closedSteps (hs : IsRun P R s n) (hsw : NoInternalSwitch s n)
    (hc : IsClosed s n) (hn : 0 < n) : IsClosedWalk P R (closedSteps s n) := by
  have hm := hs.pos_visitOf_of_closed hc hn
  have hne : closedSteps s n ≠ [] := by
    rw [← List.length_pos_iff, length_closedSteps]
    exact hm
  -- the crossing out of each visit, with the step of that visit
  have hout : ∀ k < visitOf s n, ∃ c, c + 1 = firstOf s (k + 1) ∧ c < n ∧
      IsCrossing (s c) (s (c + 1)) ∧ visitOf s c = k ∧
      (closedStep s (visitOf s n) k).index = (s c).state.index ∧
      (closedStep s (visitOf s n) k).exit = (s c).state.pos := by
    intro k hk
    obtain ⟨c, hc₁, hcn, hcross, hv⟩ := crossing_out_of_visit (s := s) hk
    refine ⟨c, hc₁, hcn, hcross, hv, ?_, ?_⟩
    · simp only [closedStep]
      rw [← hv]
      exact (hs.index_eq_firstOf hcn.le).symm
    · simp only [closedStep, show firstOf s (k + 1) - 1 = c by omega]
  -- each step of the walk is a step of `P` on `R`
  have hstep : ∀ k < visitOf s n, IsStep P R (closedStep s (visitOf s n) k) := by
    intro k hk
    obtain ⟨c, hc₁, hcn, hcross, hvc, hidx, hexit⟩ := hout k hk
    obtain ⟨-, -, -, a, a', ha, -, hR, -⟩ := (hs.2 c hcn).crossing_spec hcross
    -- the visit at which the step is entered, `k` or, for the joined visit, `m`
    have hk' : 0 < (if k = 0 then visitOf s n else k) ∧ (if k = 0 then visitOf s n else k) ≤
        visitOf s n := by
      split_ifs <;> omega
    obtain ⟨c', hc'₁, hc'n, hcross', -⟩ := crossing_into_firstOf (s := s) hk'.1 hk'.2
    obtain ⟨-, -, -, b, b', -, hb', hR', hco'⟩ := (hs.2 c' hc'n).crossing_spec hcross'
    have hentry_idx : (closedStep s (visitOf s n) k).index =
        (s (firstOf s (if k = 0 then visitOf s n else k))).state.index := by
      split_ifs with h0
      · simp only [closedStep, h0, firstOf_zero]
        exact (hs.index_firstOf_last hc).symm
      · rfl
    refine ⟨⟨b', ?_, hco'.2.1 ▸ hR'⟩, ⟨a, ?_, hR⟩, ?_⟩
    · rw [hentry_idx]
      simp only [closedStep]
      rw [← hc'₁]
      exact hb'
    · rw [hidx, hexit]
      exact ha
    · -- the entry and the exit differ, by the invariant of the visit
      have hdown : (s (firstOf s (if k = 0 then visitOf s n else k))).state.dir = .down := by
        rw [← hc'₁]
        exact hcross'.2
      have hinv₀ := visitInv_self hdown
      simp only [closedStep]
      rw [show firstOf s (k + 1) - 1 = c by omega]
      intro heq
      split_ifs at heq hinv₀ hdown with h0
      · -- the joined visit: from the first situation of visit `m` to `n`, then from `0` on
        subst h0
        obtain ⟨hle, hv⟩ := firstOf_spec (s := s) (le_refl (visitOf s n))
        have hinvn := hs.visitInv hsw hle le_rfl hv.symm hinv₀
        have hinv0 : VisitInv (s (firstOf s (visitOf s n))).state.pos (s 0).state := by
          rw [← (show (s n).state = (s 0).state from hc)]
          exact hinvn
        have hinvc := hs.visitInv hsw (Nat.zero_le c) hcn.le (by rw [hvc, visitOf_zero]) hinv0
        exact hinvc.2 hcross.1 heq.symm
      · -- a visit between two crossings
        have hne' := hs.pos_ne_of_visit hsw (Nat.pos_of_ne_zero h0) hk
        rw [show firstOf s (k + 1) - 1 = c by omega] at hne'
        exact hne' heq.symm
  refine ⟨hne, (cycle_chain_iff hne).mpr fun k hk x y hx hy => ?_⟩
  rw [length_closedSteps] at hk hy
  rw [getElem?_closedSteps hk] at hx
  rw [getElem?_closedSteps (Nat.mod_lt _ hm)] at hy
  cases hx
  cases hy
  obtain ⟨c, hc₁, hcn, hcross, -, hidx, hexit⟩ := hout k hk
  obtain ⟨-, -, -, a, a', ha, ha', hR, hco⟩ := (hs.2 c hcn).crossing_spec hcross
  obtain ⟨hidx', hentry'⟩ := hs.closedStep_next hc hk
  refine ⟨hstep k hk, hstep _ (Nat.mod_lt _ hm), a, a', ?_, ?_, hR, hco⟩
  · rw [hidx, hexit]
    exact ha
  · rw [hidx', hentry', ← hc₁]
    exact ha'

/-- **The matching of the closed walk of the visits realises the closed run**, each situation given
the instance of its visit, counted modulo the number `m` of crossings: the first and last visits,
`0` and `m`, have one instance. -/
theorem IsRun.realises_closedSteps (hs : IsRun P R s n) (hc : IsClosed s n) (hn : 0 < n) :
    Realises (walkMatching (closedSteps s n)) s n (fun i => visitOf s i % visitOf s n) where
  index i hi := by
    have hm := hs.pos_visitOf_of_closed hc hn
    rw [getElem?_walkMatching_instances, getElem?_closedSteps (Nat.mod_lt _ hm)]
    refine congrArg some ?_
    have hvi := visitOf_mono (s := s) hi
    rcases Nat.lt_or_ge (visitOf s i) (visitOf s n) with h | h
    · rw [Nat.mod_eq_of_lt h]
      exact (hs.index_eq_firstOf hi).symm
    · have e : visitOf s i = visitOf s n := by omega
      rw [e, Nat.mod_self]
      simp only [closedStep, firstOf_zero]
      rw [← congrArg State.index (show (s n).state = (s 0).state from hc)]
      exact hs.index_eq_of_visitOf_eq hi le_rfl e.symm
  visit _ _ hc' := by
    simp only [visitOf_succ_of_not_crossing hc']
  link i hi hcross := by
    have hv := visitOf_succ_of_crossing hcross
    have hle : visitOf s (i + 1) ≤ visitOf s n := visitOf_mono (by omega)
    have hk : visitOf s i < visitOf s n := by omega
    have hf := firstOf_of_crossing hcross
    refine Or.inl (mem_walkMatching_links.mpr ⟨visitOf s i, by rw [length_closedSteps]; exact hk,
      ?_⟩)
    obtain ⟨hidx', hentry'⟩ := hs.closedStep_next hc hk
    rw [walkLink, length_closedSteps, exitAt_eq (getElem?_closedSteps hk),
      entryAt_eq (getElem?_closedSteps (Nat.mod_lt _ (by omega))), hentry', hf, hv,
      Nat.mod_eq_of_lt hk]
    simp only [closedStep, hf, Nat.add_sub_cancel]

/-- **The links of `Γ` follow crossings of the run** `s` of length `n`: each link of `Γ` joins, at
instances of their indices, the two positions of some crossing of the run. This is the converse of
the condition on links of `Realises`, under which each crossing follows a link. -/
def LinksFollowCrossings (Γ : TranscendentalSyntax.Interaction ι) (s : Nat → Situation ι)
    (n : Nat) : Prop :=
  ∀ l ∈ Γ.links, ∃ c < n, IsCrossing (s c) (s (c + 1)) ∧
    Γ.instances[l.1.inst]? = some (s c).state.index ∧ l.1.pos = (s c).state.pos ∧
    Γ.instances[l.2.inst]? = some (s (c + 1)).state.index ∧ l.2.pos = (s (c + 1)).state.pos

/-- **Each link of the matching of the closed walk of the visits follows a crossing** of the closed
run: link `k` joins the exit of visit `k` to the entry of the next visit, the two positions of the
crossing out of visit `k`. -/
theorem IsRun.linksFollowCrossings_closedSteps (hs : IsRun P R s n) (hc : IsClosed s n)
    (hn : 0 < n) : LinksFollowCrossings (walkMatching (closedSteps s n)) s n := by
  have hm := hs.pos_visitOf_of_closed hc hn
  have hr := hs.realises_closedSteps hc hn
  intro l hl
  obtain ⟨k, hk, rfl⟩ := mem_walkMatching_links.mp hl
  rw [length_closedSteps] at hk
  obtain ⟨c, hc₁, hcn, hcross, hv⟩ := crossing_out_of_visit (s := s) hk
  have h₁ := hr.index c hcn.le
  have h₂ := hr.index (c + 1) (by omega)
  rw [hv, Nat.mod_eq_of_lt hk] at h₁
  rw [visitOf_succ_of_crossing hcross, hv] at h₂
  obtain ⟨-, hentry⟩ := hs.closedStep_next hc hk
  refine ⟨c, hcn, hcross, h₁, ?_, by rw [walkLink, length_closedSteps]; exact h₂, ?_⟩
  · rw [walkLink, exitAt_eq (getElem?_closedSteps hk)]
    simp only [closedStep, show firstOf s (k + 1) - 1 = c by omega]
  · rw [walkLink, length_closedSteps, entryAt_eq (getElem?_closedSteps (Nat.mod_lt _ hm)),
      hentry, ← hc₁]

/-- **Lemma 7.7(2), second sentence** ("Address pumping", RES-077): a closed run of positive length
without internal switches is realised by a matching whose graph is a cycle, in which its first and
last visits have the same instance: the matching of the closed walk of its visits, which links each
instance to the next, cyclically. That matching is connected, of cycle rank `1`, and each of its
links follows a crossing of the run. -/
theorem IsRun.exists_closedWalk (hs : IsRun P R s n) (hsw : NoInternalSwitch s n)
    (hc : IsClosed s n) (hn : 0 < n) :
    ∃ W γ, IsClosedWalk P R W ∧ IsMatching P R (walkMatching W) ∧ Connected (walkMatching W) ∧
      cycleRank (walkMatching W) = 1 ∧ Realises (walkMatching W) s n γ ∧ γ n = γ 0 ∧
      LinksFollowCrossings (walkMatching W) s n :=
  ⟨closedSteps s n, fun i => visitOf s i % visitOf s n, hs.isClosedWalk_closedSteps hsw hc hn,
    isMatching_walkMatching (hs.isClosedWalk_closedSteps hsw hc hn),
    connected_walkMatching (hs.isClosedWalk_closedSteps hsw hc hn).1, cycleRank_walkMatching _,
    hs.realises_closedSteps hc hn, by simp, hs.linksFollowCrossings_closedSteps hc hn⟩

end Cycles

end AddressAutomaton

end Matchings
end Contraction
