import TranscendentalSyntaxMathlib.Width.LinearArgumentsDecision
import TranscendentalSyntaxMathlib.Width.OneSidedSharing

/-!
# Row 11: the decisions

The decisions in row 11 ("one-sided sharing") of Table 5 of Theorem 7.12 (RES-082) of Paper IV
(Resources), Section 7.7: from the clauses and a list of every index, whether a finite programme
lies in row 11 and, when it does, whether it satisfies (H).

* **The positions on `R`** (`positionsOnRList`, `mem_positionsOnRList`, `nodup_positionsOnRList`):
  the pairs of an index of the list, taken once, and a position on `R` of its clause, from
  `positionList`.
* **The out variables** (`oneSidedOutVars`, `oneSidedOutVars_nodup_iff`): for a mark on each
  position, the list of the variables of the arguments of the out positions on `R` of an index has
  no repeats exactly when no variable has two places among them, as a one-sided marking asks.
* **Row 11 from the clauses** (`oneSidedSharingB`, `oneSidedSharingB_iff`, made a decision by
  `decideOneSidedSharing`): one of the markings of the positions on `R` by in and out
  (`oneSidedMarkings`, read by `oneSidedMarkOf`) gives opposite marks to any two partners, found by
  `linkB` (`oneSidedPartnersB`), and leaves no variable two places among the out arguments of an
  index (`oneSidedOutPlacesB`). A one-sided marking matters only at the positions on `R`, where it
  is one of these markings (`oneSidedMarkOf_map`), so the search is complete.
* **The decisions**: `oneSidedSharingDecision`, with `oneSidedSharingDecision_eq_none_iff` and
  `oneSidedSharingDecision_eq_some_iff`, and `oneSidedSharingDecisionOn` on a list of every index,
  with `oneSidedSharingDecisionOn_eq_none_iff` and `oneSidedSharingDecisionOn_eq_some_iff`. They
  return `none` outside row 11, and otherwise the check of `H_{4|P|-1}` of Proposition 7.5(2)
  (`oneSidedSharing_summaryCheck_iff`).

The decision of whether `P` lies in row 11 is the paper's (the proof of the last sentence of
Theorem 7.12 in Appendix A.6): one of finitely many markings, each checked by reading the
arguments and the partners. The cost is not formalised: the search tries the `2^k` markings of
the `k` positions on `R`, each listed once.

Uses, from the core: `Term.vars`, `Term.Absent`, `ResourceOverlay.Linear`, `Literal`,
`Literal.Complementary`. From Lean: `List.find?`, `Std.Symm`. From Mathlib: `List.dedup`,
`List.mem_dedup`, `List.nodup_dedup`, `List.sections`, `List.mem_sections`, `List.nodup_flatMap`,
`List.Nodup.pairwise_of_forall_ne`, `List.Pairwise.forall`, `List.forall₂_same`,
`List.forall₂_map_left_iff`, `List.forall₂_map_right_iff`. From this package:
`Width/OneSidedSharing.lean` (`OneSidedMarking`, `OneSidedSharing`,
`oneSidedSharing_summaryCheck_iff`), `Width/LinearArgumentsDecision.lean`
(`absent_iff_not_mem_vars`, `linear_iff_nodup_vars`), `Width/LinearArguments.lean`
(`not_absent_of_subtermAt`, `exists_subtermAt_var_of_not_absent`, `Linear.eq_of_subtermAt_var`,
`linear_iff_eq_of_subtermAt_var`), `Width/TreeSummaries.lean` (`linkB`, `linkB_iff`,
`summaryCheck`), `Width/Matchings.lean` (`complementary_iff_solvable`, `SatisfiesH`),
`Width/RouteFlows.lean` (`literalAt`, `argAt`, `PositionOn`), `Width/Rounds.lean` (`Address`,
`subtermAt`), `Width/StepCycleDecision.lean` (`positionList`, `mem_positionList`,
`nodup_positionList`, `sizeOnROf`) and `Width/ShiftGradedHypothesis.lean` (`IndexList`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## The positions on `R` -/

section Positions

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq ι]

/-- **The positions on `R`** of the indices in `idx`: the pairs of an index, taken once, and a
position on `R` of its clause. -/
def positionsOnRList (idx : List ι) : List (ι × Nat) :=
  idx.dedup.flatMap fun j => (positionList P R j).map ((j, ·))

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
theorem nodup_positionsOnRList (idx : List ι) : (positionsOnRList P R idx).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun j _ => (nodup_positionList j).map fun p p' h =>
    (Prod.mk.inj h).2, (List.nodup_dedup idx).pairwise_of_forall_ne fun j _ j' _ hjj => ?_⟩
  intro q hq hq'
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
  obtain ⟨p', -, h⟩ := List.mem_map.mp hq'
  exact hjj (Prod.mk.inj h).1.symm

end Positions

/-! ## The out variables -/

section OutVariables

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]

/-- **The out variables of an index** for a mark `m` on each position, `false` for out: the
variables of the arguments of its out positions on `R`, in order, with repetitions. -/
def oneSidedOutVars (m : ι → Nat → Bool) (j : ι) : List Nat :=
  ((positionList P R j).filter fun p => !m j p).flatMap fun p => (argAt P j p).vars

variable {P R}

/-- A variable at an address of a term is in the list of its variables. -/
theorem mem_vars_of_subtermAt {t : Term Symbol} {ω : Address} {y : Nat}
    (h : subtermAt t ω = some (.var y)) : y ∈ t.vars := by
  by_contra hy
  exact not_absent_of_subtermAt h (fun hne => (show y ≠ y from hne) rfl)
    (absent_iff_not_mem_vars.mpr hy)

/-- **The out variables have no repeats exactly when no variable has two places among the
arguments of the out positions on `R` of the index**, the condition of a one-sided marking. -/
theorem oneSidedOutVars_nodup_iff {m : ι → Nat → Bool} {j : ι} :
    (oneSidedOutVars P R m j).Nodup ↔ ∀ {p p' : Nat} {ω ω' : Address} {y : Nat},
      PositionOn P R j p → PositionOn P R j p' → m j p = false → m j p' = false →
      subtermAt (argAt P j p) ω = some (.var y) → subtermAt (argAt P j p') ω' = some (.var y) →
      (p, ω) = (p', ω') := by
  have hmem : ∀ {p : Nat}, p ∈ (positionList P R j).filter (fun p => !m j p) ↔
      PositionOn P R j p ∧ m j p = false := by
    intro p
    simp only [List.mem_filter, mem_positionList, Bool.not_eq_true']
  have hnd : ((positionList P R j).filter fun p => !m j p).Nodup :=
    (nodup_positionList j).filter _
  rw [oneSidedOutVars, List.nodup_flatMap]
  constructor
  · rintro ⟨hlin, hdis⟩ p p' ω ω' y hp hp' hm hm' hω hω'
    by_cases hpp : p = p'
    · subst hpp
      have hl : ResourceOverlay.Linear (argAt P j p) :=
        linear_iff_nodup_vars.mpr (hlin p (hmem.mpr ⟨hp, hm⟩))
      exact Prod.ext rfl (Linear.eq_of_subtermAt_var hl hω hω')
    · exfalso
      have : Std.Symm fun p p' : Nat => List.Disjoint (argAt P j p).vars (argAt P j p').vars :=
        ⟨fun _ _ h => List.Disjoint.symm h⟩
      exact hdis.forall (hmem.mpr ⟨hp, hm⟩) (hmem.mpr ⟨hp', hm'⟩) hpp
        (mem_vars_of_subtermAt hω) (mem_vars_of_subtermAt hω')
  · intro h
    refine ⟨fun p hp => ?_, hnd.pairwise_of_forall_ne fun p hp p' hp' hpp => ?_⟩
    · obtain ⟨hpos, hm⟩ := hmem.mp hp
      refine linear_iff_nodup_vars.mp (linear_iff_eq_of_subtermAt_var.mpr fun y ω ω' hω hω' => ?_)
      exact (Prod.mk.inj (h hpos hpos hm hm hω hω')).2
    · obtain ⟨hpos, hm⟩ := hmem.mp hp
      obtain ⟨hpos', hm'⟩ := hmem.mp hp'
      show List.Disjoint (argAt P j p).vars (argAt P j p').vars
      intro y hy hy'
      obtain ⟨ω, hω⟩ :=
        exists_subtermAt_var_of_not_absent fun ha => absent_iff_not_mem_vars.mp ha hy
      obtain ⟨ω', hω'⟩ :=
        exists_subtermAt_var_of_not_absent fun ha => absent_iff_not_mem_vars.mp ha hy'
      exact hpp (Prod.mk.inj (h hpos hpos' hm hm' hω hω')).1

end OutVariables

/-! ## Row 11 from the clauses -/

section Clauses

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (idx : List ι)

/-- The mark that a list of marked positions gives a position: that of its first entry for the
position, and `true` (in) when it has none. -/
def oneSidedMarkOf (L : List ((ι × Nat) × Bool)) (j : ι) (p : Nat) : Bool :=
  ((L.find? fun e => e.1 = (j, p)).map Prod.snd).getD true

/-- **The markings of the positions on `R`**: every choice of in or out at each of them. -/
def oneSidedMarkings : List (List ((ι × Nat) × Bool)) :=
  ((positionsOnRList P R idx).map fun q => [(q, false), (q, true)]).sections

/-- Whether a marking gives opposite marks to any two partners on `R`. -/
def oneSidedPartnersB (L : List ((ι × Nat) × Bool)) : Bool :=
  (positionsOnRList P R idx).all fun q => (positionsOnRList P R idx).all fun q' =>
    !linkB P R q.1 q.2 q'.1 q'.2 || oneSidedMarkOf L q.1 q.2 != oneSidedMarkOf L q'.1 q'.2

/-- Whether no variable has two places among the arguments of the out positions of an index, for
a marking. -/
def oneSidedOutPlacesB (L : List ((ι × Nat) × Bool)) : Bool :=
  idx.all fun j => decide (oneSidedOutVars P R (oneSidedMarkOf L) j).Nodup

/-- **Whether `P` lies in row 11**, read from the clauses of the indices in `idx`: one of the
markings of the positions on `R` gives opposite marks to partners and leaves no variable two
places among the out arguments of an index. -/
def oneSidedSharingB : Bool :=
  (oneSidedMarkings P R idx).any fun L =>
    oneSidedPartnersB P R idx L && oneSidedOutPlacesB P R idx L

variable {P R idx}

/-- The marking that lists each position of `Q` with its mark under `m` gives each of them that
mark. -/
theorem oneSidedMarkOf_map {m : ι → Nat → Bool} {Q : List (ι × Nat)} {q : ι × Nat} (hq : q ∈ Q) :
    oneSidedMarkOf (Q.map fun q => (q, m q.1 q.2)) q.1 q.2 = m q.1 q.2 := by
  unfold oneSidedMarkOf
  induction Q with
  | nil => exact absurd hq List.not_mem_nil
  | cons q₀ Q ih =>
    rw [List.map_cons, List.find?_cons]
    by_cases h : q₀ = q
    · subst h
      simp
    · have hq' : q ∈ Q := (List.mem_cons.mp hq).resolve_left (Ne.symm h)
      have hne : (decide (q₀ = (q.1, q.2))) = false := by simpa using h
      rw [hne]
      exact ih hq'

/-- **The check of row 11 is correct**: when `idx` lists every index, `oneSidedSharingB` passes
exactly when `P` lies in row 11. -/
theorem oneSidedSharingB_iff (hidx : ∀ j, j ∈ idx) :
    oneSidedSharingB P R idx = true ↔ OneSidedSharing P R := by
  simp only [oneSidedSharingB, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨L, -, hpart, hout⟩
    refine ⟨oneSidedMarkOf L, fun {j j' p p' a a'} ha ha' hR hc => ?_,
      fun {j p p' ω ω' y} hp hp' hm hm' hω hω' => ?_⟩
    · obtain ⟨hs, hf, -⟩ := (complementary_iff_solvable a a').mp hc
      have hq : (j, p) ∈ positionsOnRList P R idx :=
        mem_positionsOnRList.mpr ⟨hidx j, a, ha, hR⟩
      have hq' : (j', p') ∈ positionsOnRList P R idx :=
        mem_positionsOnRList.mpr ⟨hidx j', a', ha', hf ▸ hR⟩
      have hl : linkB P R j p j' p' = true := linkB_iff.mpr ⟨a, a', ha, ha', hR, hc⟩
      have h := List.all_eq_true.mp (List.all_eq_true.mp hpart _ hq) _ hq'
      simp only [hl, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at h
      exact h
    · have h := List.all_eq_true.mp hout j (hidx j)
      exact (oneSidedOutVars_nodup_iff.mp (of_decide_eq_true h)) hp hp' hm hm' hω hω'
  · rintro ⟨m, hm⟩
    refine ⟨(positionsOnRList P R idx).map fun q => (q, m q.1 q.2), ?_, ?_, ?_⟩
    · rw [oneSidedMarkings, List.mem_sections, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun q _ => by cases m q.1 q.2 <;> simp
    · refine List.all_eq_true.mpr fun q hq => List.all_eq_true.mpr fun q' hq' => ?_
      rw [oneSidedMarkOf_map hq, oneSidedMarkOf_map hq']
      cases hl : linkB P R q.1 q.2 q'.1 q'.2 with
      | false => rfl
      | true =>
        obtain ⟨a, a', ha, ha', hR, hc⟩ := linkB_iff.mp hl
        simp only [Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq]
        exact hm.partners ha ha' hR hc
    · refine List.all_eq_true.mpr fun j _ => decide_eq_true (oneSidedOutVars_nodup_iff.mpr ?_)
      intro p p' ω ω' y hp hp' hmp hmp' hω hω'
      have hq : (j, p) ∈ positionsOnRList P R idx := mem_positionsOnRList.mpr ⟨hidx j, hp⟩
      have hq' : (j, p') ∈ positionsOnRList P R idx := mem_positionsOnRList.mpr ⟨hidx j, hp'⟩
      rw [oneSidedMarkOf_map hq] at hmp
      rw [oneSidedMarkOf_map hq'] at hmp'
      exact hm.out_places hp hp' hmp hmp' hω hω'

/-- **Whether `P` lies in row 11 is decidable**, for a programme with finitely many indices,
listed in `idx`: by `oneSidedSharingB`, through `decidable_of_iff`. -/
def decideOneSidedSharing (hidx : ∀ j, j ∈ idx) : Decidable (OneSidedSharing P R) :=
  decidable_of_iff _ (oneSidedSharingB_iff hidx)

end Clauses

/-! ## The decisions -/

section Decision

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (z : Symbol)

/-- **The decision of (H) in row 11**: `none` when `P` does not lie in row 11, and otherwise the
check of `H_{4|P|-1}` of Proposition 7.5(2), with `|P|` computed. The symbol `z` plays the paper's
`nil`. The answers mean this only when `idx` lists every index; `oneSidedSharingDecisionOn` takes
the list with the proof that it lists every index. -/
def oneSidedSharingDecision (idx : List ι) : Option Bool :=
  if oneSidedSharingB P R idx then some (summaryCheck P R z idx (4 * sizeOnROf P R idx - 1))
  else none

variable {P R}

/-- **`oneSidedSharingDecision` says when it does not apply**: it returns `none` exactly when `P`
does not lie in row 11. -/
theorem oneSidedSharingDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    oneSidedSharingDecision P R z idx = none ↔ ¬ OneSidedSharing P R := by
  unfold oneSidedSharingDecision
  split
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun h' => absurd ((oneSidedSharingB_iff hidx).mp h) h'⟩
  · rename_i h
    exact ⟨fun _ hr => h ((oneSidedSharingB_iff hidx).mpr hr), fun _ => rfl⟩

/-- **`oneSidedSharingDecision` decides (H) in row 11**: when `idx` lists every index, it returns
`some v` exactly when `P` lies in row 11 and `v` says whether `P` satisfies (H) on `R`. -/
theorem oneSidedSharingDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    oneSidedSharingDecision P R z idx = some v ↔
      OneSidedSharing P R ∧ (v = true ↔ SatisfiesH P R) := by
  unfold oneSidedSharingDecision
  split
  · rename_i h
    have hr := (oneSidedSharingB_iff hidx).mp h
    rw [Option.some.injEq, ← oneSidedSharing_summaryCheck_iff z hidx hr]
    exact ⟨fun hv => ⟨hr, by rw [hv]⟩, fun ⟨_, hv⟩ => Bool.eq_iff_iff.mpr hv.symm⟩
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun ⟨hr, _⟩ => absurd ((oneSidedSharingB_iff hidx).mpr hr) h⟩

variable (P R)

/-- **The decision of (H) in row 11 on a list of every index**: `oneSidedSharingDecision` on the
list of `idx`, whose answers need no further hypothesis (`oneSidedSharingDecisionOn_eq_none_iff`,
`oneSidedSharingDecisionOn_eq_some_iff`). -/
def oneSidedSharingDecisionOn (idx : IndexList ι) : Option Bool :=
  oneSidedSharingDecision P R z idx.list

variable {P R}

/-- **`oneSidedSharingDecisionOn` says when it does not apply**: it returns `none` exactly when
`P` does not lie in row 11. -/
theorem oneSidedSharingDecisionOn_eq_none_iff (idx : IndexList ι) :
    oneSidedSharingDecisionOn P R z idx = none ↔ ¬ OneSidedSharing P R :=
  oneSidedSharingDecision_eq_none_iff z idx.mem_list

/-- **`oneSidedSharingDecisionOn` decides (H) in row 11** (Theorem 7.12, RES-082, row 11 of its
Table 5): it returns `some v` exactly when `P` lies in row 11 and `v` says whether `P` satisfies
(H) on `R`. -/
theorem oneSidedSharingDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    oneSidedSharingDecisionOn P R z idx = some v ↔
      OneSidedSharing P R ∧ (v = true ↔ SatisfiesH P R) :=
  oneSidedSharingDecision_eq_some_iff z idx.mem_list v

end Decision

end Matchings
end Contraction
