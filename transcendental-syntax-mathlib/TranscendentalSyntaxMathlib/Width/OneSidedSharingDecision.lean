import TranscendentalSyntaxMathlib.Width.LinearArgumentsDecision
import TranscendentalSyntaxMathlib.Width.OneSidedSharing

/-!
# Row 11: the decisions

The decisions in row 11 ("one-sided sharing") of Table 5 of Theorem 7.12 (RES-082) of Paper IV
(Resources), Section 7.7: from the clauses and a list of every index, whether a finite programme
lies in row 11 and, when it does, whether it satisfies (H).

* **The positions on `R`** (`positionsOnRList`, `mem_positionsOnRList`): the pairs of an index of
  the list and a position on `R` of its clause, found by `positionOnB`.
* **The out variables** (`outVars`, `outVars_nodup_iff`): for a mark on each position, the list of
  the variables of the arguments of the out positions on `R` of an index has no repeats exactly
  when no variable has two places among them, as a one-sided marking asks.
* **Row 11 from the clauses** (`oneSidedSharingB`, `oneSidedSharingB_iff`, made a decision by
  `decideOneSidedSharing`): one of the markings of the positions on `R` by in and out
  (`markings`, read by `markOf`) gives opposite marks to any two partners, found by `linkB`
  (`partnersMarkedB`), and leaves no variable two places among the out arguments of an index
  (`outPlacesB`). A one-sided marking matters only at the positions on `R`, where it is one of
  these markings (`markOf_map`), so the search is complete.
* **The decisions** (`oneSidedSharingDecision`, its `_eq_none_iff` and `_eq_some_iff`, and
  `oneSidedSharingDecisionOn` on a list of every index): `none` outside row 11, and otherwise the
  check of `H_{4|P|-1}` of Proposition 7.5(2) (`oneSidedSharing_summaryCheck_iff`).

The decision of whether `P` lies in row 11 is the paper's (the proof of the last sentence of
Theorem 7.12 in Appendix A.6): one of finitely many markings, each checked by reading the
arguments and the partners. The cost is not formalised: the search tries the `2^k` markings of
`k` positions on `R`.

Uses, from the core: `Term.vars`, `Term.Absent`, `ResourceOverlay.Linear`, `Literal`. From Lean:
`List.find?`, `List.nodup_range`, `List.pairwise_cons`. From Mathlib: `List.sections`,
`List.mem_sections`, `List.nodup_flatMap`, `List.Nodup.pairwise_of_forall_ne`, `List.forall₂_same`,
`List.forall₂_map_left_iff`, `List.forall₂_map_right_iff`. From this package:
`Width/OneSidedSharing.lean` (`OneSidedMarking`, `OneSidedSharing`,
`oneSidedSharing_summaryCheck_iff`), `Width/LinearArgumentsDecision.lean`
(`absent_iff_not_mem_vars`, `linear_iff_nodup_vars`), `Width/LinearArguments.lean`
(`not_absent_of_subtermAt`, `exists_subtermAt_var_of_not_absent`, `Linear.eq_of_subtermAt_var`,
`linear_iff_eq_of_subtermAt_var`), `Width/TreeSummaries.lean` (`linkB`, `linkB_iff`,
`summaryCheck`), `Width/Matchings.lean` (`complementary_iff_solvable`, `SatisfiesH`),
`Width/RouteFlows.lean` (`literalAt`, `argAt`, `PositionOn`, `lt_length_of_literalAt`),
`Width/StepCycleDecision.lean` (`sizeOnROf`) and `Width/ShiftGradedHypothesis.lean`
(`positionOnB`, `positionOnB_iff`, `IndexList`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## The positions on `R` -/

section Positions

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]

/-- **The positions on `R`** of the indices in `idx`: the pairs of an index and a position on `R`
of its clause. -/
def positionsOnRList (idx : List ι) : List (ι × Nat) :=
  idx.flatMap fun j => ((List.range (P j).length).filter (positionOnB P R j)).map ((j, ·))

variable {P R} in
/-- **The positions on `R` of the list** are those of the indices in it. -/
theorem mem_positionsOnRList {idx : List ι} {q : ι × Nat} :
    q ∈ positionsOnRList P R idx ↔ q.1 ∈ idx ∧ PositionOn P R q.1 q.2 := by
  obtain ⟨j, p⟩ := q
  simp only [positionsOnRList, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', p', ⟨-, hp'⟩, rfl, rfl⟩
    exact ⟨hj', positionOnB_iff.mp hp'⟩
  · rintro ⟨hj, hp⟩
    obtain ⟨a, ha, -⟩ := id hp
    exact ⟨j, hj, p, ⟨lt_length_of_literalAt ha, positionOnB_iff.mpr hp⟩, rfl, rfl⟩

end Positions

/-! ## The out variables -/

section OutVariables

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]

/-- **The out variables of an index** for a mark `m` on each position, `false` for out: the
variables of the arguments of its out positions on `R`, in order, with repetitions. -/
def outVars (m : ι → Nat → Bool) (j : ι) : List Nat :=
  ((List.range (P j).length).filter fun p => positionOnB P R j p && !m j p).flatMap fun p =>
    (argAt P j p).vars

variable {P R}

/-- A variable at an address of a term is in the list of its variables. -/
theorem mem_vars_of_subtermAt {t : Term Symbol} {ω : Address} {y : Nat}
    (h : subtermAt t ω = some (.var y)) : y ∈ t.vars := by
  by_contra hy
  exact not_absent_of_subtermAt h (fun hne => (show y ≠ y from hne) rfl)
    (absent_iff_not_mem_vars.mpr hy)

/-- Two different members of a list that is pairwise related by a symmetric relation are related.
-/
theorem rel_of_pairwise_of_ne {α : Type*} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a) :
    ∀ {l : List α}, l.Pairwise r → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → r a b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact h.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hs _ _ (h.1 a ha')
      · exact rel_of_pairwise_of_ne hs h.2 ha' hb' hab

/-- **The out variables have no repeats exactly when no variable has two places among the
arguments of the out positions on `R` of the index**, the condition of a one-sided marking. -/
theorem outVars_nodup_iff {m : ι → Nat → Bool} {j : ι} :
    (outVars P R m j).Nodup ↔ ∀ {p p' : Nat} {ω ω' : Address} {y : Nat}, PositionOn P R j p →
      PositionOn P R j p' → m j p = false → m j p' = false →
      subtermAt (argAt P j p) ω = some (.var y) → subtermAt (argAt P j p') ω' = some (.var y) →
      (p, ω) = (p', ω') := by
  have hmem : ∀ {p : Nat}, p ∈ (List.range (P j).length).filter
      (fun p => positionOnB P R j p && !m j p) ↔ PositionOn P R j p ∧ m j p = false := by
    intro p
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      positionOnB_iff]
    constructor
    · rintro ⟨-, h, hm⟩
      exact ⟨h, hm⟩
    · rintro ⟨h, hm⟩
      obtain ⟨a, ha, -⟩ := id h
      exact ⟨lt_length_of_literalAt ha, h, hm⟩
  have hnd : ((List.range (P j).length).filter
      (fun p => positionOnB P R j p && !m j p)).Nodup :=
    List.nodup_range.filter _
  rw [outVars, List.nodup_flatMap]
  constructor
  · rintro ⟨hlin, hdis⟩ p p' ω ω' y hp hp' hm hm' hω hω'
    by_cases hpp : p = p'
    · subst hpp
      have hl : ResourceOverlay.Linear (argAt P j p) :=
        linear_iff_nodup_vars.mpr (hlin p (hmem.mpr ⟨hp, hm⟩))
      exact Prod.ext rfl (Linear.eq_of_subtermAt_var hl hω hω')
    · exfalso
      have hd : List.Disjoint (argAt P j p).vars (argAt P j p').vars :=
        rel_of_pairwise_of_ne (fun _ _ h => List.Disjoint.symm h) hdis (hmem.mpr ⟨hp, hm⟩)
          (hmem.mpr ⟨hp', hm'⟩) hpp
      exact hd (mem_vars_of_subtermAt hω) (mem_vars_of_subtermAt hω')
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
def markOf (L : List ((ι × Nat) × Bool)) (j : ι) (p : Nat) : Bool :=
  ((L.find? fun e => e.1 = (j, p)).map Prod.snd).getD true

/-- **The markings of the positions on `R`**: every choice of in or out at each of them. -/
def markings : List (List ((ι × Nat) × Bool)) :=
  ((positionsOnRList P R idx).map fun q => [(q, false), (q, true)]).sections

/-- Whether a marking gives opposite marks to any two partners on `R`. -/
def partnersMarkedB (L : List ((ι × Nat) × Bool)) : Bool :=
  (positionsOnRList P R idx).all fun q => (positionsOnRList P R idx).all fun q' =>
    !linkB P R q.1 q.2 q'.1 q'.2 || markOf L q.1 q.2 != markOf L q'.1 q'.2

/-- Whether no variable has two places among the arguments of the out positions of an index, for
a marking. -/
def outPlacesB (L : List ((ι × Nat) × Bool)) : Bool :=
  idx.all fun j => decide (outVars P R (markOf L) j).Nodup

/-- **Whether `P` lies in row 11**, read from the clauses of the indices in `idx`: one of the
markings of the positions on `R` gives opposite marks to partners and leaves no variable two
places among the out arguments of an index. -/
def oneSidedSharingB : Bool :=
  (markings P R idx).any fun L => partnersMarkedB P R idx L && outPlacesB P R idx L

variable {P R idx}

/-- The marking that lists each position of `Q` with its mark under `m` gives each of them that
mark. -/
theorem markOf_map {m : ι → Nat → Bool} {Q : List (ι × Nat)} {q : ι × Nat} (hq : q ∈ Q) :
    markOf (Q.map fun q => (q, m q.1 q.2)) q.1 q.2 = m q.1 q.2 := by
  unfold markOf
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
    refine ⟨markOf L, fun {j j' p p' a a'} ha ha' hR hc => ?_, fun {j p p' ω ω' y} hp hp' hm hm'
      hω hω' => ?_⟩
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
      exact (outVars_nodup_iff.mp (of_decide_eq_true h)) hp hp' hm hm' hω hω'
  · rintro ⟨m, hm⟩
    refine ⟨(positionsOnRList P R idx).map fun q => (q, m q.1 q.2), ?_, ?_, ?_⟩
    · rw [markings, List.mem_sections, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun q _ => by cases m q.1 q.2 <;> simp
    · refine List.all_eq_true.mpr fun q hq => List.all_eq_true.mpr fun q' hq' => ?_
      rw [markOf_map hq, markOf_map hq']
      cases hl : linkB P R q.1 q.2 q'.1 q'.2 with
      | false => rfl
      | true =>
        obtain ⟨a, a', ha, ha', hR, hc⟩ := linkB_iff.mp hl
        simp only [Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq]
        exact hm.partners ha ha' hR hc
    · refine List.all_eq_true.mpr fun j _ => decide_eq_true (outVars_nodup_iff.mpr ?_)
      intro p p' ω ω' y hp hp' hmp hmp' hω hω'
      have hq : (j, p) ∈ positionsOnRList P R idx := mem_positionsOnRList.mpr ⟨hidx j, hp⟩
      have hq' : (j, p') ∈ positionsOnRList P R idx := mem_positionsOnRList.mpr ⟨hidx j, hp'⟩
      rw [markOf_map hq] at hmp
      rw [markOf_map hq'] at hmp'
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
