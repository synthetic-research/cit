import TranscendentalSyntaxMathlib.Width.ReachedSites
import TranscendentalSyntaxMathlib.Width.StepCycleDecision

/-!
# Row 11: one-sided sharing

Row 11 ("one-sided sharing") of Table 5 of Theorem 7.12, "Decidable fragments" (RES-082), of
Paper IV (Resources) at main 67ceca11, Section 7.7, with its proof in Appendix A.6 ("Linear
arguments and one-sided sharing"). The positions on `R` can be marked in or out, with opposite
marks on any two partners, so that no variable has two places among the arguments of the out
positions of its index (`OneSidedMarking`, `OneSidedSharing`).

* **At most one internal switch** (`IsRun.eq_of_internalSwitch`): with such a marking, every run
  of the address automaton has at most one internal switch.
* **The depth bound** (`IsRun.length_stack_le`): under (H), a run from the empty stack ends with
  at most `4|P| - 2` letters on its stack. Cut at its internal switch, which keeps the stack, the
  run is made of two runs without internal switches, in each of which the stack grows by less
  than `2|P|`, by Lemma 7.7(3) (`IsRun.not_satisfiesH`).
* **Row 11** (`oneSidedSharing_satisfiesH_iff`): (H) holds exactly when `H_{4|P|-1}` does. Every
  reached site has depth at most `4|P| - 2`, and pruning a unifier at the other sites gives the
  ground unifier (`satisfiesHeight_of_oneSidedSharing`, as `satisfiesHeight_of_noInternalSwitch`
  does for rows 2 and 4).
* **The decision of (H) in row 11** (`oneSidedSharing_summaryCheck_iff`, made a decision by
  `decideSatisfiesHOfOneSidedSharing`): the check of `H_{4|P|-1}` of Proposition 7.5(2)
  (`summaryCheck_iff`), with `|P|` computed (`sizeOnROf_eq`), as the paper decides it.

**The route.** The paper bounds the internal switches of a run that starts at a state `↑` by its
visits: once a crossing is backward, leaving an in position, all the later ones are, and an
internal switch lies in a visit entered by a forward crossing and, if it is left by a crossing,
left by a backward one. Here an invariant takes the place of the visits (`BackwardPhase`): a
situation at a state `↓` at an out position, or at a state `↑` at an in one. Every transition
keeps it (`OneSidedMarking.backwardPhase_of_transition`): a crossing joins partners, whose marks
are opposite, and a switch from an out position goes to an in one. An internal switch is at an in
position (`OneSidedMarking.mark_of_internalSwitch`), so it ends in the invariant and does not
start in it. No start at a state `↑` is needed: every run has at most one internal switch. As for
rows 2 and 4, the reached sites of `Width/ReachedSites.lean` take the place of the sites at which
a label is forced, and `Width/PrunedUnifiers.lean` the place of Lemma A.29, "Forced labels".

Membership in row 11 is decided in `Width/OneSidedSharingDecision.lean`; costs are not formalised.

Uses, from the core: `Literal.Complementary`. From this package: `Width/AddressAutomaton.lean`
(`Situation`, `Direction`, `State.AtPlace`, `Transition`, `IsRun`, `IsInternalSwitch`,
`NoInternalSwitch`, `Transition.atPlace_right`),
`Width/AddressPumping.lean` (`IsRun.not_satisfiesH`), `Width/ReachedSites.lean` (`ReachedSite`,
`ReachedSite.exists_run`, `ReachedSite.of_linked`, `ReachedSite.of_varPlaceOn`,
`reachedSite_of_labelled`), `Width/PrunedUnifiers.lean` (`exists_ground_unifier_of_closed`),
`Width/TreeSummaries.lean` (`summaryCheck`, `summaryCheck_iff`), `Width/StepCycleDecision.lean`
(`sizeOnROf`, `sizeOnROf_eq`), `Width/RouteFlows.lean` (`literalAt`, `argAt`, `PositionOn`),
`Width/Rounds.lean` (`Address`, `subtermAt`), `Width/CycleRankOne.lean` (`sizeOnR`) and
`Width/Matchings.lean` (`SatisfiesH`, `SatisfiesHeight`, `SatisfiesHeight.satisfiesH`). From
Mathlib: `Fintype.ofList`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## One-sided markings -/

section Marking

variable (P : ι → Clause Symbol) (R : Symbol → Prop)

/-- **A one-sided marking** (row 11 of Table 5 of Theorem 7.12, RES-082): a mark for each
position, `true` for in and `false` for out, such that any two partners on `R` have opposite
marks, and no variable has two places among the arguments of the out positions on `R` of its
index. Partners are the positions of complementary literals of a symbol in `R`; the core's
`Literal.Complementary` asks that the equation of their arguments, renamed apart, be solvable
(`complementary_iff_solvable`). -/
structure OneSidedMarking (m : ι → Nat → Bool) : Prop where
  /-- Any two partners have opposite marks. -/
  partners : ∀ {j j' : ι} {p p' : Nat} {a a' : Literal Symbol}, literalAt P j p = some a →
    literalAt P j' p' = some a' → R a.symbol → a.Complementary a' → m j p ≠ m j' p'
  /-- Two places of one variable among the arguments of the out positions of an index are one. -/
  out_places : ∀ {j : ι} {p p' : Nat} {ω ω' : Address} {y : Nat}, PositionOn P R j p →
    PositionOn P R j p' → m j p = false → m j p' = false →
    subtermAt (argAt P j p) ω = some (.var y) → subtermAt (argAt P j p') ω' = some (.var y) →
    (p, ω) = (p', ω')

/-- **Row 11 of Table 5, one-sided sharing** (Theorem 7.12, RES-082): the positions on `R` have a
one-sided marking. -/
def OneSidedSharing : Prop :=
  ∃ m, OneSidedMarking P R m

end Marking

namespace AddressAutomaton

/-- **The backward phase** of a marking `m` (the proof of row 11 in Appendix A.6): a situation at
a state `↓` at an out position, or at a state `↑` at an in one. A run is in it after a backward
crossing, one that leaves an in position, and stays in it. -/
def BackwardPhase (m : ι → Nat → Bool) (x : Situation ι) : Prop :=
  m x.state.index x.state.pos = true ↔ x.state.dir = .up

end AddressAutomaton

/-! ## The backward phase -/

section Phases

open AddressAutomaton

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {m : ι → Nat → Bool}

/-- **An internal switch is at an in position** (row 11): it joins two places of one variable in
one argument, which an out position does not have. -/
theorem OneSidedMarking.mark_of_internalSwitch (hm : OneSidedMarking P R m) {x y : Situation ι}
    (h : Transition P R x y) (hi : IsInternalSwitch x y) : m x.state.index x.state.pos = true := by
  cases h with
  | descent => exact nomatch hi.2.1
  | ascent => exact nomatch hi.1
  | crossing => exact nomatch hi.1
  | @switch j p p' _ _ _ _ hp hp' hne hy hy' =>
    have hpp : p' = p := hi.2.2.2
    show m j p = true
    cases hb : m j p with
    | true => rfl
    | false => exact absurd (hm.out_places hp hp' hb (hpp ▸ hb) hy hy') hne

/-- **Every transition keeps the backward phase** (row 11): a descent and an ascent keep the
position and the direction; a crossing goes from an in position to an out one, as partners have
opposite marks; and a switch from an out position goes to an in one, as no variable has two places
among the arguments of the out positions of its index. -/
theorem OneSidedMarking.backwardPhase_of_transition (hm : OneSidedMarking P R m)
    {x y : Situation ι} (h : Transition P R x y) (hx : BackwardPhase m x) : BackwardPhase m y := by
  cases h with
  | descent => exact hx
  | ascent => exact hx
  | @crossing j j' p p' _ _ _ ha ha' hR hc =>
    have hin : m j p = true := hx.mpr rfl
    have hne := hm.partners ha ha' hR hc
    show m j' p' = true ↔ Direction.down = Direction.up
    rw [hin] at hne
    exact ⟨fun h' => absurd h'.symm hne, fun h' => nomatch h'⟩
  | @switch j p p' _ _ _ _ hp hp' hne hy hy' =>
    have hout : m j p = false := by
      cases hb : m j p with
      | false => rfl
      | true => exact nomatch (hx.mp hb : Direction.down = Direction.up)
    show m j p' = true ↔ Direction.up = Direction.up
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    cases hb : m j p' with
    | true => rfl
    | false => exact absurd (hm.out_places hp hp' hout hb hy hy') hne

/-- **An internal switch ends in the backward phase** (row 11): it ends at a state `↑` at its own
position, which is in. -/
theorem OneSidedMarking.backwardPhase_of_internalSwitch (hm : OneSidedMarking P R m)
    {x y : Situation ι} (h : Transition P R x y) (hi : IsInternalSwitch x y) :
    BackwardPhase m y := by
  have hin := hm.mark_of_internalSwitch h hi
  rw [← hi.2.2.1, ← hi.2.2.2] at hin
  exact ⟨fun _ => hi.2.1, fun _ => hin⟩

/-- **No internal switch starts in the backward phase** (row 11): it starts at a state `↓` at an
in position. -/
theorem OneSidedMarking.not_backwardPhase_of_internalSwitch (hm : OneSidedMarking P R m)
    {x y : Situation ι} (h : Transition P R x y) (hi : IsInternalSwitch x y) :
    ¬ BackwardPhase m x := fun hx => by
  have hup := hx.mp (hm.mark_of_internalSwitch h hi)
  rw [hi.1] at hup
  exact nomatch hup

end Phases

namespace AddressAutomaton

/-! ## At most one internal switch, and the depth bound -/

section Runs

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {m : ι → Nat → Bool}
  {s : Nat → Situation ι} {n : Nat}

/-- **A transition from a state `↓` to a state `↑` keeps the stack**: it is a switch, and a
switch keeps the stack. -/
theorem Transition.stack_eq_of_down_up {x y : Situation ι} (h : Transition P R x y)
    (hx : x.state.dir = .down) (hy : y.state.dir = .up) : y.stack = x.stack := by
  cases h with
  | descent => exact nomatch hy
  | ascent => exact nomatch hx
  | crossing => exact nomatch hx
  | switch => rfl

/-- **An internal switch keeps the stack**, as every transition from a state `↓` to a state `↑`
does. -/
theorem Transition.stack_eq_of_internalSwitch {x y : Situation ι} (h : Transition P R x y)
    (hi : IsInternalSwitch x y) : y.stack = x.stack :=
  h.stack_eq_of_down_up hi.1 hi.2.1

/-- **A run stays in the backward phase** (row 11): from a situation in it, every later situation
is in it. -/
theorem IsRun.backwardPhase_add (hm : OneSidedMarking P R m) (hs : IsRun P R s n) {i : Nat}
    (hb : BackwardPhase m (s i)) : ∀ k, i + k ≤ n → BackwardPhase m (s (i + k))
  | 0, _ => hb
  | k + 1, hk => hm.backwardPhase_of_transition (hs.2 (i + k) (by omega))
      (IsRun.backwardPhase_add hm hs hb k (by omega))

/-- **At most one internal switch** (row 11; the proof of row 11 in Appendix A.6): two internal
switches of a run are one. The first ends in the backward phase, which the run keeps, and no
internal switch starts in it. -/
theorem IsRun.eq_of_internalSwitch (hm : OneSidedMarking P R m) (hs : IsRun P R s n)
    {i i' : Nat} (hi : i < n) (hi' : i' < n) (h : IsInternalSwitch (s i) (s (i + 1)))
    (h' : IsInternalSwitch (s i') (s (i' + 1))) : i = i' := by
  have key : ∀ a b, a < b → b < n → IsInternalSwitch (s a) (s (a + 1)) →
      ¬ IsInternalSwitch (s b) (s (b + 1)) := by
    intro a b hab hb ha hb'
    have h₁ := hm.backwardPhase_of_internalSwitch (hs.2 a (by omega)) ha
    have h₂ := IsRun.backwardPhase_add hm hs h₁ (b - (a + 1)) (by omega)
    rw [show a + 1 + (b - (a + 1)) = b by omega] at h₂
    exact hm.not_backwardPhase_of_internalSwitch (hs.2 b hb) hb' h₂
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd h' (key i i' hlt hi' h)
  · exact heq
  · exact absurd h (key i' i hgt hi h')

/-- **The depth bound of row 11** (the proof of row 11 in Appendix A.6): under (H), a run of a
finite programme with a one-sided marking, from the empty stack, ends with at most `4|P| - 2`
letters on its stack. Cut at its internal switch, if it has one, which keeps the stack, it is made
of two runs without internal switches, in each of which the stack grows by less than `2|P|`
(Lemma 7.7(3), `IsRun.not_satisfiesH`). -/
theorem IsRun.length_stack_le [Fintype ι] (hm : OneSidedMarking P R m) (hs : IsRun P R s n)
    (h0 : (s 0).stack = []) (hH : SatisfiesH P R) :
    (s n).stack.length + 2 ≤ 4 * sizeOnR P R := by
  by_cases hsw : NoInternalSwitch s n
  · have hlt : (s n).stack.length < 2 * sizeOnR P R := by
      by_contra hle
      refine hs.not_satisfiesH hsw (Nat.zero_le n) le_rfl ?_ hH
      rw [h0, List.length_nil, Nat.zero_add]
      omega
    omega
  · obtain ⟨i, hi, hsi⟩ : ∃ i < n, IsInternalSwitch (s i) (s (i + 1)) :=
      Classical.byContradiction fun hno => hsw fun k hk hk' => hno ⟨k, hk, hk'⟩
    have hs₁ : IsRun P R s i := ⟨hs.1, fun k hk => hs.2 k (by omega)⟩
    have hsw₁ : NoInternalSwitch s i := fun k hk hk' =>
      absurd (hs.eq_of_internalSwitch hm (by omega) hi hk' hsi) (by omega)
    have hlt₁ : (s i).stack.length < 2 * sizeOnR P R := by
      by_contra hle
      refine hs₁.not_satisfiesH hsw₁ (Nat.zero_le i) le_rfl ?_ hH
      rw [h0, List.length_nil, Nat.zero_add]
      omega
    have hs₂ : IsRun P R (fun k => s (k + (i + 1))) (n - (i + 1)) := by
      refine ⟨?_, fun k hk => ?_⟩
      · show (s (0 + (i + 1))).state.AtPlace P R
        rw [Nat.zero_add]
        exact (hs.2 i hi).atPlace_right
      · show Transition P R (s (k + (i + 1))) (s (k + 1 + (i + 1)))
        rw [show k + 1 + (i + 1) = k + (i + 1) + 1 by omega]
        exact hs.2 _ (by omega)
    have hsw₂ : NoInternalSwitch (fun k => s (k + (i + 1))) (n - (i + 1)) := fun k hk hk' => by
      have hk'' : IsInternalSwitch (s (k + (i + 1))) (s (k + (i + 1) + 1)) := by
        rw [show k + (i + 1) + 1 = k + 1 + (i + 1) by omega]
        exact hk'
      exact absurd (hs.eq_of_internalSwitch hm (by omega) hi hk'' hsi) (by omega)
    have hlt₂ : (s n).stack.length < (s i).stack.length + 2 * sizeOnR P R := by
      by_contra hle
      refine hs₂.not_satisfiesH hsw₂ (Nat.zero_le _) le_rfl ?_ hH
      show (s (0 + (i + 1))).stack.length + 2 * sizeOnR P R ≤
        (s (n - (i + 1) + (i + 1))).stack.length
      rw [Nat.zero_add, Nat.sub_add_cancel (show i + 1 ≤ n by omega),
        (hs.2 i hi).stack_eq_of_internalSwitch hsi]
      omega
    omega

end Runs

/-- **One-sided sharing gives `H_{4|P|-1}` under (H)** (row 11 of Theorem 7.12, RES-082; the proof
of row 11 in Appendix A.6): every reached site has depth at most `4|P| - 2`
(`IsRun.length_stack_le`), and pruning a unifier at the other sites gives the ground unifier. The
symbol `c` plays the paper's `nil`. -/
theorem satisfiesHeight_of_oneSidedSharing [Fintype ι] {P : ι → Clause Symbol}
    {R : Symbol → Prop} (c : Symbol) (hP : OneSidedSharing P R) (hH : SatisfiesH P R) :
    SatisfiesHeight P R (4 * sizeOnR P R - 1) := by
  obtain ⟨m, hm⟩ := hP
  intro Γ hΓ
  obtain ⟨θ, hθ⟩ := hH Γ hΓ
  refine exists_ground_unifier_of_closed c hΓ hθ (L := ReachedSite P R Γ)
    (fun _ _ _ hl h => h.of_linked hΓ hl) (fun _ _ _ _ hs hs' h => h.of_varPlaceOn hs hs')
    (fun _ _ _ _ ho hR hu hv => reachedSite_of_labelled ho hR hu hv) (fun o ω h => ?_)
  obtain ⟨s, n, hs, h0, hn⟩ := h.exists_run
  have hle := hs.length_stack_le hm h0 hH
  omega

end AddressAutomaton

/-- **Row 11 of Theorem 7.12** (RES-082; the proof of row 11 in Appendix A.6): a finite programme
with one-sided sharing on `R` satisfies (H) on `R` exactly when it satisfies `H_{4|P|-1}`. The
symbol `c` plays the paper's `nil`. -/
theorem oneSidedSharing_satisfiesH_iff [Fintype ι] {P : ι → Clause Symbol} {R : Symbol → Prop}
    (c : Symbol) (hP : OneSidedSharing P R) :
    SatisfiesH P R ↔ SatisfiesHeight P R (4 * sizeOnR P R - 1) :=
  ⟨AddressAutomaton.satisfiesHeight_of_oneSidedSharing c hP, SatisfiesHeight.satisfiesH⟩

/-! ## The decision of (H) in row 11 -/

section Decision

variable {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (z : Symbol)

/-- **(H) in row 11 is a check of `H_{4|P|-1}`** (Theorem 7.12, RES-082): for a programme of row 11
with its indices listed in `idx`, the check of Proposition 7.5(2) at `4|P| - 1`, with `|P|`
computed, passes exactly when `P` satisfies (H) on `R`. The symbol `z` plays the paper's `nil`. -/
theorem oneSidedSharing_summaryCheck_iff {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (hP : OneSidedSharing P R) :
    summaryCheck P R z idx (4 * sizeOnROf P R idx - 1) = true ↔ SatisfiesH P R := by
  let _ : Fintype ι := Fintype.ofList idx hidx
  rw [sizeOnROf_eq hidx, summaryCheck_iff P R z hidx]
  exact (oneSidedSharing_satisfiesH_iff z hP).symm

/-- **(H) is decidable in row 11**, for a programme with finitely many indices, listed in `idx`: by
the check of `H_{4|P|-1}`. -/
def decideSatisfiesHOfOneSidedSharing {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (hP : OneSidedSharing P R) : Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (oneSidedSharing_summaryCheck_iff z hidx hP)

end Decision

end Matchings
end Contraction
