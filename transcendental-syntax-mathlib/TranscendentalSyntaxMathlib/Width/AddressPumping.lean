import TranscendentalSyntaxMathlib.Width.RunMatchings

/-!
# Address pumping

Lemma 7.7(3), "Address pumping" (RES-077), of Paper IV (Resources) at main 67ceca11, Section 7.3
("Address pumping"), for the address automaton of `Width/AddressAutomaton.lean`. Parts (1) and (2)
are in `Width/AddressAutomaton.lean` and `Width/RunMatchings.lean`.

* **Lemma 7.7(3)** (`IsRun.exists_not_solvable`, `IsRun.not_satisfiesH`): if a run of a finite
  programme without internal switches has a situation whose stack is longer, by at least `2|P|`,
  than that of an earlier situation, then `P` violates (H) on `R`. The matching of some closed walk
  of steps, whose graph is a cycle, is not solvable; each of its links joins the two positions of a
  crossing of the run (`LinksFollowCrossings`), which `Width/PartnerSetPumping.lean` uses for the
  matchings for a partner set.

**The proof** is the paper's.
* Each transition makes the stack longer by at most one letter (`Transition.length_stack_le`), so
  the lengths of the stacks pass through every length between two of them
  (`IsRun.exists_length_eq`).
* For each length `ℓ` between those of the two situations, take the last situation of the segment
  between them whose stack has `ℓ` letters (`lastAt`, `IsRun.lastAt_spec`). After it, every stack
  is longer (`IsRun.length_lt_of_lastAt_lt`): a shorter one would have to pass through `ℓ` letters
  again. So these situations come in the order of their lengths (`IsRun.lastAt_lt_lastAt`).
* Of the `2|P| + 1` lengths from the first one, two, `ℓ < ℓ'`, have the same state at their last
  situations, as there are at most `2|P|` states (`card_states_le`).
* Between these two situations no stack has fewer than `ℓ` letters
  (`IsRun.le_length_of_lastAt_le`). Dropping the bottom `ℓ` letters of each stack (`dropBottom`)
  keeps the transitions (`Transition.dropBottom`). This gives a closed run of positive length from
  the empty stack to a stack `ζ` of `ℓ' - ℓ` letters (`IsRun.not_solvable_of_segment`).
* By Lemma 7.7(2) the matching of a closed walk of steps realises it, with one instance `γ` for its
  first and last visits (`IsRun.exists_closedWalk`). If that matching had a unifier `θ`, then by
  Lemma 7.7(1) (`Realises.denote_eq`) the last situation would denote, as `t_r^γ[θ]|_{ωζ}`, the
  subterm `t_r^γ[θ]|_ω` that the first one denotes. That would be a term equal to one of its proper
  subterms, which is impossible (`length_add_height_le`).

The paper also notes that the segment never pops the bottom `ℓ` letters of the stack. The proof
here does not need it: that no stack is shorter than `ℓ` is enough to drop them.

Uses, from the core: `Interaction.Solvable`, `Solves`, `slot`. From this package:
`Width/AddressAutomaton.lean` (the automaton, `denote`, `Realises.denote_eq`, `states`,
`mem_states`, `card_states_le`, `subtermAt_append`, `subtermAt_rename_subst`),
`Width/RunMatchings.lean` (`IsRun.exists_closedWalk`, `LinksFollowCrossings`),
`Width/WalkMatchings.lean` (`IsClosedWalk`,
`walkMatching`), `Width/Matchings.lean` (`IsMatching`, `Connected`, `cycleRank`, `SatisfiesH`),
`Width/Rounds.lean` (`length_add_height_le`) and `Width/CycleRankOne.lean` (`sizeOnR`). From
Mathlib: `Nat.findGreatest` with `findGreatest_spec`, `findGreatest_le` and
`findGreatest_is_greatest`; `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

namespace AddressAutomaton

/-! ## The stack of a transition -/

section Stacks

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- **A transition makes the stack longer by at most one letter**: only an ascent pushes one. -/
theorem Transition.length_stack_le {x y : Situation ι} (h : Transition P R x y) :
    y.stack.length ≤ x.stack.length + 1 := by
  cases h with
  | @descent _ _ _ β b =>
    show β.length ≤ (b :: β).length + 1
    simp only [List.length_cons]
    omega
  | @ascent _ _ _ β b =>
    show (b :: β).length ≤ β.length + 1
    simp only [List.length_cons]
    omega
  | @crossing _ _ _ _ β =>
    show β.length ≤ β.length + 1
    omega
  | @switch _ _ _ _ _ β =>
    show β.length ≤ β.length + 1
    omega

/-- **The situation `x` without the bottom `L` letters of its stack.** -/
def dropBottom (L : Nat) (x : Situation ι) : Situation ι :=
  ⟨x.state, x.stack.take (x.stack.length - L)⟩

/-- **The transitions do not see the bottom of the stack**: a transition between two situations
whose stacks have at least `L` letters is still one when the bottom `L` letters of both stacks are
dropped. A descent pops, and an ascent pushes, at the front of the stack; crossings and switches
keep it. -/
theorem Transition.dropBottom {x y : Situation ι} (h : Transition P R x y) {L : Nat}
    (hx : L ≤ x.stack.length) (hy : L ≤ y.stack.length) :
    Transition P R (dropBottom L x) (dropBottom L y) := by
  cases h with
  | @descent j p ω β b l r hp hω =>
    have hy' : L ≤ β.length := hy
    show Transition P R ⟨⟨j, p, ω, .down⟩, (b :: β).take ((b :: β).length - L)⟩
      ⟨⟨j, p, b :: ω, .down⟩, β.take (β.length - L)⟩
    rw [List.length_cons, show β.length + 1 - L = β.length - L + 1 by omega, List.take_succ_cons]
    exact .descent hp hω
  | @ascent j p ω β b h =>
    have hx' : L ≤ β.length := hx
    show Transition P R ⟨⟨j, p, b :: ω, .up⟩, β.take (β.length - L)⟩
      ⟨⟨j, p, ω, .up⟩, (b :: β).take ((b :: β).length - L)⟩
    rw [List.length_cons, show β.length + 1 - L = β.length - L + 1 by omega, List.take_succ_cons]
    exact .ascent h
  | crossing ha ha' hR hc => exact .crossing ha ha' hR hc
  | switch hp hp' hne hy₁ hy₂ => exact .switch hp hp' hne hy₁ hy₂

end Stacks

/-! ## The last situation with each stack length -/

section Lengths

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {s : Nat → Situation ι} {n : Nat}

/-- **The stacks pass through every length between two of theirs**: if the stack of situation `a`
has at most `ℓ` letters and that of a later situation `b` at least `ℓ`, then some situation between
them has a stack of exactly `ℓ` letters, as each transition pushes at most one letter. -/
theorem IsRun.exists_length_eq (hs : IsRun P R s n) {a b ℓ : Nat} (hab : a ≤ b) (hb : b ≤ n)
    (ha : (s a).stack.length ≤ ℓ) (hb' : ℓ ≤ (s b).stack.length) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ (s k).stack.length = ℓ := by
  have key : ∀ d, a + d ≤ n → ℓ ≤ (s (a + d)).stack.length →
      ∃ k, a ≤ k ∧ k ≤ a + d ∧ (s k).stack.length = ℓ := by
    intro d
    induction d with
    | zero =>
      intro _ h
      rw [Nat.add_zero] at h
      exact ⟨a, le_rfl, by omega, by omega⟩
    | succ d ih =>
      intro hd h
      rw [← Nat.add_assoc] at h
      by_cases h' : ℓ ≤ (s (a + d)).stack.length
      · obtain ⟨k, hk₁, hk₂, hk⟩ := ih (by omega) h'
        exact ⟨k, hk₁, by omega, hk⟩
      · have := (hs.2 (a + d) (by omega)).length_stack_le
        exact ⟨a + d + 1, by omega, by omega, by omega⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact key d hb hb'

/-- **The last situation with `ℓ` letters** on its stack in the segment from `i` to `i'`: the last
`k` with `i ≤ k ≤ i'` whose stack has `ℓ` letters (Mathlib's `Nat.findGreatest`; `0` when there
is none, and the lemmas below assume one). -/
def lastAt (s : Nat → Situation ι) (i i' ℓ : Nat) : Nat :=
  Nat.findGreatest (fun k => i ≤ k ∧ (s k).stack.length = ℓ) i'

/-- **The last situation with `ℓ` letters lies in the segment**: for `ℓ` between the lengths of
the stacks at the two ends of the segment, there is a last situation with `ℓ` letters, in the
segment. -/
theorem IsRun.lastAt_spec (hs : IsRun P R s n) {i i' ℓ : Nat} (hii : i ≤ i') (hi' : i' ≤ n)
    (h₁ : (s i).stack.length ≤ ℓ) (h₂ : ℓ ≤ (s i').stack.length) :
    i ≤ lastAt s i i' ℓ ∧ lastAt s i i' ℓ ≤ i' ∧ (s (lastAt s i i' ℓ)).stack.length = ℓ := by
  obtain ⟨k, hk₁, hk₂, hk⟩ := hs.exists_length_eq hii hi' h₁ h₂
  have h := Nat.findGreatest_spec (P := fun k => i ≤ k ∧ (s k).stack.length = ℓ) hk₂ ⟨hk₁, hk⟩
  exact ⟨h.1, Nat.findGreatest_le _, h.2⟩

/-- **After the last situation with `ℓ` letters, every stack of the segment is longer**: a shorter
one would have to pass through `ℓ` letters again on the way to the end of the segment. -/
theorem IsRun.length_lt_of_lastAt_lt (hs : IsRun P R s n) {i i' ℓ k : Nat} (hi' : i' ≤ n)
    (h₂ : ℓ ≤ (s i').stack.length) (hk : lastAt s i i' ℓ < k) (hki : k ≤ i') (hik : i ≤ k) :
    ℓ < (s k).stack.length := by
  by_contra hle
  obtain ⟨k', hk'₁, hk'₂, hk'⟩ := hs.exists_length_eq hki hi' (by omega) h₂
  exact Nat.findGreatest_is_greatest (P := fun k => i ≤ k ∧ (s k).stack.length = ℓ)
    (lt_of_lt_of_le hk hk'₁) hk'₂ ⟨by omega, hk'⟩

/-- **The last situations come in the order of their lengths**: for `ℓ < ℓ'` between the lengths
at the two ends of the segment, the last situation with `ℓ` letters comes before the last one with
`ℓ'` letters. -/
theorem IsRun.lastAt_lt_lastAt (hs : IsRun P R s n) {i i' ℓ ℓ' : Nat} (hii : i ≤ i')
    (hi' : i' ≤ n) (h₁ : (s i).stack.length ≤ ℓ) (hℓ : ℓ < ℓ') (h₂ : ℓ' ≤ (s i').stack.length) :
    lastAt s i i' ℓ < lastAt s i i' ℓ' := by
  obtain ⟨ha₁, ha₂, ha⟩ := hs.lastAt_spec hii hi' h₁ (by omega)
  obtain ⟨-, -, hb⟩ := hs.lastAt_spec hii hi' (by omega) h₂
  by_contra hle
  rcases Nat.lt_or_ge (lastAt s i i' ℓ') (lastAt s i i' ℓ) with hlt | hge
  · have := hs.length_lt_of_lastAt_lt hi' h₂ hlt ha₂ ha₁
    omega
  · have he : lastAt s i i' ℓ' = lastAt s i i' ℓ := by omega
    rw [he] at hb
    omega

/-- **From the last situation with `ℓ` letters to the end of the segment, no stack is shorter
than `ℓ`.** -/
theorem IsRun.le_length_of_lastAt_le (hs : IsRun P R s n) {i i' ℓ k : Nat} (hii : i ≤ i')
    (hi' : i' ≤ n) (h₁ : (s i).stack.length ≤ ℓ) (h₂ : ℓ ≤ (s i').stack.length)
    (hk : lastAt s i i' ℓ ≤ k) (hki : k ≤ i') : ℓ ≤ (s k).stack.length := by
  obtain ⟨ha₁, -, ha⟩ := hs.lastAt_spec hii hi' h₁ h₂
  rcases Nat.lt_or_ge (lastAt s i i' ℓ) k with h | h
  · exact (hs.length_lt_of_lastAt_lt hi' h₂ h hki (by omega)).le
  · have he : k = lastAt s i i' ℓ := by omega
    rw [he, ha]

end Lengths

/-! ## Lemma 7.7(3): pumping -/

section Pumping

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {s : Nat → Situation ι} {n : Nat}

/-- **Pumping on a segment**: let two situations `a < b` of a run without internal switches have
one state, the stack `L` letters at `a` and more at `b`, and no stack with fewer than `L` letters
in between. Then the matching of some closed walk of steps, whose graph is a cycle, is not
solvable; each of its links follows a crossing of the run. -/
theorem IsRun.not_solvable_of_segment (hs : IsRun P R s n) (hsw : NoInternalSwitch s n)
    {a b L : Nat} (hab : a < b) (hb : b ≤ n) (hst : (s b).state = (s a).state)
    (hL : ∀ k, a ≤ k → k ≤ b → L ≤ (s k).stack.length) (ha : (s a).stack.length = L)
    (hbL : L < (s b).stack.length) :
    ∃ W, IsClosedWalk P R W ∧ IsMatching P R (walkMatching W) ∧ Connected (walkMatching W) ∧
      cycleRank (walkMatching W) = 1 ∧ ¬ (walkMatching W).Solvable P ∧
      LinksFollowCrossings (walkMatching W) s n := by
  -- the segment from `a` to `b`, without the bottom `L` letters of its stacks
  have hr : IsRun P R (fun k => dropBottom L (s (a + k))) (b - a) :=
    ⟨hs.atPlace a (by omega), fun k hk => (hs.2 (a + k) (by omega)).dropBottom
      (hL _ (by omega) (by omega)) (hL _ (by omega) (by omega))⟩
  have hsw' : NoInternalSwitch (fun k => dropBottom L (s (a + k))) (b - a) :=
    fun k hk => hsw (a + k) (by omega)
  have hc : IsClosed (fun k => dropBottom L (s (a + k))) (b - a) := by
    show (s (a + (b - a))).state = (s (a + 0)).state
    rw [Nat.add_sub_of_le hab.le, Nat.add_zero]
    exact hst
  obtain ⟨W, γ, hW, hM, hC, h1, hΓ, hγ, hlinks⟩ := hr.exists_closedWalk hsw' hc (by omega)
  refine ⟨W, hW, hM, hC, h1, ?_, fun l hl => ?_⟩
  swap
  · -- a crossing of the segment is one of the run, `a` situations later
    obtain ⟨c, hcn, hcross, h₁, h₂, h₃, h₄⟩ := hlinks l hl
    exact ⟨a + c, by omega, hcross, h₁, h₂, h₃, h₄⟩
  rintro ⟨θ, hθ⟩
  -- the last situation denotes the subterm that the first one denotes
  have hd := Realises.denote_eq hr hΓ hθ (b - a) le_rfl
  rw [hγ] at hd
  obtain ⟨-, u, hu⟩ := hs.atPlace a (by omega)
  have hv := subtermAt_rename_subst (slot (γ 0)) θ hu
  simp only [denote, dropBottom, Nat.add_sub_of_le hab.le, Nat.add_zero, hst, ha, Nat.sub_self,
    List.take_zero, List.reverse_nil, List.nil_append] at hd
  rw [subtermAt_append, hv] at hd
  -- a term equal to one of its proper subterms
  have hlen := length_add_height_le hd
  simp only [List.length_reverse, List.length_take] at hlen
  omega

/-- **Lemma 7.7(3)** ("Address pumping", RES-077): in a run of a finite programme without internal
switches, if the stack of situation `i'` is longer, by at least `2|P|`, than that of an earlier
situation `i`, then the matching of some closed walk of steps, whose graph is a cycle, is not
solvable. Each link of that matching follows a crossing of the run. -/
theorem IsRun.exists_not_solvable [Fintype ι] (hs : IsRun P R s n) (hsw : NoInternalSwitch s n)
    {i i' : Nat} (hii : i ≤ i') (hi' : i' ≤ n)
    (hlen : (s i).stack.length + 2 * sizeOnR P R ≤ (s i').stack.length) :
    ∃ W, IsClosedWalk P R W ∧ IsMatching P R (walkMatching W) ∧ Connected (walkMatching W) ∧
      cycleRank (walkMatching W) = 1 ∧ ¬ (walkMatching W).Solvable P ∧
      LinksFollowCrossings (walkMatching W) s n := by
  classical
  have hrange : ∀ m, m ≤ 2 * sizeOnR P R →
      (s i).stack.length ≤ (s i).stack.length + m ∧
        (s i).stack.length + m ≤ (s i').stack.length := fun m hm => ⟨by omega, by omega⟩
  -- two of the `2|P| + 1` lengths from that at `i` have one state at their last situations
  have hmaps : Set.MapsTo (fun m => (s (lastAt s i i' ((s i).stack.length + m))).state)
      (Finset.range (2 * sizeOnR P R + 1) : Set Nat) (states P R : Set (State ι)) := by
    intro m hm
    have hm' : m ≤ 2 * sizeOnR P R := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp hm)
      omega
    obtain ⟨-, h₂, -⟩ := hs.lastAt_spec hii hi' (hrange m hm').1 (hrange m hm').2
    exact Finset.mem_coe.mpr (mem_states (hs.atPlace _ (h₂.trans hi')))
  have hcard : (states P R).card < (Finset.range (2 * sizeOnR P R + 1)).card := by
    rw [Finset.card_range]
    have := card_states_le (P := P) (R := R)
    omega
  obtain ⟨m, hm, m', hm', hne, hst⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  -- the segment between the last situations of the two lengths
  have key : ∀ m m', m < m' → m' ≤ 2 * sizeOnR P R →
      (s (lastAt s i i' ((s i).stack.length + m))).state =
        (s (lastAt s i i' ((s i).stack.length + m'))).state →
      ∃ W, IsClosedWalk P R W ∧ IsMatching P R (walkMatching W) ∧ Connected (walkMatching W) ∧
        cycleRank (walkMatching W) = 1 ∧ ¬ (walkMatching W).Solvable P ∧
        LinksFollowCrossings (walkMatching W) s n := by
    intro m m' hmm hm' hst
    have hm : m ≤ 2 * sizeOnR P R := by omega
    obtain ⟨-, -, ha⟩ := hs.lastAt_spec hii hi' (hrange m hm).1 (hrange m hm).2
    obtain ⟨-, hb₂, hb⟩ := hs.lastAt_spec hii hi' (hrange m' hm').1 (hrange m' hm').2
    have hlt := hs.lastAt_lt_lastAt hii hi' (hrange m hm).1
      (show (s i).stack.length + m < (s i).stack.length + m' by omega) (hrange m' hm').2
    exact hs.not_solvable_of_segment hsw hlt (hb₂.trans hi') hst.symm
      (fun k hk hk' => hs.le_length_of_lastAt_le hii hi' (hrange m hm).1 (hrange m hm).2 hk
        (hk'.trans hb₂)) ha (by omega)
  have hm₁ := Finset.mem_range.mp hm
  have hm₁' := Finset.mem_range.mp hm'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key m m' h (by omega) hst
  · exact key m' m h (by omega) hst.symm

/-- **Lemma 7.7(3), as a violation of (H)**: such a run shows that `P` does not satisfy (H) on
`R`. -/
theorem IsRun.not_satisfiesH [Fintype ι] (hs : IsRun P R s n) (hsw : NoInternalSwitch s n)
    {i i' : Nat} (hii : i ≤ i') (hi' : i' ≤ n)
    (hlen : (s i).stack.length + 2 * sizeOnR P R ≤ (s i').stack.length) : ¬ SatisfiesH P R :=
  fun hH => by
    obtain ⟨W, -, hM, -, -, hns, -⟩ := hs.exists_not_solvable hsw hii hi' hlen
    exact hns (hH _ hM)

end Pumping

end AddressAutomaton

end Matchings
end Contraction
