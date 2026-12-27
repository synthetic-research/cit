import TranscendentalSyntaxMathlib.Width.MachineHeights

/-!
# The least height of doubling machines

Theorem 7.35 ("Doubling machines") of Paper IV (Resources) at main 53df42cb, Section 7.10
("Slots and doubling"), (2), the least `d`, for a doubling machine `P` without halving slots and
with bounded levels, on `{b}`, with `L` its largest level: the least `d` such that `P` satisfies
`H_d` is `r + L + 1` if `a_{T_w(0)}(u) = L` for some word `w`, possibly empty, some flow `f` and
some variable `u` of a pair slot of `f`, and `r + L` otherwise. The flows `f` are those other than
`S`, as `S` has no pair slot. `Width/MachineHeights.lean` gives the upper bounds; this module gives
the lower bounds, which hold for every doubling machine.

* **Values along a word** (`realizes_of_valuePairs`, `valuePairs_last`,
  `valuePairs_append_singleton`): values along a word are realized by its path, the last of them
  has the property of the values, and the values along `w i` are values along `w` followed by a
  step of `i`. Under `H_d` every word has ground values within height `d` along it
  (`DoublingMachine.exists_valuePairs_of_satisfiesHeight`).
* **The last argument of a word** (`DoublingMachine.instance_of_valuePairs`,
  `DoublingMachine.add_wordLevels_le`, `DoublingMachine.add_largestLevel_le`): the values along a
  word with a letter other than `S` end at an instance of `u(T_w(0))` (Lemma "Levels"), at least
  `r + T_w(0)_s` high at each slot `s`, and the words of swaps have the levels `0`; so under `H_d`
  every level `ℓ` has `r + ℓ ≤ d`, the levels are bounded, and `r + L ≤ d`.
* **A pair slot after a word** (`DoublingMachine.add_pieceLevel_lt`): along the word `w f`, the
  left argument of the step of `f` is an instance of `u(T_w(0))`, so a variable `u` of `f` takes a
  value at least `a_{T_w(0)}(u)` high, the value at a slot of its piece (Lemma "Levels"), and a
  pair slot that holds `u` is at least `a_{T_w(0)}(u) + 1` high; so `r + a_{T_w(0)}(u) < d`.
* **The least `d`** (`DoublingMachine.isLeast_of_pieceLevel_eq`,
  `DoublingMachine.isLeast_of_pieceLevel_ne`), with the upper bounds of
  `Width/MachineHeights.lean`.

Uses, from the core: `ResourcePath.Path.cons`, `Path.realizes`; `GroundBasis.Instance`,
`Instance.trans`; `ResourceInteraction.programme`; `ProtectedFork.height`; `Term`, `Term.pair`,
`Term.subst`, `Term.Absent`, `Term.subst_pair`, `Term.subst_var`. From this package:
`Width/MachineFlows.lean` (`DoublingMachine`, `DoublingMachine.NoHalving`, `MachineFlow.full_left`,
`MachineFlow.left`, `slotAt`, `dbls`, `pairBit`), `Width/MachineLevels.lean` (`pieceLevel`,
`mem_pieceSlots`, `uTerm`, `wordLevels`, `levels`, `largestLevel`, `instance_uTerm_iff`,
`instance_uTerm_zero`, `wordLevels_swaps`, `slots_of_eq`, `MachineFlow.subst_eq_of_mem`,
`MachineFlow.subst_eq_of_slotJoined`), `Width/MachineWords.lean` (`DoublingMachine.rightValues`,
`DoublingMachine.satisfiesH_iff_words`), `Width/TokenWalks.lean` (`zero_mem_levels`),
`Width/MachineHeights.lean` (`height_dbls`, `le_height_fullTerm`, `le_height_uTerm`,
`height_le_of_instance`, `DoublingMachine.satisfiesHeight_of_bddAbove`,
`DoublingMachine.satisfiesHeight_of_pieceLevel_ne`), `Width/ProgrammeWords.lean` (`pathOfWord`,
`isRoute_of_realizes`), `Width/ClosingRotation.lean` (`flowCloses_iff`), `Width/GroundRoutes.lean`
(`valuePairs`, `ValueStep`, `GroundWithin`), `Width/ClosingValues.lean`
(`OneSymbol.satisfiesHeight_iff_routeValues`), `Width/RouteFlows.lean` (`oneSymbol_flowsOn`,
`hasPosition_flowsOn`), `Width/WordMatchings.lean` (`flowsOn`) and `Width/Matchings.lean`
(`SatisfiesHeight`, `SatisfiesHeight.satisfiesH`). From Mathlib: `IsLeast`, `csSup_le`,
`Finset.sup_le`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceInteraction GroundBasis

universe u v
variable {Symbol : Type u} {ι : Type v}

/-- **Values along a word are realized by its path.** -/
theorem realizes_of_valuePairs {E : ι → Term Symbol × Term Symbol} {V : Term Symbol → Prop} :
    ∀ (j : ι) (js : List ι) {g g' : Term Symbol}, Matchings.valuePairs E V (j :: js) g g' →
      (pathOfWord E j js).realizes g g'
  | _, [], _, _, ⟨_, ⟨_, _, τ, h₁, h₂⟩, he⟩ => ⟨τ, h₁, h₂.trans he⟩
  | j, j' :: js, _, _, ⟨_, ⟨_, _, τ, h₁, h₂⟩, hrest⟩ => by
    change (Path.cons (E j).1 (E j).2 (pathOfWord E j' js)).realizes _ _
    refine ⟨τ, h₁, ?_⟩
    rw [h₂]
    exact realizes_of_valuePairs j' js hrest

/-- The last of the values along a word has the property of the values. -/
theorem valuePairs_last {E : ι → Term Symbol × Term Symbol} {V : Term Symbol → Prop} :
    ∀ (j : ι) (js : List ι) {g g' : Term Symbol}, Matchings.valuePairs E V (j :: js) g g' → V g'
  | _, [], _, _, ⟨_, ⟨_, h, _⟩, he⟩ => he ▸ h
  | _, j' :: js, _, _, ⟨_, _, hrest⟩ => valuePairs_last j' js hrest

/-- **Values along `w i`** are values along `w` followed by a step of `i`. -/
theorem valuePairs_append_singleton {E : ι → Term Symbol × Term Symbol}
    {V : Term Symbol → Prop} :
    ∀ (w : List ι) (i : ι) {g g'' : Term Symbol}, Matchings.valuePairs E V (w ++ [i]) g g'' →
      ∃ g', Matchings.valuePairs E V w g g' ∧ Matchings.ValueStep E V i g' g''
  | [], _, _, _, ⟨_, hs, he⟩ => ⟨_, rfl, he ▸ hs⟩
  | _ :: w, i, _, _, ⟨g₁, hs₁, hw⟩ => by
    obtain ⟨g', hw', hs⟩ := valuePairs_append_singleton w i hw
    exact ⟨g', ⟨g₁, hs₁, hw'⟩, hs⟩

section Routes

variable {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- Under `H_d`, every word of a doubling machine has ground values within height `d` along it:
its path realizes a pair, so it is a route. -/
theorem DoublingMachine.exists_valuePairs_of_satisfiesHeight (hP : DoublingMachine r E sw)
    (b : Symbol) {d : Nat}
    (hd : Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) d) (j : ι) (js : List ι) :
    ∃ g g', Matchings.valuePairs E (Matchings.GroundWithin d) (j :: js) g g' := by
  obtain ⟨z, hz⟩ := (flowCloses_iff _).mp ((hP.satisfiesH_iff_words b).mp hd.satisfiesH j js)
  exact ((Matchings.oneSymbol_flowsOn (R := (· = b)) rfl E).satisfiesHeight_iff_routeValues.mp
    hd) j js (Matchings.hasPosition_flowsOn (R := (· = b)) rfl E j)
    (fun j' _ => Matchings.hasPosition_flowsOn (R := (· = b)) rfl E j')
    (isRoute_of_realizes E j js z z hz)

end Routes

section Words

variable [DecidableEq ι] {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- **The last argument of a word**: the values along a word with a letter other than `S` end at
an instance of `u(T_w(0))` (Lemma "Levels"). -/
theorem DoublingMachine.instance_of_valuePairs (hP : DoublingMachine r E sw)
    {V : Term Symbol → Prop} {j : ι} {js : List ι} {g g' : Term Symbol}
    (h : Matchings.valuePairs E V (j :: js) g g') (hne : ∃ i ∈ j :: js, i ≠ sw) :
    Instance g' (uTerm r (wordLevels r E sw (j :: js) fun _ => 0)) :=
  ((hP.rightValues j js).2 hne g').mp ⟨g, realizes_of_valuePairs j js h⟩

/-- **Every level lies `r` below `d`** when a doubling machine satisfies `H_d` on `{b}`: the values
along a word with a letter other than `S` end at an instance of `u(T_w(0))`, at least
`r + T_w(0)_s` high, and a word of swaps has the levels `0`. -/
theorem DoublingMachine.add_wordLevels_le (hP : DoublingMachine r E sw) (b : Symbol) {d : Nat}
    (hd : Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) d) (w : List ι) {s : Nat}
    (hs : s < 2 ^ r) : r + wordLevels r E sw w (fun _ => 0) s ≤ d := by
  have key : ∀ (j : ι) (js : List ι), (∃ i ∈ j :: js, i ≠ sw) → ∀ t, t < 2 ^ r →
      r + wordLevels r E sw (j :: js) (fun _ => 0) t ≤ d := by
    intro j js hne t ht
    obtain ⟨g, g', hv⟩ := hP.exists_valuePairs_of_satisfiesHeight b hd j js
    have h1 := height_le_of_instance (hP.instance_of_valuePairs hv hne)
    have h2 := le_height_uTerm (Symbol := Symbol) (k := wordLevels r E sw (j :: js) fun _ => 0) ht
    have h3 := (valuePairs_last j js hv).2
    omega
  by_cases hall : ∀ i ∈ w, i = sw
  · rw [wordLevels_swaps r E sw hall]
    obtain ⟨i, hi⟩ := hP.other
    have h := key i [] ⟨i, List.mem_cons_self .., hi⟩ s hs
    show r + 0 ≤ d
    omega
  · cases w with
    | nil => simp at hall
    | cons j js =>
      refine key j js ?_ s hs
      by_contra hno
      exact hall fun i hi => Classical.byContradiction fun hi' => hno ⟨i, hi, hi'⟩

/-- **`r + L ≤ d`** when a doubling machine satisfies `H_d` on `{b}`; its levels are then
bounded by `d - r`. -/
theorem DoublingMachine.add_largestLevel_le (hP : DoublingMachine r E sw) (b : Symbol) {d : Nat}
    (hd : Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) d) :
    r + largestLevel r E sw ≤ d := by
  have h0 := hP.add_wordLevels_le b hd [] (Nat.two_pow_pos r)
  have hle : largestLevel r E sw ≤ d - r := by
    refine csSup_le ⟨0, zero_mem_levels⟩ fun ℓ hℓ => ?_
    obtain ⟨w, s, hs, hw⟩ := hℓ
    have h := hP.add_wordLevels_le b hd w hs
    omega
  omega

/-- **A pair slot after a word**: when a doubling machine satisfies `H_d` on `{b}`, every variable
`x` of a pair slot of a flow `f` other than `S` has `r + a_{T_w(0)}(x) < d`, for every word `w`,
possibly empty. Along the word `w f`, the left argument of the step of `f` is an instance of
`u(T_w(0))`, so `x` takes a value at least `a_{T_w(0)}(x)` high (Lemma "Levels"), and the pair
slot that holds `x` is at least `a_{T_w(0)}(x) + 1` high. -/
theorem DoublingMachine.add_pieceLevel_lt (hP : DoublingMachine r E sw) (b : Symbol) {d : Nat}
    (hd : Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) d) (w : List ι) {i : ι}
    (hi : i ≠ sw) {s x : Nat} (hs : s < 2 ^ r) (hpb : pairBit (slotAt r (E i).1 s) = 1)
    (hx : ¬ Term.Absent x (slotAt r (E i).1 s)) :
    r + pieceLevel r (E i).1 (wordLevels r E sw w fun _ => 0) x < d := by
  have hf := hP.machine i hi
  obtain ⟨j₀, js₀, hw⟩ : ∃ (j₀ : ι) (js₀ : List ι), w ++ [i] = j₀ :: js₀ := by
    cases w with
    | nil => exact ⟨i, [], rfl⟩
    | cons j js => exact ⟨j, js ++ [i], rfl⟩
  obtain ⟨g₀, g'', hv⟩ := hP.exists_valuePairs_of_satisfiesHeight b hd j₀ js₀
  rw [← hw] at hv
  obtain ⟨g, hvw, hVg, -, τ, h₁, -⟩ := valuePairs_append_singleton w i hv
  have hg : Instance g (uTerm r (wordLevels r E sw w fun _ => 0)) := by
    by_cases hall : ∀ a ∈ w, a = sw
    · rw [wordLevels_swaps r E sw hall]
      exact Instance.trans ⟨τ, h₁⟩ (instance_uTerm_zero hf.full_left)
    · cases w with
      | nil => simp at hall
      | cons j js =>
        refine hP.instance_of_valuePairs hvw ?_
        by_contra hno
        exact hall fun a ha => Classical.byContradiction fun ha' => hno ⟨a, ha, ha'⟩
  obtain ⟨X, hX⟩ := instance_uTerm_iff.mp hg
  have hX' : ∀ t, t < 2 ^ r →
      (slotAt r (E i).1 t).subst τ = dbls (wordLevels r E sw w (fun _ => 0) t) (X t) :=
    fun t ht => slots_of_eq hf.full_left (h₁.trans hX) ht
  have hτx : pieceLevel r (E i).1 (wordLevels r E sw w fun _ => 0) x ≤
      ProtectedFork.height (τ x) := by
    refine Finset.sup_le fun t ht => ?_
    obtain ⟨htl, hkept, y, hy, hyx⟩ := mem_pieceSlots.mp ht
    rw [← hf.subst_eq_of_slotJoined hX' hyx, hf.subst_eq_of_mem hX' htl hkept hy, height_dbls]
    exact Nat.le_add_right _ _
  have hlow : r + ProtectedFork.height (dbls (wordLevels r E sw w (fun _ => 0) s) (X s)) ≤
      ProtectedFork.height g := by
    rw [hX]
    exact le_height_fullTerm r (fun t => dbls (wordLevels r E sw w (fun _ => 0) t) (X t)) hs
  have hgd := hVg.2
  rcases hf.left s hs with ⟨y, hy⟩ | ⟨y, y', hy⟩
  · rw [hy] at hpb
    simp [pairBit] at hpb
  · have hslot := hX' s hs
    rw [hy] at hslot hx
    simp only [Term.subst_pair, Term.subst_var] at hslot
    rw [← hslot] at hlow
    have hpair : ProtectedFork.height (Term.pair (τ y) (τ y')) =
        1 + max (ProtectedFork.height (τ y)) (ProtectedFork.height (τ y')) := rfl
    have hxy : ProtectedFork.height (τ x) ≤
        max (ProtectedFork.height (τ y)) (ProtectedFork.height (τ y')) := by
      by_cases hyx : y = x
      · subst hyx
        exact Nat.le_max_left _ _
      · obtain rfl : y' = x := Classical.byContradiction fun h => hx (And.intro hyx h)
        exact Nat.le_max_right _ _
    omega

/-- **Theorem 7.35(2), the least `d`, when `a_{T_w(0)}(u) = L`** for some word `w`, possibly
empty, some flow `f` other than `S` and some variable `u` of a pair slot of `f`: for a doubling
machine without halving slots whose levels are bounded, the least `d` such that it satisfies
`H_d` on `{b}` is `r + L + 1`. -/
theorem DoublingMachine.isLeast_of_pieceLevel_eq (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (b : Symbol) (hb : BddAbove (levels r E sw))
    (h : ∃ (w : List ι) (i : ι), i ≠ sw ∧ ∃ s x, s < 2 ^ r ∧
      pairBit (slotAt r (E i).1 s) = 1 ∧ ¬ Term.Absent x (slotAt r (E i).1 s) ∧
        pieceLevel r (E i).1 (wordLevels r E sw w fun _ => 0) x = largestLevel r E sw) :
    IsLeast {d | Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) d}
      (r + largestLevel r E sw + 1) := by
  refine ⟨hP.satisfiesHeight_of_bddAbove hH b hb, fun d hd => ?_⟩
  obtain ⟨w, i, hi, s, x, hs, hpb, hx, hL⟩ := h
  have h' := hP.add_pieceLevel_lt b hd w hi hs hpb hx
  omega

/-- **Theorem 7.35(2), the least `d`, otherwise**: for a doubling machine without halving slots
whose levels are bounded, and in which no word `w`, possibly empty, flow `f` other than `S` and
variable `u` of a pair slot of `f` have `a_{T_w(0)}(u) = L`, the least `d` such that it satisfies
`H_d` on `{b}` is `r + L`. -/
theorem DoublingMachine.isLeast_of_pieceLevel_ne (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (b : Symbol) (hb : BddAbove (levels r E sw))
    (hne : ∀ (w : List ι) (i : ι), i ≠ sw → ∀ s x, s < 2 ^ r →
      pairBit (slotAt r (E i).1 s) = 1 → ¬ Term.Absent x (slotAt r (E i).1 s) →
        pieceLevel r (E i).1 (wordLevels r E sw w fun _ => 0) x ≠ largestLevel r E sw) :
    IsLeast {d | Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) d}
      (r + largestLevel r E sw) :=
  ⟨hP.satisfiesHeight_of_pieceLevel_ne hH b hb hne, fun _ hd => hP.add_largestLevel_le b hd⟩

end Words

end GradedFlows
end Contraction
