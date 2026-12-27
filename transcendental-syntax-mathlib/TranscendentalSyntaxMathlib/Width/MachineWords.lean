import TranscendentalSyntaxMathlib.Width.MachineLevels
import TranscendentalSyntaxMathlib.Width.RouteFlows

/-!
# The words of a doubling machine

The second sentence of Lemma 7.34 ("Levels") of Paper IV (Resources) at main 53df42cb, Section
7.10 ("Slots and doubling"), and the claim before the lemma that in a doubling machine every
negative position is a partner of every positive one.

* **The words** (`DoublingMachine.rightValues`, `DoublingMachine.exists_flowOf`,
  `DoublingMachine.variant_of_flowOf`): the flows of all the words of a doubling machine are
  defined, and the right argument of the flow of a word `w` that contains a letter other than `S`
  is `u(T_w(0))`, up to renaming. The right values of a word followed by one more letter are read
  off those of the word and of the letter, as the pairs realized by a word are composed letter by
  letter; the right values of a word of swaps are all the pairs.
* **Partners** (`DoublingMachine.partners`, `DoublingMachine.satisfiesH_iff_words`): the swap is a
  partner of every flow on either side, as their arguments are pairs, and machine flows of depth
  `r` are partners (`MachineFlow.partners`), so in a doubling machine every negative position is a
  partner of every positive one; then (H) on `{b}` holds exactly when the flow of every word
  closes (Proposition "Route flows"(3)).
* **Doubles and full trees** (`fullTree_eq_dbls`): for a variable `v`, `v^[n]` is the full tree
  of height `n` of `Width/GradedFlows.lean` whose leaves are `v`.

Uses, from the core: `ResourcePath.Path.realizes`; `GroundBasis.Instance`, `Variant`,
`Instance.refl`; `ResourceInteraction.programme`. From this package: `Width/MachineFlows.lean`
(`DoublingMachine`), `Width/MachineLevels.lean`, `Width/GradedFlows.lean` (`fullTree`),
`Width/ProgrammeWords.lean` (`pathOfWord`, `pathOfWord_append`, `Partners`, `instance_right`),
`Width/DisjointFlows.lean` (`realizes_appendPath`), `Width/SharedValues.lean` (`FlowOf`,
`exists_flowOf_of_realizes`), `Width/ClosingRotation.lean` (`FlowCloses`),
`Width/WordMatchings.lean` (`flowsOn`), `Width/Matchings.lean` (`SatisfiesH`) and
`Width/RouteFlows.lean` (`satisfiesH_flowsOn_iff_words`). From Mathlib: `List.reverseRecOn`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath GroundBasis

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## The words of a doubling machine -/

/-- The pairs realized by a word of one letter. -/
theorem realizes_pathOfWord_nil (E : ι → Term Symbol × Term Symbol) (i : ι)
    (x y : Term Symbol) :
    (pathOfWord E i []).realizes x y ↔
      ∃ ρ : Nat → Term Symbol, (E i).1.subst ρ = x ∧ (E i).2.subst ρ = y :=
  Iff.rfl

/-- **The right values of a word followed by one more letter** are read off those of the word and
the letter. -/
theorem exists_realizes_concat_iff (E : ι → Term Symbol × Term Symbol) (j : ι) (js : List ι)
    (i : ι) (y : Term Symbol) :
    (∃ x, (pathOfWord E j (js ++ [i])).realizes x y) ↔
      ∃ ρ : Nat → Term Symbol,
        (∃ x, (pathOfWord E j js).realizes x ((E i).1.subst ρ)) ∧ (E i).2.subst ρ = y := by
  simp only [pathOfWord_append, realizes_appendPath, realizes_pathOfWord_nil]
  constructor
  · rintro ⟨x, z, hxz, ρ, hρ, hρy⟩
    exact ⟨ρ, ⟨x, by rwa [hρ]⟩, hρy⟩
  · rintro ⟨ρ, ⟨x, hx⟩, hρy⟩
    exact ⟨x, _, hx, ρ, rfl, hρy⟩

/-- The right values of a flow are the instances of its right argument. -/
theorem instance_right_iff_of_flowOf {p : Path Symbol} {a b : Term Symbol} (hf : FlowOf p a b)
    (y : Term Symbol) : Instance y b ↔ ∃ x, p.realizes x y := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨a.subst σ, (hf _ _).mp ⟨σ, rfl⟩⟩
  · rintro ⟨x, hx⟩
    exact instance_right ((hf x y).mpr hx)

section Machine

variable [DecidableEq ι] {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- **The right values of the words of a doubling machine**: those of a word of swaps are all the
pairs, and those of a word `w` with a letter other than `S` are the instances of `u(T_w(0))`. -/
theorem DoublingMachine.rightValues (hP : DoublingMachine r E sw) (j : ι) (js : List ι) :
    ((∀ i ∈ j :: js, i = sw) →
      ∀ y, (∃ x, (pathOfWord E j js).realizes x y) ↔ ∃ c d, y = .pair c d) ∧
    ((∃ i ∈ j :: js, i ≠ sw) →
      ∀ y, (∃ x, (pathOfWord E j js).realizes x y) ↔
        Instance y (uTerm r (wordLevels r E sw (j :: js) fun _ => 0))) := by
  have hswap₂ : ∀ y, Instance y (E sw).2 ↔ ∃ c d, y = .pair c d := by
    obtain ⟨y₁, y₂, hne, he⟩ := hP.swap
    rw [he]
    exact fun y => instance_pair_vars_iff (Ne.symm hne)
  induction js using List.reverseRecOn with
  | nil =>
    have hone : ∀ y, (∃ x, (pathOfWord E j []).realizes x y) ↔ Instance y (E j).2 := fun y =>
      ⟨fun ⟨_, ρ, _, h⟩ => ⟨ρ, h⟩, fun ⟨ρ, h⟩ => ⟨_, ρ, rfl, h⟩⟩
    refine ⟨fun h y => ?_, fun h y => ?_⟩
    · obtain rfl : j = sw := h j (List.mem_cons_self ..)
      exact (hone y).trans (hswap₂ y)
    · have hj : j ≠ sw := by
        obtain ⟨i, hi, hne⟩ := h
        rwa [List.mem_singleton.mp hi] at hne
      rw [hone, (hP.machine j hj).instance_right_iff, show [j] = [] ++ [j] from rfl,
        wordLevels_concat, letterLevels_of_ne hj]
      rfl
  | append_singleton js i ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    have hlev : wordLevels r E sw (j :: (js ++ [i])) (fun _ => 0) =
        letterLevels r E sw i (wordLevels r E sw (j :: js) fun _ => 0) := by
      rw [← List.cons_append, wordLevels_concat]
    have hmem : ∀ i', i' ∈ j :: (js ++ [i]) ↔ i' ∈ j :: js ∨ i' = i := fun i' => by
      simp [or_assoc]
    by_cases hall : ∀ i' ∈ j :: js, i' = sw
    · by_cases hi : i = sw
      · refine ⟨fun _ y => ?_, fun ⟨i', hi', hne⟩ => ?_⟩
        · rw [exists_realizes_concat_iff, hi]
          simp only [ih₁ hall]
          exact (swap_step hP.swap (fun z => ∃ c d, z = .pair c d) y).trans
            ⟨fun ⟨c, d, h, _⟩ => ⟨c, d, h⟩, fun ⟨c, d, h⟩ => ⟨c, d, h, d, c, rfl⟩⟩
        · rcases (hmem i').mp hi' with h | h
          · exact absurd (hall i' h) hne
          · exact absurd (h.trans hi) hne
      · refine ⟨fun h => absurd (h i ((hmem i).mpr (Or.inr rfl))) hi, fun _ y => ?_⟩
        rw [exists_realizes_concat_iff, hlev, wordLevels_swaps r E sw hall,
          letterLevels_of_ne hi]
        simp only [ih₁ hall]
        exact (hP.machine i hi).step_pairs hP.one_le y
    · have hex : ∃ i' ∈ j :: js, i' ≠ sw := by
        by_contra hno
        exact hall fun i' hi' => Classical.byContradiction fun hne => hno ⟨i', hi', hne⟩
      refine ⟨fun h => absurd (fun i' hi' => h i' ((hmem i').mpr (Or.inl hi'))) hall,
        fun _ y => ?_⟩
      rw [exists_realizes_concat_iff, hlev]
      simp only [ih₂ hex]
      by_cases hi : i = sw
      · rw [hi, letterLevels_self]
        refine (swap_step hP.swap (fun z => Instance z (uTerm r _)) y).trans ⟨?_, fun hy => ?_⟩
        · rintro ⟨c, d, rfl, h⟩
          exact (instance_swap_uTerm hP.one_le _ d c).mpr h
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hP.one_le; omega⟩
          obtain ⟨σ, rfl⟩ := hy
          refine ⟨_, _, rfl, (instance_swap_uTerm hP.one_le _ _ _).mp ⟨σ, rfl⟩⟩
      · rw [letterLevels_of_ne hi]
        exact (hP.machine i hi).rightValues_iff _ y

/-- **The right argument of the flow of a word `w` with a letter other than `S` is `u(T_w(0))`**,
up to renaming (Lemma "Levels"). -/
theorem DoublingMachine.variant_of_flowOf (hP : DoublingMachine r E sw) {j : ι} {js : List ι}
    (h : ∃ i ∈ j :: js, i ≠ sw) {a b : Term Symbol} (hf : FlowOf (pathOfWord E j js) a b) :
    Variant b (uTerm r (wordLevels r E sw (j :: js) fun _ => 0)) := by
  have key : ∀ y, Instance y b ↔ Instance y (uTerm r (wordLevels r E sw (j :: js) fun _ => 0)) :=
    fun y => (instance_right_iff_of_flowOf hf y).trans ((hP.rightValues j js).2 h y)
  exact ⟨(key _).mp (Instance.refl _), (key _).mpr (Instance.refl _)⟩

end Machine

/-! ## Flows and partners -/

section Partners

variable {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- **The flows of all the words of a doubling machine are defined** (Lemma "Levels"). -/
theorem DoublingMachine.exists_flowOf (hP : DoublingMachine r E sw) (j : ι) (js : List ι) :
    ∃ a b, FlowOf (pathOfWord E j js) a b := by
  classical
  by_cases hall : ∀ i ∈ j :: js, i = sw
  · obtain ⟨x, hx⟩ := ((hP.rightValues j js).1 hall (.pair (.var 0) (.var 0))).mpr ⟨_, _, rfl⟩
    exact exists_flowOf_of_realizes hx
  · have hex : ∃ i ∈ j :: js, i ≠ sw := by
      by_contra hno
      exact hall fun i hi => Classical.byContradiction fun hne => hno ⟨i, hi, hne⟩
    obtain ⟨x, hx⟩ := ((hP.rightValues j js).2 hex _).mpr (Instance.refl _)
    exact exists_flowOf_of_realizes hx

/-- The arguments of every flow of a doubling machine are pairs. -/
theorem DoublingMachine.pairs (hP : DoublingMachine r E sw) (i : ι) :
    (∃ c d, (E i).1 = .pair c d) ∧ ∃ c d, (E i).2 = .pair c d := by
  by_cases hi : i = sw
  · obtain ⟨y₁, y₂, -, he⟩ := hP.swap
    rw [hi, he]
    exact ⟨⟨_, _, rfl⟩, _, _, rfl⟩
  · exact (hP.machine i hi).pairs hP.one_le

/-- **In a doubling machine every negative position is a partner of every positive one** (Paper
IV (Resources) at main 53df42cb, Section 7.10): machine flows of depth `r` are partners, and the
swap is a partner of every flow on either side, as their arguments are pairs. -/
theorem DoublingMachine.partners (hP : DoublingMachine r E sw) (i i' : ι) : Partners E i i' := by
  have hpairs : ∀ y, Instance y (E sw).1 ↔ ∃ c d, y = .pair c d := by
    obtain ⟨y₁, y₂, hne, he⟩ := hP.swap
    rw [he]
    exact fun y => instance_pair_vars_iff hne
  have hpairs' : ∀ y, Instance y (E sw).2 ↔ ∃ c d, y = .pair c d := by
    obtain ⟨y₁, y₂, hne, he⟩ := hP.swap
    rw [he]
    exact fun y => instance_pair_vars_iff (Ne.symm hne)
  by_cases hi' : i' = sw
  · obtain ⟨c, d, hcd⟩ := (hP.pairs i).2
    refine ⟨(E i).2, Instance.refl _, ?_⟩
    rw [hi', hpairs, hcd]
    exact ⟨c, d, rfl⟩
  · by_cases hi : i = sw
    · obtain ⟨c, d, hcd⟩ := (hP.pairs i').1
      refine ⟨(E i').1, ?_, Instance.refl _⟩
      rw [hi, hpairs', hcd]
      exact ⟨c, d, rfl⟩
    · exact (hP.machine i hi).partners (hP.machine i' hi')

/-- **(H) on the words of a doubling machine** (Proposition "Route flows"(3), RES-130): as every
negative position is a partner of every positive one, a doubling machine satisfies (H) on `{b}`
exactly when the flow of every word is defined and closes. -/
theorem DoublingMachine.satisfiesH_iff_words (hP : DoublingMachine r E sw) (b : Symbol) :
    Matchings.SatisfiesH (ResourceInteraction.programme (flowsOn b E)) (· = b) ↔
      ∀ j js, FlowCloses (pathOfWord E j js) :=
  Matchings.satisfiesH_flowsOn_iff_words (R := (· = b)) rfl hP.partners

end Partners

/-! ## Doubles and full trees -/

/-- **`v^[n]` is the full tree of height `n` whose leaves are `v`** (`fullTree`, of
`Width/GradedFlows.lean`). -/
theorem fullTree_eq_dbls (v : Nat) : ∀ n : Nat, fullTree (Symbol := Symbol) v n = dbls n (.var v)
  | 0 => rfl
  | n + 1 => congrArg₂ Term.pair (fullTree_eq_dbls v n) (fullTree_eq_dbls v n)

end GradedFlows
end Contraction
