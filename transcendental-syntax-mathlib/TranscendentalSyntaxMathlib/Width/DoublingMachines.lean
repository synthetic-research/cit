import Mathlib.Tactic.TFAE
import TranscendentalSyntaxMathlib.Width.MachineHeights

/-!
# Theorem "Doubling machines"(1)

Theorem 7.35 ("Doubling machines") of Paper IV (Resources) at main 53df42cb, Section 7.10 ("Slots
and doubling"), for a doubling machine `P` without halving slots, on `{b}`: (a) ⟹ (d) of (1), and so
the equivalence of (a) to (e), with (d) ⟺ (e) of `Width/TokenWalks.lean`, (b) ⟹ (a) of
`Width/Matchings.lean` and the other steps of `Width/MachineHeights.lean`; and, with the bounds of
`L` in (2), (H) exactly when `H_d` for `d = r + n 2^n + 1`, the bound of row 19 of Table 5 of
Theorem 7.12 ("Decidable fragments").

* **Powers of a closed walk** (`TokenWalk.powers`): `n + 1` copies of a closed walk of the token
  graph that spells `ρ = j :: js` form a closed walk that spells `ρ^(n+1) = j :: powerTail j js n`.
* **Levels from flows** (`le_of_instance_uTerm`, `DoublingMachine.wordLevels_eq_of_variant`): the
  right values of a word with a letter other than `S` are the instances of `u(T_w(0))`
  (Lemma "Levels"), so the words `w ρ'` and `w ρ''` have the same levels when the flows of `ρ'`
  and `ρ''` are variants of one term: the paths of `ρ'` and `ρ''` then realize the same pairs.
* **(a) ⟹ (d)** (`DoublingMachine.bddAbove_levels_of_satisfiesH`): if the levels are unbounded,
  some closed walk at a vertex `(Φ_w(∅), s)` has a positive weight (`bddAbove_levels_iff`), so
  the word `w ρ^(n+1)` has a level at least `n + 1` at `s`. Under (H) the flow of `ρ` closes, so
  the flows of its powers are finitely many, up to renaming (Proposition "Route flows"(2),
  `powers_cover`), and the levels of the words `w ρ^(n+1)` at `s` take finitely many values.
* **Theorem 7.35(1)** (`DoublingMachine.tfae`), and **(H) exactly when `H_{r+n 2^n+1}`**
  (`DoublingMachine.satisfiesH_iff_satisfiesHeight`).

Uses, from the core: `Term`; `ResourcePath.Path.realizes`; `GroundBasis.Instance`, `Instance.refl`,
`Instance.trans`, `Variant`; `ResourceInteraction.programme`; `ProtectedFork.height`. From this
package: `Width/MachineFlows.lean` (`DoublingMachine`, `DoublingMachine.NoHalving`, `slotAt`,
`fullTerm`, `dbls`, `slotAt_fullTerm`), `Width/MachineLevels.lean` (`uTerm`, `wordLevels`, `levels`,
`instance_uTerm_iff`, `wordLevels_swaps`), `Width/MachineWords.lean` (`DoublingMachine.rightValues`,
`DoublingMachine.exists_flowOf`, `DoublingMachine.satisfiesH_iff_words`), `Width/TokenGraph.lean`
(`tokens`, `IsTokenVertex.lt`, `TokenWalk`, `TokenWalk.vertex_left`, `TokenWalk.append`,
`wordLevels_append`, `DoublingMachine.tokens_wordLevels_zero`), `Width/TokenWalks.lean`
(`NoHeavyCycle`, `noHeavyCycle_iff`, `DoublingMachine.bddAbove_levels_iff`,
`DoublingMachine.le_wordLevels_of_walk`, `DoublingMachine.largestLevel_le`),
`Width/MachineHeights.lean` (`height_dbls`, `FiniteWordFlows`,
`DoublingMachine.uniformHeight_of_bddAbove`, `DoublingMachine.satisfiesHeight_of_bddAbove`,
`finiteWordFlows_of_uniformHeight`, `DoublingMachine.bddAbove_levels_of_finiteWordFlows`),
`Width/RoutePowers.lean` (`powerTail`, `powers_cover`), `Width/ProgrammeWords.lean` (`pathOfWord`,
`pathOfWord_append`), `Width/DisjointFlows.lean` (`realizes_appendPath`), `Width/SharedValues.lean`
(`FlowOf`), `Width/WordMatchings.lean` (`flowsOn`) and `Width/Matchings.lean` (`SatisfiesH`,
`UniformHeight`, `SatisfiesHeight`, `SatisfiesHeight.satisfiesH`, `SatisfiesHeight.mono`). From
Mathlib: `List.TFAE`, `tfae_have`, `tfae_finish`, `Finset.notMem_empty`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourceInteraction GroundBasis

universe u v
variable {Symbol : Type u} {ι : Type v}

/-- **`u(k)` is an instance of `u(k')` only if `k'_s ≤ k_s`** at every slot `s`. -/
theorem le_of_instance_uTerm {r : Nat} {k k' : Nat → Nat}
    (h : Instance (uTerm (Symbol := Symbol) r k) (uTerm r k')) {s : Nat} (hs : s < 2 ^ r) :
    k' s ≤ k s := by
  obtain ⟨X, hX⟩ := instance_uTerm_iff.mp h
  have h1 : slotAt r (uTerm (Symbol := Symbol) r k) s =
      slotAt r (fullTerm r fun s => dbls (k' s) (X s)) s := by rw [hX]
  rw [slotAt_fullTerm r _ hs] at h1
  unfold uTerm at h1
  rw [slotAt_fullTerm r _ hs] at h1
  have h2 := congrArg ProtectedFork.height h1
  rw [height_dbls, height_dbls] at h2
  have h3 : ProtectedFork.height (Term.var (Symbol := Symbol) s) = 0 := rfl
  omega

section Words

variable [DecidableEq ι] {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- An empty walk has the weight `0`. -/
theorem TokenWalk.weight_nil {x y : Finset Nat × Nat} {c : Nat}
    (h : TokenWalk r E sw [] x y c) : c = 0 := by
  cases h
  rfl

/-- **The powers of a closed walk**: `n + 1` copies of a closed walk of the weight `c` that spells
`j :: js` form a closed walk of the weight `(n + 1) c` that spells `j :: powerTail j js n`. -/
theorem TokenWalk.powers {j : ι} {js : List ι} {x : Finset Nat × Nat} {c : Nat}
    (h : TokenWalk r E sw (j :: js) x x c) :
    ∀ n, TokenWalk r E sw (j :: powerTail j js n) x x ((n + 1) * c)
  | 0 => by
    rw [Nat.zero_add, Nat.one_mul]
    exact h
  | n + 1 => by
    have h' := h.append (TokenWalk.powers h n)
    have e : (n + 1 + 1) * c = c + (n + 1) * c := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [e]
    exact h'

/-- **Words whose tails have one flow, up to renaming, have the same levels.** If the flows of
the words `j :: js` and `j' :: js'` are variants of one term `G`, the words
`j₀ :: (js₀ ++ j :: js)` and `j₀ :: (js₀ ++ j' :: js')`, each with a letter other than `S`, have
the same levels: their paths realize the same pairs, so they have the same right values, which
are the instances of `u` of their levels (Lemma "Levels"). -/
theorem DoublingMachine.wordLevels_eq_of_variant (hP : DoublingMachine r E sw) {j₀ j j' : ι}
    {js₀ js js' : List ι} {a a' c c' G : Term Symbol}
    (hf : FlowOf (pathOfWord E j js) a a') (hf' : FlowOf (pathOfWord E j' js') c c')
    (hG : Variant (.pair a a') G) (hG' : Variant (.pair c c') G)
    (hne : ∃ i ∈ j₀ :: (js₀ ++ j :: js), i ≠ sw)
    (hne' : ∃ i ∈ j₀ :: (js₀ ++ j' :: js'), i ≠ sw) {s : Nat} (hs : s < 2 ^ r) :
    wordLevels r E sw (j₀ :: (js₀ ++ j :: js)) (fun _ => 0) s =
      wordLevels r E sw (j₀ :: (js₀ ++ j' :: js')) (fun _ => 0) s := by
  have hrel : ∀ x y, (pathOfWord E j js).realizes x y ↔ (pathOfWord E j' js').realizes x y := by
    intro x y
    rw [← hf x y, ← hf' x y]
    exact ⟨fun h => (h.trans hG.1).trans hG'.2, fun h => (h.trans hG'.1).trans hG.2⟩
  have hval : ∀ y, (∃ x, (pathOfWord E j₀ (js₀ ++ j :: js)).realizes x y) ↔
      ∃ x, (pathOfWord E j₀ (js₀ ++ j' :: js')).realizes x y := by
    intro y
    simp only [pathOfWord_append, realizes_appendPath, hrel]
  have hu : ∀ y, Instance y (uTerm r (wordLevels r E sw (j₀ :: (js₀ ++ j :: js)) fun _ => 0)) ↔
      Instance y (uTerm r (wordLevels r E sw (j₀ :: (js₀ ++ j' :: js')) fun _ => 0)) :=
    fun y => ((hP.rightValues j₀ _).2 hne y).symm.trans
      ((hval y).trans ((hP.rightValues j₀ _).2 hne' y))
  exact Nat.le_antisymm (le_of_instance_uTerm ((hu _).mpr (Instance.refl _)) hs)
    (le_of_instance_uTerm ((hu _).mp (Instance.refl _)) hs)

/-- **Theorem 7.35(1), (a) ⟹ (d)**: when a doubling machine without halving slots satisfies (H)
on `{b}`, its levels are bounded. Otherwise some closed walk `ρ` of positive weight at a vertex
`(Φ_w(∅), s)` lifts the level at `s` of the words `w ρ^(n+1)` to at least `n + 1`; but under (H)
the flow of `ρ` closes, the flows of its powers are finitely many, up to renaming (Proposition
"Route flows"(2)), and the levels of these words at `s` then take finitely many values. -/
theorem DoublingMachine.bddAbove_levels_of_satisfiesH (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (b : Symbol)
    (h : Matchings.SatisfiesH (programme (flowsOn b E)) (· = b)) : BddAbove (levels r E sw) := by
  classical
  by_contra hb
  rw [hP.bddAbove_levels_iff hH, noHeavyCycle_iff] at hb
  obtain ⟨w, x, c, hw, hc⟩ : ∃ (w : List ι) (x : Finset Nat × Nat) (c : Nat),
      TokenWalk r E sw w x x c ∧ c ≠ 0 :=
    Classical.byContradiction fun hno =>
      hb fun w x c hw => Classical.byContradiction fun hc => hno ⟨w, x, c, hw, hc⟩
  cases w with
  | nil => exact hc hw.weight_nil
  | cons j js =>
    have hlt := hw.vertex_left.lt
    obtain ⟨hs, w₀, hw₀⟩ := hw.vertex_left
    cases w₀ with
    | nil =>
      rw [hw₀] at hs
      exact Finset.notMem_empty _ hs
    | cons j₀ js₀ =>
      have hk₀ : tokens r (wordLevels r E sw (j₀ :: js₀) fun _ => 0) = x.1 :=
        (hP.tokens_wordLevels_zero hH (j₀ :: js₀)).trans hw₀.symm
      have hK : ∀ n, n + 1 ≤
          wordLevels r E sw (j₀ :: (js₀ ++ j :: powerTail j js n)) (fun _ => 0) x.2 := by
        intro n
        have h1 := (hP.le_wordLevels_of_walk hH (hw.powers n) hk₀).1
        rw [← wordLevels_append] at h1
        have h2 : n + 1 ≤ (n + 1) * c := Nat.le_mul_of_pos_right (n + 1) (Nat.pos_of_ne_zero hc)
        exact Nat.le_trans h2 (Nat.le_trans (Nat.le_add_left _ _) h1)
      have hne : ∀ n, ∃ i ∈ j₀ :: (js₀ ++ j :: powerTail j js n), i ≠ sw := by
        intro n
        by_contra hno
        have hall : ∀ i ∈ j₀ :: (js₀ ++ j :: powerTail j js n), i = sw := fun i hi =>
          Classical.byContradiction fun hi' => hno ⟨i, hi, hi'⟩
        have h1 := hK n
        rw [wordLevels_swaps r E sw hall] at h1
        exact Nat.not_succ_le_zero n h1
      obtain ⟨M, hM⟩ := powers_cover E j js ((hP.satisfiesH_iff_words b).mp h j js)
      have hcov : ∀ n, ∃ G ∈ M, ∃ a a',
          FlowOf (pathOfWord E j (powerTail j js n)) a a' ∧ Variant (.pair a a') G := by
        intro n
        obtain ⟨a, a', hf⟩ := hP.exists_flowOf j (powerTail j js n)
        obtain ⟨G, hG, hv⟩ := hM n a a' hf
        exact ⟨G, hG, a, a', hf, hv⟩
      have hKG : ∀ n m G,
          (∃ a a', FlowOf (pathOfWord E j (powerTail j js n)) a a' ∧ Variant (.pair a a') G) →
          (∃ a a', FlowOf (pathOfWord E j (powerTail j js m)) a a' ∧ Variant (.pair a a') G) →
          wordLevels r E sw (j₀ :: (js₀ ++ j :: powerTail j js n)) (fun _ => 0) x.2 =
            wordLevels r E sw (j₀ :: (js₀ ++ j :: powerTail j js m)) (fun _ => 0) x.2 := by
        rintro n m G ⟨a, a', hf, hv⟩ ⟨e, e', hf', hv'⟩
        exact hP.wordLevels_eq_of_variant hf hf' hv hv' (hne n) (hne m) hlt
      let f : Term Symbol → Nat := fun G =>
        if hG : ∃ n a a', FlowOf (pathOfWord E j (powerTail j js n)) a a' ∧
            Variant (.pair a a') G then
          wordLevels r E sw (j₀ :: (js₀ ++ j :: powerTail j js hG.choose)) (fun _ => 0) x.2
        else 0
      have hsum : ∀ (L : List (Term Symbol)) (G : Term Symbol), G ∈ L → f G ≤ (L.map f).sum := by
        intro L G hG
        induction L with
        | nil => simp at hG
        | cons G' L ih =>
          rw [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hG with rfl | hG'
          · exact Nat.le_add_right _ _
          · exact Nat.le_trans (ih hG') (Nat.le_add_left _ _)
      have hle : ∀ n,
          wordLevels r E sw (j₀ :: (js₀ ++ j :: powerTail j js n)) (fun _ => 0) x.2 ≤
            (M.map f).sum := by
        intro n
        obtain ⟨G, hGM, hGn⟩ := hcov n
        have hfG : f G =
            wordLevels r E sw (j₀ :: (js₀ ++ j :: powerTail j js n)) (fun _ => 0) x.2 := by
          dsimp only [f]
          split
          · next hex => exact hKG _ _ G hex.choose_spec hGn
          · next hno => exact absurd ⟨n, hGn⟩ hno
        rw [← hfG]
        exact hsum M G hGM
      have h1 := hK (M.map f).sum
      have h2 := hle (M.map f).sum
      omega

/-- **Theorem 7.35(1)**: for a doubling machine without halving slots, the following are
equivalent: (a) it satisfies (H) on `{b}`; (b) it satisfies `UH` on `{b}`; (c) the flows of its
words are finitely many, up to renaming (`FiniteWordFlows`); (d) its levels are bounded; (e) no
cycle of its token graph has an edge of weight `1` (`NoHeavyCycle`). -/
theorem DoublingMachine.tfae [Fintype ι] (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (b : Symbol) :
    [Matchings.SatisfiesH (programme (flowsOn b E)) (· = b),
      Matchings.UniformHeight (programme (flowsOn b E)) (· = b), FiniteWordFlows E,
      BddAbove (levels r E sw), NoHeavyCycle r E sw].TFAE := by
  tfae_have 1 → 4 := hP.bddAbove_levels_of_satisfiesH hH b
  tfae_have 4 → 2 := hP.uniformHeight_of_bddAbove hH b
  tfae_have 2 → 1 := fun ⟨_, hd⟩ => hd.satisfiesH
  tfae_have 2 → 3 := finiteWordFlows_of_uniformHeight b
  tfae_have 3 → 4 := hP.bddAbove_levels_of_finiteWordFlows
  tfae_have 4 ↔ 5 := hP.bddAbove_levels_iff hH
  tfae_finish

end Words

section Row

variable {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- **(H) exactly when `H_d` for `d = r + n 2^n + 1`**, with `n = 2^r`, the bound of row 19 of
Table 5 of Theorem 7.12 ("Decidable fragments"): under (H) the levels are bounded, `L ≤ n 2^n`
(Theorem 7.35(2)), and `H_{r+L+1}` holds. -/
theorem DoublingMachine.satisfiesH_iff_satisfiesHeight (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (b : Symbol) :
    Matchings.SatisfiesH (programme (flowsOn b E)) (· = b) ↔
      Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) (r + 2 ^ r * 2 ^ 2 ^ r + 1) := by
  classical
  refine ⟨fun h => ?_, fun h => h.satisfiesH⟩
  have hb := hP.bddAbove_levels_of_satisfiesH hH b h
  obtain ⟨h1, h2⟩ := hP.largestLevel_le hH hb
  exact (hP.satisfiesHeight_of_bddAbove hH b hb).mono
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_trans h1 h2) r) 1)

end Row

end GradedFlows
end Contraction
