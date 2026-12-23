import TranscendentalSyntaxMathlib.Width.ProgrammeWords
import TranscendentalSyntaxMathlib.Width.ShiftGradedFlows

/-!
# Shift-graded products, read on the flows of paths

Lemma "Shift-graded products" (RES-138, being placed in Paper IV (Resources) Section 7.9, "Two
positions per index"), in the form that the proof of Theorem "Shift-graded clauses" (RES-139,
being placed in the same section) uses: for any flow `[a, b]` of a path, with no fresh scopes
and no principal unifier, as `Width/ShiftGradedFlows.lean` has them. The flows of the path are
shift-graded with the shifts `k`.

* **Part (1)** (`shiftGraded_of_flowOf`): every flow of the path is shift-graded with the sum of
  the shifts, by `levelled_flowOf`, which reads the levels of the cut of `realizes_cut` on the
  flow.
* **Part (3)** (`right_height_le_of_flowOf`): when the shifts of the final parts of the path,
  short of the whole path, add up to at most `B`, the right argument has height at most `h + B`.
  No part needs to be set aside as disjoint here: at a record low of the proof of the theorem
  every final part has a negative sum of shifts.
* **Part (2)** (`left_height_le_of_flowOf`): when the shifts of the first parts of the path,
  short of the whole path, whose relations are not rectangles add up to at least `-B`, the left
  argument has height at most `h + B`. A first part whose relation is a rectangle (a disjoint
  flow, by `disjoint_iff_rectangle`) gives the left argument, up to renaming
  (`variant_left_of_rectangle`). This is the lemma with the maximum taken over the first parts
  short of the whole path only, a slightly stronger form.
* **The paths of words** (`pathOfWord_split`, `shiftSum_pathOfWord`): the parts of the path of
  a word are the paths of the parts of the word, and the sum of the shifts along it is the sum
  over its letters.

Uses, from the core: `ResourcePath.Path`, `realizes`, `allRules`; `GroundBasis.Instance`,
`Variant`; `ProtectedFork.height`, `height_le_subst`; `Term.subst_pair`. From this package:
`Width/ShiftGradedFlows.lean` (`ShiftGraded`, `shiftSum`, `shiftSum_appendPath`, `UnderCuts`,
`UnderCutsLeft`, `UnderCutsRight`, `underCuts_nonneg`, `underCuts_of_le`, `realizes_cut`,
`realizes_cut_left`, `realizes_cut_right`, `placeAt_of_cut`, `underCutsLeft_of_cuts`,
`underCutsRight_of_cuts`, `leftHeight`, `rightHeight`, `leftHeight_le_maxHeight`,
`maxHeight_le_leftHeight_appendPath`), `Width/GradedFlows.lean` (`truncate`, `height_truncate`,
`fullTree`), `Width/DisjointFlows.lean` (`appendPath`, `pathLength`, `realizes_appendPath`,
`Rectangle`, `height_of_variant`), `Width/SharedValues.lean` (`FlowOf`, `realizes_of_flowOf`,
`exists_flowOf_of_realizes`) and `Width/ProgrammeWords.lean` (`pathOfWord`, `pathOf`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath GroundBasis ProtectedFork

universe u v
variable {Symbol : Type u} {ι : Type v}

theorem instance_left {x z a b : Term Symbol} (h : Instance (.pair x z) (.pair a b)) :
    Instance x a := by
  obtain ⟨ρ, hρ⟩ := h
  rw [Term.subst_pair] at hρ
  exact ⟨ρ, (Term.pair.inj hρ).1⟩

/-! ## Shift-graded paths, read on their flows -/

/-- **Levels give the shift and the heights, on the flow of a path**: `levelled_bounds` for any
flow `[a, b]` of a path, with no fresh scopes. -/
theorem levelled_flowOf (k : Term Symbol → Term Symbol → Int) (p : Path Symbol)
    (hk : p.allRules fun a b => ShiftGraded (k a b) a b) {c : Int} (hfit : UnderCuts k c p)
    {a b : Term Symbol} (hf : FlowOf p a b) :
    (height a : Int) ≤ c ∧ (height b : Int) ≤ c + shiftSum k p ∧
      ShiftGraded (shiftSum k p) a b := by
  obtain ⟨hc, hc'⟩ := underCuts_nonneg k p c hfit
  obtain ⟨H, hH⟩ : ∃ H : Nat, H = c.toNat + (c + shiftSum k p).toNat := ⟨_, rfl⟩
  have hr : p.realizes (a.subst fun _ => fullTree 0 H) (b.subst fun _ => fullTree 0 H) :=
    (hf _ _).mp ⟨fun _ => fullTree 0 H, by rw [Term.subst_pair]⟩
  have hcut := realizes_cut 0 k p c hk hfit _ _ hr
  obtain ⟨θ, hθ⟩ := (hf _ _).mpr hcut
  rw [Term.subst_pair] at hθ
  obtain ⟨h₁, h₂⟩ := Term.pair.inj hθ
  have hu : height a ≤ c.toNat := by
    have t₁ := height_le_subst θ a
    have t₂ := height_truncate (Symbol := Symbol) 0 c.toNat (a.subst fun _ => fullTree 0 H)
    rw [← h₁] at t₂
    omega
  have hu' : height b ≤ (c + shiftSum k p).toNat := by
    have t₁ := height_le_subst θ b
    have t₂ := height_truncate (Symbol := Symbol) 0 (c + shiftSum k p).toNat
      (b.subst fun _ => fullTree 0 H)
    rw [← h₂] at t₂
    omega
  have du := placeAt_of_cut 0 H θ a 0 c.toNat (by omega) (by omega)
    (by rw [Nat.sub_zero]; exact h₁.symm)
  have du' := placeAt_of_cut 0 H θ b 0 (c + shiftSum k p).toNat (by omega) (by omega)
    (by rw [Nat.sub_zero]; exact h₂.symm)
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · intro x i j hi hj
    have := du x i hi
    have := du x j hj
    omega
  · intro x i j hi hj
    have := du' x i hi
    have := du' x j hj
    omega
  · intro x i j hi hj
    have := du x i hi
    have := du' x j hj
    omega

/-- **Lemma "Shift-graded products"(1), on the flow of a path**: if the flows of a path are
shift-graded with the shifts `k`, every flow of the path is shift-graded with the sum of the
shifts. -/
theorem shiftGraded_of_flowOf (k : Term Symbol → Term Symbol → Int) (p : Path Symbol)
    (hk : p.allRules fun a b => ShiftGraded (k a b) a b) {a b : Term Symbol}
    (hf : FlowOf p a b) : ShiftGraded (shiftSum k p) a b :=
  (levelled_flowOf k p hk (underCuts_of_le k p _ (Int.le_refl _)) hf).2.2

/-- **Lemma "Shift-graded products"(3), on the flow of a path**: if the flows of a path are
shift-graded with the shifts `k`, all their arguments but the left one of the first flow have
height at most `h`, and the shifts of all the final parts `r` of the path, short of the whole
path, add up to at most `B`, the right argument of every flow of the path has height at most
`h + B`. Disjoint parts need no separate treatment here. -/
theorem right_height_le_of_flowOf (k : Term Symbol → Term Symbol → Int) (h B : Nat)
    (p : Path Symbol) (hk : p.allRules fun a b => ShiftGraded (k a b) a b)
    (hh : rightHeight p ≤ h) (hB : ∀ q r, p = appendPath q r → shiftSum k r ≤ (B : Int))
    {a b : Term Symbol} (hf : FlowOf p a b) : height b ≤ h + B := by
  have hfit : UnderCutsRight k ((h : Int) + B - shiftSum k p) p := by
    refine underCutsRight_of_cuts k h p _ hh (fun q r hqr => ?_) (by omega)
    have h₁ := hB q r hqr
    have h₂ : shiftSum k p = shiftSum k q + shiftSum k r := by rw [hqr, shiftSum_appendPath]
    omega
  obtain ⟨x', hx'⟩ := realizes_cut_right 0 k p _ hk hfit _ _ (realizes_of_flowOf hf)
  obtain ⟨θ, hθ⟩ := (hf _ _).mpr hx'
  rw [Term.subst_pair] at hθ
  have t₁ := height_le_subst θ b
  have t₂ := height_truncate (Symbol := Symbol) 0
    ((h : Int) + B - shiftSum k p + shiftSum k p).toNat b
  rw [← (Term.pair.inj hθ).2] at t₂
  omega

/-- A path whose first part is a rectangle has, on the left, the flows of that part: their left
arguments are renamings of each other. -/
theorem variant_left_of_rectangle {q r : Path Symbol} (hq : Rectangle q.realizes)
    {a b a' b' : Term Symbol} (hf : FlowOf (appendPath q r) a b) (hf' : FlowOf q a' b') :
    Variant a a' := by
  obtain ⟨z, hz, hzb⟩ := (realizes_appendPath q r a b).mp (realizes_of_flowOf hf)
  refine ⟨instance_left ((hf' a z).mpr hz), ?_⟩
  have h₁ : q.realizes a' z := hq a' b' a z (realizes_of_flowOf hf') hz
  exact instance_left ((hf a' b).mpr ((realizes_appendPath q r a' b).mpr ⟨z, h₁, hzb⟩))

theorem left_height_le_aux_of_flowOf (k : Term Symbol → Term Symbol → Int) (h B : Nat) :
    ∀ (n : Nat) (p : Path Symbol), pathLength p ≤ n →
      p.allRules (fun a b => ShiftGraded (k a b) a b) → leftHeight p ≤ h →
      (∀ q r, p = appendPath q r → ¬ Rectangle q.realizes → -shiftSum k q ≤ (B : Int)) →
      ∀ a b : Term Symbol, FlowOf p a b → height a ≤ h + B
  | 0, p, hn, _, _, _, _, _, _ => absurd hn (by have := pathLength_pos p; omega)
  | n + 1, p, hn, hk, hh, hB, a, b, hf => by
    by_cases hD : ∃ q r, p = appendPath q r ∧ Rectangle q.realizes
    · -- a first part is a rectangle: it gives the left argument
      obtain ⟨q, r, rfl, hq⟩ := hD
      have hlen : pathLength q ≤ n := by
        rw [pathLength_appendPath] at hn
        have := pathLength_pos r
        omega
      have hkq := ((allRules_appendPath q r _).mp hk).1
      have hhq : leftHeight q ≤ h :=
        Nat.le_trans (leftHeight_le_maxHeight q)
          (Nat.le_trans (maxHeight_le_leftHeight_appendPath q r) hh)
      obtain ⟨z, hz, -⟩ := (realizes_appendPath q r a b).mp (realizes_of_flowOf hf)
      obtain ⟨a', b', hf'⟩ := exists_flowOf_of_realizes hz
      have ih := left_height_le_aux_of_flowOf k h B n q hlen hkq hhq
        (fun q₁ r₁ hq₁ => hB q₁ (appendPath r₁ r) (by rw [hq₁, appendPath_assoc])) a' b' hf'
      rw [height_of_variant (variant_left_of_rectangle hq hf hf')]
      exact ih
    · -- no first part is a rectangle: cut every level at `h` plus at least `B`
      have hfit : UnderCutsLeft k ((h : Int) + B) p := by
        refine underCutsLeft_of_cuts k h p _ hh (by omega) fun q r hqr => ?_
        have := hB q r hqr fun hq => hD ⟨q, r, hqr, hq⟩
        omega
      obtain ⟨y', hy'⟩ := realizes_cut_left 0 k p _ hk hfit _ _ (realizes_of_flowOf hf)
      obtain ⟨θ, hθ⟩ := (hf _ _).mpr hy'
      rw [Term.subst_pair] at hθ
      have t₁ := height_le_subst θ a
      have t₂ := height_truncate (Symbol := Symbol) 0 ((h : Int) + B).toNat a
      rw [← (Term.pair.inj hθ).1] at t₂
      omega

/-- **Lemma "Shift-graded products"(2), on the flow of a path**: if the flows of a path are
shift-graded with the shifts `k`, all their arguments but the right one of the last flow have
height at most `h`, and the shifts of the first parts `q` of the path, short of the whole path,
whose relations are not rectangles add up to at least `-B`, the left argument of every flow of
the path has height at most `h + B`. -/
theorem left_height_le_of_flowOf (k : Term Symbol → Term Symbol → Int) (h B : Nat)
    (p : Path Symbol) (hk : p.allRules fun a b => ShiftGraded (k a b) a b)
    (hh : leftHeight p ≤ h)
    (hB : ∀ q r, p = appendPath q r → ¬ Rectangle q.realizes → -shiftSum k q ≤ (B : Int))
    {a b : Term Symbol} (hf : FlowOf p a b) : height a ≤ h + B :=
  left_height_le_aux_of_flowOf k h B (pathLength p) p (Nat.le_refl _) hk hh hB a b hf

/-! ## Words and their paths -/

/-- The parts of the path of a word are the paths of the parts of the word. -/
theorem pathOfWord_split (E : ι → Term Symbol × Term Symbol) :
    ∀ (j : ι) (js : List ι) (q r : Path Symbol), pathOfWord E j js = appendPath q r →
      ∃ js₁ j' js₂, js = js₁ ++ j' :: js₂ ∧ q = pathOfWord E j js₁ ∧ r = pathOfWord E j' js₂
  | j, [], q, r, h => by
    cases q <;> exact absurd h (by simp [pathOfWord, pathOf, appendPath])
  | j, j₁ :: js', q, r, h => by
    cases q with
    | one a b =>
      change Path.cons (E j).1 (E j).2 (pathOfWord E j₁ js') = Path.cons a b r at h
      obtain ⟨rfl, rfl, rfl⟩ := Path.cons.inj h
      exact ⟨[], j₁, js', rfl, rfl, rfl⟩
    | cons a b q' =>
      change Path.cons (E j).1 (E j).2 (pathOfWord E j₁ js') =
        Path.cons a b (appendPath q' r) at h
      obtain ⟨rfl, rfl, h'⟩ := Path.cons.inj h
      obtain ⟨js₁, j', js₂, rfl, rfl, rfl⟩ := pathOfWord_split E j₁ js' q' r h'
      exact ⟨j₁ :: js₁, j', js₂, rfl, rfl, rfl⟩

/-- The sum of the shifts along the path of a word. -/
theorem shiftSum_pathOfWord (k : Term Symbol → Term Symbol → Int)
    (E : ι → Term Symbol × Term Symbol) :
    ∀ (j : ι) (js : List ι),
      shiftSum k (pathOfWord E j js) = ((j :: js).map fun i => k (E i).1 (E i).2).sum
  | j, [] => by simp [pathOfWord, pathOf, shiftSum]
  | j, j' :: js => by
    change k (E j).1 (E j).2 + shiftSum k (pathOfWord E j' js) = _
    rw [shiftSum_pathOfWord k E j' js]
    simp

end GradedFlows
end Contraction
