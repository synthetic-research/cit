import Contraction.SeriesAtOneStaging

/-!
# Centre reflection for native weighted execution

Transfer the certified full-support centre lemma to the native
indexed and canonical series. The hypotheses concern only the
noncentre sources and an unselected private set of heads.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- A nonzero residual avoiding private heads forces a nonzero
centre source avoiding those heads. All noncentre sources have
a selected occurrence and a common sign at every selected head. -/
theorem executeIndexed_centre [DecidableEq Symbol]
    (P : ι → Clause Symbol) (w : ι → ℝ≥0∞)
    (A W : Symbol → Prop) (R : Clause Symbol) (centre : ι → Prop)
    (s : Sign)
    (hselected : ∀ i, ¬ centre i →
      ∃ a : Literal Symbol, Item.literal a ∈ P i ∧ A a.symbol)
    (hsign : ∀ i, ¬ centre i → ∀ a : Literal Symbol,
      Item.literal a ∈ P i → A a.symbol → a.sign = s)
    (hprivate : ∀ b, W b → ¬ A b)
    (hR : ∀ b : Literal Symbol, Item.literal b ∈ R → ¬ W b.symbol)
    (h : executeIndexed P w A (Configuration.mk R) ≠ 0) :
    ∃ i, centre i ∧ w i ≠ 0 ∧
      ∀ a : Literal Symbol, Item.literal a ∈ P i → ¬ W a.symbol := by
  let X := fullEmbed P
  have hfull : ∀ a : Literal Symbol, X.support a := fun _ => trivial
  have hw : weightedValueExecution X w A R ≠ 0 := by
    rw [weightedValueExecution_fullSupport X A hfull w R]
    exact h
  exact weightedValueExecution_centre_full_support X w A W R centre s
    hfull hselected hsign hprivate hR hw

/-- A sum of a one-sided forced-leaf family and an arbitrary
centre programme: nonzero private-free output reflects a
nonzero private-free centre coefficient. The arbitrary programme
may have infinitely many configurations, including infinite weights. -/
theorem execute_add_centre [DecidableEq Symbol]
    (P : Configuration Symbol → Clause Symbol) (w : SeriesAtOne Symbol)
    (S : SeriesAtOne Symbol) (A W : Symbol → Prop) (R : Clause Symbol)
    (s : Sign)
    (hselected : ∀ i, ∃ a : Literal Symbol, Item.literal a ∈ P i ∧ A a.symbol)
    (hsign : ∀ i a, Item.literal a ∈ P i → A a.symbol → a.sign = s)
    (hprivate : ∀ b, W b → ¬ A b)
    (hR : ∀ b : Literal Symbol, Item.literal b ∈ R → ¬ W b.symbol)
    (h : execute (present P w + S) A (Configuration.mk R) ≠ 0) :
    ∃ C : Configuration Symbol, S C ≠ 0 ∧
      ∀ a : Literal Symbol, Item.literal a ∈ representative C → ¬ W a.symbol := by
  let Q : Configuration Symbol ⊕ Configuration Symbol → Clause Symbol :=
    Sum.elim P representative
  let z : Configuration Symbol ⊕ Configuration Symbol → ℝ≥0∞ := Sum.elim w S
  let centre : Configuration Symbol ⊕ Configuration Symbol → Prop :=
    fun i => match i with
      | .inl _ => False
      | .inr _ => True
  have hp : present Q z = present P w + S := by
    unfold Q z
    rw [present_sum, present_representative]
  have he : executeIndexed Q z A (Configuration.mk R) ≠ 0 := by
    rw [executeIndexed_present, hp]
    exact h
  obtain ⟨i,hi,hw,havoid⟩ := executeIndexed_centre Q z A W R centre s
    (by
      intro i hn
      cases i with
      | inl i => exact hselected i
      | inr i => exact (hn trivial).elim)
    (by
      intro i hn a ha hA
      cases i with
      | inl i => exact hsign i a ha hA
      | inr i => exact (hn trivial).elim)
    hprivate hR he
  cases i with
  | inl i => exact hi.elim
  | inr i => exact ⟨i,hw,havoid⟩

end SeriesAtOne
end Contraction
