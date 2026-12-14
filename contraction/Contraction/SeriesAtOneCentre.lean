import Contraction.SeriesAtOneStaging
import Contraction.SeriesAtOneSurvival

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
    rw [show X.values = P from fullEmbed_values P]
    exact h
  have hl : X.labels = P := by
    change (EnrichedObject.embed P).labels = P
    exact EnrichedObject.embed_labels P
  have hv : X.values = P := fullEmbed_values P
  obtain ⟨i,hi,hwi,ha⟩ := weightedValueExecution_centre_full_support X w A W R centre s
    hfull (by rw [hl]; exact hselected) (by rw [hl]; exact hsign) hprivate hR hw
  rw [hv] at ha
  exact ⟨i,hi,hwi,ha⟩

/-- A sum of a one-sided forced-leaf family and an arbitrary
centre programme: nonzero private-free output reflects a
nonzero private-free centre coefficient. The arbitrary programme
may have infinitely many configurations, including infinite weights. -/
theorem execute_add_centre [DecidableEq Symbol] {I : Type v}
    (P : I → Clause Symbol) (w : I → ℝ≥0∞)
    (S : SeriesAtOne Symbol) (A W : Symbol → Prop) (R : Clause Symbol)
    (s : Sign)
    (hselected : ∀ i, ∃ a : Literal Symbol, Item.literal a ∈ P i ∧ A a.symbol)
    (hsign : ∀ i a, Item.literal a ∈ P i → A a.symbol → a.sign = s)
    (hprivate : ∀ b, W b → ¬ A b)
    (hR : ∀ b : Literal Symbol, Item.literal b ∈ R → ¬ W b.symbol)
    (h : execute (present P w + S) A (Configuration.mk R) ≠ 0) :
    ∃ C : Configuration Symbol, S C ≠ 0 ∧
      ∀ a : Literal Symbol, Item.literal a ∈ representative C → ¬ W a.symbol := by
  let Q : I ⊕ Configuration Symbol → Clause Symbol :=
    Sum.elim P representative
  let z : I ⊕ Configuration Symbol → ℝ≥0∞ := Sum.elim w S
  let centre : I ⊕ Configuration Symbol → Prop :=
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


/-- Local constant-wire reflection: the counit equation bounds
every private-free centre coefficient by the generic drop. If a
forced-leaf execution has nonzero private-free output, the centre
must already contain that drop.

All three series live in one fixed layout. No naturality,
comonoid axioms or finite-support condition is assumed here. -/
theorem execute_add_centre_reflect_drop [DecidableEq Symbol] {I : Type v}
    (P : I → Clause Symbol) (w : I → ℝ≥0∞)
    (S T D : SeriesAtOne Symbol) (A W : Symbol → Prop) (R : Clause Symbol)
    (d : Configuration Symbol) (s : Sign)
    (hselected : ∀ i, ∃ a : Literal Symbol, Item.literal a ∈ P i ∧ A a.symbol)
    (hsign : ∀ i a, Item.literal a ∈ P i → A a.symbol → a.sign = s)
    (hprivate : ∀ b, W b → ¬ A b)
    (hR : ∀ b : Literal Symbol, Item.literal b ∈ R → ¬ W b.symbol)
    (h : execute (present P w + S) A (Configuration.mk R) ≠ 0)
    (hcounit : execute (S + T) W = D)
    (hdrop : ∀ C, D C ≠ 0 → C = d) :
    S d ≠ 0 := by
  obtain ⟨C,hC,havoid⟩ := execute_add_centre P w S A W R s
    hselected hsign hprivate hR h
  have hle := coefficient_le_execute_add S T W C havoid
  rw [hcounit] at hle
  have hd : D C ≠ 0 := by
    intro hz
    exact hC (le_antisymm (hz ▸ hle) bot_le)
  rwa [hdrop C hd] at hC

/-- The reflected drop survives composition with every subsequent
programme on the private interface, provided it avoids the cut. -/
theorem reflected_drop_survives [DecidableEq Symbol]
    (S T : SeriesAtOne Symbol) (W : Symbol → Prop) (d : Configuration Symbol)
    (h : S d ≠ 0)
    (hd : ∀ a : Literal Symbol, Item.literal a ∈ representative d → ¬ W a.symbol) :
    execute (S + T) W d ≠ 0 := by
  have hle := coefficient_le_execute_add S T W d hd
  intro hz
  exact h (le_antisymm (hz ▸ hle) bot_le)


end SeriesAtOne
end Contraction
