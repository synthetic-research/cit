import Contraction.WeightedHiding.Weights
import TranscendentalSyntax.Composition.Hiding.Enriched
import TranscendentalSyntax.Interactions.Interaction
import TranscendentalSyntax.Interactions.ResidualSupport
import TranscendentalSyntax.Interactions.Solvability
import TranscendentalSyntax.Interactions.Variants

/-!
# Support of weighted execution

A nonzero coefficient has a contributing class, and every index
occurring in its representative has nonzero source weight. These
lemmas use the actual extended-nonnegative weighted execution,
including infinite index types and infinite coefficients.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u v

private theorem product_zero_of_zero_member {ι : Type u}
    (w : ι → ℝ≥0∞) {i : ι} (hz : w i = 0)
    (L : List ι) (hi : i ∈ L) : (L.map w).prod = 0 := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rcases List.mem_cons.mp hi with rfl | hm
    · simp [hz]
    · simp [ih hm]

/-- A nonzero groupoid weight implies that every participating source
index has nonzero weight. -/
theorem source_weight_ne_zero_of_groupoidWeight_ne_zero {ι : Type u}
    {w : ι → ℝ≥0∞} {δ : TranscendentalSyntax.Interaction ι}
    (h : groupoidWeight w δ ≠ 0) {i : ι} (hi : i ∈ δ.instances) :
    w i ≠ 0 := by
  intro hz
  exact h (by simp [groupoidWeight, interactionWeight,
    product_zero_of_zero_member w hz δ.instances hi])

/-- A nonzero weighted coefficient is witnessed by an actual residual
class of nonzero groupoid weight. No finite-support hypothesis. -/
theorem exists_weightedExecution_witness {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞)
    (A : Symbol → Prop) (R : LabelledClause Symbol)
    (h : weightedExecution X w A R ≠ 0) :
    ∃ κ : EnrichedExecution X A,
      LabelledClause.Variant (EnrichedExecution.residual X A κ) R ∧
      groupoidWeight w (EnrichedExecution.rep X A κ) ≠ 0 := by
  classical
  by_contra hn
  apply h
  unfold weightedExecution
  apply ENNReal.tsum_eq_zero.2
  intro κ
  by_contra hk
  exact hn ⟨κ.1, κ.2, hk⟩


/-- The coefficient of an unlabelled value clause, forgetting residual
labels but retaining all interaction classes and their groupoid weights.
This is an indexed execution reading; presentation independence of an
entire category of at-one series is not asserted here. -/
noncomputable def weightedValueExecution {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞)
    (A : Symbol → Prop) (R : Clause Symbol) : ℝ≥0∞ :=
  ∑' κ : {κ : EnrichedExecution X A //
    Clause.Variant (EnrichedExecution.resolvent X A κ) R},
    groupoidWeight w (EnrichedExecution.rep X A κ)

/-- A nonzero unlabelled coefficient has a witness whose participating
clauses all have positive source weight. Every unselected literal symbol
of every participating clause occurs in the requested residual.
This statement does not assume finite support or unary clauses. -/
theorem weightedValueExecution_support {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞)
    (A : Symbol → Prop) (R : Clause Symbol)
    (h : weightedValueExecution X w A R ≠ 0) :
    ∃ κ : EnrichedExecution X A,
      Clause.Variant (EnrichedExecution.resolvent X A κ) R ∧
      groupoidWeight w (EnrichedExecution.rep X A κ) ≠ 0 ∧
      ∀ i ∈ (EnrichedExecution.rep X A κ).instances,
        w i ≠ 0 ∧
        ∀ a : Literal Symbol, Item.literal a ∈ X.values i → ¬ A a.symbol →
          ∃ b : Literal Symbol, Item.literal b ∈ R ∧ b.symbol = a.symbol := by
  classical
  have hw : ∃ κ : {κ : EnrichedExecution X A //
      Clause.Variant (EnrichedExecution.resolvent X A κ) R},
      groupoidWeight w (EnrichedExecution.rep X A κ.1) ≠ 0 := by
    by_contra hn
    apply h
    unfold weightedValueExecution
    apply ENNReal.tsum_eq_zero.2
    intro κ
    by_contra hk
    exact hn ⟨κ, hk⟩
  obtain ⟨κ, hk⟩ := hw
  refine ⟨κ.1, κ.2, hk, ?_⟩
  intro i hi
  refine ⟨source_weight_ne_zero_of_groupoidWeight_ne_zero hk hi, ?_⟩
  intro a ha hn
  have had := (EnrichedExecution.rep_accepted X A κ.1).admissible
  obtain ⟨b, hb, hba⟩ := had.unselected_source_literal_survives hi ha hn
    (((EnrichedExecution.rep X A κ.1).unifier X.values).getD Term.var)
  have hr : Item.literal b ∈ EnrichedExecution.resolvent X A κ.1 := hb
  obtain ⟨c, hc, hcb⟩ := κ.2.1.literal_symbol_survives hr
  exact ⟨c, hc, hcb.trans hba⟩

end Contraction
