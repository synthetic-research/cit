import Contraction.SeriesAtOneIdentity
import Contraction.WeightedHiding.Support
import Contraction.WeightedHiding.Adequacy

/-!
# Staging at one

Bridge the enriched hiding theorem to native full closure. Labels may
retain older arguments after hiding; only their symbols matter for
full closure. The weights and residuals are read on values.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v

section FullSupport

variable {ι : Type u} {Symbol : Type v}

/-- Full support gives native closed completion even after labels and
values have diverged under substitution. -/
theorem enriched_accepted_iff_closed (X : EnrichedObject ι Symbol)
    (A : Symbol → Prop) (hfull : ∀ a : Literal Symbol, X.support a)
    (δ : TranscendentalSyntax.Interaction ι) :
    X.Accepted A δ ↔ δ.Accepted X.values A .closed := by
  constructor
  · intro h
    refine ⟨h.admissible, h.solvable, ?_⟩
    intro o a ha hA
    obtain ⟨b, σ, hb, rfl⟩ := X.literal_labels_of_values ha
    exact (complete_iff_all_selected_labels X A hfull δ).1 h.complete o b hb hA
  · intro h
    refine ⟨h.admissible, h.solvable, ?_⟩
    apply (complete_iff_all_selected_labels X A hfull δ).2
    intro o b hb hB
    obtain ⟨σ, ha⟩ := X.literal_values_of_labels hb
    exact h.complete o (b.subst σ) ha hB

/-- The full-support bridge preserves classes, not only the existence
of an accepted interaction. -/
def fullSupportExecutionEquiv (X : EnrichedObject ι Symbol)
    (A : Symbol → Prop) (hfull : ∀ a : Literal Symbol, X.support a) :
    EnrichedExecution X A ≃ Execution X.values A .closed where
  toFun := Quotient.lift
    (fun δ => Execution.mk X.values A .closed δ.1
      ((enriched_accepted_iff_closed X A hfull δ.1).1 δ.2))
    (fun _ _ h => Quotient.sound h)
  invFun := Quotient.lift
    (fun δ => EnrichedExecution.mk X A δ.1
      ((enriched_accepted_iff_closed X A hfull δ.1).2 δ.2))
    (fun _ _ h => Quotient.sound h)
  left_inv c := by induction c using Quotient.inductionOn; rfl
  right_inv c := by induction c using Quotient.inductionOn; rfl

theorem fullSupportExecutionEquiv_mk (X : EnrichedObject ι Symbol)
    (A : Symbol → Prop) (hfull : ∀ a : Literal Symbol, X.support a)
    (δ : TranscendentalSyntax.Interaction ι) (h : X.Accepted A δ) :
    fullSupportExecutionEquiv X A hfull (EnrichedExecution.mk X A δ h) =
      Execution.mk X.values A .closed δ
        ((enriched_accepted_iff_closed X A hfull δ).1 h) := rfl

/-- Quotient representatives on either side may be different; their
groupoid weights agree by the common representative. -/
theorem fullSupportExecutionEquiv_weight (X : EnrichedObject ι Symbol)
    (A : Symbol → Prop) (hfull : ∀ a : Literal Symbol, X.support a)
    (w : ι → ℝ≥0∞) (c : EnrichedExecution X A) :
    groupoidWeight w (Execution.rep X.values A .closed
      (fullSupportExecutionEquiv X A hfull c)) =
      groupoidWeight w (EnrichedExecution.rep X A c) := by
  induction c using Quotient.inductionOn with
  | h δ =>
    change groupoidWeight w (Execution.rep X.values A .closed
      (fullSupportExecutionEquiv X A hfull (EnrichedExecution.mk X A δ.1 δ.2))) =
      groupoidWeight w (EnrichedExecution.rep X A (EnrichedExecution.mk X A δ.1 δ.2))
    rw [fullSupportExecutionEquiv_mk, native_groupoidWeight_rep_mk, groupoidWeight_rep_mk]

theorem fullSupportExecutionEquiv_residual [DecidableEq Symbol]
    (X : EnrichedObject ι Symbol) (A : Symbol → Prop)
    (hfull : ∀ a : Literal Symbol, X.support a) (c : EnrichedExecution X A) :
    Configuration.mk (Execution.resolvent X.values A .closed
      (fullSupportExecutionEquiv X A hfull c)) =
      Configuration.mk (EnrichedExecution.resolvent X A c) := by
  induction c using Quotient.inductionOn with
  | h δ =>
    change Configuration.mk (Execution.resolvent X.values A .closed
      (fullSupportExecutionEquiv X A hfull (EnrichedExecution.mk X A δ.1 δ.2))) =
      Configuration.mk (EnrichedExecution.resolvent X A (EnrichedExecution.mk X A δ.1 δ.2))
    rw [fullSupportExecutionEquiv_mk, residualConfiguration_mk]
    exact configuration_eq_of_clauseVariant (EnrichedExecution.resolvent_mk X A δ.1 δ.2)

/-- Restrict the class equivalence to a given residual configuration. -/
noncomputable def fullSupportResidualEquiv [DecidableEq Symbol]
    (X : EnrichedObject ι Symbol) (A : Symbol → Prop)
    (hfull : ∀ a : Literal Symbol, X.support a) (R : Clause Symbol) :
    {c : EnrichedExecution X A // Clause.Variant (EnrichedExecution.resolvent X A c) R} ≃
    {c : Execution X.values A .closed //
      Configuration.mk (Execution.resolvent X.values A .closed c) = Configuration.mk R} :=
  Equiv.ofBijective
    (fun c => ⟨fullSupportExecutionEquiv X A hfull c.1,
      (fullSupportExecutionEquiv_residual X A hfull c.1).trans
        (configuration_eq_of_clauseVariant c.2)⟩) (by
    constructor
    · intro c d h
      exact Subtype.ext ((fullSupportExecutionEquiv X A hfull).injective
        (congrArg Subtype.val h))
    · intro c
      obtain ⟨d, hd⟩ := (fullSupportExecutionEquiv X A hfull).surjective c.1
      refine ⟨⟨d, configuration_eq_iff_clauseVariant.1 ?_⟩, Subtype.ext hd⟩
      rw [← fullSupportExecutionEquiv_residual X A hfull d, hd]
      exact c.2)

/-- At full support, the unlabelled weighted reading of enriched
execution is exactly native at-one execution. -/
theorem weightedValueExecution_fullSupport [DecidableEq Symbol]
    (X : EnrichedObject ι Symbol) (A : Symbol → Prop)
    (hfull : ∀ a : Literal Symbol, X.support a) (w : ι → ℝ≥0∞) (R : Clause Symbol) :
    weightedValueExecution X w A R =
      executeIndexed X.values w A (Configuration.mk R) := by
  unfold weightedValueExecution executeIndexed
  let e := fullSupportResidualEquiv X A hfull R
  calc
    _ = ∑' c : {c : EnrichedExecution X A //
        Clause.Variant (EnrichedExecution.resolvent X A c) R},
      groupoidWeight w (Execution.rep X.values A .closed (e c).1) := by
        apply tsum_congr
        intro c
        exact (fullSupportExecutionEquiv_weight X A hfull w c.1).symm
    _ = _ := e.tsum_eq (fun c : {c : Execution X.values A .closed //
        Configuration.mk (Execution.resolvent X.values A .closed c) = Configuration.mk R} =>
        groupoidWeight w (Execution.rep X.values A .closed c.1))

end FullSupport

section ValueStaging

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u}
  {X : EnrichedObject ι Symbol} {W : EnrichedObject κ Symbol}
  {A B : Symbol → Prop}

/-- The weighted fibre theorem applies to the unlabelled reading as
well: each expansion fibre preserves the residual value variant. -/
theorem weightedValueExecution_union_hide (hAB : ∀ s, A s → B s)
    (hW : W.Avoids A) (wX : ι → ℝ≥0∞) (wW : κ → ℝ≥0∞)
    (R : Clause Symbol) :
    weightedValueExecution (W.union (X.hide A)) (Sum.elim wW (hiddenWeight X wX A)) B R =
      weightedValueExecution (W.union X) (Sum.elim wW wX) B R := by
  classical
  let S := EnrichedExecution (W.union (X.hide A)) B
  let U := EnrichedExecution (W.union X) B
  let q : S → U := EnrichedObject.expansionClass X A W B hAB
  have hres (c : S) : Clause.Variant
      (EnrichedExecution.resolvent (W.union (X.hide A)) B c)
      (EnrichedExecution.resolvent (W.union X) B (q c)) := by
    have h := (EnrichedObject.residual_expansionClass hAB c).symm.values
    rw [EnrichedExecution.residual_values, EnrichedExecution.residual_values] at h
    exact h
  unfold weightedValueExecution
  rw [tsum_subtype, tsum_subtype,
    ← (Equiv.sigmaFiberEquiv q).tsum_eq,
    ENNReal.tsum_sigma']
  refine tsum_congr fun d => ?_
  simp only [Equiv.sigmaFiberEquiv_apply]
  obtain ⟨c₀, hc₀⟩ := EnrichedObject.expansionClass_surjective hAB hW d
  by_cases hd : Clause.Variant (EnrichedExecution.resolvent (W.union X) B d) R
  · rw [Set.indicator_of_mem (s := {d | Clause.Variant
      (EnrichedExecution.resolvent (W.union X) B d) R}) hd,
      ← tsum_groupoidWeight_fibre hAB wX wW hc₀]
    refine tsum_congr fun c => Set.indicator_of_mem ?_ _
    have h := hres c.1
    rw [c.2] at h
    exact h.trans hd
  · rw [Set.indicator_of_notMem (s := {d | Clause.Variant
      (EnrichedExecution.resolvent (W.union X) B d) R}) hd]
    refine ENNReal.tsum_eq_zero.2 fun c => Set.indicator_of_notMem (fun hc => hd ?_) _
    have h := hres c.1
    rw [c.2] at h
    exact h.symm.trans hc

end ValueStaging

end SeriesAtOne
end Contraction
