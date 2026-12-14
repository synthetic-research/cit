import Contraction.SeriesAtOneIdentity
import Contraction.WeightedHiding.Support
import Contraction.WeightedHiding.Adequacy
import Contraction.SymmetricHiding.Selection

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
  have hv (Y : EnrichedObject (κ ⊕ EnrichedExecution X A) Symbol)
      (w : (κ ⊕ EnrichedExecution X A) → ℝ≥0∞) :
      weightedValueExecution Y w B R =
        ∑' c, {c | Clause.Variant (EnrichedExecution.resolvent Y B c) R}.indicator
          (fun c => groupoidWeight w (EnrichedExecution.rep Y B c)) c :=
    tsum_subtype {c | Clause.Variant (EnrichedExecution.resolvent Y B c) R}
      (fun c => groupoidWeight w (EnrichedExecution.rep Y B c))
  have hu : weightedValueExecution (W.union X) (Sum.elim wW wX) B R =
      ∑' d, {d | Clause.Variant (EnrichedExecution.resolvent (W.union X) B d) R}.indicator
        (fun d => groupoidWeight (Sum.elim wW wX) (EnrichedExecution.rep (W.union X) B d)) d :=
    tsum_subtype {d | Clause.Variant (EnrichedExecution.resolvent (W.union X) B d) R}
      (fun d => groupoidWeight (Sum.elim wW wX) (EnrichedExecution.rep (W.union X) B d))
  rw [hv, hu,
    ← (Equiv.sigmaFiberEquiv q).tsum_eq
      (fun c : S => {c | Clause.Variant (EnrichedExecution.resolvent (W.union (X.hide A)) B c) R}.indicator
        (fun c => groupoidWeight (Sum.elim wW (hiddenWeight X wX A))
          (EnrichedExecution.rep (W.union (X.hide A)) B c)) c),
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



/-- Changing the selection without changing accepted numbered
interactions preserves the weighted value observation. The quotient
isomorphism relation is the same on both sides. -/
theorem weightedValueExecution_selection_congr {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (Y : EnrichedObject ι Symbol)
    (A B : Symbol → Prop) (w : ι → ℝ≥0∞) (R : Clause Symbol)
    (h : ∀ δ, Y.Accepted A δ ↔ Y.Accepted B δ) :
    weightedValueExecution Y w A R = weightedValueExecution Y w B R := by
  let e : EnrichedExecution Y A ≃ EnrichedExecution Y B :=
    Quotient.congr (Equiv.subtypeEquivRight fun δ => h δ) (fun _ _ => Iff.rfl)
  have hm (δ : TranscendentalSyntax.Interaction ι) (ha : Y.Accepted A δ) :
      e (EnrichedExecution.mk Y A δ ha) =
        EnrichedExecution.mk Y B δ ((h δ).1 ha) := rfl
  have hr (c : EnrichedExecution Y A) :
      Clause.Variant (EnrichedExecution.resolvent Y A c)
        (EnrichedExecution.resolvent Y B (e c)) := by
    obtain ⟨δ, ha, rfl⟩ := EnrichedExecution.exists_mk Y A c
    rw [hm]
    exact (EnrichedExecution.resolvent_mk Y A δ ha).symm.trans
      (EnrichedExecution.resolvent_mk Y B δ ((h δ).1 ha))
  have hw (c : EnrichedExecution Y A) :
      groupoidWeight w (EnrichedExecution.rep Y A c) =
        groupoidWeight w (EnrichedExecution.rep Y B (e c)) := by
    obtain ⟨δ, ha, rfl⟩ := EnrichedExecution.exists_mk Y A c
    rw [hm, groupoidWeight_rep_mk, groupoidWeight_rep_mk]
  let eR : {c : EnrichedExecution Y A //
      Clause.Variant (EnrichedExecution.resolvent Y A c) R} ≃
      {c : EnrichedExecution Y B //
        Clause.Variant (EnrichedExecution.resolvent Y B c) R} :=
    e.subtypeEquiv (fun c =>
      ⟨fun hc => (hr c).symm.trans hc, fun hc => (hr c).trans hc⟩)
  unfold weightedValueExecution
  calc
    _ = ∑' c : {c : EnrichedExecution Y A //
          Clause.Variant (EnrichedExecution.resolvent Y A c) R},
        groupoidWeight w (EnrichedExecution.rep Y B (eR c).1) :=
      tsum_congr fun c => hw c.1
    _ = _ := eR.tsum_eq (fun c : {c : EnrichedExecution Y B //
        Clause.Variant (EnrichedExecution.resolvent Y B c) R} =>
        groupoidWeight w (EnrichedExecution.rep Y B c.1))

/-- Weighted staging for arbitrary selections: only the direct
execution must use the union. The already hidden object and the
avoiding context cannot link a label on the first selection. -/
theorem weightedValueExecution_union_hide_or {Symbol : Type v} [DecidableEq Symbol]
    {ι κ : Type u} {X : EnrichedObject ι Symbol} {W : EnrichedObject κ Symbol}
    {A B : Symbol → Prop} (hW : W.Avoids A)
    (wX : ι → ℝ≥0∞) (wW : κ → ℝ≥0∞) (R : Clause Symbol) :
    weightedValueExecution (W.union (X.hide A)) (Sum.elim wW (hiddenWeight X wX A)) B R =
      weightedValueExecution (W.union X) (Sum.elim wW wX) (fun s => A s ∨ B s) R := by
  calc
    _ = weightedValueExecution (W.union (X.hide A))
        (Sum.elim wW (hiddenWeight X wX A)) (fun s => A s ∨ B s) R :=
      weightedValueExecution_selection_congr _ _ _ _ _
        (fun _ => (accepted_union_hide_or_iff hW).symm)
    _ = _ := weightedValueExecution_union_hide (fun _ => Or.inl) hW wX wW R


section CanonicalStaging

variable {Symbol : Type v} {ι κ : Type u}

/-- Presenting two families side by side adds their series. -/
theorem present_sum (P : ι → Clause Symbol) (Q : κ → Clause Symbol)
    (w : ι → ℝ≥0∞) (z : κ → ℝ≥0∞) :
    present (Sum.elim P Q) (Sum.elim w z) = present P w + present Q z := by
  funext C
  let e : {i : ι // Configuration.mk (P i) = C} ⊕
      {j : κ // Configuration.mk (Q j) = C} ≃
      {s : ι ⊕ κ // Configuration.mk (Sum.elim P Q s) = C} :=
    { toFun := fun s => match s with
        | .inl i => ⟨.inl i.1, i.2⟩
        | .inr j => ⟨.inr j.1, j.2⟩
      invFun := fun s => match s with
        | ⟨.inl i, h⟩ => .inl ⟨i, h⟩
        | ⟨.inr j, h⟩ => .inr ⟨j, h⟩
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by rcases s with ⟨s, h⟩; cases s <;> rfl }
  unfold present
  change (∑' s : {s : ι ⊕ κ // Configuration.mk (Sum.elim P Q s) = C},
    Sum.elim w z s.1) =
    (∑' i : {i : ι // Configuration.mk (P i) = C}, w i.1) +
    (∑' j : {j : κ // Configuration.mk (Q j) = C}, z j.1)
  rw [← e.tsum_eq (fun s : {s : ι ⊕ κ // Configuration.mk (Sum.elim P Q s) = C} =>
    Sum.elim w z s.1)]
  let I : Bool → Type u := fun b => if b then
    {j : κ // Configuration.mk (Q j) = C} else
    {i : ι // Configuration.mk (P i) = C}
  let d : (Σ b, I b) ≃
      ({i : ι // Configuration.mk (P i) = C} ⊕
        {j : κ // Configuration.mk (Q j) = C}) :=
    { toFun := fun s => match s with
        | ⟨false, i⟩ => .inl i
        | ⟨true, j⟩ => .inr j
      invFun := fun s => match s with
        | .inl i => ⟨false, i⟩
        | .inr j => ⟨true, j⟩
      left_inv := fun s => by rcases s with ⟨b, i⟩; cases b <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  rw [← d.tsum_eq (fun s => Sum.elim w z (e s).1),
    ENNReal.tsum_sigma', tsum_fintype]
  have hbool : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hbool, Finset.sum_pair (by decide : false ≠ true)]
  rfl

/-- Zero-weight clauses can be replaced freely in a presentation. -/
theorem present_congr_of_ne_zero (P Q : ι → Clause Symbol)
    (w : ι → ℝ≥0∞)
    (h : ∀ i, w i ≠ 0 → Configuration.mk (P i) = Configuration.mk (Q i)) :
    present P w = present Q w := by
  classical
  funext C
  have hpresent (L : ι → Clause Symbol) :
      present L w C = ∑' i, {i | Configuration.mk (L i) = C}.indicator w i :=
    tsum_subtype {i | Configuration.mk (L i) = C} w
  rw [hpresent, hpresent]
  refine tsum_congr fun i => ?_
  by_cases hi : w i = 0
  · simp [Set.indicator_apply, hi]
  · by_cases hp : Configuration.mk (P i) = C
    · have hq : Configuration.mk (Q i) = C := (h i hi).symm.trans hp
      rw [Set.indicator_of_mem (s := {i | Configuration.mk (P i) = C}) hp,
        Set.indicator_of_mem (s := {i | Configuration.mk (Q i) = C}) hq]
    · have hq : Configuration.mk (Q i) ≠ C := fun hq => hp ((h i hi).trans hq)
      rw [Set.indicator_of_notMem (s := {i | Configuration.mk (P i) = C}) hp,
        Set.indicator_of_notMem (s := {i | Configuration.mk (Q i) = C}) hq]

/-- The full-support embedding makes closure independent of whether a
complementary source is present. The context uses the ordinary embed. -/
def fullEmbed (P : ι → Clause Symbol) : EnrichedObject ι Symbol :=
  { EnrichedObject.embed P with support := fun _ => True }

theorem fullEmbed_values (P : ι → Clause Symbol) : (fullEmbed P).values = P :=
  EnrichedObject.embed_values P

/-- The aggregate series presented by a weighted enriched hiding is
the native execution series when the original object has full support. -/
theorem present_hide [DecidableEq Symbol] (X : EnrichedObject ι Symbol) (A : Symbol → Prop)
    (hfull : ∀ a : Literal Symbol, X.support a) (w : ι → ℝ≥0∞) :
    present (X.hide A).values (hiddenWeight X w A) = executeIndexed X.values w A := by
  funext C
  obtain ⟨R, rfl⟩ := Configuration.mk_surjective C
  rw [← weightedValueExecution_fullSupport X A hfull w R]
  unfold present weightedValueExecution hiddenWeight
  have h (c : EnrichedExecution X A) :
      Configuration.mk ((X.hide A).values c) = Configuration.mk R ↔
        Clause.Variant (EnrichedExecution.resolvent X A c) R := by
    change Configuration.mk ((EnrichedExecution.residual X A c).values) =
      Configuration.mk R ↔ _
    rw [EnrichedExecution.residual_values, configuration_eq_iff_clauseVariant]
  exact (Equiv.subtypeEquivRight h).tsum_eq
    (fun c : {c : EnrichedExecution X A //
      Clause.Variant (EnrichedExecution.resolvent X A c) R} =>
      groupoidWeight w (EnrichedExecution.rep X A c.1))

/-- Native staging, first for a context presented without selected
literals. The enriched context itself has no additional support. -/
theorem execute_staging_present_union [DecidableEq Symbol] (P : ι → Clause Symbol) (Q : κ → Clause Symbol)
    (w : ι → ℝ≥0∞) (z : κ → ℝ≥0∞) (A B : Symbol → Prop)
    (hQ : ∀ j a, Item.literal a ∈ Q j → ¬ A a.symbol) :
    execute (present Q z + execute (present P w) A) B =
      execute (present Q z + present P w) (fun s => A s ∨ B s) := by
  let X := fullEmbed P
  let W := EnrichedObject.embed Q
  have hX : ∀ a : Literal Symbol, X.support a := fun _ => trivial
  have hW : W.Avoids A := by
    intro a ha
    obtain ⟨j, hj⟩ := EnrichedObject.obligation_embed.1 ha
    exact hQ j a hj
  have hhide : ∀ a : Literal Symbol, (W.union (X.hide A)).support a :=
    fun a => Or.inr (Or.inr (hX a))
  have hunion : ∀ a : Literal Symbol, (W.union X).support a :=
    fun a => Or.inr (hX a)
  have he : executeIndexed (W.union (X.hide A)).values
      (Sum.elim z (hiddenWeight X w A)) B =
      executeIndexed (W.union X).values (Sum.elim z w) (fun s => A s ∨ B s) := by
    funext C
    obtain ⟨R, rfl⟩ := Configuration.mk_surjective C
    rw [← weightedValueExecution_fullSupport _ B hhide,
      ← weightedValueExecution_fullSupport _ (fun s => A s ∨ B s) hunion]
    exact weightedValueExecution_union_hide_or hW w z R
  have hXP : X.values = P := fullEmbed_values P
  have hWQ : W.values = Q := EnrichedObject.embed_values Q
  rw [executeIndexed_present, executeIndexed_present, EnrichedObject.union_values,
    EnrichedObject.union_values, present_sum, present_sum,
    present_hide X A hX, executeIndexed_present, hXP, hWQ] at he
  exact he

/-- A context avoids a selection on its actual support. Zero-weight
canonical representatives are not required to avoid that selection. -/
def AvoidsSelection (T : SeriesAtOne Symbol) (A : Symbol → Prop) : Prop :=
  ∀ C, T C ≠ 0 → ∀ a : Literal Symbol,
    Item.literal a ∈ representative C → ¬ A a.symbol

/-- **Canonical staging at one.** No finite support or finite weight
restriction. Zero-weight sources in the context are replaced by the
empty clause before applying the indexed staging theorem. -/
theorem execute_staging_union [DecidableEq Symbol] (S T : SeriesAtOne Symbol) (A B : Symbol → Prop)
    (hT : AvoidsSelection T A) :
    execute (T + execute S A) B = execute (T + S) (fun s => A s ∨ B s) := by
  classical
  let Q : Configuration Symbol → Clause Symbol :=
    fun C => if T C = 0 then [] else representative C
  have hQ : ∀ j a, Item.literal a ∈ Q j → ¬ A a.symbol := by
    intro j a ha
    by_cases hj : T j = 0
    · simp [Q, hj] at ha
    · exact hT j hj a (by simpa [Q, hj] using ha)
  have hpresent : present Q T = T := by
    calc
      present Q T = present representative T :=
        present_congr_of_ne_zero Q representative T (fun i hi => by simp [Q, hi])
      _ = T := present_representative T
  have h := execute_staging_present_union representative Q S T A B hQ
  rw [present_representative, hpresent] at h
  exact h


/-- The nested-selection form is the special case A ⊆ B. -/
theorem execute_staging_present [DecidableEq Symbol]
    (P : ι → Clause Symbol) (Q : κ → Clause Symbol)
    (w : ι → ℝ≥0∞) (z : κ → ℝ≥0∞) (A B : Symbol → Prop)
    (hAB : ∀ s, A s → B s)
    (hQ : ∀ j a, Item.literal a ∈ Q j → ¬ A a.symbol) :
    execute (present Q z + execute (present P w) A) B =
      execute (present Q z + present P w) B := by
  have h := execute_staging_present_union P Q w z A B hQ
  have he : (fun s => A s ∨ B s) = B :=
    funext fun s => propext ⟨fun hs => hs.elim (hAB s) id, Or.inr⟩
  rw [he] at h
  exact h

theorem execute_staging [DecidableEq Symbol] (S T : SeriesAtOne Symbol) (A B : Symbol → Prop)
    (hAB : ∀ s, A s → B s) (hT : AvoidsSelection T A) :
    execute (T + execute S A) B = execute (T + S) B := by
  have h := execute_staging_union S T A B hT
  have he : (fun s => A s ∨ B s) = B :=
    funext fun s => propext ⟨fun hs => hs.elim (hAB s) id, Or.inr⟩
  rw [he] at h
  exact h


/-- Associativity in a common ambient alphabet with fresh intermediate
interfaces. The left morphism avoids the second cut, the right
morphism avoids the first. No wire or relabelling law is assumed. -/
theorem execute_comp_assoc [DecidableEq Symbol]
    (F G K : SeriesAtOne Symbol) (A B : Symbol → Prop)
    (hF : AvoidsSelection F B) (hK : AvoidsSelection K A) :
    execute (execute (F + G) A + K) B =
      execute (F + execute (G + K) B) A := by
  have hsum : K + (F + G) = F + (G + K) := by
    rw [add_comm K (F + G), add_assoc]
  have hsel : (fun s => A s ∨ B s) = (fun s => B s ∨ A s) :=
    funext fun _ => propext or_comm
  calc
    _ = execute (K + execute (F + G) A) B := by
      rw [add_comm (execute (F + G) A) K]
    _ = execute (K + (F + G)) (fun s => A s ∨ B s) :=
      execute_staging_union (F + G) K A B hK
    _ = execute (F + (G + K)) (fun s => B s ∨ A s) := by
      rw [hsum, hsel]
    _ = _ := (execute_staging_union (G + K) F B A hF).symm

end CanonicalStaging

end SeriesAtOne
end Contraction
