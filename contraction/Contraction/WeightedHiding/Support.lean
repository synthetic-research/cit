import Contraction.WeightedHiding.Weights
import TranscendentalSyntax.Composition.Hiding.Enriched
import TranscendentalSyntax.Composition.Hiding.Coherence
import TranscendentalSyntax.Interactions.Occurrences
import Contraction.Translation.Automorphisms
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


/-- Each accepted interaction contributes at least its own groupoid
weight to the coefficient of its unlabelled residual. -/
theorem groupoidWeight_le_weightedValueExecution {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞)
    (A : Symbol → Prop) (R : Clause Symbol) {δ : TranscendentalSyntax.Interaction ι}
    (hδ : X.Accepted A δ) (hr : Clause.Variant (δ.resolvent X.values) R) :
    groupoidWeight w δ ≤ weightedValueExecution X w A R := by
  let κ : {κ : EnrichedExecution X A //
      Clause.Variant (EnrichedExecution.resolvent X A κ) R} :=
    ⟨EnrichedExecution.mk X A δ hδ,
      (EnrichedExecution.resolvent_mk X A δ hδ).symm.trans hr⟩
  have hk : groupoidWeight w (EnrichedExecution.rep X A κ.1) =
      groupoidWeight w δ := groupoidWeight_rep_mk X w A hδ
  rw [← hk]
  unfold weightedValueExecution
  exact ENNReal.le_tsum (f := fun j => groupoidWeight w (EnrichedExecution.rep X A j.1)) κ

/-- A single instance of a clause with no selected literal label
is an accepted interaction, regardless of the other source clauses. -/
theorem accepted_single_of_no_selected_labels {ι : Type u} {Symbol : Type v}
    (X : EnrichedObject ι Symbol) (A : Symbol → Prop) (i : ι)
    (hi : ∀ a : Literal Symbol, Item.literal a ∈ X.labels i → ¬ A a.symbol) :
    X.Accepted A (EnrichedObject.single i) where
  admissible :=
    { nonempty := List.cons_ne_nil _ _
      complementary := fun _ hl => absurd hl List.not_mem_nil
      disjoint := List.nodup_nil
      connected := fun n hn => by
        have : n = 0 := by simpa [EnrichedObject.single] using hn
        rw [this]
        exact Interaction.Reaches.refl 0 }
  solvable := ⟨Term.var, fun _ he => absurd he List.not_mem_nil⟩
  complete := by
    intro o a ha hl
    obtain ⟨j, hj, hitem⟩ := Interaction.item_eq_some.mp
      (Interaction.literal_eq_some.mp ha)
    have hji : j = i := by
      have hm := List.mem_of_getElem? hj
      simpa [EnrichedObject.single] using hm
    subst j
    exact False.elim (hi a (List.mem_of_getElem? hitem) hl.1)

/-- Surviving clauses: a source clause containing no selected literal
retains at least its own weight in the unlabelled residual coefficient.
Other source indices and accepted interactions can only increase it. -/
theorem source_weight_le_weightedValueExecution {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞)
    (A : Symbol → Prop) (i : ι)
    (hi : ∀ a : Literal Symbol, Item.literal a ∈ X.labels i → ¬ A a.symbol) :
    w i ≤ weightedValueExecution X w A (X.values i) := by
  have hδ := accepted_single_of_no_selected_labels X A i hi
  have hr := (EnrichedObject.residual_single_variant X i).symm.values
  rw [EnrichedObject.residual_values] at hr
  have hl := groupoidWeight_le_weightedValueExecution X w A (X.values i) hδ hr
  have haut : InstanceIso.autCard (EnrichedObject.single i) = 1 := by
    apply (InstanceIso.autCard_eq_one_iff).2
    intro e n
    apply Fin.ext
    have h₁ := (e.toEquiv n).isLt
    have h₂ := n.isLt
    simp only [EnrichedObject.single, List.length_cons, List.length_nil] at h₁ h₂
    omega
  rw [groupoidWeight, interactionWeight, haut] at hl
  simpa [EnrichedObject.single] using hl


/-- An accepted interaction cannot consist entirely of one-sided
sources whose selected labels have a common sign, if every such
source has a linkable label. This is the source-class part of the
constant-wire argument; linkability is essential (mere selection
does not imply completeness for enriched execution). -/
theorem accepted_has_centre {ι : Type u} {Symbol : Type v}
    (X : EnrichedObject ι Symbol) (A : Symbol → Prop)
    (centre : ι → Prop) (s : Sign)
    {δ : TranscendentalSyntax.Interaction ι} (hδ : X.Accepted A δ)
    (hforced : ∀ i, ¬ centre i →
      ∃ a : Literal Symbol, Item.literal a ∈ X.labels i ∧ X.Linkable A a)
    (hsign : ∀ i, ¬ centre i → ∀ a : Literal Symbol,
      Item.literal a ∈ X.labels i → A a.symbol → a.sign = s) :
    ∃ i ∈ δ.instances, centre i := by
  classical
  by_contra hn
  have hnot : ∀ i ∈ δ.instances, ¬ centre i := by
    intro i hi hc
    exact hn ⟨i, hi, hc⟩
  have hex : ∃ i, i ∈ δ.instances := by
    cases he : δ.instances with
    | nil => exact False.elim (hδ.admissible.nonempty he)
    | cons i is => exact ⟨i, List.mem_cons_self ..⟩
  obtain ⟨i, hi⟩ := hex
  obtain ⟨a, ha, hlink⟩ := hforced i (hnot i hi)
  obtain ⟨n, hn', he⟩ := List.mem_iff_getElem.mp hi
  obtain ⟨j, hj, he'⟩ := List.mem_iff_getElem.mp ha
  have hocc : δ.literal X.labels ⟨n, j⟩ = some a :=
    Interaction.literal_eq_some.mpr (Interaction.item_eq_some.mpr
      ⟨i, List.getElem?_eq_some_iff.mpr ⟨hn', he⟩,
        List.getElem?_eq_some_iff.mpr ⟨hj, he'⟩⟩)
  obtain ⟨l, hl, _⟩ := Interaction.mem_endpoints.mp
    (hδ.complete _ _ hocc hlink)
  have had := EnrichedObject.admissible_labels hδ.admissible
  obtain ⟨b, c, hb, hc, hA, hbc⟩ := had.complementary l hl
  obtain ⟨i₁, hi₁, hb'⟩ := Interaction.item_eq_some.mp
    (Interaction.literal_eq_some.mp hb)
  obtain ⟨i₂, hi₂, hc'⟩ := Interaction.item_eq_some.mp
    (Interaction.literal_eq_some.mp hc)
  have hcA : A c.symbol := hbc.2.1 ▸ hA
  have hs₁ := hsign i₁ (hnot i₁ (List.mem_of_getElem? hi₁)) b
    (List.mem_of_getElem? hb') hA
  have hs₂ := hsign i₂ (hnot i₂ (List.mem_of_getElem? hi₂)) c
    (List.mem_of_getElem? hc') hcA
  exact hbc.1 (hs₁.trans hs₂.symm)

/-- A positive residual that avoids an unselected output interface
must have a positive centre source avoiding that interface, provided
the other sources are one-sided forced leaves. This combines actual
weighted support reflection with completeness, not an assumption that
every interaction has a centre. -/
theorem weightedValueExecution_centre {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞)
    (A W : Symbol → Prop) (R : Clause Symbol) (centre : ι → Prop)
    (s : Sign)
    (hforced : ∀ i, ¬ centre i →
      ∃ a : Literal Symbol, Item.literal a ∈ X.labels i ∧ X.Linkable A a)
    (hsign : ∀ i, ¬ centre i → ∀ a : Literal Symbol,
      Item.literal a ∈ X.labels i → A a.symbol → a.sign = s)
    (hprivate : ∀ b, W b → ¬ A b)
    (hR : ∀ b : Literal Symbol, Item.literal b ∈ R → ¬ W b.symbol)
    (h : weightedValueExecution X w A R ≠ 0) :
    ∃ i, centre i ∧ w i ≠ 0 ∧
      ∀ a : Literal Symbol, Item.literal a ∈ X.values i → ¬ W a.symbol := by
  obtain ⟨κ, _, _, hsupport⟩ := weightedValueExecution_support X w A R h
  obtain ⟨i, hi, hcentre⟩ := accepted_has_centre X A centre s
    (EnrichedExecution.rep_accepted X A κ) hforced hsign
  refine ⟨i, hcentre, (hsupport i hi).1, ?_⟩
  intro a ha hw
  obtain ⟨b, hb, hba⟩ := (hsupport i hi).2 a ha (hprivate _ hw)
  exact hR b hb (hba.symm ▸ hw)


/-- Full support makes every selected label linkable. In particular,
an isolated selected constant wire cannot be accepted merely because
there is no matching clause in the supplied programme. -/
theorem linkable_of_full_support {ι : Type u} {Symbol : Type v}
    (X : EnrichedObject ι Symbol) (A : Symbol → Prop)
    (hfull : ∀ a : Literal Symbol, X.support a)
    (a : Literal Symbol) (ha : A a.symbol) : X.Linkable A a := by
  refine ⟨ha, { a with sign := a.sign.flip }, Or.inr (hfull _), ?_⟩
  exact ⟨fun he => Sign.flip_ne a.sign he.symm, rfl, Term.var, Term.var, rfl⟩

/-- With full support, enriched completeness is precisely the
requirement that every selected label be linked. For self-labelled
source clauses this is the closure convention of Part III. -/
theorem complete_iff_all_selected_labels {ι : Type u} {Symbol : Type v}
    (X : EnrichedObject ι Symbol) (A : Symbol → Prop)
    (hfull : ∀ a : Literal Symbol, X.support a)
    (δ : TranscendentalSyntax.Interaction ι) :
    X.Complete A δ ↔
      ∀ o a, δ.literal X.labels o = some a →
        A a.symbol → o ∈ δ.endpoints := by
  constructor
  · intro h o a ho ha
    exact h o a ho (linkable_of_full_support X A hfull a ha)
  · intro h o a ho ha
    exact h o a ho ha.1

/-- Source reflection in the full-selection regime. The selected
literal on every noncentre source need not have any partner among
the actual clauses; full closure alone forces the link. -/
theorem weightedValueExecution_centre_full_support {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞)
    (A W : Symbol → Prop) (R : Clause Symbol) (centre : ι → Prop)
    (s : Sign) (hfull : ∀ a : Literal Symbol, X.support a)
    (hselected : ∀ i, ¬ centre i →
      ∃ a : Literal Symbol, Item.literal a ∈ X.labels i ∧ A a.symbol)
    (hsign : ∀ i, ¬ centre i → ∀ a : Literal Symbol,
      Item.literal a ∈ X.labels i → A a.symbol → a.sign = s)
    (hprivate : ∀ b, W b → ¬ A b)
    (hR : ∀ b : Literal Symbol, Item.literal b ∈ R → ¬ W b.symbol)
    (h : weightedValueExecution X w A R ≠ 0) :
    ∃ i, centre i ∧ w i ≠ 0 ∧
      ∀ a : Literal Symbol, Item.literal a ∈ X.values i → ¬ W a.symbol := by
  apply weightedValueExecution_centre X w A W R centre s _ hsign hprivate hR h
  intro i hi
  obtain ⟨a, ha, hA⟩ := hselected i hi
  exact ⟨a, ha, linkable_of_full_support X A hfull a hA⟩

end Contraction
