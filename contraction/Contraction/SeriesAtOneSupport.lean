import Contraction.SeriesAtOneStaging

/-!
# Support of native execution at one

A nonzero residual coefficient is witnessed by an actual accepted
class with nonzero groupoid weight. Every residual literal comes
from a positive-weight source with unchanged symbol and sign, and
no selected symbol survives native full closure.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- Substitution and permutation preserve the signed symbol of
each literal. This is independent of the term in its argument. -/
theorem instanceOf_signed_symbol {L K : Clause Symbol}
    (h : Clause.InstanceOf L K) {a : Literal Symbol}
    (ha : Item.literal a ∈ L) :
    ∃ b : Literal Symbol, Item.literal b ∈ K ∧
      b.symbol = a.symbol ∧ b.sign = a.sign := by
  obtain ⟨ρ, hp⟩ := h
  exact ⟨a.subst ρ, hp.mem_iff.mp (List.mem_map.mpr
    ⟨Item.literal a, ha, rfl⟩), rfl, rfl⟩

/-- Trace a residual literal to its source index. Full closure
forces that source literal to be unselected. -/
theorem closed_residual_literal_origin {P : ι → Clause Symbol}
    {A : Symbol → Prop} {δ : TranscendentalSyntax.Interaction ι}
    (h : δ.Accepted P A .closed) (μ : Nat → Term Symbol)
    {a : Literal Symbol} (ha : Item.literal a ∈ δ.resolventWith P μ) :
    ∃ i ∈ δ.instances, ∃ b : Literal Symbol, Item.literal b ∈ P i ∧
      b.symbol = a.symbol ∧ b.sign = a.sign ∧ ¬ A b.symbol := by
  obtain ⟨o, ho, y, hy, he⟩ := Interaction.mem_resolventWith.1 ha
  cases y with
  | term t => simp [Item.rename, Item.subst] at he
  | literal b =>
    have hab : a = (b.subst fun x => Term.var (slot o.inst x)).subst μ :=
      Item.literal.inj he
    have hl : δ.literal P o = some b := Interaction.literal_eq_some.2 hy
    obtain ⟨i, hi, hb⟩ := Interaction.item_eq_some.1 hy
    refine ⟨i, List.mem_of_getElem? hi, b, List.mem_of_getElem? hb, ?_, ?_, ?_⟩
    · rw [hab]
      rfl
    · rw [hab]
      rfl
    · intro hA
      exact (Interaction.mem_unlinked.1 ho).2 (h.complete o b hl hA)

/-- Every nonzero coefficient has a class of nonzero weight, whose
residual has the required exact configuration. -/
theorem executeIndexed_ne_zero_witness [DecidableEq Symbol]
    (P : ι → Clause Symbol) (w : ι → ℝ≥0∞) (A : Symbol → Prop)
    (C : Configuration Symbol) (h : executeIndexed P w A C ≠ 0) :
    ∃ c : Execution P A .closed,
      Configuration.mk (Execution.resolvent P A .closed c) = C ∧
      groupoidWeight w (Execution.rep P A .closed c) ≠ 0 := by
  classical
  by_contra hn
  apply h
  unfold executeIndexed
  apply ENNReal.tsum_eq_zero.2
  intro c
  by_contra hz
  exact hn ⟨c.1, c.2, hz⟩

/-- At the level of coefficients, every residual literal traces to
a positive-weight source, preserving sign and symbol. -/
theorem executeIndexed_literal_origin [DecidableEq Symbol]
    (P : ι → Clause Symbol) (w : ι → ℝ≥0∞) (A : Symbol → Prop)
    (C : Configuration Symbol) (h : executeIndexed P w A C ≠ 0)
    {a : Literal Symbol} (ha : Item.literal a ∈ representative C) :
    ∃ i, w i ≠ 0 ∧ ∃ b : Literal Symbol, Item.literal b ∈ P i ∧
      b.symbol = a.symbol ∧ b.sign = a.sign ∧ ¬ A b.symbol := by
  obtain ⟨c, hc, hw⟩ := executeIndexed_ne_zero_witness P w A C h
  have hv : Clause.Variant (representative C) (Execution.resolvent P A .closed c) :=
    configuration_eq_iff_clauseVariant.1 ((mk_representative C).trans hc.symm)
  obtain ⟨b, hb, hbs, hbg⟩ := instanceOf_signed_symbol hv.1 ha
  let δ := Execution.rep P A .closed c
  have hδ := Execution.rep_accepted P A .closed c
  change Item.literal b ∈ δ.resolventWith P ((δ.unifier P).getD Term.var) at hb
  obtain ⟨i, hi, d, hd, hds, hdg, hA⟩ :=
    closed_residual_literal_origin hδ _ hb
  exact ⟨i, source_weight_ne_zero_of_groupoidWeight_ne_zero hw hi,
    d, hd, hds.trans hbs, hdg.trans hbg, hA⟩

/-- No selected symbol occurs in the nonzero support of execution. -/
theorem execute_avoidsSelection [DecidableEq Symbol]
    (S : SeriesAtOne Symbol) (A : Symbol → Prop) :
    AvoidsSelection (execute S A) A := by
  intro C h a ha
  obtain ⟨_, _, b, _, hb, _, hA⟩ :=
    executeIndexed_literal_origin representative S A C h ha
  exact fun hs => hA (hb.symm ▸ hs)

/-- Support bounds use signed symbols rather than arguments, which
can change during unification. -/
def SignedSupport (S : SeriesAtOne Symbol) (D : Symbol → Sign → Prop) : Prop :=
  ∀ C, S C ≠ 0 → ∀ a : Literal Symbol,
    Item.literal a ∈ representative C → D a.symbol a.sign

/-- Execution cannot introduce a signed symbol absent from the
nonzero source support, and it removes every selected symbol. -/
theorem execute_signedSupport [DecidableEq Symbol]
    (S : SeriesAtOne Symbol) (A : Symbol → Prop) (D : Symbol → Sign → Prop)
    (hS : SignedSupport S D) :
    SignedSupport (execute S A) (fun s p => D s p ∧ ¬ A s) := by
  intro C h a ha
  obtain ⟨i, hi, b, hb, hs, hp, hA⟩ :=
    executeIndexed_literal_origin representative S A C h ha
  have hD := hS i hi b hb
  rw [hs, hp] at hD
  exact ⟨hD, fun h => hA (hs.symm ▸ h)⟩

/-- Union of support bounds for programme addition. -/
theorem signedSupport_add (S T : SeriesAtOne Symbol)
    (D E : Symbol → Sign → Prop)
    (hS : SignedSupport S D) (hT : SignedSupport T E) :
    SignedSupport (S + T) (fun s p => D s p ∨ E s p) := by
  intro C h a ha
  by_cases hs : S C = 0
  · have ht : T C ≠ 0 := by
      intro ht
      apply h
      change S C + T C = 0
      rw [hs, ht, add_zero]
    exact Or.inr (hT C ht a ha)
  · exact Or.inl (hS C hs a ha)

end SeriesAtOne
end Contraction
