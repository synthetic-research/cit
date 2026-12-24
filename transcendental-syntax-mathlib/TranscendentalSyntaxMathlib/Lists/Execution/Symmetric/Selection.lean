import TranscendentalSyntaxMathlib.Lists.Execution.Symmetric.Adequacy
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Selection
import TranscendentalSyntax.Staging.Labelled.Coherence

/-!
# Symmetric hiding adequacy without `A ⊆ B`

The first paper at 0a8a6b16 states Theorem 6.33 (symmetric hiding adequacy) for `A ⊆ B` and `W`
free of `A`. This module drops `A ⊆ B` and keeps `W` free of `A`, with the groupoid `U` of the
accepted interactions over `X + W` taken on `A ∪ B`: it is Theorem 6.33 with `A ∪ B` in place of
`B`. As in `TranscendentalSyntaxMathlib.Lists.Execution.Symmetric.Adequacy`, the paper's `X ∖ A + W` is
`W.union (X.hide A)` and its `X + W` is `W.union X`.

* **Changing the selection** (`accepted_union_hide_or_iff`). When `W` is free of `A`, the
  interactions over `X ∖ A + W` accepted on `A ∪ B` are those accepted on `B`: no label of
  `X ∖ A + W` is required on `A` (the core's `Programme.labelsNotRequired_hide` and
  `Programme.LabelsNotRequired.union`), and over such a programme the core's
  `Programme.accepted_or_iff` changes the selection. The expansion `E(π, g)` is the same over
  `B` and over `A ∪ B` (`acceptedExpansion_or`), and the expansions of the accepted interactions
  on `B` are accepted over `X + W` on `A ∪ B` (`accepted_expand_or`).
* **The bijection on isomorphisms** (`SymmetricIso.acceptedExpansion_bijective_of_avoids`). For
  all accepted `δ'` and `δ''` over `X ∖ A + W` on `B`, `E` is a bijection from the symmetric
  isomorphisms `δ' → δ''` onto the isomorphisms `exp(δ') → exp(δ'')`, and symmetrically
  isomorphic interactions have variant residuals (`SymmetricIso.residual_variant_of_avoids`).
* **Part 1, classes** (`SymmetricClass.expansionEquivOr`). Expansion induces a bijection from
  the symmetric classes over `X ∖ A + W` on `B` onto the classes of `X + W` on `A ∪ B`, which
  keeps residuals up to variants (`SymmetricClass.residual_expansionEquivOr`). So, for every
  clause `η`, the symmetric classes whose resolvent is a variant of `η` are in bijection with
  the classes of `X + W` on `A ∪ B` whose resolvent is a variant of `η`
  (`SymmetricClass.withResolventEquivOr`).
* **The first identity of Paper I's Theorem 6.9(3) without `A ⊆ B`** (Paper I (Structure) at
  main 0e8f3800, STR-109; `finsum_inv_autCard_symmetricClass_or`): the classes on `B` contained in
  a symmetric class on `B`, each counted as `1/|Aut|`, add up to `∏_v |Aut(δ_{κ(v)})| / |Aut_sym|`.
  The classes on `B` are those on `A ∪ B`, with isomorphic representatives
  (`TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Selection`), and the symmetric classes
  they lie in correspond, so this is `finsum_inv_autCard_symmetricClass` on `A ∪ B`.

With `A ⊆ B`, the selections `A ∪ B` and `B` have the same symbols, and these are the
statements of `TranscendentalSyntaxMathlib.Lists.Execution.Symmetric.Adequacy`.

Core declarations used: `Programme.accepted_or_iff`, `Programme.labelsNotRequired_hide`,
`Programme.LabelsNotRequired.union`, `Programme.accepted_expand`,
`ProgrammeExecution.residual_values`. Package declarations used (from
`TranscendentalSyntaxMathlib.Lists.Execution.Symmetric.Adequacy`): `SymmetricIso.acceptedExpansion`,
`SymmetricIso.acceptedExpansion_bijective`, `SymmetricIso.residual_variant`, `SymmetricClass`,
`symmetricSetoid`, `SymmetricClass.mk`, `SymmetricClass.exists_mk`,
`SymmetricClass.expansionEquiv`, `SymmetricClass.residual`, `SymmetricClass.resolvent`,
`SymmetricClass.residual_expansionClass`.
-/

namespace Contraction

open TranscendentalSyntax Staging

universe u v

section Selection

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : Programme ι Symbol}
  {A : Symbol → Prop} {W : Programme κ Symbol} {B : Symbol → Prop}
  {δ₁ δ₂ : TranscendentalSyntax.Interaction (κ ⊕ ProgrammeExecution X A)}

/-- **Changing the selection over `X ∖ A + W`.** When `W` is free of `A`, an interaction over
`X ∖ A + W` is accepted on `A ∪ B` exactly when it is accepted on `B`, as no label of
`X ∖ A + W` is required on `A`. -/
theorem accepted_union_hide_or_iff (hW : W.Avoids A)
    {δ : TranscendentalSyntax.Interaction (κ ⊕ ProgrammeExecution X A)} :
    (W.union (X.hide A)).Accepted (fun s => A s ∨ B s) δ ↔ (W.union (X.hide A)).Accepted B δ :=
  Programme.accepted_or_iff ((Programme.labelsNotRequired_hide X A).union hW)

/-- The expansions of the accepted interactions over `X ∖ A + W` on `B` are accepted over
`X + W` on `A ∪ B`, when `W` is free of `A`. -/
theorem accepted_expand_or (hW : W.Avoids A) (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    (W.union X).Accepted (fun s => A s ∨ B s) (expand X.values (ProgrammeExecution.rep X A) δ₁) :=
  Programme.accepted_expand (fun _ => Or.inl) ((accepted_union_hide_or_iff hW).2 h₁)

namespace SymmetricIso

/-- The expansion `E(π, g)` is the same over `B` and over `A ∪ B`. -/
theorem acceptedExpansion_or (hW : W.Avoids A) (h₁ : (W.union (X.hide A)).Accepted B δ₁)
    (h₂ : (W.union (X.hide A)).Accepted B δ₂)
    (f : SymmetricIso X.values (ProgrammeExecution.rep X A) δ₁ δ₂) :
    f.acceptedExpansion ((accepted_union_hide_or_iff hW).2 h₁)
      ((accepted_union_hide_or_iff hW).2 h₂) = f.acceptedExpansion h₁ h₂ :=
  rfl

/-- **`E` is a bijection without `A ⊆ B`** (Theorem 6.33 with `A ∪ B` in place of `B`): when `W`
is free of `A`, for accepted `δ₁` and `δ₂` over `X ∖ A + W` on `B`, `E` is a bijection from the
symmetric isomorphisms `δ₁ → δ₂` onto the isomorphisms `exp(δ₁) → exp(δ₂)`. -/
theorem acceptedExpansion_bijective_of_avoids (hW : W.Avoids A)
    (h₁ : (W.union (X.hide A)).Accepted B δ₁) (h₂ : (W.union (X.hide A)).Accepted B δ₂) :
    Function.Bijective (fun f : SymmetricIso X.values (ProgrammeExecution.rep X A) δ₁ δ₂ =>
      f.acceptedExpansion h₁ h₂) :=
  acceptedExpansion_bijective (fun _ => Or.inl) ((accepted_union_hide_or_iff hW).2 h₁)
    ((accepted_union_hide_or_iff hW).2 h₂)

/-- Symmetrically isomorphic accepted interactions over `X ∖ A + W` on `B` have variant
residuals, when `W` is free of `A`. -/
theorem residual_variant_of_avoids (hW : W.Avoids A) (h₁ : (W.union (X.hide A)).Accepted B δ₁)
    (h₂ : (W.union (X.hide A)).Accepted B δ₂)
    (f : SymmetricIso X.values (ProgrammeExecution.rep X A) δ₁ δ₂) :
    LabelledClause.Variant ((W.union (X.hide A)).residual δ₁)
      ((W.union (X.hide A)).residual δ₂) :=
  residual_variant (fun _ => Or.inl) ((accepted_union_hide_or_iff hW).2 h₁)
    ((accepted_union_hide_or_iff hW).2 h₂) f

end SymmetricIso

namespace SymmetricClass

/-- The symmetric classes on `B` are those on `A ∪ B`, when `W` is free of `A`. -/
noncomputable def orEquiv (hW : W.Avoids A) :
    SymmetricClass X A W B ≃ SymmetricClass X A W (fun s => A s ∨ B s) :=
  Quotient.congr (Equiv.subtypeEquivRight fun _ => (accepted_union_hide_or_iff hW).symm)
    fun _ _ => Iff.rfl

theorem orEquiv_mk (hW : W.Avoids A) (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    orEquiv hW (mk δ₁ h₁) = mk δ₁ ((accepted_union_hide_or_iff hW).2 h₁) :=
  rfl

/-- **Classes without `A ⊆ B`** (Theorem 6.33(1) with `A ∪ B` in place of `B`): when `W` is free
of `A`, expansion induces a bijection from the symmetric classes over `X ∖ A + W` on `B` onto
the classes of `X + W` on `A ∪ B`. -/
noncomputable def expansionEquivOr (hW : W.Avoids A) :
    SymmetricClass X A W B ≃ ProgrammeExecution (W.union X) (fun s => A s ∨ B s) :=
  (orEquiv hW).trans (expansionEquiv (fun _ => Or.inl) hW)

theorem expansionEquivOr_mk (hW : W.Avoids A) (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    expansionEquivOr hW (mk δ₁ h₁) =
      ProgrammeExecution.mk (W.union X) (fun s => A s ∨ B s)
        (expand X.values (ProgrammeExecution.rep X A) δ₁) (accepted_expand_or hW h₁) :=
  rfl

/-- The residual of a symmetric class on `B` is that of each of its interactions, up to
variants, when `W` is free of `A`. -/
theorem residual_mk_of_avoids (hW : W.Avoids A) (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    LabelledClause.Variant ((W.union (X.hide A)).residual δ₁) (residual (mk δ₁ h₁)) := by
  obtain ⟨f⟩ := Quotient.mk_out (s := symmetricSetoid X A W B) (⟨δ₁, h₁⟩ :
    {δ : TranscendentalSyntax.Interaction (κ ⊕ ProgrammeExecution X A) //
      (W.union (X.hide A)).Accepted B δ})
  exact (SymmetricIso.residual_variant_of_avoids hW (Quotient.out (mk δ₁ h₁)).2 h₁ f).symm

/-- **The bijection keeps residuals up to variants**, without `A ⊆ B`. -/
theorem residual_expansionEquivOr (hW : W.Avoids A) (s : SymmetricClass X A W B) :
    LabelledClause.Variant
      (ProgrammeExecution.residual (W.union X) (fun s => A s ∨ B s) (expansionEquivOr hW s))
      (residual s) := by
  obtain ⟨δ, h, rfl⟩ := exists_mk s
  exact (residual_expansionClass (fun _ => Or.inl) (orEquiv hW (mk δ h))).trans
    ((residual_mk_of_avoids hW ((accepted_union_hide_or_iff hW).2 h)).symm.trans
      (residual_mk_of_avoids hW h))

/-- **Counts without `A ⊆ B`**: when `W` is free of `A`, for every clause `η`, the symmetric
classes over `X ∖ A + W` on `B` whose resolvent is a variant of `η` are in bijection with the
classes of `X + W` on `A ∪ B` whose resolvent is a variant of `η`. -/
noncomputable def withResolventEquivOr (hW : W.Avoids A) (η : Clause Symbol) :
    {s : SymmetricClass X A W B // Clause.Variant (resolvent s) η} ≃
      ProgrammeExecution.WithResolvent (W.union X) (fun s => A s ∨ B s) η :=
  (expansionEquivOr hW).subtypeEquiv fun s => by
    have h := (residual_expansionEquivOr hW s).values
    rw [ProgrammeExecution.residual_values] at h
    exact ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩

end SymmetricClass

open scoped NNRat in
/-- **The first identity of Theorem 6.9(3) without `A ⊆ B`** (Paper I (Structure) at main
0e8f3800, STR-109): when `W` is free of `A`, for an accepted `δ'` over `X ∖ A + W` on `B`,
`∑_{[δ''] ⊆ [δ']_sym} 1/|Aut(δ'')| = ∏_v |Aut(δ_{κ(v)})| / |Aut_sym(δ')|`, the sum over the classes
on `B` contained in the symmetric class of `δ'` and the product over its instances. -/
theorem finsum_inv_autCard_symmetricClass_or (hW : W.Avoids A)
    (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    ∑ᶠ c : {c : ProgrammeExecution (W.union (X.hide A)) B //
        toSymmetricClass c = SymmetricClass.mk δ₁ h₁},
      ((InstanceIso.autCard (ProgrammeExecution.rep (W.union (X.hide A)) B c.1) : ℚ≥0))⁻¹ =
        (pieceAutProduct (ProgrammeExecution.rep X A) δ₁ : ℚ≥0) /
          Nat.card (SymmetricIso X.values (ProgrammeExecution.rep X A) δ₁ δ₁) := by
  have h₁' := (accepted_union_hide_or_iff hW).2 h₁
  have hiff : ∀ c : ProgrammeExecution (W.union (X.hide A)) B,
      toSymmetricClass c = SymmetricClass.mk δ₁ h₁ ↔
        toSymmetricClass (orClassEquiv hW c) = SymmetricClass.mk δ₁ h₁' := by
    intro c
    obtain ⟨δ, hδ, rfl⟩ := ProgrammeExecution.exists_mk _ B c
    rw [orClassEquiv, classEquivOfAccepted_mk, toSymmetricClass_mk, toSymmetricClass_mk,
      SymmetricClass.mk_eq_mk, SymmetricClass.mk_eq_mk]
  rw [← finsum_inv_autCard_symmetricClass (fun _ => Or.inl) h₁',
    ← finsum_comp_equiv (Equiv.subtypeEquiv (orClassEquiv hW) hiff)]
  refine finsum_congr fun c => ?_
  obtain ⟨e⟩ := isomorphic_rep_classEquivOfAccepted (accepted_union_hide_iff_or hW) c.1
  exact congrArg (fun n : ℕ => ((n : ℚ≥0))⁻¹) (InstanceIso.ofIso e).autCard_eq.symm

end Selection

end Contraction
