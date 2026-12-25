import TranscendentalSyntaxMathlib.Lists.Execution.Symmetric.Selection
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Selection

/-!
# The groups as weights, for the residual programme of one execution

Paper I (Structure) at main 0e8f3800, Theorem 6.9(1) (STR-109), *the groups as weights*,
`μ(Z_B) = μ(Z'_B)`, for `Z = Y + W`: `Y` is the skeletal presentation of `X_A` with its groups
`Aut(δ_κ)`, the one programme with groups that the library has, and `W` is a programme whose
clauses carry no groups and that is free of `A`, for all `A` and `B`. Then `Z'` is `Y' + W`: the
groups made trivial and the weights `w(δ_κ)` divided by `|Aut(δ_κ)|` (`hiddenWeight`), while `W`
keeps its weights, as its groups are trivial. The module also counts the classes inside a
symmetric class, the first identity of Theorem 6.9(3), without `A ⊆ B`.

* **The series of `(Y + W)_B`** (`symmetricGradedWeightedExecution`, Definition 6.2(3)): at a
  degree `n` and a labelled clause `R`, the sum, over the classes of `Int_B(Y + W)` (the symmetric
  classes, `SymmetricClass`) of degree `n` whose residual is a variant of `R`, of
  `w(Γ) / |Aut_{Y + W}(Γ)|`, where `Aut_{Y + W}(Γ)` is the group of symmetric automorphisms of a
  representative `Γ`, and a residual instance of a class `κ` has the weight `w(δ_κ)` and the
  degree `n(δ_κ)` of `X_A` (`classWeight`, `classDegree`).
* **It is the series of `(X + W)_{A ∪ B}`** (`symmetricGradedWeightedExecution_eq`): the symmetric
  classes correspond to the classes of `X + W` on `A ∪ B` (`SymmetricClass.expansionEquivOr`),
  keeping residuals up to variants; expansion keeps weights and degrees
  (`interactionWeight_expand`, `interactionDegree_expand`) and maps `Aut_{Y + W}(Γ)` onto
  `Aut(Expand(Γ))` (`card_symmetricIso_self`).
* **The groups as weights** (`symmetricGradedWeightedExecution_eq_hidden`): so it is the series of
  `(Y' + W)_B`, by contextual staging in weight (`gradedWeightedExecution_union_hide_or`), at
  every degree and labelled clause; and summed over the degrees
  (`tsum_symmetricGradedWeightedExecution_eq_hidden`).
* **The first identity of Paper I's Theorem 6.9(3) without `A ⊆ B`** (Paper I (Structure) at
  main 0e8f3800, STR-109; `finsum_inv_autCard_symmetricClass_or`): the classes on `B` contained in
  a symmetric class on `B`, each counted as `1/|Aut|`, add up to `∏_v |Aut(δ_{κ(v)})| / |Aut_sym|`.
  The classes on `B` are those on `A ∪ B`, with isomorphic representatives
  (`TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Selection`), and the symmetric classes
  they lie in correspond, so this is `finsum_inv_autCard_symmetricClass` on `A ∪ B`.

Core declarations used: `ProgrammeExecution.isomorphic_rep`, `ProgrammeExecution.exists_mk`.
Package declarations used: `SymmetricClass`, `SymmetricClass.residual`,
`SymmetricClass.expansionEquivOr`,
`SymmetricClass.expansionEquivOr_mk`, `SymmetricClass.residual_expansionEquivOr`,
`accepted_expand_or`, `accepted_union_hide_or_iff`, `card_symmetricIso_self`,
`InstanceIso.ofIso`, `interactionWeight_expand`, `interactionDegree_expand`, `groupoidWeight_eq`,
`interactionDegree_eq`, `gradedWeightedExecution`, `gradedWeightedExecution_union_hide_or`,
`tsum_gradedWeightedExecution`; for the count, `toSymmetricClass`, `toSymmetricClass_mk`,
`SymmetricClass.mk_eq_mk`, `finsum_inv_autCard_symmetricClass`, `pieceAutProduct`,
`InstanceIso.autCard`, `orClassEquiv`, `classEquivOfAccepted_mk`, `accepted_union_hide_iff_or` and
`isomorphic_rep_classEquivOfAccepted`.

The paper states the groups as weights for every programme with a skeletal presentation, and
proves it by the orbit–stabiliser theorem (Lemma `lem:orbit-stabiliser`); here it is proved for
`Y + W` through expansion, which needs `W` free of `A`.
-/

namespace Contraction

open TranscendentalSyntax Staging
open scoped ENNReal

universe u v

section Counts

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : Programme ι Symbol}
  {A : Symbol → Prop} {W : Programme κ Symbol} {B : Symbol → Prop}
  {δ₁ : TranscendentalSyntax.Interaction (κ ⊕ ProgrammeExecution X A)}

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

end Counts

section Weights

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : Programme ι Symbol}
  {A : Symbol → Prop} {W : Programme κ Symbol} {B : Symbol → Prop}

variable (X A W B) in
/-- **The series of `(Y + W)_B`, with the groups of `Y` kept** (Paper I, Definition 6.2(3)): its
coefficient at `z^n R`, the sum of `w(Γ) / |Aut_{Y + W}(Γ)|` over the symmetric classes of degree
`n` whose residual is a variant of `R`, with the weight `w(δ_κ)` and the degree `n(δ_κ)` at a
residual instance of the class `κ`. -/
noncomputable def symmetricGradedWeightedExecution (wX : ι → ℝ≥0∞) (wW : κ → ℝ≥0∞)
    (nX : ι → ℕ) (nW : κ → ℕ) (n : ℕ) (R : LabelledClause Symbol) : ℝ≥0∞ :=
  ∑' s : {s : SymmetricClass X A W B // LabelledClause.Variant (SymmetricClass.residual s) R ∧
      interactionDegree (Sum.elim nW (classDegree X A nX)) (Quotient.out s).1 = n},
    interactionWeight (Sum.elim wW (classWeight X A wX)) (Quotient.out s.1).1 /
      (Nat.card (SymmetricIso X.values (ProgrammeExecution.rep X A) (Quotient.out s.1).1
        (Quotient.out s.1).1) : ℝ≥0∞)

/-- The class of the expansion of a representative of a symmetric class is its image. -/
theorem expansionEquivOr_eq_mk (hW : W.Avoids A) (s : SymmetricClass X A W B) :
    SymmetricClass.expansionEquivOr hW s =
      ProgrammeExecution.mk (W.union X) (fun s => A s ∨ B s)
        (expand X.values (ProgrammeExecution.rep X A) (Quotient.out s).1)
        (accepted_expand_or hW (Quotient.out s).2) := by
  conv_lhs => rw [← Quotient.out_eq s]
  exact SymmetricClass.expansionEquivOr_mk hW (Quotient.out s).2

/-- **The series of `(Y + W)_B` is the series of `(X + W)_{A ∪ B}`**, at every degree and
labelled clause, when `W` is free of `A`. -/
theorem symmetricGradedWeightedExecution_eq (hW : W.Avoids A) (wX : ι → ℝ≥0∞) (wW : κ → ℝ≥0∞)
    (nX : ι → ℕ) (nW : κ → ℕ) (n : ℕ) (R : LabelledClause Symbol) :
    symmetricGradedWeightedExecution X A W B wX wW nX nW n R =
      gradedWeightedExecution (W.union X) (Sum.elim wW wX) (Sum.elim nW nX)
        (fun s => A s ∨ B s) n R := by
  have hiso : ∀ s : SymmetricClass X A W B,
      TranscendentalSyntax.Interaction.Isomorphic
        (expand X.values (ProgrammeExecution.rep X A) (Quotient.out s).1)
        (ProgrammeExecution.rep (W.union X) (fun s => A s ∨ B s)
          (SymmetricClass.expansionEquivOr hW s)) := by
    intro s
    rw [expansionEquivOr_eq_mk]
    exact ProgrammeExecution.isomorphic_rep _ _ _ _
  have hdeg : ∀ s : SymmetricClass X A W B,
      classDegree (W.union X) (fun s => A s ∨ B s) (Sum.elim nW nX)
          (SymmetricClass.expansionEquivOr hW s) =
        interactionDegree (Sum.elim nW (classDegree X A nX)) (Quotient.out s).1 := by
    intro s
    obtain ⟨e⟩ := hiso s
    rw [classDegree, interactionDegree_eq (InstanceIso.ofIso e)]
    exact interactionDegree_expand _ nW nX _
  have hc : ∀ s : SymmetricClass X A W B,
      (LabelledClause.Variant (SymmetricClass.residual s) R ∧
          interactionDegree (Sum.elim nW (classDegree X A nX)) (Quotient.out s).1 = n) ↔
        (LabelledClause.Variant (ProgrammeExecution.residual (W.union X) (fun s => A s ∨ B s)
            (SymmetricClass.expansionEquivOr hW s)) R ∧
          classDegree (W.union X) (fun s => A s ∨ B s) (Sum.elim nW nX)
            (SymmetricClass.expansionEquivOr hW s) = n) := by
    intro s
    rw [hdeg]
    exact and_congr_left' ⟨(SymmetricClass.residual_expansionEquivOr hW s).trans,
      (SymmetricClass.residual_expansionEquivOr hW s).symm.trans⟩
  unfold symmetricGradedWeightedExecution gradedWeightedExecution
  rw [← (Equiv.subtypeEquiv (SymmetricClass.expansionEquivOr hW) hc).tsum_eq]
  refine tsum_congr fun s => ?_
  obtain ⟨e⟩ := hiso s.1
  show _ = groupoidWeight (Sum.elim wW wX)
    (ProgrammeExecution.rep (W.union X) (fun s => A s ∨ B s)
      (SymmetricClass.expansionEquivOr hW s.1))
  rw [groupoidWeight_eq (InstanceIso.ofIso e), groupoidWeight,
    interactionWeight_expand (ProgrammeExecution.rep X A) wW wX,
    card_symmetricIso_self (fun _ => Or.inl)
      ((accepted_union_hide_or_iff hW).2 (Quotient.out s.1).2)]
  rfl

/-- **The groups as weights** (Paper I, Theorem 6.9(1), for `Z = Y + W`): when `W` is free of
`A`, the series of `(Y + W)_B`, with the groups `Aut(δ_κ)` of `Y`, and of `(Y' + W)_B`, with the
groups made trivial and the weights `w(δ_κ) / |Aut(δ_κ)|`, have the same coefficient at every
degree and labelled clause. -/
theorem symmetricGradedWeightedExecution_eq_hidden (hW : W.Avoids A) (wX : ι → ℝ≥0∞)
    (wW : κ → ℝ≥0∞) (nX : ι → ℕ) (nW : κ → ℕ) (n : ℕ) (R : LabelledClause Symbol) :
    symmetricGradedWeightedExecution X A W B wX wW nX nW n R =
      gradedWeightedExecution (W.union (X.hide A)) (Sum.elim wW (hiddenWeight X wX A))
        (Sum.elim nW (classDegree X A nX)) B n R :=
  (symmetricGradedWeightedExecution_eq hW wX wW nX nW n R).trans
    (gradedWeightedExecution_union_hide_or hW wX wW nX nW n R).symm

/-- **The groups as weights, summed over the degrees.** -/
theorem tsum_symmetricGradedWeightedExecution_eq_hidden (hW : W.Avoids A) (wX : ι → ℝ≥0∞)
    (wW : κ → ℝ≥0∞) (nX : ι → ℕ) (nW : κ → ℕ) (R : LabelledClause Symbol) :
    ∑' n, symmetricGradedWeightedExecution X A W B wX wW nX nW n R =
      weightedExecution (W.union (X.hide A)) (Sum.elim wW (hiddenWeight X wX A)) B R := by
  rw [← tsum_gradedWeightedExecution _ _ (Sum.elim nW (classDegree X A nX))]
  exact tsum_congr fun n => symmetricGradedWeightedExecution_eq_hidden hW wX wW nX nW n R

end Weights

end Contraction
