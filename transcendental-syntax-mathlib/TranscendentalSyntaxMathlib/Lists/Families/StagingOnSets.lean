import TranscendentalSyntaxMathlib.Lists.Families.StagedFamily

/-!
# Staging on sets

The contraction paper at a38b294d, Section 7, Corollary 7.4 (staging on sets), with `k = ℝ` and
positive weights.

* **Residuals.** The residuals of a family `P` on `A` in degree `d` (`Family.residualsOfDegree`)
  are the residuals of its connected, solvable, closed interactions on `A` of degree `d`;
  forgetting the degree, they are `Family.residuals` (`Family.residuals_eq_iUnion`). Residuals
  are configurations: lists up to variants.
* **The first sentence of Corollary 7.4.** In degree `d`, the coefficient of a configuration `C`
  in `Ex_A(P)` sums `w(Γ)/|Aut Γ|` over the classes of degree `d` with residual `C`
  (`Family.coeff_coeff_weightedExecution`, over any field of characteristic `0`). With positive
  real weights every term is positive, so the configurations with a nonzero coefficient are the
  residuals, degree by degree (`Family.coeff_coeff_weightedExecution_ne_zero_iff`) and
  forgetting the degree (`Family.exists_coeff_coeff_weightedExecution_ne_zero_iff`).
* **The step of the proof on weights.** The residuals of a family do not depend on its weights
  (`Family.residualsOfDegree_withWeights` and `Family.residuals_withWeights`, where
  `Family.withWeights` keeps the clauses and degrees and changes the weights), so neither do the
  configurations with a nonzero coefficient in `Ex_A(P)`, as long as the weights are positive
  (`Family.coeff_coeff_weightedExecution_withWeights_ne_zero_iff`).
* **Corollary 7.4(1).** Executing `⟨P⟩_A` on `B` gives the residuals of `P` on `A ∪ B`
  (`Family.residualsOfDegree_staged`, `Family.residuals_staged`).
* **Corollary 7.4(2).** Executing `⟨P⟩_A + Q` on `B` gives the residuals of `P + Q` on `A ∪ B`,
  when no literal of `Q` has its symbol in `A` (`Family.residualsOfDegree_staged_sum`,
  `Family.residuals_staged_sum`).
* **The first paper's staged programme**, `⟨P⟩_A` with weight `1` on each class, has the same
  residuals as `⟨P⟩_A`, so (1) and (2) hold for it too (`Family.residuals_withWeights_staged`,
  `Family.residuals_withWeights_staged_sum`, for any weights on the classes).

(1) and (2) follow from Theorem 7.2 and the first sentence, as in the paper, and hold for every
decidable equality on the indices of the staged family.
-/

namespace Contraction

open TranscendentalSyntax Configuration PowerSeries

universe u v w

namespace Family

variable {k : Type*} {Symbol : Type u} {I : Type v} {J : Type w}

/-! ## Residuals -/

section Residuals

variable [DecidableEq I] (P : Family k Symbol I) (A : Set Symbol)

/-- The *residuals of `P` on `A` in degree `d`*: the residuals of the connected, solvable,
closed interactions of `P` on `A` of degree `d`. -/
def residualsOfDegree (d : ℕ) : Set (Configuration Symbol) :=
  {C | ∃ Γ : Interaction P A, Γ.Connected ∧ Γ.Solvable ∧ Γ.Closed ∧ Γ.degree = d ∧ Γ.residual = C}

/-- The *residuals of `P` on `A`*: the residuals of its connected, solvable, closed interactions
on `A`, of any degree. -/
def residuals : Set (Configuration Symbol) :=
  {C | ∃ Γ : Interaction P A, Γ.Connected ∧ Γ.Solvable ∧ Γ.Closed ∧ Γ.residual = C}

theorem residuals_eq_iUnion : P.residuals A = ⋃ d, P.residualsOfDegree A d := by
  ext C
  simp only [residuals, residualsOfDegree, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Γ, h₁, h₂, h₃, h₄⟩
    exact ⟨Γ.degree, Γ, h₁, h₂, h₃, rfl, h₄⟩
  · rintro ⟨d, Γ, h₁, h₂, h₃, -, h₄⟩
    exact ⟨Γ, h₁, h₂, h₃, h₄⟩

variable {P A} in
/-- The residuals in degree `d` are the residuals of the representatives of the classes of
connected, solvable, closed interactions of degree `d`. -/
theorem mem_residualsOfDegree_iff {d : ℕ} {C : Configuration Symbol} :
    C ∈ P.residualsOfDegree A d ↔ ∃ q : Quotient (Interaction.isoSetoid P A),
      (q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧ q.out.degree = d) ∧
        q.out.residual = C := by
  constructor
  · rintro ⟨Γ, hc, hs, hcl, hd, hr⟩
    obtain ⟨f⟩ := Quotient.mk_out (s := Interaction.isoSetoid P A) Γ
    have hΓ : Γ.links ∈ P.closedMatchings A Γ.instances :=
      (Interaction.mem_closedMatchings_iff Γ).2 ⟨hs, hcl⟩
    have h' := (Interaction.mem_closedMatchings_iff _).1 (f.symm.mem_closedMatchings hΓ)
    exact ⟨Quotient.mk _ Γ, ⟨f.connected_iff.1 hc, h'.1, h'.2, f.degree_eq.symm.trans hd⟩,
      (f.symm.residual_eq hΓ).trans hr⟩
  · rintro ⟨q, ⟨hc, hs, hcl, hd⟩, hr⟩
    exact ⟨q.out, hc, hs, hcl, hd, hr⟩

open Classical in
/-- In degree `d`, the coefficient of a configuration `C` in `Ex_A(P)` is the sum of
`w(Γ)/|Aut Γ|` over the classes of connected, solvable, closed interactions of degree `d` with
residual `C`. -/
theorem coeff_coeff_weightedExecution [Field k] [CharZero k] (d : ℕ) (C : Configuration Symbol) :
    (coeff d (P.weightedExecution A)).coeff C =
      ∑ q ∈ (Labelled.finite_classes (P := P) (A := A) d).toFinset,
        if q.out.residual = C then q.out.weight / (q.out.autCard : k) else 0 := by
  rw [weightedExecution, coeff_mk, finsum_eq_sum_of_support_subset _
    (s := (Labelled.finite_classes (P := P) (A := A) d).toFinset) ?_]
  · rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Set.Finite.mem_toFinset] at hq
    have hq' : q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧ q.out.degree = d := hq
    rw [ite_eq_left hq', MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.smul_apply,
      Finsupp.single_apply]
    split_ifs <;> simp
  · intro q hq
    rw [Function.mem_support] at hq
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hq (ite_eq_right h)

end Residuals

/-! ## Other weights -/

section Weights

/-- The family with the clauses and degrees of `P` and the weights `w`. -/
def withWeights (P : Family k Symbol I) (w : I → k) : Family k Symbol I where
  clause := P.clause
  degree := P.degree
  weight := w
  one_le_degree := P.one_le_degree
  finite_degree := P.finite_degree

variable [DecidableEq I] (P : Family k Symbol I) (w : I → k) (A : Set Symbol)

/-- The residuals of a family do not depend on its weights: its interactions, with their
connectedness, solvability, closedness, degrees and residuals, do not see them. -/
theorem residualsOfDegree_withWeights (d : ℕ) :
    (P.withWeights w).residualsOfDegree A d = P.residualsOfDegree A d := by
  ext C
  constructor
  · rintro ⟨Γ, h⟩
    exact ⟨⟨Γ.instances, Γ.links, Γ.isMatching, Γ.mem_instances⟩, h⟩
  · rintro ⟨Γ, h⟩
    exact ⟨⟨Γ.instances, Γ.links, Γ.isMatching, Γ.mem_instances⟩, h⟩

theorem residuals_withWeights : (P.withWeights w).residuals A = P.residuals A := by
  simp only [residuals_eq_iUnion, residualsOfDegree_withWeights]

omit [DecidableEq I] in
theorem withWeights_sum (Q : Family k Symbol J) :
    (P.withWeights w).sum Q = (P.sum Q).withWeights (Sum.elim w Q.weight) :=
  rfl

end Weights

/-! ## Positive real weights -/

section Positive

variable {Symbol : Type u} {I : Type v} {J : Type w} [DecidableEq I] (P : Family ℝ Symbol I)
  (A : Set Symbol)

omit [DecidableEq I] in
theorem weight_pos (hP : ∀ i, 0 < P.weight i) (Γ : Interaction P A) : 0 < Γ.weight :=
  Finset.prod_pos fun v _ => hP v.1

/-- **Corollary 7.4.** With positive real weights, the configurations with a nonzero
coefficient in degree `d` of `Ex_A(P)` are the residuals of the connected, solvable, closed
interactions of `P` on `A` of degree `d`. -/
theorem coeff_coeff_weightedExecution_ne_zero_iff (hP : ∀ i, 0 < P.weight i) {d : ℕ}
    {C : Configuration Symbol} :
    (coeff d (P.weightedExecution A)).coeff C ≠ 0 ↔ C ∈ P.residualsOfDegree A d := by
  classical
  have hpos : ∀ q : Quotient (Interaction.isoSetoid P A),
      0 < q.out.weight / (q.out.autCard : ℝ) :=
    fun q => div_pos (weight_pos P A hP _) (Nat.cast_pos.2 (Interaction.autCard_pos _))
  have hnonneg : ∀ q ∈ (Labelled.finite_classes (P := P) (A := A) d).toFinset,
      0 ≤ if q.out.residual = C then q.out.weight / (q.out.autCard : ℝ) else 0 := fun q _ => by
    split_ifs
    exacts [(hpos q).le, le_rfl]
  rw [coeff_coeff_weightedExecution, Ne, Finset.sum_eq_zero_iff_of_nonneg hnonneg,
    mem_residualsOfDegree_iff]
  constructor
  · intro h
    by_contra hC
    refine h fun q hq => ite_eq_right fun hr => hC ⟨q, ?_, hr⟩
    rw [Set.Finite.mem_toFinset] at hq
    exact hq
  · rintro ⟨q, hq, hr⟩ h
    have h' := h q ((Set.Finite.mem_toFinset _).2 hq)
    rw [ite_eq_left hr] at h'
    exact (hpos q).ne' h'

/-- **Corollary 7.4**, forgetting the degree. With positive real weights, the configurations with
a nonzero coefficient in `Ex_A(P)` are the residuals of `P` on `A`. -/
theorem exists_coeff_coeff_weightedExecution_ne_zero_iff (hP : ∀ i, 0 < P.weight i)
    {C : Configuration Symbol} :
    (∃ d, (coeff d (P.weightedExecution A)).coeff C ≠ 0) ↔ C ∈ P.residuals A := by
  simp only [coeff_coeff_weightedExecution_ne_zero_iff P A hP, residuals_eq_iUnion,
    Set.mem_iUnion]

/-- **The proof of Corollary 7.4.** With positive real weights, the configurations with a
nonzero coefficient in `Ex_A(P)` do not depend on the weights. -/
theorem coeff_coeff_weightedExecution_withWeights_ne_zero_iff (hP : ∀ i, 0 < P.weight i)
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {d : ℕ} {C : Configuration Symbol} :
    (coeff d ((P.withWeights w).weightedExecution A)).coeff C ≠ 0 ↔
      (coeff d (P.weightedExecution A)).coeff C ≠ 0 := by
  rw [coeff_coeff_weightedExecution_ne_zero_iff _ _ hw,
    coeff_coeff_weightedExecution_ne_zero_iff _ _ hP, residualsOfDegree_withWeights]

/-- With positive weights, the staged family has positive weights `w(κ)/|Aut κ|`. -/
theorem staged_weight_pos (hP : ∀ i, 0 < P.weight i) (κ : P.StagedIndex A) :
    0 < (P.staged A).weight κ :=
  div_pos (weight_pos P A hP _) (Nat.cast_pos.2 (Interaction.autCard_pos _))

omit [DecidableEq I] in
theorem sum_weight_pos (hP : ∀ i, 0 < P.weight i) {Q : Family ℝ Symbol J}
    (hQ : ∀ j, 0 < Q.weight j) : ∀ x, 0 < (P.sum Q).weight x
  | .inl i => hP i
  | .inr j => hQ j

/-- **Corollary 7.4(1).** With positive real weights, executing `⟨P⟩_A` on `B` gives the
residuals of `P` on `A ∪ B`, in each degree. -/
theorem residualsOfDegree_staged [DecidableEq (P.StagedIndex A)] (hP : ∀ i, 0 < P.weight i)
    (B : Set Symbol) (d : ℕ) :
    (P.staged A).residualsOfDegree B d = P.residualsOfDegree (A ∪ B) d := by
  ext C
  rw [← coeff_coeff_weightedExecution_ne_zero_iff _ _ (staged_weight_pos P A hP),
    ← coeff_coeff_weightedExecution_ne_zero_iff _ _ hP, weightedExecution_staged]

/-- **Corollary 7.4(1)**, forgetting the degree. -/
theorem residuals_staged [DecidableEq (P.StagedIndex A)] (hP : ∀ i, 0 < P.weight i)
    (B : Set Symbol) : (P.staged A).residuals B = P.residuals (A ∪ B) := by
  simp only [residuals_eq_iUnion, residualsOfDegree_staged P A hP]

/-- **Corollary 7.4(2).** With positive real weights, executing `⟨P⟩_A + Q` on `B` gives the
residuals of `P + Q` on `A ∪ B`, in each degree, when no literal of `Q` has its symbol in `A`. -/
theorem residualsOfDegree_staged_sum [DecidableEq (P.StagedIndex A ⊕ J)] [DecidableEq (I ⊕ J)]
    (hP : ∀ i, 0 < P.weight i) {Q : Family ℝ Symbol J} (hQ : ∀ j, 0 < Q.weight j)
    (hQA : Q.Free A) (B : Set Symbol) (d : ℕ) :
    ((P.staged A).sum Q).residualsOfDegree B d = (P.sum Q).residualsOfDegree (A ∪ B) d := by
  ext C
  rw [← coeff_coeff_weightedExecution_ne_zero_iff _ _
      (sum_weight_pos _ (staged_weight_pos P A hP) hQ),
    ← coeff_coeff_weightedExecution_ne_zero_iff _ _ (sum_weight_pos P hP hQ),
    weightedExecution_staged_sum P A hQA]

/-- **Corollary 7.4(2)**, forgetting the degree. -/
theorem residuals_staged_sum [DecidableEq (P.StagedIndex A ⊕ J)] [DecidableEq (I ⊕ J)]
    (hP : ∀ i, 0 < P.weight i) {Q : Family ℝ Symbol J} (hQ : ∀ j, 0 < Q.weight j)
    (hQA : Q.Free A) (B : Set Symbol) :
    ((P.staged A).sum Q).residuals B = (P.sum Q).residuals (A ∪ B) := by
  simp only [residuals_eq_iUnion, residualsOfDegree_staged_sum P A hP hQ hQA]

/-- **Corollary 7.4(1)**, for the first paper's staged programme: `⟨P⟩_A` with weight `1` on each
class, or any other weights, has the residuals of `⟨P⟩_A` on `B`, those of `P` on `A ∪ B`. -/
theorem residuals_withWeights_staged [DecidableEq (P.StagedIndex A)] (hP : ∀ i, 0 < P.weight i)
    (w : P.StagedIndex A → ℝ) (B : Set Symbol) :
    ((P.staged A).withWeights w).residuals B = P.residuals (A ∪ B) := by
  rw [residuals_withWeights, residuals_staged P A hP]

/-- **Corollary 7.4(2)**, for the first paper's staged programme: with weight `1` on each class
of `⟨P⟩_A`, or any other weights, executing `⟨P⟩_A + Q` on `B` gives the residuals of `P + Q` on
`A ∪ B`, when no literal of `Q` has its symbol in `A`. -/
theorem residuals_withWeights_staged_sum [DecidableEq (P.StagedIndex A ⊕ J)]
    [DecidableEq (I ⊕ J)] (hP : ∀ i, 0 < P.weight i) (w : P.StagedIndex A → ℝ)
    {Q : Family ℝ Symbol J} (hQ : ∀ j, 0 < Q.weight j) (hQA : Q.Free A) (B : Set Symbol) :
    (((P.staged A).withWeights w).sum Q).residuals B = (P.sum Q).residuals (A ∪ B) := by
  rw [withWeights_sum, residuals_withWeights, residuals_staged_sum P A hP hQ hQA]

end Positive

end Family

end Contraction
