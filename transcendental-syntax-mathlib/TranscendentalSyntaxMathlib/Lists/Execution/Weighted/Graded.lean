import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Adequacy
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Counts

/-!
# The weighted execution graded by degree

Paper I (Structure) at main 0e8f3800, Theorem 6.9(3) (STR-109), the second identity,
`μ((Y' + W)_B) = μ((X + W)_B)`, with its grading by degree, for programmes whose clauses carry no
groups and `A ⊆ B`. The series of Definition 6.2(3) (STR-102) has the coefficient at `z^n K` the
sum of the groupoid weights of the classes of degree `n` whose residual is a variant of `K`.
`TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Adequacy` proves the identity with each
coefficient summed over all degrees (`weightedExecution_union_hide`); this module keeps the
degrees.

* **The graded weighted execution** (`gradedWeightedExecution`): at a degree `n` and a labelled
  clause `R`, the sum of the groupoid weights `μ(δ_κ)` of the representatives of the classes of
  degree `n` whose residual is a variant of `R`, with degrees `deg : ι → ℕ` beside the programme.
  Summed over the degrees it is the weighted execution (`tsum_gradedWeightedExecution`). A
  bijection of the classes of two programmes that keeps residuals up to variants, degrees and
  groupoid weights keeps it (`gradedWeightedExecution_eq_of_equiv`).
* **Fibres over a set of direct classes** (`tsum_groupoidWeight_preimage`): for every set `S` of
  classes of `X + W` on `B`, the classes of `Y' + W` on `B` that `q` sends into `S` weigh what `S`
  weighs, from the weight of each fibre (`tsum_groupoidWeight_fibre`). The library's
  `weightedExecution_union_hide` is the case of the classes with one residual.
* **Contextual staging in weight, graded** (`gradedWeightedExecution_union_hide`): with the weights
  `μ(δ_κ)` and the degrees `n(δ_κ)` on the clauses of `Y'` (`hiddenWeight`, `classDegree`), the
  graded weighted executions of `Y' + W` and `X + W` on `B` agree at every degree and labelled
  clause, as `q` keeps residuals up to variants and degrees (`classDegree_expansionClass`).

Core declarations used: `Programme.expansionClass`, `Programme.expansionClass_surjective`,
`Programme.residual_expansionClass`, `ProgrammeExecution.residual`, `ProgrammeExecution.rep`.
Package declarations used: `groupoidWeight`, `weightedExecution`, `hiddenWeight`,
`tsum_groupoidWeight_fibre`, `classDegree`, `classDegree_expansionClass`,
`read_residual_expansionClass_iff`.
-/

namespace Contraction

open TranscendentalSyntax Staging
open scoped ENNReal

universe u v

section Graded

variable {Symbol : Type v} [DecidableEq Symbol] {ι : Type u}

/-- **The weighted execution, graded by degree** (Paper I, Definition 6.2(3)): the coefficient at
`z^n R` of the series of `X_B`, the sum of the groupoid weights `μ(δ_κ)` of the representatives of
the classes `κ` of degree `n` whose residual is a variant of `R`. -/
noncomputable def gradedWeightedExecution (X : Programme ι Symbol) (w : ι → ℝ≥0∞)
    (deg : ι → ℕ) (B : Symbol → Prop) (n : ℕ) (R : LabelledClause Symbol) : ℝ≥0∞ :=
  ∑' κ : {κ : ProgrammeExecution X B //
      LabelledClause.Variant (ProgrammeExecution.residual X B κ) R ∧ classDegree X B deg κ = n},
    groupoidWeight w (ProgrammeExecution.rep X B κ.1)

/-- **Summed over the degrees**, the graded weighted execution is the weighted execution. -/
theorem tsum_gradedWeightedExecution (X : Programme ι Symbol) (w : ι → ℝ≥0∞) (deg : ι → ℕ)
    (B : Symbol → Prop) (R : LabelledClause Symbol) :
    ∑' n, gradedWeightedExecution X w deg B n R = weightedExecution X w B R := by
  unfold gradedWeightedExecution weightedExecution
  let e : (Σ n, {κ : ProgrammeExecution X B //
      LabelledClause.Variant (ProgrammeExecution.residual X B κ) R ∧
        classDegree X B deg κ = n}) ≃
      {κ : ProgrammeExecution X B //
        LabelledClause.Variant (ProgrammeExecution.residual X B κ) R} :=
    { toFun := fun x => ⟨x.2.1, x.2.2.1⟩
      invFun := fun κ => ⟨classDegree X B deg κ.1, κ.1, κ.2, rfl⟩
      left_inv := by
        rintro ⟨n, κ, hκ, rfl⟩
        rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq, tsum_sigma']
  rfl

end Graded

section Equiv

variable {Symbol : Type v} [DecidableEq Symbol] {ι ι' : Type u}

/-- **A bijection of classes keeps the graded weighted execution** when it keeps residuals up to
variants, degrees and the groupoid weights of the representatives. -/
theorem gradedWeightedExecution_eq_of_equiv {X : Programme ι Symbol} {X' : Programme ι' Symbol}
    {A A' : Symbol → Prop} {w : ι → ℝ≥0∞} {w' : ι' → ℝ≥0∞} {deg : ι → ℕ} {deg' : ι' → ℕ}
    (F : ProgrammeExecution X A ≃ ProgrammeExecution X' A')
    (hres : ∀ c, LabelledClause.Variant (ProgrammeExecution.residual X' A' (F c))
      (ProgrammeExecution.residual X A c))
    (hdeg : ∀ c, classDegree X' A' deg' (F c) = classDegree X A deg c)
    (hwt : ∀ c, groupoidWeight w' (ProgrammeExecution.rep X' A' (F c)) =
      groupoidWeight w (ProgrammeExecution.rep X A c)) (n : ℕ) (R : LabelledClause Symbol) :
    gradedWeightedExecution X w deg A n R = gradedWeightedExecution X' w' deg' A' n R := by
  unfold gradedWeightedExecution
  have hc : ∀ c : ProgrammeExecution X A,
      (LabelledClause.Variant (ProgrammeExecution.residual X A c) R ∧
        classDegree X A deg c = n) ↔
      (LabelledClause.Variant (ProgrammeExecution.residual X' A' (F c)) R ∧
        classDegree X' A' deg' (F c) = n) := by
    intro c
    rw [hdeg]
    exact and_congr_left' ⟨(hres c).trans, (hres c).symm.trans⟩
  rw [← (Equiv.subtypeEquiv F hc).tsum_eq]
  exact tsum_congr fun c => (hwt c.1).symm

end Equiv

section Adequacy

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : Programme ι Symbol}
  {A : Symbol → Prop} {W : Programme κ Symbol} {B : Symbol → Prop}

/-- **The classes over a set of direct classes weigh what the set weighs** (Paper I,
Theorem 6.9(3)): for every set `S` of classes of `X + W` on `B`, the sum of the groupoid weights of
the classes of `Y' + W` on `B` that `q` sends into `S` is that of the classes in `S`. -/
theorem tsum_groupoidWeight_preimage (hAB : ∀ s, A s → B s) (hW : W.Avoids A) (wX : ι → ℝ≥0∞)
    (wW : κ → ℝ≥0∞) (S : Set (ProgrammeExecution (W.union X) B)) :
    ∑' c : {c : ProgrammeExecution (W.union (X.hide A)) B //
        Programme.expansionClass X A W B hAB c ∈ S},
      groupoidWeight (Sum.elim wW (hiddenWeight X wX A))
        (ProgrammeExecution.rep (W.union (X.hide A)) B c.1) =
      ∑' d : S, groupoidWeight (Sum.elim wW wX) (ProgrammeExecution.rep (W.union X) B d.1) := by
  show ∑' c : ↥(Programme.expansionClass X A W B hAB ⁻¹' S),
      groupoidWeight (Sum.elim wW (hiddenWeight X wX A))
        (ProgrammeExecution.rep (W.union (X.hide A)) B c.1) = _
  rw [tsum_subtype (Programme.expansionClass X A W B hAB ⁻¹' S)
      (fun c => groupoidWeight (Sum.elim wW (hiddenWeight X wX A))
        (ProgrammeExecution.rep (W.union (X.hide A)) B c)),
    tsum_subtype S (fun d => groupoidWeight (Sum.elim wW wX) (ProgrammeExecution.rep (W.union X) B d)),
    ← (Equiv.sigmaFiberEquiv (Programme.expansionClass X A W B hAB)).tsum_eq, tsum_sigma']
  refine tsum_congr fun d => ?_
  simp only [Equiv.sigmaFiberEquiv_apply]
  obtain ⟨c₀, hc₀⟩ := Programme.expansionClass_surjective hAB hW d
  by_cases hd : d ∈ S
  · rw [Set.indicator_of_mem hd, ← tsum_groupoidWeight_fibre hAB wX wW hc₀]
    refine tsum_congr fun c => Set.indicator_of_mem ?_ _
    show Programme.expansionClass X A W B hAB c.1 ∈ S
    rw [c.2]
    exact hd
  · rw [Set.indicator_of_notMem hd]
    refine tsum_eq_zero_iff.2 fun c => Set.indicator_of_notMem (fun hc => hd ?_) _
    have hc' : Programme.expansionClass X A W B hAB c.1 ∈ S := hc
    rwa [c.2] at hc'

/-- **Contextual staging in weight, graded by degree** (Paper I, Theorem 6.9(3), the second
identity, for `A ⊆ B` and programmes whose clauses carry no groups): when `W` is free of `A`, with
the weights `μ(δ_κ)` and the degrees `n(δ_κ)` on the clauses of `Y'`, the series of `(Y' + W)_B`
and of `(X + W)_B` have the same coefficient at every degree `n` and labelled clause `R`. -/
theorem gradedWeightedExecution_union_hide (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (wX : ι → ℝ≥0∞) (wW : κ → ℝ≥0∞) (nX : ι → ℕ) (nW : κ → ℕ) (n : ℕ)
    (R : LabelledClause Symbol) :
    gradedWeightedExecution (W.union (X.hide A)) (Sum.elim wW (hiddenWeight X wX A))
        (Sum.elim nW (classDegree X A nX)) B n R =
      gradedWeightedExecution (W.union X) (Sum.elim wW wX) (Sum.elim nW nX) B n R := by
  have h : ∀ c : ProgrammeExecution (W.union (X.hide A)) B,
      (LabelledClause.Variant (ProgrammeExecution.residual (W.union (X.hide A)) B c) R ∧
        classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n) ↔
      Programme.expansionClass X A W B hAB c ∈
        {d | LabelledClause.Variant (ProgrammeExecution.residual (W.union X) B d) R ∧
          classDegree (W.union X) B (Sum.elim nW nX) d = n} := by
    intro c
    rw [Set.mem_ofPred_eq, classDegree_expansionClass,
      read_residual_expansionClass_iff hAB (r := fun R' => LabelledClause.Variant R' R)
        (fun _ _ h h' => h.symm.trans h')]
  unfold gradedWeightedExecution
  rw [← (Equiv.subtypeEquivRight h).symm.tsum_eq]
  exact tsum_groupoidWeight_preimage hAB hW wX wW _

end Adequacy

end Contraction
