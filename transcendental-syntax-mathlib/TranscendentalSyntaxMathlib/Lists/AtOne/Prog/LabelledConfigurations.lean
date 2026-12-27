import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.PatternWeights
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledConfiguration

/-!
# The weights at labelled configurations

Paper I (Structure) at main 53df42cb, Definition 6.2(3) (STR-102), the coefficients of the weight
series at the classes of `Rc` (Definition 3.3, STR-020), and Section 6.3 (Full abstraction for
weights, Theorem 6.20, STR-120): agreement of the coefficients at labelled clauses up to variants
that keep the labels implies agreement at the classes of `Rc`, for programmes whose clauses carry
no groups.

* **The labelled configuration of a labelled clause** (`LabelledItem.toExpression`,
  `LabelledClause.configuration`). A labelled item is a labelled expression of Paper II at main
  0e8f3800 (Definition 2.2, ALG-003): its value, with its label up to renaming. A labelled clause
  has the labelled configuration of the list of these, Paper II's `LabelledConfiguration`.
  Labelled clauses that are variants, instances of each other up to order with the same labels,
  have the same labelled configuration (`LabelledClause.configuration_eq_of_variant`): the
  substitution that carries one onto the other renames the variables of the values by a
  bijection (`exists_perm_of_subst_perm`).
* **The weights at a labelled configuration** (`configurationGradedWeightedExecution`): the
  coefficient at `z^n K` of Definition 6.2(3), the sum of the groupoid weights of the classes of
  degree `n` whose residual has the labelled configuration `K`. It is the sum, over the classes
  of labelled clauses up to variants with the labelled configuration `K`
  (`LabelledClause.variantSetoid`), of the graded weighted execution at a labelled clause of each
  class (`configurationGradedWeightedExecution_eq_tsum`). So two programmes whose graded
  weighted executions agree at every labelled clause have the same weights at every labelled
  configuration (`configurationGradedWeightedExecution_eq_of_forall`).
* **The weights through patterns at labelled configurations**
  (`configurationGradedWeightedExecution_union_patterns`): the first step of the proof of
  Theorem 6.20 with the paper's coefficients.
* **Equivalence of weights under completeness at labelled configurations**
  (`ConfigurationWeightsEquivCp`): the relation `X ≃^{H,cp}_μ Y` of the paper, with its
  coefficients and with contexts whose degrees are at least `1`, as Paper I's programmes have.
  Its finer form at labelled lists, `WeightsEquivCp`, implies it
  (`WeightsEquivCp.configuration`).

Readings of the paper's statements:
* The classes of `Rc` are Paper II's labelled configurations: lists of labelled expressions up to
  one renaming of the values by a bijection of the variables and a permutation of the positions,
  each label up to its own renaming (`LabelledVariant`). Paper I's morphisms of `Rc` are these
  bijections of the positions.
* The converse of `configurationGradedWeightedExecution_eq_of_forall` is not stated: the
  coefficients at labelled clauses up to variants that keep the labels are finer than the
  paper's.
* The contexts of `ConfigurationWeightsEquivCp` have degrees at least `1`, as Paper I's
  programmes do (Definition 3.4, STR-021). `WeightsEquivCp` and the weights through patterns take
  contexts of any degree.

Core declarations used: `LabelledItem`, `LabelledItem.value`, `LabelledItem.label`,
`LabelledItem.isInstance`, `LabelledItem.instantiate`, `LabelledClause`, `LabelledClause.values`,
`LabelledClause.instantiate`, `LabelledClause.instantiate_instantiate`,
`LabelledClause.values_instantiate`, `LabelledClause.Variant`, `LabelledClause.Variant.refl`,
`LabelledClause.Variant.symm`, `LabelledClause.Variant.trans`, `Clause.mem_vars`, `Item.rename`,
`Item.subst`, `Item.subst_congr`, `Term.subst`, `Programme`, `Programme.union`, `Programme.Avoids`,
`ProgrammeExecution`, `ProgrammeExecution.residual`, `ProgrammeExecution.rep`. Package declarations
used: `LabelledExpression`, `LabelledExpression.ext`, `LabelledExpression.rename`,
`LabelledConfiguration`, `LabelledConfiguration.mk`, `LabelledConfiguration.mk_eq_mk`, `Label`,
`Label.mk`, `Label.isInstance_mk`, `exists_perm_of_subst_perm`, `gradedWeightedExecution`,
`groupoidWeight`, `classDegree`, `requireAll`, `WeightsEquivCp`, `LiteralValues`, `Pattern`,
`Pattern.programme`, `Pattern.degree`, `residualSeries`, `gradedWeightedExecution_union_patterns`.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u v

variable {Symbol : Type u}

/-! ## The labelled configuration of a labelled clause -/

/-- A labelled item as a labelled expression (Paper II at main 0e8f3800, Definition 2.2,
ALG-003): its value, with its label up to renaming. -/
def LabelledItem.toExpression (l : LabelledItem Symbol) : LabelledExpression Symbol :=
  ⟨l.value, Label.mk l.label, Label.isInstance_mk.2 <| by
    obtain ⟨σ, h⟩ := l.isInstance
    exact ⟨σ, h.symm⟩⟩

/-- The *labelled configuration* of a labelled clause (Paper II at main 0e8f3800, Definition 2.2,
ALG-003): that of the list of its labelled expressions, Paper I's class of the labelled list in
`Rc`. -/
def LabelledClause.configuration (R : LabelledClause Symbol) : LabelledConfiguration Symbol :=
  LabelledConfiguration.mk (R.map LabelledItem.toExpression)

/-- **Variants have the same labelled configuration.** Labelled clauses that are instances of each
other up to order, with the same labels, are variants in `Rc`: the substitution that carries one
onto the other renames the variables of the values by a bijection. -/
theorem LabelledClause.configuration_eq_of_variant {R R' : LabelledClause Symbol}
    (h : LabelledClause.Variant R R') :
    LabelledClause.configuration R = LabelledClause.configuration R' := by
  obtain ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩ := h
  have hθ : (R.instantiate fun y => (ρ y).subst σ).Perm R := by
    rw [← LabelledClause.instantiate_instantiate ρ σ R]
    exact (hρ.map (LabelledItem.instantiate σ)).trans hσ
  obtain ⟨π, hπ⟩ := exists_perm_of_subst_perm (L := R.values) (ρ := ρ) (σ := σ) (by
    rw [← LabelledClause.values_instantiate]
    exact hθ.map LabelledItem.value)
  refine LabelledConfiguration.mk_eq_mk.2 ⟨π, ?_⟩
  have hmap : (R.map LabelledItem.toExpression).map (LabelledExpression.rename π) =
      (R.instantiate ρ).map LabelledItem.toExpression := by
    simp only [List.map_map, LabelledClause.instantiate]
    refine List.map_congr_left fun l hl => LabelledExpression.ext ?_ rfl
    show l.value.rename π = l.value.subst ρ
    exact Item.subst_congr fun y hy =>
      (hπ y (Clause.mem_vars.2 ⟨l.value, List.mem_map_of_mem hl, hy⟩)).symm
  rw [hmap]
  exact hρ.map _

variable (Symbol) in
/-- The setoid of the variants of labelled clauses (`LabelledClause.Variant`), which keep the
labels. -/
def LabelledClause.variantSetoid : Setoid (LabelledClause Symbol) where
  r := LabelledClause.Variant
  iseqv := ⟨LabelledClause.Variant.refl, LabelledClause.Variant.symm,
    LabelledClause.Variant.trans⟩

/-! ## The weights at a labelled configuration -/

section Weights

variable [DecidableEq Symbol] {ι ι' : Type v}

/-- **The weights at a labelled configuration** (Paper I, Definition 6.2(3), STR-102): the
coefficient at `z^n K` of the series of `X_B`, the sum of the groupoid weights of the classes of
degree `n` whose residual has the labelled configuration `K`. -/
noncomputable def configurationGradedWeightedExecution (X : Programme ι Symbol) (w : ι → ℝ≥0∞)
    (deg : ι → ℕ) (B : Symbol → Prop) (n : ℕ) (K : LabelledConfiguration Symbol) : ℝ≥0∞ :=
  ∑' κ : {κ : ProgrammeExecution X B //
      LabelledClause.configuration (ProgrammeExecution.residual X B κ) = K ∧
        classDegree X B deg κ = n},
    groupoidWeight w (ProgrammeExecution.rep X B κ.1)

/-- **The weights at a labelled configuration, by classes of variants**: the sum, over the classes
of labelled clauses up to variants with the labelled configuration `K`, of the graded weighted
execution at a labelled clause of each class. -/
theorem configurationGradedWeightedExecution_eq_tsum (X : Programme ι Symbol) (w : ι → ℝ≥0∞)
    (deg : ι → ℕ) (B : Symbol → Prop) (n : ℕ) (K : LabelledConfiguration Symbol) :
    configurationGradedWeightedExecution X w deg B n K =
      ∑' q : {q : Quotient (LabelledClause.variantSetoid Symbol) //
          LabelledClause.configuration q.out = K},
        gradedWeightedExecution X w deg B n q.1.out := by
  let s := LabelledClause.variantSetoid Symbol
  let e : {κ : ProgrammeExecution X B //
        LabelledClause.configuration (ProgrammeExecution.residual X B κ) = K ∧
          classDegree X B deg κ = n} ≃
      Σ q : {q : Quotient s // LabelledClause.configuration q.out = K},
        {κ : ProgrammeExecution X B //
          LabelledClause.Variant (ProgrammeExecution.residual X B κ) q.1.out ∧
            classDegree X B deg κ = n} :=
    { toFun := fun κ => ⟨⟨Quotient.mk s (ProgrammeExecution.residual X B κ.1),
          (LabelledClause.configuration_eq_of_variant (Quotient.mk_out (s := s) _)).trans
            κ.2.1⟩,
        κ.1, LabelledClause.Variant.symm (Quotient.mk_out (s := s) _), κ.2.2⟩
      invFun := fun x => ⟨x.2.1,
        (LabelledClause.configuration_eq_of_variant x.2.2.1).trans x.1.2, x.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨q, hq⟩, κ, hv, hd⟩
        obtain rfl : Quotient.mk s (ProgrammeExecution.residual X B κ) = q :=
          (Quotient.sound (s := s) hv).trans (Quotient.out_eq q)
        rfl }
  unfold configurationGradedWeightedExecution gradedWeightedExecution
  rw [← e.symm.tsum_eq, tsum_sigma']
  rfl

/-- **Agreement at labelled clauses gives agreement at labelled configurations**: two programmes
whose graded weighted executions agree at every labelled clause, at a degree, have the same
weights at every labelled configuration, at that degree. -/
theorem configurationGradedWeightedExecution_eq_of_forall {X : Programme ι Symbol}
    {X' : Programme ι' Symbol} {w : ι → ℝ≥0∞} {w' : ι' → ℝ≥0∞} {deg : ι → ℕ} {deg' : ι' → ℕ}
    {B B' : Symbol → Prop} {n : ℕ}
    (h : ∀ R, gradedWeightedExecution X w deg B n R = gradedWeightedExecution X' w' deg' B' n R)
    (K : LabelledConfiguration Symbol) :
    configurationGradedWeightedExecution X w deg B n K =
      configurationGradedWeightedExecution X' w' deg' B' n K := by
  rw [configurationGradedWeightedExecution_eq_tsum, configurationGradedWeightedExecution_eq_tsum]
  exact tsum_congr fun q => h _

end Weights

/-! ## Patterns and the relation at labelled configurations -/

section Patterns

variable [DecidableEq Symbol] {ι ι' κ : Type u} {X : Programme ι Symbol} {H : Symbol → Prop}
  {nX : ι → ℕ}

/-- **The weights through patterns, at labelled configurations** (Paper I, Theorem 6.20, the first
step of the proof): let `W` be free of `H`, the degrees of `X` at least `1`, and the values of `Z`
literals. Then `(X + W)^cp` with the weights of `X` and `Pat_{u_Z} + W` have the same weights at
every degree and labelled configuration, under completeness on all symbols. -/
theorem configurationGradedWeightedExecution_union_patterns {W : Programme κ Symbol}
    (hW : W.Avoids H) (hX : ∀ i, 1 ≤ nX i) (hZ : LiteralValues X H) (wX : ι → ℝ≥0∞)
    (wW : κ → ℝ≥0∞) (nW : κ → ℕ) (n : ℕ) (K : LabelledConfiguration Symbol) :
    configurationGradedWeightedExecution (W.union (requireAll X)) (Sum.elim wW wX)
        (Sum.elim nW nX) (fun _ => True) n K =
      configurationGradedWeightedExecution (W.union (Pattern.programme Symbol))
        (Sum.elim wW (residualSeries X wX nX H)) (Sum.elim nW Pattern.degree)
        (fun _ => True) n K :=
  configurationGradedWeightedExecution_eq_of_forall
    (fun R => gradedWeightedExecution_union_patterns hW hX hZ wX wW nW n R) K

/-- **Equivalence of weights under completeness, at labelled configurations** (Paper I,
Section 6.3): `X ≃^{H,cp}_μ Y` with the paper's coefficients, when, for every programme `W` free
of `H`, with any weights and with degrees at least `1`, as Paper I's programmes have,
`(X + W)^cp` and `(Y + W)^cp` have the same weights on all symbols at every degree and labelled
configuration. -/
def ConfigurationWeightsEquivCp (X : Programme ι Symbol) (wX : ι → ℝ≥0∞) (nX : ι → ℕ)
    (Y : Programme ι' Symbol) (wY : ι' → ℝ≥0∞) (nY : ι' → ℕ) (H : Symbol → Prop) : Prop :=
  ∀ (κ : Type u) (W : Programme κ Symbol), W.Avoids H → ∀ (wW : κ → ℝ≥0∞) (nW : κ → ℕ),
    (∀ k, 1 ≤ nW k) → ∀ (n : ℕ) (K : LabelledConfiguration Symbol),
    configurationGradedWeightedExecution (W.union (requireAll X)) (Sum.elim wW wX)
        (Sum.elim nW nX) (fun _ => True) n K =
      configurationGradedWeightedExecution (W.union (requireAll Y)) (Sum.elim wW wY)
        (Sum.elim nW nY) (fun _ => True) n K

/-- **`WeightsEquivCp` gives the paper's relation**: agreement at every labelled clause up to
variants that keep the labels, for contexts of any degree, implies agreement at every labelled
configuration, for contexts whose degrees are at least `1`. -/
theorem WeightsEquivCp.configuration {wX : ι → ℝ≥0∞} {Y : Programme ι' Symbol}
    {wY : ι' → ℝ≥0∞} {nY : ι' → ℕ} (h : WeightsEquivCp X wX nX Y wY nY H) :
    ConfigurationWeightsEquivCp X wX nX Y wY nY H :=
  fun κ W hW wW nW _ n => configurationGradedWeightedExecution_eq_of_forall (h κ W hW wW nW n)

end Patterns

end Contraction
