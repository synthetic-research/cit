import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Expectation

/-!
# Directed suprema of weights

Paper III (Logic) at main 0e8f3800, Lemma 8.2 (LOG-126), the exponential formula at 1,
`E_S[e^σ] = e^{σ_S}` for every series `σ`: the step from the series with finitely many
configurations to all series.

* **Suprema in `[0, ∞]`.** Over a directed set, the suprema of monotone families pass through
  products, sums and finite products (private helpers of this module).
* **The four operations of the formula keep directed suprema** of monotone families of series:
  the product of series and its powers (`CfgSeries.iSup_mul_iSup`, `CfgSeries.iSup_pow`), and so
  the exponential (`CfgSeries.iSup_exp`), as their weights are sums of products of weights; the
  expectation (`CfgSeries.iSup_expect`), a sum of weights times counts; and the execution at 1
  (`Series.iSup_execution`), as its classes of accepted interactions are those of the fixed lists
  of all configurations, which do not depend on the weights, and the weight of a class is a
  product of weights. Each operation is monotone in the weights (`CfgSeries.mul_le_mul_of_le`,
  `CfgSeries.pow_le_pow_of_le`, `CfgSeries.exp_mono`, `CfgSeries.expect_mono`,
  `Series.execution_mono`).
* **Lower bounds up to a positive weight** (`CfgSeries.smul_le_smul_of_le`,
  `CfgSeries.one_le_exp`, `CfgSeries.exists_smul_mul_le_mul`, `CfgSeries.exists_smul_prod_le_prod`):
  every exponential is at least `[ ]`, and if each factor of a finite product is at least a
  positive multiple of a series, the product is at least a positive multiple of their product.
  Step (S5) of the converse of Theorem 8.29(3) (`Cfg/Logic/CycleTests.lean`) bounds `e^π` times
  its test below in this way, before execution.
* **Restrictions to finite sets.** A series is the directed supremum of its restrictions to the
  finite sets of configurations (`Series.iSup_indicator_finset`), so the formula for these
  restrictions gives it for the series (`CfgSeries.expect_exp_of_indicator`).

The series under the product carry the pointwise order of their weights
(`CfgSeries.instCompleteLattice`), that of the series at 1.

Package declarations used: `Configuration`, `Configuration.mk` (from
`Lists/ConfigurationAlgebra/Configuration.lean`); `InstanceIso.autCard` (from
`Lists/Execution/Weighted/Automorphisms.lean`); `Configuration.out`, `Series`, `Series.execution`
(from `Lists/AtOne/Series.lean`); `CfgSeries`, `CfgSeries.ext`, `CfgSeries.ofSeries`,
`CfgSeries.ofSeries_apply`, `CfgSeries.mul_apply`, `CfgSeries.smul_apply`, `CfgSeries.zero_apply`,
`CfgSeries.exp`, `CfgSeries.exp_apply`, `CfgSeries.exp_zero` (from `Lists/AtOne/Cfg/Product.lean`);
`CfgSeries.expect`, `CfgSeries.expect_apply`, `expectCount` (from
`Lists/AtOne/Cfg/Expectation.lean`). Core declarations used: `Completion.closed`, `Execution`,
`Execution.rep`, `Execution.resolvent`, `Interaction.instances`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u

/-! ## Directed suprema in `[0, ∞]` -/

section Suprema

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]

/-- Over a directed set, the product of the suprema of two monotone families is the supremum of
their products. -/
private theorem iSup_mul_iSup_of_monotone {f g : ι → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) :
    (⨆ i, f i) * ⨆ i, g i = ⨆ i, f i * g i := by
  refine le_antisymm ?_ (iSup_le fun i => mul_le_mul' (le_iSup f i) (le_iSup g i))
  rw [ENNReal.iSup_mul]
  refine iSup_le fun i => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun j => ?_
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact le_iSup_of_le k (mul_le_mul' (hf hik) (hg hjk))

/-- Over a directed set, the sum of the suprema of monotone families is the supremum of their
sums. -/
private theorem tsum_iSup_of_monotone {κ : Type*} {f : κ → ι → ℝ≥0∞} (hf : ∀ x, Monotone (f x)) :
    ∑' x, ⨆ i, f x i = ⨆ i, ∑' x, f x i := by
  rw [tsum_eq_iSup_sum]
  have h : ∀ s : Finset κ, ∑ x ∈ s, ⨆ i, f x i = ⨆ i, ∑ x ∈ s, f x i := fun s =>
    ENNReal.finsetSum_iSup_of_monotone hf
  simp_rw [h]
  rw [iSup_comm]
  simp_rw [← tsum_eq_iSup_sum]

omit [IsDirectedOrder ι] in
/-- A finite product of monotone families is monotone. -/
private theorem list_prod_monotone {κ : Type*} {f : κ → ι → ℝ≥0∞} (hf : ∀ x, Monotone (f x))
    (l : List κ) : Monotone fun i => (l.map fun x => f x i).prod := by
  induction l with
  | nil => exact fun _ _ _ => le_rfl
  | cons a l ih =>
    intro i j hij
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul' (hf a hij) (ih hij)

/-- Over a nonempty directed set, the finite product of the suprema of monotone families is the
supremum of their finite products. -/
private theorem list_prod_iSup_of_monotone [Nonempty ι] {κ : Type*} {f : κ → ι → ℝ≥0∞}
    (hf : ∀ x, Monotone (f x)) (l : List κ) :
    (l.map fun x => ⨆ i, f x i).prod = ⨆ i, (l.map fun x => f x i).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, iSup_mul_iSup_of_monotone (hf a) (list_prod_monotone hf l)]

end Suprema

/-! ## Series under the product -/

namespace CfgSeries

variable {S : Type u}

/-- The pointwise order of the weights, that of the series at 1. -/
noncomputable instance instCompleteLattice : CompleteLattice (CfgSeries S) :=
  inferInstanceAs (CompleteLattice (Configuration S → ℝ≥0∞))

/-- One series is below another when each of its weights is. -/
theorem le_def {σ τ : CfgSeries S} : σ ≤ τ ↔ ∀ E, σ E ≤ τ E :=
  Iff.rfl

/-- The weights of a supremum of series are the suprema of their weights. -/
theorem iSup_apply {ι : Sort*} (σ : ι → CfgSeries S) (E : Configuration S) :
    (⨆ i, σ i) E = ⨆ i, σ i E :=
  _root_.iSup_apply

/-- Reading series at 1 under the product keeps suprema. -/
theorem ofSeries_iSup {ι : Sort*} (σ : ι → Series S) :
    ofSeries (⨆ i, σ i) = ⨆ i, ofSeries (σ i) := by
  ext E
  rw [ofSeries_apply, _root_.iSup_apply, iSup_apply]
  rfl

/-- Reading series at 1 under the product keeps the order. -/
theorem ofSeries_le_ofSeries {σ τ : Series S} (h : σ ≤ τ) : ofSeries σ ≤ ofSeries τ :=
  h

/-! ### Monotonicity -/

/-- The product of series is monotone in both factors. -/
theorem mul_le_mul_of_le {σ σ' τ τ' : CfgSeries S} (hσ : σ ≤ σ') (hτ : τ ≤ τ') :
    σ * τ ≤ σ' * τ' := le_def.2 fun E => by
  rw [mul_apply, mul_apply]
  exact tsum_le_tsum fun p => mul_le_mul' (hσ _) (hτ _)

/-- Each power of series is monotone. -/
theorem pow_le_pow_of_le {σ τ : CfgSeries S} (h : σ ≤ τ) (n : ℕ) : σ ^ n ≤ τ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul_of_le ih h

/-- The exponential is monotone. -/
theorem exp_mono {σ τ : CfgSeries S} (h : σ ≤ τ) : exp σ ≤ exp τ := le_def.2 fun E => by
  rw [exp_apply, exp_apply]
  exact tsum_le_tsum fun n => mul_le_mul' le_rfl (pow_le_pow_of_le h n E)

/-- The expectation on a set of symbols is monotone. -/
theorem expect_mono (A : Set S) {Z Z' : CfgSeries S} (h : Z ≤ Z') :
    expect A Z ≤ expect A Z' := le_def.2 fun D => by
  rw [expect_apply, expect_apply]
  exact tsum_le_tsum fun K => mul_le_mul' (h K) le_rfl

/-- Multiplying by a weight keeps the order. -/
theorem smul_le_smul_of_le (c : ℝ≥0∞) {σ τ : CfgSeries S} (h : σ ≤ τ) : c • σ ≤ c • τ :=
  le_def.2 fun E => by
    rw [smul_apply, smul_apply]
    exact mul_le_mul' le_rfl (le_def.1 h E)

/-- The exponential of a series is at least `[ ]`, the exponential of `0`. -/
theorem one_le_exp (σ : CfgSeries S) : 1 ≤ exp σ := by
  rw [← exp_zero]
  exact exp_mono (le_def.2 fun E => by rw [zero_apply]; exact zero_le)

/-- **Lower bounds up to a positive weight multiply**: if `Y` is at least a positive multiple of
`X`, and `Y'` of `X'`, then `Y Y'` is at least a positive multiple of `X X'`. -/
theorem exists_smul_mul_le_mul {X X' Y Y' : CfgSeries S}
    (h : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • X ≤ Y) (h' : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • X' ≤ Y') :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • (X * X') ≤ Y * Y' := by
  obtain ⟨c, hc, hle⟩ := h
  obtain ⟨c', hc', hle'⟩ := h'
  refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
  rw [← smul_mul_smul_comm]
  exact mul_le_mul_of_le hle hle'

/-- **Lower bounds up to a positive weight multiply**, over a finite product. -/
theorem exists_smul_prod_le_prod {ι : Type*} (s : Finset ι) {X Y : ι → CfgSeries S}
    (h : ∀ i ∈ s, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • X i ≤ Y i) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • ∏ i ∈ s, X i ≤ ∏ i ∈ s, Y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by rw [Finset.prod_empty, Finset.prod_empty, one_smul]⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact exists_smul_mul_le_mul (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Directed suprema -/

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]

/-- **The product keeps directed suprema** of monotone families. -/
theorem iSup_mul_iSup {σ τ : ι → CfgSeries S} (hσ : Monotone σ) (hτ : Monotone τ) :
    (⨆ i, σ i) * (⨆ i, τ i) = ⨆ i, σ i * τ i := by
  ext E
  rw [mul_apply, iSup_apply]
  calc ∑' p : {p : Configuration S × Configuration S // p.1 * p.2 = E},
        (⨆ i, σ i) p.1.1 * (⨆ i, τ i) p.1.2
      = ∑' p : {p : Configuration S × Configuration S // p.1 * p.2 = E},
          ⨆ i, σ i p.1.1 * τ i p.1.2 := tsum_congr fun p => by
        rw [iSup_apply, iSup_apply]
        exact iSup_mul_iSup_of_monotone (fun _ _ h => hσ h _) (fun _ _ h => hτ h _)
    _ = ⨆ i, ∑' p : {p : Configuration S × Configuration S // p.1 * p.2 = E},
          σ i p.1.1 * τ i p.1.2 :=
        tsum_iSup_of_monotone fun p _ _ h => mul_le_mul' (hσ h _) (hτ h _)
    _ = ⨆ i, (σ i * τ i) E := rfl

/-- **The powers keep directed suprema** of monotone families. -/
theorem iSup_pow [Nonempty ι] {σ : ι → CfgSeries S} (hσ : Monotone σ) (n : ℕ) :
    (⨆ i, σ i) ^ n = ⨆ i, σ i ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact iSup_const.symm
  | succ n ih =>
    rw [pow_succ, ih, iSup_mul_iSup (fun _ _ h => pow_le_pow_of_le (hσ h) n) hσ]
    simp only [pow_succ]

/-- **The exponential keeps directed suprema** of monotone families. -/
theorem iSup_exp [Nonempty ι] {σ : ι → CfgSeries S} (hσ : Monotone σ) :
    exp (⨆ i, σ i) = ⨆ i, exp (σ i) := by
  ext E
  rw [exp_apply, iSup_apply]
  calc ∑' n : ℕ, ((n.factorial : ℝ≥0∞))⁻¹ * ((⨆ i, σ i) ^ n) E
      = ∑' n : ℕ, ⨆ i, ((n.factorial : ℝ≥0∞))⁻¹ * (σ i ^ n) E := tsum_congr fun n => by
        rw [iSup_pow hσ, iSup_apply, ENNReal.mul_iSup]
    _ = ⨆ i, ∑' n : ℕ, ((n.factorial : ℝ≥0∞))⁻¹ * (σ i ^ n) E :=
        tsum_iSup_of_monotone fun n _ _ h => mul_le_mul' le_rfl (pow_le_pow_of_le (hσ h) n E)
    _ = ⨆ i, exp (σ i) E := by simp_rw [exp_apply]

/-- **The expectation keeps directed suprema** of monotone families. -/
theorem iSup_expect (A : Set S) {Z : ι → CfgSeries S} (hZ : Monotone Z) :
    expect A (⨆ i, Z i) = ⨆ i, expect A (Z i) := by
  ext D
  rw [expect_apply, iSup_apply]
  calc ∑' K, (⨆ i, Z i) K * (expectCount A K D : ℝ≥0∞)
      = ∑' K, ⨆ i, Z i K * (expectCount A K D : ℝ≥0∞) := tsum_congr fun K => by
        rw [iSup_apply, ENNReal.iSup_mul]
    _ = ⨆ i, ∑' K, Z i K * (expectCount A K D : ℝ≥0∞) :=
        tsum_iSup_of_monotone fun K _ _ h => mul_le_mul' (hZ h K) le_rfl
    _ = ⨆ i, expect A (Z i) D := by simp_rw [expect_apply]

end CfgSeries

/-! ## The execution at 1 -/

namespace Series

variable {S : Type u} [DecidableEq S]

/-- **The execution at 1, over classes that do not depend on the weights**: the sum over the
classes of accepted interactions of the fixed lists of all configurations with the residual `D`
of the product of the weights of the instances over the number of automorphisms. -/
theorem execution_apply_eq (σ : Series S) (R : Set S) (D : Configuration S) :
    σ.execution R D =
      ∑' κ : {κ : Execution (Configuration.out (Symbol := S)) (· ∈ R) .closed //
          Configuration.mk (Execution.resolvent Configuration.out (· ∈ R) .closed κ) = D},
        ((Execution.rep Configuration.out (· ∈ R) .closed κ.1).instances.map σ).prod /
          (InstanceIso.autCard (Execution.rep Configuration.out (· ∈ R) .closed κ.1) : ℝ≥0∞) :=
  rfl

/-- The execution at 1 is monotone in the weights. -/
theorem execution_mono {σ τ : Series S} (h : σ ≤ τ) (R : Set S) :
    σ.execution R ≤ τ.execution R := fun D => by
  rw [execution_apply_eq, execution_apply_eq]
  refine tsum_le_tsum fun κ => ENNReal.div_le_div_right ?_ _
  exact List.prod_le_prod fun x _ => h x

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]

/-- **The execution at 1 keeps directed suprema** of monotone families. -/
theorem iSup_execution [Nonempty ι] {σ : ι → Series S} (hσ : Monotone σ) (R : Set S) :
    (⨆ i, σ i).execution R = ⨆ i, (σ i).execution R := by
  funext D
  rw [execution_apply_eq, iSup_apply]
  have hsup : (⨆ i, σ i) = fun E => ⨆ i, σ i E := funext fun E => iSup_apply
  have h : ∀ l : List (Configuration S),
      (l.map (⨆ i, σ i)).prod = ⨆ i, (l.map fun E => σ i E).prod := fun l => by
    rw [hsup]
    exact list_prod_iSup_of_monotone (fun E _ _ h => hσ h E) l
  simp_rw [h, ENNReal.iSup_div]
  exact tsum_iSup_of_monotone fun κ _ _ hij =>
    ENNReal.div_le_div_right (list_prod_monotone (fun E _ _ h => hσ h E) _ hij) _

/-! ## Restrictions to finite sets of configurations -/

omit [DecidableEq S] in
/-- The restrictions of a series to the finite sets of configurations grow with the sets. -/
theorem monotone_indicator_finset (σ : Series S) :
    Monotone fun F : Finset (Configuration S) => (F : Set (Configuration S)).indicator σ :=
  fun _ _ h => Set.indicator_le_indicator_of_subset (Finset.coe_subset.2 h) fun _ => zero_le

omit [DecidableEq S] in
/-- **A series is the supremum of its restrictions to the finite sets of configurations.** -/
theorem iSup_indicator_finset (σ : Series S) :
    ⨆ F : Finset (Configuration S), (F : Set (Configuration S)).indicator σ = σ := by
  classical
  funext E
  rw [iSup_apply]
  refine le_antisymm (iSup_le fun F => Set.indicator_le_self _ _ E) ?_
  refine le_iSup_of_le {E} ?_
  rw [Set.indicator_of_mem (by simp)]

end Series

namespace CfgSeries

variable {S : Type u} [DecidableEq S]

/-- **The exponential formula from finite restrictions**: if `E_A[e^σ] = e^{σ_A}` holds for the
restrictions of a series `σ` to the finite sets of configurations, it holds for `σ`, as both
sides keep directed suprema. -/
theorem expect_exp_of_indicator (σ : Series S) (A : Set S)
    (h : ∀ F : Finset (Configuration S),
      expect A (exp (ofSeries ((F : Set (Configuration S)).indicator σ))) =
        exp (ofSeries (Series.execution ((F : Set (Configuration S)).indicator σ) A))) :
    expect A (exp (ofSeries σ)) = exp (ofSeries (σ.execution A)) := by
  classical
  have hm := Series.monotone_indicator_finset σ
  calc expect A (exp (ofSeries σ))
      = expect A (exp (ofSeries
          (⨆ F : Finset (Configuration S), (F : Set (Configuration S)).indicator σ))) := by
        rw [Series.iSup_indicator_finset]
    _ = ⨆ F : Finset (Configuration S),
          expect A (exp (ofSeries ((F : Set (Configuration S)).indicator σ))) := by
        rw [ofSeries_iSup, iSup_exp fun _ _ h => ofSeries_le_ofSeries (hm h),
          iSup_expect A fun _ _ h => exp_mono (ofSeries_le_ofSeries (hm h))]
    _ = ⨆ F : Finset (Configuration S),
          exp (ofSeries (Series.execution ((F : Set (Configuration S)).indicator σ) A)) :=
        iSup_congr h
    _ = exp (ofSeries (Series.execution (⨆ F : Finset (Configuration S),
          (F : Set (Configuration S)).indicator σ) A)) := by
        rw [Series.iSup_execution hm, ofSeries_iSup,
          iSup_exp fun _ _ h => ofSeries_le_ofSeries (Series.execution_mono (hm h) A)]
    _ = exp (ofSeries (σ.execution A)) := by
        rw [Series.iSup_indicator_finset]

end CfgSeries

end Contraction.AtOne
