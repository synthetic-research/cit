import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.RealElements
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Suprema
import TranscendentalSyntaxMathlib.Lists.AtOne.Graded.Values

/-!
# The exponential formula at 1, and Cfg as a compact closed category

Paper III (Logic) at main 0e8f3800, Lemma 8.2 (LOG-126), *the exponential formula at 1*: for
every series `σ` at 1 and every set `A` of symbols, `E_A[e^σ] = e^{σ_A}`
(`CfgSeries.expect_exp`), where `e^σ := ∑ σ^k / k!` is the exponential under the product of
series, `E_A` the expectation at 1 and `σ_A` the execution at 1 of Definition 2.5 (LOG-005).
With it, Theorem 8.3 (LOG-127) for the category `Cfg` of Definition 8.1 (LOG-125), on interfaces
read as finite types of signed ports, in one statement (`CalculusCfg.compactClosed`), the
composition law of (3) included: the exponential is a functor from `Prog` to `Cfg`
(`CalculusCfg.exponential_comp`, `CalculusCfg.exponentialFunctor`).

The proof of Lemma 8.2 is not the paper's count of interactions
(Appendix, proof of Lemma 8.2). It goes through graded series, where Paper III's
Definition 2.4 defines execution by the same identity, `σ_A := log E_A[e^σ]`
(`Contraction.hide`), and through Lemma 2.6 (LOG-006), execution commutes with taking values at
1 (`Series.valueAtOne_hide`):
* **values at 1 keep the operations** of graded series with nonnegative coefficients: products
  (`Series.valueAtOne_mul`), powers, the exponential (`Series.valueAtOne_seriesExp`) and Paper
  II's expectation (`Series.valueAtOne_expectation`), from the same facts for the coefficients
  (`Lists/AtOne/Cfg/RealElements.lean`);
* **a series at 1 with finitely many configurations is a value at 1**
  (`Series.exists_valueAtOne_eq_indicator`), so for it the formula is
  `E_A[e^{G(1)}] = E_A[e^G](1) = (e^{log E_A[e^G]})(1) = e^{G_A(1)} = e^{G(1)_A}`
  (`CfgSeries.expect_exp_valueAtOne`);
* **every series at 1 is the supremum of its restrictions to finite sets of configurations**,
  and both sides of the formula keep these suprema (`CfgSeries.expect_exp_of_indicator`,
  `Lists/AtOne/Cfg/Suprema.lean`).

The module is the bridge between the two models of the rules of execution, the series at 1
with execution (`Lists/AtOne/Prog/`) and the series at 1 under the product with the expectation
(`Lists/AtOne/Cfg/`), and the graded series of `Lists/AtOne/Graded/Values.lean`. No module of
`Lists/AtOne/Cfg/` reaches `Lists/Translation/`; of this folder `Values.lean` imports it, and this
module reaches it through `Values.lean` (`Series.valueAtOne_hide`).

Package declarations used: `Series.valueAtOne`, `Series.valueAtOne_hide`, `coeff_hide_nonneg`,
`Contraction.hide`, `Contraction.expectation`, `Contraction.coeff_expectation`,
`Contraction.seriesExp`, `Contraction.coeff_seriesExp`, `Contraction.coeff_pow_eq_zero_of_lt`,
`Contraction.seriesExp_seriesLog`, `Contraction.constantCoeff_expectation_seriesExp`,
`Contraction.constantCoeff_hide`, `CfgSeries.ofReal`, `CfgSeries.ofReal_mul`,
`CfgSeries.ofReal_expectationMap`, `CfgSeries.expect_exp_of_indicator`,
`SortedCfgSeries.executionRules`, `Prog.relabel_inl_comp`, and the declarations that
`CalculusCfg.compactClosed` collects.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open PowerSeries (coeff constantCoeff)
open Function (Embedding)
open CategoryTheory MonoidalCategory
open Contraction.Logic
open scoped ENNReal

universe u v

/-! ## Nonnegative coefficients -/

section Nonnegative

variable {S : Type u}

theorem powerSeries_coeff_mul_nonneg {F G : PowerSeries (ConfigurationAlgebra ℝ S)}
    (hF : ∀ n E, 0 ≤ (coeff n F).coeff E) (hG : ∀ n E, 0 ≤ (coeff n G).coeff E) (n : ℕ)
    (E : Configuration S) : 0 ≤ (coeff n (F * G)).coeff E := by
  rw [PowerSeries.coeff_mul, MonoidAlgebra.coeff_sum, _root_.sum_apply]
  exact Finset.sum_nonneg fun p _ => coeff_mul_nonneg (hF p.1) (hG p.2) E

theorem powerSeries_coeff_one_nonneg (n : ℕ) (E : Configuration S) :
    0 ≤ (coeff n (1 : PowerSeries (ConfigurationAlgebra ℝ S))).coeff E := by
  classical
  rw [PowerSeries.coeff_one]
  split_ifs
  · rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [MonoidAlgebra.coeff_zero, _root_.zero_apply]

theorem powerSeries_coeff_pow_nonneg {F : PowerSeries (ConfigurationAlgebra ℝ S)}
    (hF : ∀ n E, 0 ≤ (coeff n F).coeff E) (k : ℕ) : ∀ n E, 0 ≤ (coeff n (F ^ k)).coeff E := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact powerSeries_coeff_one_nonneg
  | succ k ih =>
    rw [pow_succ]
    exact powerSeries_coeff_mul_nonneg ih hF

theorem coeff_seriesExp_nonneg {F : PowerSeries (ConfigurationAlgebra ℝ S)} (hF0 : IsProgramme F)
    (hF : ∀ n E, 0 ≤ (coeff n F).coeff E) (n : ℕ) (E : Configuration S) :
    0 ≤ (coeff n (seriesExp F)).coeff E := by
  rw [coeff_seriesExp hF0, MonoidAlgebra.coeff_sum, _root_.sum_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [coeff_algebraMap_mul]
  exact mul_nonneg (Rat.cast_nonneg.2 (by positivity)) (powerSeries_coeff_pow_nonneg hF j n E)

theorem coeff_expectation_nonneg (A : Set S) {F : PowerSeries (ConfigurationAlgebra ℝ S)}
    (hF : ∀ n E, 0 ≤ (coeff n F).coeff E) (n : ℕ) (E : Configuration S) :
    0 ≤ (coeff n (expectation ℝ A F)).coeff E := by
  rw [coeff_expectation]
  exact coeff_expectationMap_nonneg A (hF n) E

end Nonnegative

/-! ## Values at 1 keep the operations -/

namespace Series

variable {S : Type u}

/-- The value at 1, under the product: the sum of the coefficients read at 1. -/
theorem ofSeries_valueAtOne (F : PowerSeries (ConfigurationAlgebra ℝ S)) :
    CfgSeries.ofSeries (valueAtOne F) = ∑' n, CfgSeries.ofReal (coeff n F) := by
  ext E
  rw [CfgSeries.tsum_apply]
  rfl

/-- **The value at 1 of a product is the product of the values**, for graded series with
nonnegative coefficients: the coefficients of degree `n` of `F G` are the products of those of
degrees `i` and `j` with `i + j = n`. -/
theorem valueAtOne_mul {F G : PowerSeries (ConfigurationAlgebra ℝ S)}
    (hF : ∀ n E, 0 ≤ (coeff n F).coeff E) (hG : ∀ n E, 0 ≤ (coeff n G).coeff E) :
    CfgSeries.ofSeries (valueAtOne (F * G)) =
      CfgSeries.ofSeries (valueAtOne F) * CfgSeries.ofSeries (valueAtOne G) := by
  have h : ∀ n, CfgSeries.ofReal (coeff n (F * G)) = ∑ p ∈ Finset.antidiagonal n,
      CfgSeries.ofReal (coeff p.1 F) * CfgSeries.ofReal (coeff p.2 G) := by
    intro n
    rw [PowerSeries.coeff_mul,
      CfgSeries.ofReal_sum _ fun p _ => coeff_mul_nonneg (hF p.1) (hG p.2)]
    exact Finset.sum_congr rfl fun p _ => CfgSeries.ofReal_mul (hF p.1) (hG p.2)
  rw [ofSeries_valueAtOne, ofSeries_valueAtOne, ofSeries_valueAtOne]
  simp_rw [h]
  rw [CfgSeries.tsum_antidiagonal
      (fun p => CfgSeries.ofReal (coeff p.1 F) * CfgSeries.ofReal (coeff p.2 G)),
    CfgSeries.tsum_prod, CfgSeries.tsum_mul]
  refine tsum_congr fun i => ?_
  rw [CfgSeries.mul_tsum]

theorem valueAtOne_one :
    CfgSeries.ofSeries (valueAtOne (1 : PowerSeries (ConfigurationAlgebra ℝ S))) = 1 := by
  rw [ofSeries_valueAtOne, tsum_eq_single 0 fun n hn => ?_]
  · rw [PowerSeries.coeff_zero_one, CfgSeries.ofReal_one]
  · rw [PowerSeries.coeff_one, ite_eq_right hn, CfgSeries.ofReal_zero]

theorem valueAtOne_pow {F : PowerSeries (ConfigurationAlgebra ℝ S)}
    (hF : ∀ n E, 0 ≤ (coeff n F).coeff E) (k : ℕ) :
    CfgSeries.ofSeries (valueAtOne (F ^ k)) = CfgSeries.ofSeries (valueAtOne F) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, valueAtOne_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, valueAtOne_mul (powerSeries_coeff_pow_nonneg hF k) hF, ih]

theorem ofReal_inv_factorial (j : ℕ) :
    ENNReal.ofReal (((1 / j.factorial : ℚ)) : ℝ) = (j.factorial : ℝ≥0∞)⁻¹ := by
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 j.factorial_pos), ENNReal.ofReal_natCast]

/-- **The value at 1 of an exponential is the exponential of the value**, for a graded series
without constant term and with nonnegative coefficients: `(e^F)(1) = e^{F(1)}`, with the
exponential of graded series (Definition 3.3 of Paper II) on the left and that of series under
the product on the right. -/
theorem valueAtOne_seriesExp {F : PowerSeries (ConfigurationAlgebra ℝ S)} (hF0 : IsProgramme F)
    (hF : ∀ n E, 0 ≤ (coeff n F).coeff E) :
    CfgSeries.ofSeries (valueAtOne (seriesExp F)) =
      CfgSeries.exp (CfgSeries.ofSeries (valueAtOne F)) := by
  have hpow := powerSeries_coeff_pow_nonneg hF
  have h : ∀ n, CfgSeries.ofReal (coeff n (seriesExp F)) =
      ∑' j, (j.factorial : ℝ≥0∞)⁻¹ • CfgSeries.ofReal (coeff n (F ^ j)) := by
    intro n
    have hnn : ∀ j ∈ Finset.range (n + 1), ∀ E,
        0 ≤ (algebraMap ℚ (ConfigurationAlgebra ℝ S) (1 / j.factorial) *
          coeff n (F ^ j)).coeff E := by
      intro j _ E
      rw [coeff_algebraMap_mul]
      exact mul_nonneg (Rat.cast_nonneg.2 (by positivity)) (hpow j n E)
    have hzero : ∀ j ∉ Finset.range (n + 1),
        (j.factorial : ℝ≥0∞)⁻¹ • CfgSeries.ofReal (coeff n (F ^ j)) = 0 := by
      intro j hj
      have hnj : n < j := by
        rw [Finset.mem_range] at hj
        omega
      rw [coeff_pow_eq_zero_of_lt hF0 hnj, CfgSeries.ofReal_zero, smul_zero]
    rw [coeff_seriesExp hF0, CfgSeries.ofReal_sum _ hnn, _root_.tsum_eq_sum hzero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [CfgSeries.ofReal_algebraMap_mul (by positivity), ofReal_inv_factorial]
  rw [ofSeries_valueAtOne (seriesExp F)]
  simp_rw [h]
  rw [CfgSeries.tsum_comm, CfgSeries.exp]
  refine tsum_congr fun j => ?_
  rw [CfgSeries.tsum_smul, ← ofSeries_valueAtOne, valueAtOne_pow hF]

/-- **The value at 1 of Paper II's expectation is the expectation at 1 of the value**, for
graded series with nonnegative coefficients. -/
theorem valueAtOne_expectation (A : Set S) {F : PowerSeries (ConfigurationAlgebra ℝ S)}
    (hF : ∀ n E, 0 ≤ (coeff n F).coeff E) :
    CfgSeries.ofSeries (valueAtOne (expectation ℝ A F)) =
      CfgSeries.expect A (CfgSeries.ofSeries (valueAtOne F)) := by
  rw [ofSeries_valueAtOne, ofSeries_valueAtOne, CfgSeries.expect_tsum]
  refine tsum_congr fun n => ?_
  rw [coeff_expectation, CfgSeries.ofReal_expectationMap A (hF n)]

/-- **A series at 1 with finitely many configurations is the value at 1 of a graded series**
without constant term and with nonnegative coefficients: the restriction of `σ` to a finite set
`F` of configurations. A finite weight `σ(E)` is the coefficient of `E` in degree 1, and the
weight `∞` the sum of the coefficients `1` in all degrees `n ≥ 1`. -/
theorem exists_valueAtOne_eq_indicator (σ : Series S) (F : Finset (Configuration S)) :
    ∃ G : PowerSeries (ConfigurationAlgebra ℝ S), IsProgramme G ∧
      (∀ n E, 0 ≤ (coeff n G).coeff E) ∧
      valueAtOne G = (F : Set (Configuration S)).indicator σ := by
  classical
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → Configuration S → ℝ, c = fun n E =>
      if n = 0 then 0 else if σ E = ∞ then 1 else if n = 1 then (σ E).toReal else 0 :=
    ⟨_, rfl⟩
  have hc0 : ∀ E, c 0 E = 0 := fun E => by rw [hcdef]; simp
  have hctop : ∀ n E, σ E = ∞ → c n E = if n = 0 then 0 else 1 := by
    intro n E hE
    rw [hcdef]
    simp only [hE]
    split_ifs <;> simp_all
  have hcfin : ∀ n E, σ E ≠ ∞ → c n E = if n = 1 then (σ E).toReal else 0 := by
    intro n E hE
    rw [hcdef]
    simp only [hE]
    split_ifs <;> simp_all
  have hc : ∀ n E, 0 ≤ c n E := by
    intro n E
    by_cases hE : σ E = ∞
    · rw [hctop n E hE]
      split_ifs <;> norm_num
    · rw [hcfin n E hE]
      split_ifs
      exacts [ENNReal.toReal_nonneg, le_rfl]
  obtain ⟨G, hGdef⟩ : ∃ G : PowerSeries (ConfigurationAlgebra ℝ S),
      G = PowerSeries.mk fun n => ∑ E ∈ F, MonoidAlgebra.single E (c n E) :=
    ⟨_, rfl⟩
  have hG : ∀ n D, (coeff n G).coeff D = if D ∈ F then c n D else 0 := by
    intro n D
    rw [hGdef, PowerSeries.coeff_mk, MonoidAlgebra.coeff_sum, _root_.sum_apply]
    simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_ite_eq]
  refine ⟨G, ?_, fun n E => ?_, ?_⟩
  · show constantCoeff G = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hGdef, PowerSeries.coeff_mk]
    exact Finset.sum_eq_zero fun E _ => by rw [hc0, MonoidAlgebra.single_zero]
  · rw [hG]
    split_ifs
    exacts [hc n E, le_rfl]
  · funext D
    change ∑' n, ENNReal.ofReal ((coeff n G).coeff D) = _
    simp_rw [hG]
    by_cases hD : D ∈ F
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hD)]
      simp_rw [ite_eq_left hD]
      by_cases hσ : σ D = ∞
      · have h1 : ∀ n, ENNReal.ofReal (c n D) = if n = 0 then 0 else 1 := by
          intro n
          rw [hctop n D hσ]
          split_ifs <;> simp
        simp_rw [h1]
        rw [hσ]
        have hle : ∑' _ : ℕ, (1 : ℝ≥0∞) ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ≥0∞) else 1) := by
          have h := tsum_comp_le_tsum_of_injective Nat.succ_injective
            (fun n : ℕ => if n = 0 then (0 : ℝ≥0∞) else 1)
          simpa using h
        rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hle
        exact top_le_iff.1 hle
      · have h1 : ∀ n, ENNReal.ofReal (c n D) = if n = 1 then σ D else 0 := by
          intro n
          rw [hcfin n D hσ]
          split_ifs <;> simp [ENNReal.ofReal_toReal hσ]
        simp_rw [h1]
        exact tsum_ite_eq 1 fun _ => σ D
    · rw [Set.indicator_of_notMem (by simpa using hD)]
      simp [hD]

end Series

/-! ## The exponential formula at 1 -/

namespace CfgSeries

variable {S : Type u} [DecidableEq S]

/-- The exponential formula at 1 for the value at 1 of a graded series without constant term and
with nonnegative coefficients `G`: `E_A[e^{G(1)}] = E_A[e^G](1) = (e^{G_A})(1) = e^{G_A(1)}`, with
`G_A = log E_A[e^G]` (Paper III's Definition 2.4) and `G_A(1) = G(1)_A` (Lemma 2.6). -/
theorem expect_exp_valueAtOne (A : Set S) {G : PowerSeries (ConfigurationAlgebra ℝ S)}
    (hG0 : IsProgramme G) (hG : ∀ n E, 0 ≤ (coeff n G).coeff E) :
    expect A (exp (ofSeries (Series.valueAtOne G))) =
      exp (ofSeries ((Series.valueAtOne G).execution A)) := by
  rw [← Series.valueAtOne_seriesExp hG0 hG,
    ← Series.valueAtOne_expectation A (coeff_seriesExp_nonneg hG0 hG),
    ← seriesExp_seriesLog (constantCoeff_expectation_seriesExp A hG0),
    ← Series.valueAtOne_hide G hG0 hG A]
  exact Series.valueAtOne_seriesExp (constantCoeff_hide A hG0) (coeff_hide_nonneg G hG0 hG A)

/-- **The exponential formula at 1** (Paper III at main 0e8f3800, Lemma 8.2, LOG-126): for every
series `σ` at 1 and every set `A` of symbols, `E_A[e^σ] = e^{σ_A}`, with the exponential under
the product of series, the expectation at 1 on `A`, and the execution at 1 of Definition 2.5
(LOG-005). For a series with finitely many configurations it is `expect_exp_valueAtOne`, as
such a series is a value at 1 (`Series.exists_valueAtOne_eq_indicator`); every series is the
supremum of its restrictions to finite sets of configurations, and both sides keep these
suprema (`expect_exp_of_indicator`). -/
theorem expect_exp (σ : Series S) (A : Set S) :
    expect A (exp (ofSeries σ)) = exp (ofSeries (σ.execution A)) :=
  expect_exp_of_indicator σ A fun F => by
    obtain ⟨G, hG0, hG, hGσ⟩ := Series.exists_valueAtOne_eq_indicator σ F
    rw [← hGσ]
    exact expect_exp_valueAtOne A hG0 hG

end CfgSeries

namespace SortedCfgSeries

variable {Γ α : Type u}

/-- **Execution in `Cfg` of an exponential is the exponential of the execution** (Lemma 8.2 on
sorted series): the expectation on the heads in `R` of `e^σ` is `e^{σ_R}`. -/
theorem execute_exp (R : Set α) (σ : SortedSeries Γ α) :
    execute R (exp σ) = exp (SortedSeries.execute R σ) := by
  classical
  apply ext
  rw [execute_val, exp_val, exp_val, SortedSeries.execute_val]
  exact CfgSeries.expect_exp σ.1 (Sum.inl '' R)

end SortedCfgSeries

/-! ## The exponential is a functor -/

namespace CalculusCfg

open CalculusProg

variable {Γ : Type u}

/-- **`e^{(f + g)_S} = e^g ∘ e^f`** (Paper III at main 0e8f3800, Theorem 8.3 (3), LOG-127), from
Lemma 8.2 (LOG-126): placed in `(R ⊕ Q) ⊕ S`, the exponential of the execution on `S` of the
two morphisms of `Prog` is the expectation on `S` of the product of their exponentials, which is
their composite in `Cfg`. -/
theorem exponential_comp {R S Q : CalculusProg Γ} (f : R ⟶ S) (g : S ⟶ Q) :
    exponential (f ≫ g) = exponential f ≫ exponential g := by
  apply Prog.hom_ext
  apply ExecutionRules.relabel_injective (Series := SortedCfgSeries Γ)
    (Embedding.inl :
      R.toCfg.ports ⊕ Q.toCfg.ports ↪ (R.toCfg.ports ⊕ Q.toCfg.ports) ⊕ S.toCfg.ports)
  have hx : ∀ (T : Set ((R.ports ⊕ Q.ports) ⊕ S.ports))
      (σ : SortedSeries Γ ((R.ports ⊕ Q.ports) ⊕ S.ports)),
      ExecutionRules.execute T (SortedCfgSeries.exp σ) =
        SortedCfgSeries.exp (ExecutionRules.execute T σ) :=
    SortedCfgSeries.execute_exp
  rw [Prog.comp_def (exponential f) (exponential g), Prog.relabel_inl_comp]
  show (ExecutionRules.relabel
      (Embedding.inl : R.ports ⊕ Q.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports)
      (SortedCfgSeries.exp (f ≫ g).series) :
        SortedCfgSeries Γ ((R.ports ⊕ Q.ports) ⊕ S.ports)) =
    ExecutionRules.execute (Set.range Sum.inr)
      (ExecutionRules.relabel (Prog.leftIn R S Q) (SortedCfgSeries.exp f.series) +
        ExecutionRules.relabel (Prog.rightIn R S Q) (SortedCfgSeries.exp g.series))
  rw [← SortedCfgSeries.exp_relabel, Prog.comp_def f g, Prog.relabel_inl_comp]
  show SortedCfgSeries.exp (ExecutionRules.execute (Set.range Sum.inr)
      (ExecutionRules.relabel (Prog.leftIn R S Q) f.series +
        ExecutionRules.relabel (Prog.rightIn R S Q) g.series)) = _
  rw [← hx, map_add, SortedCfgSeries.exp_relabel, SortedCfgSeries.exp_relabel]

/-- **The exponential is a functor** from `Prog` to `Cfg` (Paper III at main 0e8f3800,
Theorem 8.3 (3), LOG-127), on interfaces read as finite types of signed ports, which are the same
interfaces in both (`CalculusProg.toCfg`): it keeps the identities (`exponential_id`) and the
composites (`exponential_comp`). -/
noncomputable def exponentialFunctor (Γ : Type u) : CalculusProg Γ ⥤ CalculusCfg Γ where
  obj R := R.toCfg
  map f := exponential f
  map_id R := exponential_id R
  map_comp f g := exponential_comp f g

/-! ## Theorem 8.3 -/

/-- **Theorem 8.3 of Paper III** (Paper III at main 0e8f3800, Theorem 8.3, LOG-127), for the
category `Cfg` of Definition 8.1 (LOG-125) on interfaces read as finite types of signed ports,
with term symbols in `Γ`:
* Definition 8.1: the composite is `E_S[Z · Z']`, the identity is `e^{w_R}`, the tensor product
  is `Z · Z'`, and the morphisms are those of `Prog`, the same series;
* (1) with the instances `symmetricCategory` and `rigidCategory`, `Cfg` is compact closed, and
  its structure maps are the exponentials of those of `Prog`;
* (2) composition and the tensor product keep all sums, also infinite ones, and all multiples by
  numbers in `[0, ∞]`, in each argument; the zero series is a zero morphism; the scalars compose
  by the product, and `id_I = [ ]`;
* (3) `e^{(f + g)_S} = e^g ∘ e^f`, by Lemma 8.2 (LOG-126), `e^{w_R} = id_R` (the first structure
  map of (1)) and `e^{f + h} = e^f ⊗ e^h`, so that the exponential is a functor
  (`exponentialFunctor`) that keeps the tensor product and the structure maps;
* (4) the exponential is injective on the morphisms with finite weights and on the morphisms
  with one output; for a symbol `nil` of the terms, the points `f := ∞ [a⁺]` and
  `f' := f + [a⁺, a⁺]` of `{a}`, with the sign `+` and `a⁺ := a⁺(nil)`, have `e^f = e^{f'}`, and
  `f ≠ f'`. -/
theorem compactClosed :
    (∀ (R S Q : CalculusCfg Γ) (f : R ⟶ S) (g : S ⟶ Q),
      (ExecutionRules.relabel Embedding.inl (f ≫ g).series).val =
        CfgSeries.expect (Sum.inl '' Set.range Sum.inr)
          ((ExecutionRules.relabel (Prog.leftIn R S Q) f.series).val *
            (ExecutionRules.relabel (Prog.rightIn R S Q) g.series).val)) ∧
    (∀ R : CalculusProg Γ,
      Prog.Hom.series (𝟙 R.toCfg) = SortedCfgSeries.exp (Prog.Hom.series (𝟙 R))) ∧
    (∀ (R S R' S' : CalculusCfg Γ) (f : R ⟶ S) (g : R' ⟶ S'),
      (f ⊗ₘ g).series.val =
        (ExecutionRules.relabel (Embedding.sumMap Embedding.inl Embedding.inl) f.series).val *
          (ExecutionRules.relabel (Embedding.sumMap Embedding.inr Embedding.inr) g.series).val) ∧
    (∀ (R S : CalculusProg Γ) (f : R.toCfg ⟶ S.toCfg),
      (homEquiv R S f).series.1 = CfgSeries.toSeries f.series.val) ∧
    (∀ R S Q : CalculusProg Γ,
      exponential (𝟙 R) = 𝟙 R.toCfg ∧
      exponential (α_ R S Q).hom = (α_ R.toCfg S.toCfg Q.toCfg).hom ∧
      exponential (α_ R S Q).inv = (α_ R.toCfg S.toCfg Q.toCfg).inv ∧
      exponential (λ_ R).hom = (λ_ R.toCfg).hom ∧ exponential (λ_ R).inv = (λ_ R.toCfg).inv ∧
      exponential (ρ_ R).hom = (ρ_ R.toCfg).hom ∧ exponential (ρ_ R).inv = (ρ_ R.toCfg).inv ∧
      exponential (β_ R S).hom = (β_ R.toCfg S.toCfg).hom ∧
      exponential (η_ R Rᘁ) = η_ R.toCfg R.toCfgᘁ ∧
      exponential (ε_ R Rᘁ) = ε_ R.toCfg R.toCfgᘁ ∧
      exponential (η_ ᘁR R) = η_ ᘁR.toCfg R.toCfg ∧
      exponential (ε_ ᘁR R) = ε_ ᘁR.toCfg R.toCfg) ∧
    (∀ (X Y Z : CalculusCfg Γ) (ι : Type v) (f : X ⟶ Y) (g : ι → (Y ⟶ Z)),
      f ≫ sum g = sum fun i => f ≫ g i) ∧
    (∀ (X Y Z : CalculusCfg Γ) (ι : Type v) (f : ι → (X ⟶ Y)) (g : Y ⟶ Z),
      sum f ≫ g = sum fun i => f i ≫ g) ∧
    (∀ (X Y Z : CalculusCfg Γ) (c : ℝ≥0∞) (f : X ⟶ Y) (g : Y ⟶ Z),
      f ≫ smul c g = smul c (f ≫ g) ∧ smul c f ≫ g = smul c (f ≫ g)) ∧
    (∀ (X Y X' Y' : CalculusCfg Γ) (ι : Type v) (f : X ⟶ Y) (g : ι → (X' ⟶ Y')),
      f ⊗ₘ sum g = sum fun i => f ⊗ₘ g i) ∧
    (∀ (X Y X' Y' : CalculusCfg Γ) (ι : Type v) (f : ι → (X ⟶ Y)) (g : X' ⟶ Y'),
      sum f ⊗ₘ g = sum fun i => f i ⊗ₘ g) ∧
    (∀ (X Y X' Y' : CalculusCfg Γ) (c : ℝ≥0∞) (f : X ⟶ Y) (g : X' ⟶ Y'),
      f ⊗ₘ smul c g = smul c (f ⊗ₘ g) ∧ smul c f ⊗ₘ g = smul c (f ⊗ₘ g)) ∧
    (∀ (X Y Z : CalculusCfg Γ) (f : X ⟶ Y), f ≫ zero Y Z = zero X Z) ∧
    (∀ (X Y Z : CalculusCfg Γ) (g : Y ⟶ Z), zero X Y ≫ g = zero X Z) ∧
    (∀ s s' : (Prog.unit : CalculusCfg Γ) ⟶ Prog.unit,
      (s ≫ s').series.val = s.series.val * s'.series.val) ∧
    (Prog.Hom.series (𝟙 (Prog.unit : CalculusCfg Γ))).val = 1 ∧
    (∀ (R S Q : CalculusProg Γ) (f : R ⟶ S) (g : S ⟶ Q),
      exponential (f ≫ g) = exponential f ≫ exponential g) ∧
    (∀ (R S R' S' : CalculusProg Γ) (f : R ⟶ S) (g : R' ⟶ S'),
      exponential (f ⊗ₘ g) =
        (exponential f ⊗ₘ exponential g : R.toCfg ⊗ R'.toCfg ⟶ S.toCfg ⊗ S'.toCfg)) ∧
    (∀ (R S : CalculusProg Γ) (f f' : R ⟶ S), (∀ E, f'.series.1 E ≠ ∞) →
      exponential f = exponential f' → f = f') ∧
    (∀ (R S : CalculusProg Γ) (f f' : R ⟶ S), OneOutput f → OneOutput f' →
      exponential f = exponential f' → f = f') ∧
    (∀ nil : Γ,
      exponential (witness nil) = exponential (witness' nil) ∧ witness nil ≠ witness' nil) :=
  ⟨fun _ _ _ f g => relabel_inl_comp_val f g, id_eq_exponential,
    fun _ _ _ _ f g => tensorHom_val f g, fun _ _ f => homEquiv_series_val f,
    exponential_structure, fun _ _ _ _ f g => comp_sum f g, fun _ _ _ _ f g => sum_comp f g,
    fun _ _ _ c f g => ⟨comp_smul c f g, smul_comp c f g⟩,
    fun _ _ _ _ _ f g => tensorHom_sum f g, fun _ _ _ _ _ f g => sum_tensorHom f g,
    fun _ _ _ _ c f g => ⟨tensorHom_smul c f g, smul_tensorHom c f g⟩,
    fun _ _ _ f => comp_zero f, fun _ _ _ g => zero_comp g, comp_val_of_unit, id_unit_val,
    fun _ _ _ f g => exponential_comp f g, fun _ _ _ _ f g => exponential_tensorHom f g,
    fun _ _ _ _ hf' h => exponential_injective_of_ne_top hf' h,
    fun _ _ _ _ hf hf' h => exponential_injective_of_oneOutput hf hf' h, exponential_witness⟩

end CalculusCfg

end Contraction.AtOne
