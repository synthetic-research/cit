import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Injectivity

/-!
# Real elements of the configuration algebra at 1

Paper III (Logic) at main 0e8f3800, the proof of Lemma 8.2 (LOG-126) through graded series: an
element of Paper II's configuration algebra over `ℝ` with nonnegative coefficients, read as a
series at 1 (`CfgSeries.ofReal`), gives each configuration its coefficient in `[0, ∞]`. On such
elements the reading keeps

* sums and multiples by nonnegative numbers (`CfgSeries.ofReal_add`, `CfgSeries.ofReal_sum`,
  `CfgSeries.ofReal_smul`, `CfgSeries.ofReal_algebraMap_mul`), and `0` and `1`;
* products: the product of the configuration algebra is the product of series at 1
  (`CfgSeries.ofReal_mul`), as both sum over the finitely many factorisations of a
  configuration (`coeff_mul_eq_sum`, `Configuration.finite_factorisations`);
* the expectation: Paper II's `E_A` is the expectation at 1 (`CfgSeries.ofReal_expectationMap`),
  as both count the closed solvable matchings of each configuration (`coeff_expectationMap`, from
  Paper II's Proposition 5.2, `expectationMap_ofFamily`).

Each of these operations keeps nonnegative coefficients (`coeff_mul_nonneg`,
`coeff_expectationMap_nonneg`).

Package declarations used: `expectationMap`, `expectationMap_ofFamily`,
`Configuration.ofFamily_family`, `expectCount`, `Configuration.finite_factorisations`,
`CfgSeries.mul_apply`, `CfgSeries.expect_apply`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open MonoidAlgebra (single)
open scoped ENNReal

universe u

variable {S : Type u}

/-! ## Coefficients -/

/-- The coefficient of a product, as a sum over the finitely many factorisations. -/
theorem coeff_mul_eq_sum (x y : ConfigurationAlgebra ℝ S) (E : Configuration S) :
    (x * y).coeff E =
      ∑ p ∈ (Configuration.finite_factorisations E).toFinset, x.coeff p.1 * y.coeff p.2 :=
  MonoidAlgebra.coeff_mul_antidiag x y E _ fun {_} => Set.Finite.mem_toFinset _

theorem coeff_mul_nonneg {x y : ConfigurationAlgebra ℝ S} (hx : ∀ E, 0 ≤ x.coeff E)
    (hy : ∀ E, 0 ≤ y.coeff E) (E : Configuration S) : 0 ≤ (x * y).coeff E := by
  rw [coeff_mul_eq_sum]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hx _) (hy _)

open Classical in
/-- **Paper II's expectation of a configuration counts its matchings** (Paper II's
Proposition 5.2): over `ℝ`, the coefficients of `E_A[C]` are the numbers of closed solvable
matchings on `A` of `C` with each residual. -/
theorem coeff_expectationMap_single (A : Set S) (C D : Configuration S) :
    (expectationMap ℝ A (single C 1)).coeff D = (expectCount A C D : ℝ) := by
  conv_lhs => rw [← Configuration.ofFamily_family C]
  rw [expectationMap_ofFamily, expectCount, MonoidAlgebra.coeff_sum, _root_.sum_apply,
    _root_.sum_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- The coefficients of Paper II's expectation: `E_A[x](D) = ∑_C x(C) n_C(D)`, with `n_C(D)` the
number of closed solvable matchings on `A` of `C` with the residual `D`. -/
theorem coeff_expectationMap (A : Set S) (x : ConfigurationAlgebra ℝ S) (D : Configuration S) :
    (expectationMap ℝ A x).coeff D =
      ∑ C ∈ x.coeff.support, x.coeff C * (expectCount A C D : ℝ) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum, map_sum, MonoidAlgebra.coeff_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun C _ => ?_
  have h : single C (x.coeff C) = x.coeff C • single C 1 := by
    rw [MonoidAlgebra.smul_single', mul_one]
  rw [h, map_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_expectationMap_single]

theorem coeff_expectationMap_nonneg (A : Set S) {x : ConfigurationAlgebra ℝ S}
    (hx : ∀ E, 0 ≤ x.coeff E) (D : Configuration S) : 0 ≤ (expectationMap ℝ A x).coeff D := by
  rw [coeff_expectationMap]
  exact Finset.sum_nonneg fun C _ => mul_nonneg (hx C) (Nat.cast_nonneg _)

/-- A rational multiple, through the algebra map. -/
theorem coeff_algebraMap_mul (q : ℚ) (y : ConfigurationAlgebra ℝ S) (E : Configuration S) :
    (algebraMap ℚ (ConfigurationAlgebra ℝ S) q * y).coeff E = (q : ℝ) * y.coeff E := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MonoidAlgebra.coeff_smul_apply,
    Rat.smul_def]

/-! ## Reading at 1 -/

namespace CfgSeries

/-- **An element of the configuration algebra over `ℝ`, read at 1**: each configuration gets its
coefficient in `[0, ∞]`. It is read for nonnegative coefficients. -/
noncomputable def ofReal (x : ConfigurationAlgebra ℝ S) : CfgSeries S :=
  fun E => ENNReal.ofReal (x.coeff E)

theorem ofReal_apply (x : ConfigurationAlgebra ℝ S) (E : Configuration S) :
    ofReal x E = ENNReal.ofReal (x.coeff E) :=
  rfl

theorem ofReal_zero : ofReal (0 : ConfigurationAlgebra ℝ S) = 0 := by
  ext E
  rw [ofReal_apply, MonoidAlgebra.coeff_zero, _root_.zero_apply, ENNReal.ofReal_zero, zero_apply]

theorem ofReal_one : ofReal (1 : ConfigurationAlgebra ℝ S) = 1 := by
  classical
  ext E
  rw [ofReal_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : E = 1
  · subst h
    rw [← single_one_one, single_apply_self]
    simp
  · rw [one_apply_of_ne h]
    simp [h]

theorem ofReal_add {x y : ConfigurationAlgebra ℝ S} (hx : ∀ E, 0 ≤ x.coeff E)
    (hy : ∀ E, 0 ≤ y.coeff E) : ofReal (x + y) = ofReal x + ofReal y := by
  ext E
  rw [ofReal_apply, MonoidAlgebra.coeff_add, _root_.add_apply, ENNReal.ofReal_add (hx E) (hy E),
    add_apply]
  rfl

theorem ofReal_sum {ι : Type*} (s : Finset ι) {f : ι → ConfigurationAlgebra ℝ S}
    (hf : ∀ i ∈ s, ∀ E, 0 ≤ (f i).coeff E) : ofReal (∑ i ∈ s, f i) = ∑ i ∈ s, ofReal (f i) := by
  ext E
  rw [ofReal_apply, MonoidAlgebra.coeff_sum, _root_.sum_apply,
    ENNReal.ofReal_sum_of_nonneg fun i hi => hf i hi E, sum_apply]
  rfl

theorem ofReal_smul {c : ℝ} (hc : 0 ≤ c) (x : ConfigurationAlgebra ℝ S) :
    ofReal (c • x) = ENNReal.ofReal c • ofReal x := by
  ext E
  rw [ofReal_apply, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc,
    smul_apply]
  rfl

theorem ofReal_algebraMap_mul {q : ℚ} (hq : 0 ≤ q) (y : ConfigurationAlgebra ℝ S) :
    ofReal (algebraMap ℚ (ConfigurationAlgebra ℝ S) q * y) = ENNReal.ofReal q • ofReal y := by
  ext E
  rw [ofReal_apply, coeff_algebraMap_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.2 hq), smul_apply]
  rfl

/-- **The product of the configuration algebra is the product of series at 1**, on elements with
nonnegative coefficients. -/
theorem ofReal_mul {x y : ConfigurationAlgebra ℝ S} (hx : ∀ E, 0 ≤ x.coeff E)
    (hy : ∀ E, 0 ≤ y.coeff E) : ofReal (x * y) = ofReal x * ofReal y := by
  ext E
  rw [ofReal_apply, coeff_mul_eq_sum,
    ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hx _) (hy _), mul_apply]
  simp_rw [ENNReal.ofReal_mul (hx _)]
  rw [← Finset.tsum_subtype]
  exact (Equiv.subtypeEquivRight
    (p := fun p => p ∈ (Configuration.finite_factorisations E).toFinset)
    (q := fun p : Configuration S × Configuration S => p.1 * p.2 = E)
    fun p => Set.Finite.mem_toFinset _).tsum_eq fun p => ofReal x p.1.1 * ofReal y p.1.2

/-- **Paper II's expectation is the expectation at 1**, on elements with nonnegative
coefficients. -/
theorem ofReal_expectationMap (A : Set S) {x : ConfigurationAlgebra ℝ S}
    (hx : ∀ E, 0 ≤ x.coeff E) : ofReal (expectationMap ℝ A x) = expect A (ofReal x) := by
  ext D
  rw [ofReal_apply, coeff_expectationMap,
    ENNReal.ofReal_sum_of_nonneg fun C _ => mul_nonneg (hx C) (Nat.cast_nonneg _), expect_apply]
  simp_rw [ENNReal.ofReal_mul (hx _), ENNReal.ofReal_natCast]
  refine (_root_.tsum_eq_sum fun C hC => ?_).symm
  rw [Finsupp.notMem_support_iff.1 hC, ENNReal.ofReal_zero, zero_mul]

end CfgSeries

end Contraction.AtOne
