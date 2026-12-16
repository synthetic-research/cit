import TranscendentalSyntaxMathlib.Algebra.PowerSeries
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Operator
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Series

/-!
# Expectation and hiding

The contraction paper at a38b294d, Section 5: Definition 5.1 (expectation and hiding),
Proposition 5.2 (expectation of a configuration) and Theorem 5.3 (a conditional expectation).

* **Definition 5.1.** The expectation over `A` is `E_A = π_A e^{D_A}` (`expectationMap` on the
  configuration algebra, `expectation` on series, coefficientwise), and the hiding of `A` in a
  programme `S` is `H_A(S) = log E_A[e^S]` (`hide`). A series is `A`-free (`IsFreeSeries`) when
  its coefficients are.
* **Proposition 5.2.** `E_A` is linear over `k[[z]]` (`expectation_map_mul`) and keeps the degree in
  `z` (`coeff_expectation`); `E_A[1] = 1` (`expectation_one`); `E_A[C] = ∑ C/M` over the closed
  solvable matchings on `A` (`expectationMap_ofFamily`); `E_A[e^S]` has constant term `1`
  (`constantCoeff_expectation_seriesExp`), so `H_A(S)` is a programme (`constantCoeff_hide`) of
  `A`-free series (`isFreeSeries_hide`).
* **Theorem 5.3.** (1) `E_A[G] = G` for `A`-free `G` (`expectation_of_isFreeSeries`) and `E_A[F]`
  is `A`-free (`isFreeSeries_expectation`); (2) `E_A[F G] = E_A[F] G` for `A`-free `G`
  (`expectation_mul_of_isFreeSeries`); (3) `E_B[E_A[F]] = E_{A ∪ B}[F]`
  (`expectation_expectation`). The proof of (3) is the paper's: first for disjoint `A` and `B`
  (`expectationMap_comp_of_disjoint`), then in general, since on `A`-free elements `D_B` acts as
  `D_{B \ A}` and `π_B` as `π_{B \ A}`.
-/

namespace Contraction

open TranscendentalSyntax Configuration PowerSeries
open MonoidAlgebra (single)

universe u

variable {Symbol : Type u} (k : Type*) [Field k]

/-! ## On the configuration algebra -/

/-- The expectation over `A` on the configuration algebra: `E_A = π_A e^{D_A}` (Definition 5.1). -/
noncomputable def expectationMap (A : Set Symbol) : Module.End k (ConfigurationAlgebra k Symbol) :=
  closureMap k A * locExp (contraction k A)

variable {k}

theorem single_mem_freeSubmodule {A : Set Symbol} {C : Configuration Symbol} (hC : C.Free A) :
    single C (1 : k) ∈ freeSubmodule k A :=
  Submodule.subset_span ⟨C, hC, rfl⟩

theorem one_mem_freeSubmodule (A : Set Symbol) :
    (1 : ConfigurationAlgebra k Symbol) ∈ freeSubmodule k A :=
  single_mem_freeSubmodule (free_one A)

/-- **Theorem 5.3(1)**, on the configuration algebra: `E_A` fixes `A`-free elements. -/
theorem expectationMap_of_mem_free {A : Set Symbol} {x : ConfigurationAlgebra k Symbol}
    (hx : x ∈ freeSubmodule k A) : expectationMap k A x = x := by
  rw [expectationMap, Module.End.mul_apply, locExp_apply_of_apply_eq_zero
    (locallyNilpotent_contraction k A) (contraction_eq_zero_of_mem_free k hx)]
  exact closure_eq_self_iff.2 hx

/-- **Theorem 5.3(1)**, on the configuration algebra: `E_A` takes values in the `A`-free
elements. -/
theorem expectationMap_mem_free (A : Set Symbol) (x : ConfigurationAlgebra k Symbol) :
    expectationMap k A x ∈ freeSubmodule k A := by
  rw [expectationMap, Module.End.mul_apply]
  exact closure_mem_free A _

/-- **Theorem 5.3(2)**, on the configuration algebra: `E_A (x g) = E_A(x) g` for `A`-free `g`. -/
theorem expectationMap_mul_of_mem_free {A : Set Symbol} (x : ConfigurationAlgebra k Symbol)
    {g : ConfigurationAlgebra k Symbol} (hg : g ∈ freeSubmodule k A) :
    expectationMap k A (x * g) = expectationMap k A x * g := by
  have hcomm : Commute (LinearMap.mulRight k g) (contraction k A) := by
    refine LinearMap.ext fun y => ?_
    simp only [Module.End.mul_apply, LinearMap.mulRight_apply]
    exact (contraction_mul_of_mem_free k y hg).symm
  have h : locExp (contraction k A) (x * g) = locExp (contraction k A) x * g :=
    (LinearMap.congr_fun (locExp_comm (locallyNilpotent_contraction k A) hcomm) x).symm
  rw [expectationMap, Module.End.mul_apply, Module.End.mul_apply, h]
  simp only [closureMap, AlgHom.toLinearMap_apply, map_mul, closure_eq_self_iff.2 hg]

theorem isLiteralOn_diff {A B : Set Symbol} {x : Item Symbol} :
    IsLiteralOn (B \ A) x ↔ IsLiteralOn B x ∧ ¬ IsLiteralOn A x := by
  cases x <;> simp [IsLiteralOn]

theorem free_diff_iff {A B : Set Symbol} {C : Configuration Symbol} (hC : C.Free A) :
    C.Free (B \ A) ↔ C.Free B := by
  have hC' : ∀ i, ¬ IsLiteralOn A (C.family i) := by
    rw [← free_ofFamily, ofFamily_family]
    exact hC
  rw [← ofFamily_family C, free_ofFamily, free_ofFamily]
  simp only [isLiteralOn_diff, not_and, not_not]
  exact ⟨fun h i hB => hC' i (h i hB), fun h i hB => absurd hB (h i)⟩

/-- On `A`-free elements, `π_B` acts as `π_{B \ A}`. -/
theorem closure_apply_eq_of_mem_free {A B : Set Symbol} {x : ConfigurationAlgebra k Symbol}
    (hx : x ∈ freeSubmodule k A) : closure k B x = closure k (B \ A) x := by
  rw [freeSubmodule] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨C, hC, rfl⟩ := hy
      by_cases h : C.Free B
      · rw [closure_single_of_free h, closure_single_of_free ((free_diff_iff hC).2 h)]
      · rw [closure_single_of_not_free h, closure_single_of_not_free (mt (free_diff_iff hC).1 h)]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- On `A`-free elements, `e^{D_B}` acts as `e^{D_{B \ A}}`. -/
theorem locExp_contraction_apply_eq_of_mem_free {A B : Set Symbol}
    {x : ConfigurationAlgebra k Symbol} (hx : x ∈ freeSubmodule k A) :
    locExp (contraction k B) x = locExp (contraction k (B \ A)) x :=
  locExp_apply_congr (locallyNilpotent_contraction k B) (locallyNilpotent_contraction k (B \ A))
    fun n => (contraction_pow_apply_eq_of_mem_free k hx n).1

/-- `e^{D_B}` keeps `A`-free elements `A`-free. -/
theorem locExp_contraction_mem_free {A B : Set Symbol} {x : ConfigurationAlgebra k Symbol}
    (hx : x ∈ freeSubmodule k A) : locExp (contraction k B) x ∈ freeSubmodule k A := by
  obtain ⟨n, hn⟩ := locallyNilpotent_contraction k B x
  rw [locExp_apply (locallyNilpotent_contraction k B) hn, expSum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (contraction_pow_apply_eq_of_mem_free k hx i).2

/-- On `A`-free elements, `E_B` acts as `E_{B \ A}`. -/
theorem expectationMap_apply_eq_of_mem_free {A B : Set Symbol} {x : ConfigurationAlgebra k Symbol}
    (hx : x ∈ freeSubmodule k A) : expectationMap k B x = expectationMap k (B \ A) x := by
  rw [expectationMap, expectationMap, Module.End.mul_apply, Module.End.mul_apply,
    locExp_contraction_apply_eq_of_mem_free hx]
  exact closure_apply_eq_of_mem_free (locExp_contraction_mem_free hx)

/-- **Theorem 5.3(3)** for disjoint `A` and `B`, on the configuration algebra. -/
theorem expectationMap_comp_of_disjoint [CharZero k] {A B : Set Symbol} (hAB : Disjoint A B) :
    expectationMap k B * expectationMap k A = expectationMap k (A ∪ B) := by
  have hcomm : locExp (contraction k B) * closureMap k A =
      closureMap k A * locExp (contraction k B) :=
    (locExp_comm (locallyNilpotent_contraction k B) (closure_comp_contraction k hAB)).symm
  have hexp : locExp (contraction k B) * locExp (contraction k A) =
      locExp (contraction k (A ∪ B)) := by
    rw [contraction_union k hAB, add_comm, locExp_add_of_commute
      (locallyNilpotent_contraction k B) (locallyNilpotent_contraction k A) (contraction_comm k B A)]
  have hcl : closureMap k B * closureMap k A = closureMap k (Symbol := Symbol) (A ∪ B) := by
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, Set.union_comm]
    simp only [closureMap, AlgHom.toLinearMap_apply]
    rw [← AlgHom.comp_apply, closure_comp_closure]
  calc expectationMap k B * expectationMap k A
      = closureMap k B * (locExp (contraction k B) * closureMap k A) *
          locExp (contraction k A) := by
        simp only [expectationMap, mul_assoc]
    _ = closureMap k B * closureMap k A *
          (locExp (contraction k B) * locExp (contraction k A)) := by
        rw [hcomm]
        simp only [mul_assoc]
    _ = expectationMap k (A ∪ B) := by
        rw [hcl, hexp]
        rfl

/-- **Theorem 5.3(3)**, on the configuration algebra: `E_B E_A = E_{A ∪ B}`. -/
theorem expectationMap_comp [CharZero k] (A B : Set Symbol) :
    expectationMap k B * expectationMap k A = expectationMap k (Symbol := Symbol) (A ∪ B) := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, expectationMap_apply_eq_of_mem_free (expectationMap_mem_free A x),
    ← Module.End.mul_apply, expectationMap_comp_of_disjoint Set.disjoint_sdiff_right,
    Set.union_sdiff_self]

open Classical in
/-- **Proposition 5.2.** `E_A[C] = ∑ C/M` over the closed solvable matchings on `A`. -/
theorem expectationMap_ofFamily [CharZero k] (A : Set Symbol) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : ι → Item Symbol) :
    expectationMap k A (single (ofFamily e) 1) =
      ∑ M ∈ solvableMatchings A e with IsClosed A e M, single (residual e M) 1 := by
  rw [expectationMap, Module.End.mul_apply, locExp_contraction_ofFamily, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [closureMap, AlgHom.toLinearMap_apply]
  by_cases h : IsClosed A e M
  · simp only [h, ↓reduceIte]
    exact closure_single_of_free (free_residual_iff_isClosed.2 h) 1
  · simp only [h, ↓reduceIte]
    exact closure_single_of_not_free (mt free_residual_iff_isClosed.1 h) 1

/-! ## On series -/

variable (k)

/-- **Definition 5.1.** The *expectation over `A`* of a series, coefficientwise. -/
noncomputable def expectation (A : Set Symbol) :
    PowerSeries (ConfigurationAlgebra k Symbol) →ₗ[k] PowerSeries (ConfigurationAlgebra k Symbol) :=
  coeffwise (expectationMap k A)

/-- An `A`-*free series*: a series whose coefficients are `A`-free. -/
def IsFreeSeries (A : Set Symbol) (F : PowerSeries (ConfigurationAlgebra k Symbol)) : Prop :=
  ∀ n, coeff n F ∈ freeSubmodule k A

/-- **Definition 5.1.** The *hiding* of `A` in a programme `S`: `H_A(S) = log E_A[e^S]`. -/
noncomputable def hide [CharZero k] (A : Set Symbol)
    (S : PowerSeries (ConfigurationAlgebra k Symbol)) : PowerSeries (ConfigurationAlgebra k Symbol) :=
  seriesLog (expectation k A (seriesExp S))

variable {k}

/-- **Proposition 5.2.** The expectation keeps the degree in `z`. -/
theorem coeff_expectation (A : Set Symbol) (F : PowerSeries (ConfigurationAlgebra k Symbol))
    (n : ℕ) : coeff n (expectation k A F) = expectationMap k A (coeff n F) :=
  coeff_coeffwise _ F n

/-- **Proposition 5.2.** The expectation is linear over `k[[z]]`. -/
theorem expectation_map_mul (A : Set Symbol) (f : PowerSeries k)
    (F : PowerSeries (ConfigurationAlgebra k Symbol)) :
    expectation k A (map (algebraMap k (ConfigurationAlgebra k Symbol)) f * F) =
      map (algebraMap k (ConfigurationAlgebra k Symbol)) f * expectation k A F := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_expectation, coeff_mul, map_sum, coeff_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]

/-- **Proposition 5.2.** `E_A[1] = 1`. -/
theorem expectation_one (A : Set Symbol) :
    expectation k A (1 : PowerSeries (ConfigurationAlgebra k Symbol)) = 1 := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_expectation, coeff_one]
  split_ifs
  · exact expectationMap_of_mem_free (one_mem_freeSubmodule A)
  · exact map_zero _

theorem isFreeSeries_iff_map {A : Set Symbol} {F : PowerSeries (ConfigurationAlgebra k Symbol)} :
    IsFreeSeries k A F ↔ map (closure k A).toRingHom F = F := by
  constructor
  · intro h
    refine PowerSeries.ext fun n => ?_
    rw [coeff_map]
    exact closure_eq_self_iff.2 (h n)
  · intro h n
    rw [← h, coeff_map]
    exact closure_mem_free A _

/-- **Theorem 5.3(1).** `E_A[G] = G` for an `A`-free series `G`. -/
theorem expectation_of_isFreeSeries {A : Set Symbol} {G : PowerSeries (ConfigurationAlgebra k Symbol)}
    (hG : IsFreeSeries k A G) : expectation k A G = G := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_expectation, expectationMap_of_mem_free (hG n)]

/-- **Theorem 5.3(1).** `E_A[F]` is `A`-free. -/
theorem isFreeSeries_expectation (A : Set Symbol) (F : PowerSeries (ConfigurationAlgebra k Symbol)) :
    IsFreeSeries k A (expectation k A F) := fun n => by
  rw [coeff_expectation]
  exact expectationMap_mem_free A _

/-- **Theorem 5.3(2).** `E_A[F G] = E_A[F] G` for an `A`-free series `G`. -/
theorem expectation_mul_of_isFreeSeries {A : Set Symbol}
    (F : PowerSeries (ConfigurationAlgebra k Symbol)) {G : PowerSeries (ConfigurationAlgebra k Symbol)}
    (hG : IsFreeSeries k A G) : expectation k A (F * G) = expectation k A F * G := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_expectation, coeff_mul, map_sum]
  exact Finset.sum_congr rfl fun p _ => expectationMap_mul_of_mem_free _ (hG p.2)

/-- **Theorem 5.3(3).** The tower property: `E_B[E_A[F]] = E_{A ∪ B}[F]`. -/
theorem expectation_expectation [CharZero k] (A B : Set Symbol)
    (F : PowerSeries (ConfigurationAlgebra k Symbol)) :
    expectation k B (expectation k A F) = expectation k (A ∪ B) F := by
  simp only [expectation]
  rw [coeffwise_comp, ← Module.End.mul_eq_comp, expectationMap_comp]

/-- **Proposition 5.2.** For a programme `S`, `E_A[e^S]` has constant term `1`. -/
theorem constantCoeff_expectation_seriesExp [CharZero k] (A : Set Symbol)
    {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : IsProgramme S) :
    constantCoeff (expectation k A (seriesExp S)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expectation, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_seriesExp hS]
  exact expectationMap_of_mem_free (one_mem_freeSubmodule A)

/-- **Proposition 5.2.** The hiding of `A` in a programme is a programme. -/
theorem constantCoeff_hide [CharZero k] (A : Set Symbol)
    {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : IsProgramme S) :
    constantCoeff (hide k A S) = 0 :=
  constantCoeff_seriesLog (constantCoeff_expectation_seriesExp A hS)

/-- **Proposition 5.2.** The hiding of `A` in a programme is `A`-free. -/
theorem isFreeSeries_hide [CharZero k] (A : Set Symbol)
    {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : IsProgramme S) :
    IsFreeSeries k A (hide k A S) := by
  rw [isFreeSeries_iff_map, hide, map_seriesLog _ (constantCoeff_expectation_seriesExp A hS),
    isFreeSeries_iff_map.1 (isFreeSeries_expectation A _)]

end Contraction
