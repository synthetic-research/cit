import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Expectation

/-!
# Staging for hiding

The contraction paper at a38b294d, Section 5: Corollary 5.4 (staging), the remark after it
(hiding nothing is the identity) and Corollary 5.5 (independent parts).

* **Corollary 5.4.** For programmes `S` and `T`, where `T` has no literal on `A`,
  `H_B(H_A(S) + T) = H_{A ∪ B}(S + T)` (`hide_hide_add`), and in particular
  `H_B(H_A(S)) = H_{A ∪ B}(S)` (`hide_hide`). "No literal on `A`" is `IsFreeSeries k A T`. The
  proof is the paper's: `e^{H_A(S)} = E_A[e^S]` (`seriesExp_hide`), `e^T` is `A`-free
  (`isFreeSeries_seriesExp`, since the closure projection is a ring homomorphism, Proposition
  3.5), and Theorem 5.3(2) and (3) give `E_B[e^{H_A(S) + T}] = E_{A ∪ B}[e^{S + T}]`.
* **The remark after Corollary 5.4.** `E_∅` is the identity (`expectation_empty`), since every
  configuration is `∅`-free, so `H_∅` is the identity on programmes (`hide_empty`).
* **Corollary 5.5.** (1) `H_A(S + T) = H_A(S) + T` when `T` has no literal on `A`
  (`hide_add_of_isFreeSeries`), by Corollary 5.4 with `B = ∅`. (2) If `S₁` has no literal on
  `A₂` and `S₂` none on `A₁`, then `H_{A₁ ∪ A₂}(S₁ + S₂) = H_{A₁}(S₁) + H_{A₂}(S₂)`
  (`hide_union_add`). The paper takes `A₁` and `A₂` disjoint; the proof does not use it. Its step
  "hiding creates no literal" is `isFreeSeries_hide_of_isFreeSeries`: `E_B` keeps `A`-free
  elements `A`-free (`expectationMap_mem_free_of_mem_free`), and so do the exponential and the
  logarithm.
-/

namespace Contraction

open TranscendentalSyntax Configuration PowerSeries

universe u

variable {Symbol : Type u} {k : Type*} [Field k]

/-! ## Freeness -/

/-- Every configuration is `∅`-free. -/
theorem Configuration.free_empty (C : Configuration Symbol) : C.Free ∅ := by
  induction C using Configuration.ind with
  | h L =>
    rw [free_mk]
    intro e _ he
    cases e <;> simp [IsLiteralOn] at he

/-- The closure projection on `∅` is the identity. -/
theorem closure_empty : closure k (∅ : Set Symbol) = AlgHom.id k _ :=
  algHom_ext_configuration fun C => closure_single_of_free (free_empty C) 1

theorem mem_freeSubmodule_empty (x : ConfigurationAlgebra k Symbol) :
    x ∈ freeSubmodule k (∅ : Set Symbol) := by
  rw [← closure_eq_self_iff, closure_empty]
  rfl

/-- Every series is `∅`-free. -/
theorem isFreeSeries_empty (F : PowerSeries (ConfigurationAlgebra k Symbol)) :
    IsFreeSeries k ∅ F := fun _ => mem_freeSubmodule_empty _

/-- The closure projection on `B` keeps `A`-free elements `A`-free. -/
theorem closure_mem_free_of_mem_free {A : Set Symbol} (B : Set Symbol)
    {x : ConfigurationAlgebra k Symbol} (hx : x ∈ freeSubmodule k A) :
    closure k B x ∈ freeSubmodule k A := by
  rw [← closure_eq_self_iff] at hx ⊢
  rw [← AlgHom.comp_apply, closure_comp_closure, Set.union_comm, ← closure_comp_closure,
    AlgHom.comp_apply, hx]

/-- `E_B` keeps `A`-free elements `A`-free: the expectation creates no literal. -/
theorem expectationMap_mem_free_of_mem_free {A : Set Symbol} (B : Set Symbol)
    {x : ConfigurationAlgebra k Symbol} (hx : x ∈ freeSubmodule k A) :
    expectationMap k B x ∈ freeSubmodule k A := by
  rw [expectationMap, Module.End.mul_apply]
  exact closure_mem_free_of_mem_free B (locExp_contraction_mem_free hx)

/-- `E_B` keeps `A`-free series `A`-free. -/
theorem isFreeSeries_expectation_of_isFreeSeries {A : Set Symbol} (B : Set Symbol)
    {F : PowerSeries (ConfigurationAlgebra k Symbol)} (hF : IsFreeSeries k A F) :
    IsFreeSeries k A (expectation k B F) := fun n => by
  rw [coeff_expectation]
  exact expectationMap_mem_free_of_mem_free B (hF n)

/-- **The remark after Corollary 5.4.** `E_∅` is the identity. -/
theorem expectation_empty (F : PowerSeries (ConfigurationAlgebra k Symbol)) :
    expectation k ∅ F = F :=
  expectation_of_isFreeSeries (isFreeSeries_empty F)

variable [CharZero k]

/-- The exponential of an `A`-free series without constant term is `A`-free. -/
theorem isFreeSeries_seriesExp {A : Set Symbol} {F : PowerSeries (ConfigurationAlgebra k Symbol)}
    (hF : constantCoeff F = 0) (hA : IsFreeSeries k A F) : IsFreeSeries k A (seriesExp F) := by
  rw [isFreeSeries_iff_map] at hA ⊢
  rw [map_seriesExp _ hF, hA]

/-- The logarithm of an `A`-free series with constant term `1` is `A`-free. -/
theorem isFreeSeries_seriesLog {A : Set Symbol} {H : PowerSeries (ConfigurationAlgebra k Symbol)}
    (hH : constantCoeff H = 1) (hA : IsFreeSeries k A H) : IsFreeSeries k A (seriesLog H) := by
  rw [isFreeSeries_iff_map] at hA ⊢
  rw [map_seriesLog _ hH, hA]

/-- **Hiding creates no literal** (the proof of Corollary 5.5(2)): hiding `B` in an `A`-free
programme gives an `A`-free series. -/
theorem isFreeSeries_hide_of_isFreeSeries {A : Set Symbol} (B : Set Symbol)
    {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : IsProgramme S)
    (hA : IsFreeSeries k A S) : IsFreeSeries k A (hide k B S) :=
  isFreeSeries_seriesLog (constantCoeff_expectation_seriesExp B hS)
    (isFreeSeries_expectation_of_isFreeSeries B (isFreeSeries_seriesExp hS hA))

/-- `e^{H_A(S)} = E_A[e^S]` for a programme `S`. -/
theorem seriesExp_hide (A : Set Symbol) {S : PowerSeries (ConfigurationAlgebra k Symbol)}
    (hS : IsProgramme S) : seriesExp (hide k A S) = expectation k A (seriesExp S) :=
  seriesExp_seriesLog (constantCoeff_expectation_seriesExp A hS)

/-! ## Staging -/

/-- **Corollary 5.4 (staging).** For programmes `S` and `T`, where `T` has no literal on `A`,
`H_B(H_A(S) + T) = H_{A ∪ B}(S + T)`. -/
theorem hide_hide_add (A B : Set Symbol) {S T : PowerSeries (ConfigurationAlgebra k Symbol)}
    (hS : IsProgramme S) (hT : IsProgramme T) (hTA : IsFreeSeries k A T) :
    hide k B (hide k A S + T) = hide k (A ∪ B) (S + T) := by
  have h : seriesExp (hide k A S + T) = expectation k A (seriesExp (S + T)) := by
    rw [seriesExp_add (constantCoeff_hide A hS) hT, seriesExp_hide A hS,
      ← expectation_mul_of_isFreeSeries _ (isFreeSeries_seriesExp hT hTA), seriesExp_add hS hT]
  rw [hide, h, expectation_expectation, hide]

/-- **Corollary 5.4 (staging), in particular.** `H_B(H_A(S)) = H_{A ∪ B}(S)` for a programme
`S`. -/
theorem hide_hide (A B : Set Symbol) {S : PowerSeries (ConfigurationAlgebra k Symbol)}
    (hS : IsProgramme S) : hide k B (hide k A S) = hide k (A ∪ B) S := by
  simpa using hide_hide_add A B hS (map_zero _) (fun _ => by simp)

/-- **The remark after Corollary 5.4.** `H_∅` is the identity on programmes, since `E_∅` is. -/
theorem hide_empty {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : IsProgramme S) :
    hide k ∅ S = S := by
  rw [hide, expectation_empty, seriesLog_seriesExp hS]

/-! ## Independent parts -/

/-- **Corollary 5.5(1) (independent parts).** `H_A(S + T) = H_A(S) + T` for programmes `S` and
`T`, where `T` has no literal on `A`. -/
theorem hide_add_of_isFreeSeries (A : Set Symbol)
    {S T : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : IsProgramme S) (hT : IsProgramme T)
    (hTA : IsFreeSeries k A T) : hide k A (S + T) = hide k A S + T := by
  have h := hide_hide_add A ∅ hS hT hTA
  rwa [Set.union_empty, hide_empty, eq_comm] at h
  rw [IsProgramme, map_add, constantCoeff_hide A hS, hT, add_zero]

/-- **Corollary 5.5(2) (independent parts).** For programmes `S₁` and `S₂`, where `S₁` has no
literal on `A₂` and `S₂` none on `A₁`, `H_{A₁ ∪ A₂}(S₁ + S₂) = H_{A₁}(S₁) + H_{A₂}(S₂)`. The
paper takes `A₁` and `A₂` disjoint; the proof does not use it. -/
theorem hide_union_add (A₁ A₂ : Set Symbol) {S₁ S₂ : PowerSeries (ConfigurationAlgebra k Symbol)}
    (hS₁ : IsProgramme S₁) (hS₂ : IsProgramme S₂) (h₁ : IsFreeSeries k A₂ S₁)
    (h₂ : IsFreeSeries k A₁ S₂) :
    hide k (A₁ ∪ A₂) (S₁ + S₂) = hide k A₁ S₁ + hide k A₂ S₂ := by
  rw [← hide_hide_add A₁ A₂ hS₁ hS₂ h₂, add_comm,
    hide_add_of_isFreeSeries A₂ hS₂ (constantCoeff_hide A₁ hS₁)
      (isFreeSeries_hide_of_isFreeSeries A₁ hS₁ h₁), add_comm]

end Contraction
