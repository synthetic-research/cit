import TranscendentalSyntaxMathlib.Lists.AtOne.Presentation
import TranscendentalSyntaxMathlib.Lists.Translation.Execution

/-!
# Values at 1 of graded series

Paper III (Logic) at main 0e8f3800, Definition 2.5 (LOG-005), the value `σ(1) := ∑ₙ aₙ` at
`z = 1` of a graded series with nonnegative coefficients, and Lemma 2.6 (LOG-006), the last
sentence of rule (X1): *execution commutes with taking values at 1*, `σ_R(1) = (σ(1))_R`.

A graded series is Paper III's `σ = ∑_{n ≥ 1} aₙ zⁿ` in `z 𝒜[[z]]`, a power series over the real
configuration algebra without constant term (`IsProgramme`), and its execution on `R` is
`σ_R := log E_R[e^σ]` (`Contraction.hide`), Paper III's Definition 2.4.

* **The value at 1** (`Series.valueAtOne`): the series at 1 `E ↦ ∑ₙ aₙ(E)`, in `[0, ∞]`.
* **The family of the clauses** (`clauseFamily`, `programme_clauseFamily`): one index for each
  clause `(n, E)` of `σ`, with a fixed list of `E`, the degree `n` and the weight `aₙ(E)`; it
  presents `σ`.
* **The programme of the clauses at 1** (`clauseProgrammeAtOne`,
  `clauseProgrammeAtOne_presents`): the same lists, with the weights in `[0, ∞]`; it presents
  `σ(1)`, so by (X1) at 1 (`Programme.Presents.execution_eq`) it executes to `(σ(1))_R`.
* **Execution commutes with values at 1** (`Series.valueAtOne_hide`). The proof is the paper's
  (Appendix, proof of Lemma 2.6): Theorem "Correspondence" of Paper II computes `σ_R` with the
  family of the clauses, coefficient by coefficient as a finite sum over the classes of
  accepted interactions of each degree (`Family.hide_programme`,
  `Family.coeff_weightedExecution_eq_sum`); with nonnegative weights each sum passes to
  `[0, ∞]`, and summing over the degrees counts every class once, with the weight that the
  execution at 1 gives it. The coefficients of `σ_R` are nonnegative (`coeff_hide_nonneg`), so
  its value at 1 is the paper's.

Package declarations used: `Contraction.Family`, `Contraction.Family.programme`,
`Contraction.Family.hide_programme`, `Contraction.Family.coeff_weightedExecution_eq_sum`,
`Contraction.Family.classDegree`, `Contraction.Family.classWeight`,
`Contraction.Family.classAutCard`, `Contraction.hide`, `Contraction.IsProgramme`,
`Contraction.AtOne.Programme`, `Contraction.AtOne.Programme.execution`,
`Contraction.AtOne.Programme.Presents.execution_eq`, `Contraction.groupoidWeight`,
`Contraction.InstanceIso.autCard_pos`. Core declarations used: `Execution`,
`Execution.resolvent`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax PowerSeries
open MonoidAlgebra (single)
open scoped ENNReal

universe u

variable {Symbol : Type u}

namespace Series

/-- **The value at `z = 1`** of a graded series (Paper III at main 0e8f3800, Definition 2.5,
LOG-005): `σ(1) := ∑ₙ aₙ`, the series at 1 that gives each configuration `E` the sum of its
coefficients, in `[0, ∞]`. It is read for nonnegative coefficients. -/
noncomputable def valueAtOne (σ : PowerSeries (ConfigurationAlgebra ℝ Symbol)) : Series Symbol :=
  fun E => ∑' n, ENNReal.ofReal ((coeff n σ).coeff E)

end Series

/-- **The clauses of a graded series** (Paper III at main 0e8f3800, the paragraph "Series"
before Definition 2.4): the pairs `(n, E)` such that `E` has a nonzero coefficient in `aₙ`. -/
abbrev GradedClause (σ : PowerSeries (ConfigurationAlgebra ℝ Symbol)) : Type u :=
  {p : ℕ × Configuration Symbol // (coeff p.1 σ).coeff p.2 ≠ 0}

/-- **The family of the clauses** of a graded series without constant term: one index for each
clause `(n, E)`, with a fixed list of `E`, the degree `n` and the weight `aₙ(E)`. -/
noncomputable def clauseFamily (σ : PowerSeries (ConfigurationAlgebra ℝ Symbol))
    (hσ : IsProgramme σ) : Family ℝ Symbol (GradedClause σ) where
  clause p := Configuration.out p.1.2
  degree p := p.1.1
  weight p := (coeff p.1.1 σ).coeff p.1.2
  one_le_degree p := by
    obtain ⟨⟨n, E⟩, h⟩ := p
    refine Nat.one_le_iff_ne_zero.2 fun hn => h ?_
    have h0 : constantCoeff σ = 0 := hσ
    simp only at hn
    rw [hn, coeff_zero_eq_constantCoeff_apply, h0]
    rfl
  finite_degree d := by
    refine Set.Finite.of_finite_image (f := fun p : GradedClause σ => p.1.2) ?_ ?_
    · refine (coeff d σ).coeff.support.finite_toSet.subset ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      have hp' : p.1.1 = d := hp
      rw [← hp']
      exact p.2
    · intro p hp q hq h
      have hp' : p.1.1 = d := hp
      have hq' : q.1.1 = d := hq
      exact Subtype.ext (Prod.ext (hp'.trans hq'.symm) h)

/-- **The family of the clauses presents the series** (Paper III at main 0e8f3800, the paragraph
"Series": `μ(P) = σ`). -/
theorem programme_clauseFamily (σ : PowerSeries (ConfigurationAlgebra ℝ Symbol))
    (hσ : IsProgramme σ) : (clauseFamily σ hσ).programme = σ := by
  classical
  refine PowerSeries.ext fun d => ?_
  rw [Family.programme, coeff_mk]
  refine MonoidAlgebra.ext (Finsupp.ext fun E => ?_)
  rw [MonoidAlgebra.coeff_sum, sum_apply]
  simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  by_cases hE : (coeff d σ).coeff E = 0
  · rw [hE]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.Finite.mem_toFinset] at hi
    have hi' : i.1.1 = d := hi
    split_ifs with h
    · exfalso
      apply i.2
      have h' : i.1.2 = E := (Configuration.mk_out _).symm.trans h.symm
      rw [← hi', ← h'] at hE
      exact hE
    · rw [mul_zero]
  · refine (Finset.sum_eq_single_of_mem (⟨(d, E), hE⟩ : GradedClause σ) ?_ ?_).trans ?_
    · rw [Set.Finite.mem_toFinset]
      rfl
    · intro j hj hne
      rw [Set.Finite.mem_toFinset] at hj
      have hj' : j.1.1 = d := hj
      split_ifs with h
      · exfalso
        apply hne
        have h' : j.1.2 = E := (Configuration.mk_out _).symm.trans h.symm
        exact Subtype.ext (Prod.ext hj' h')
      · rw [mul_zero]
    · show (coeff d σ).coeff E * (if E = Configuration.mk (Configuration.out E) then 1 else 0) = _
      rw [Configuration.mk_out, ite_eq_left rfl, mul_one]

/-- **The programme of the clauses at 1** of a graded series: one index for each clause
`(n, E)`, with a fixed list of `E` and the weight `aₙ(E)` in `[0, ∞]`. -/
noncomputable def clauseProgrammeAtOne (σ : PowerSeries (ConfigurationAlgebra ℝ Symbol)) :
    Programme Symbol (GradedClause σ) where
  clause p := Configuration.out p.1.2
  weight p := ENNReal.ofReal ((coeff p.1.1 σ).coeff p.1.2)

/-- **The programme of the clauses at 1 presents the value at 1** (Paper III at main 0e8f3800,
Definition 2.5): the weights of the clauses `(n, E)` with a given `E` add up to `σ(1)(E)`. -/
theorem clauseProgrammeAtOne_presents (σ : PowerSeries (ConfigurationAlgebra ℝ Symbol)) :
    (clauseProgrammeAtOne σ).Presents (Series.valueAtOne σ) := by
  funext E
  have h1 : ∀ i : {i : GradedClause σ //
      Configuration.mk ((clauseProgrammeAtOne σ).clause i) = E}, i.1.1.2 = E :=
    fun i => (Configuration.mk_out _).symm.trans i.2
  show ∑' i : {i : GradedClause σ // Configuration.mk ((clauseProgrammeAtOne σ).clause i) = E},
      ENNReal.ofReal ((coeff i.1.1.1 σ).coeff i.1.1.2) = ∑' n, ENNReal.ofReal ((coeff n σ).coeff E)
  calc ∑' i : {i : GradedClause σ // Configuration.mk ((clauseProgrammeAtOne σ).clause i) = E},
        ENNReal.ofReal ((coeff i.1.1.1 σ).coeff i.1.1.2)
      = ∑' i : {i : GradedClause σ // Configuration.mk ((clauseProgrammeAtOne σ).clause i) = E},
          (fun n => ENNReal.ofReal ((coeff n σ).coeff E)) i.1.1.1 :=
        tsum_congr fun i => by rw [h1 i]
    _ = ∑' n, ENNReal.ofReal ((coeff n σ).coeff E) := by
        refine Function.Injective.tsum_eq (f := fun n => ENNReal.ofReal ((coeff n σ).coeff E))
          (fun i j hij => ?_) fun n hn => ?_
        · exact Subtype.ext (Subtype.ext (Prod.ext hij ((h1 i).trans (h1 j).symm)))
        · have hc : (coeff n σ).coeff E ≠ 0 := fun h => hn (by simp only [h, ENNReal.ofReal_zero])
          exact ⟨⟨⟨(n, E), hc⟩, Configuration.mk_out E⟩, rfl⟩

/-- A product of weights in `[0, ∞)`, read in `[0, ∞]`. -/
theorem list_prod_map_ofReal {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (l : List ι) :
    (l.map fun i => ENNReal.ofReal (w i)).prod = ENNReal.ofReal (l.map w).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
      ENNReal.ofReal_mul (hw a)]

variable [DecidableEq Symbol]

open Classical in
/-- The coefficient of `zᵈ D` in the execution of a graded series with nonnegative coefficients,
in `[0, ∞]`: the sum of the weights `w(Γ)/|Aut Γ|` of the classes of degree `d` with the
residual `D`, over the classes of accepted interactions of the family of the clauses. -/
theorem ofReal_coeff_hide (σ : PowerSeries (ConfigurationAlgebra ℝ Symbol)) (hσ : IsProgramme σ)
    (hnn : ∀ n E, 0 ≤ (coeff n σ).coeff E) (R : Set Symbol) (d : ℕ) (D : Configuration Symbol) :
    ENNReal.ofReal ((coeff d (hide ℝ R σ)).coeff D) =
      ∑' κ : Execution (clauseFamily σ hσ).clause (· ∈ R) .closed,
        if (clauseFamily σ hσ).classDegree R κ = d ∧
            Configuration.mk (Execution.resolvent (clauseFamily σ hσ).clause (· ∈ R) .closed κ) = D
        then ENNReal.ofReal ((clauseFamily σ hσ).classWeight R κ /
          ((clauseFamily σ hσ).classAutCard R κ : ℝ))
        else 0 := by
  classical
  set F := clauseFamily σ hσ with hFdef
  have hw : ∀ κ : Execution F.clause (· ∈ R) .closed,
      0 ≤ F.classWeight R κ / (F.classAutCard R κ : ℝ) := fun κ =>
    div_nonneg (List.prod_nonneg fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact hnn _ _) (Nat.cast_nonneg _)
  have hh : hide ℝ R σ = F.weightedExecution R :=
    (congrArg (hide ℝ R) (programme_clauseFamily σ hσ).symm).trans (F.hide_programme R)
  rw [hh, F.coeff_weightedExecution_eq_sum R d, MonoidAlgebra.coeff_sum, sum_apply]
  simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [ENNReal.ofReal_sum_of_nonneg fun κ _ => by split_ifs; exacts [hw κ, le_rfl],
    tsum_eq_sum (s := (Family.finite_classesOfDegree F R d).toFinset) fun κ hκ => ?_]
  · refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [Set.Finite.mem_toFinset] at hκ
    have hκ' : F.classDegree R κ = d := hκ
    by_cases hD : Configuration.mk (Execution.resolvent F.clause (· ∈ R) .closed κ) = D
    · rw [ite_eq_left hD.symm, ite_eq_left ⟨hκ', hD⟩]
    · rw [ite_eq_right fun h => hD h.symm, ite_eq_right fun h => hD h.2, ENNReal.ofReal_zero]
  · rw [Set.Finite.mem_toFinset] at hκ
    exact ite_eq_right fun h => hκ h.1

omit [DecidableEq Symbol] in
/-- **The coefficients of the execution are nonnegative** for a graded series with nonnegative
coefficients, so that its value at 1 is defined (Paper III at main 0e8f3800, Definition 2.5). -/
theorem coeff_hide_nonneg (σ : PowerSeries (ConfigurationAlgebra ℝ Symbol)) (hσ : IsProgramme σ)
    (hnn : ∀ n E, 0 ≤ (coeff n σ).coeff E) (R : Set Symbol) (d : ℕ) (D : Configuration Symbol) :
    0 ≤ (coeff d (hide ℝ R σ)).coeff D := by
  classical
  set F := clauseFamily σ hσ with hFdef
  have hh : hide ℝ R σ = F.weightedExecution R :=
    (congrArg (hide ℝ R) (programme_clauseFamily σ hσ).symm).trans (F.hide_programme R)
  rw [hh, F.coeff_weightedExecution_eq_sum R d, MonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_nonneg fun κ _ => ?_
  simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  refine mul_nonneg (div_nonneg (List.prod_nonneg fun a ha => ?_) (Nat.cast_nonneg _)) ?_
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact hnn _ _
  · split_ifs
    exacts [zero_le_one, le_rfl]

namespace Series

/-- **Execution commutes with taking values at 1** (Paper III at main 0e8f3800, Lemma 2.6,
LOG-006, the last sentence of rule (X1)): `σ_R(1) = (σ(1))_R` for a graded series `σ` with
nonnegative coefficients, where `σ_R = log E_R[e^σ]` is the execution of graded series and
`(σ(1))_R` the execution at 1 of its value. The coefficients of `σ_R` are nonnegative
(`coeff_hide_nonneg`). -/
theorem valueAtOne_hide (σ : PowerSeries (ConfigurationAlgebra ℝ Symbol)) (hσ : IsProgramme σ)
    (hnn : ∀ n E, 0 ≤ (coeff n σ).coeff E) (R : Set Symbol) :
    valueAtOne (hide ℝ R σ) = (valueAtOne σ).execution R := by
  classical
  set F := clauseFamily σ hσ with hFdef
  rw [← (clauseProgrammeAtOne_presents σ).execution_eq R]
  funext D
  rw [Programme.execution_apply, valueAtOne]
  simp_rw [ofReal_coeff_hide σ hσ hnn R _ D]
  rw [tsum_comm]
  have hclass : ∀ κ : Execution F.clause (· ∈ R) .closed,
      ENNReal.ofReal (F.classWeight R κ / (F.classAutCard R κ : ℝ)) =
        (clauseProgrammeAtOne σ).classWeight R κ := by
    intro κ
    have hpos : (0 : ℝ) < (F.classAutCard R κ : ℝ) :=
      Nat.cast_pos.2 (InstanceIso.autCard_pos _)
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast]
    have hP : (clauseProgrammeAtOne σ).classWeight R κ =
        ((Execution.rep F.clause (· ∈ R) .closed κ).instances.map
          (fun p : GradedClause σ => ENNReal.ofReal ((coeff p.1.1 σ).coeff p.1.2))).prod /
        (InstanceIso.autCard (Execution.rep F.clause (· ∈ R) .closed κ) : ℝ≥0∞) := rfl
    rw [hP, list_prod_map_ofReal (fun p : GradedClause σ => (coeff p.1.1 σ).coeff p.1.2)
      (fun p => hnn _ _)]
    rfl
  calc ∑' κ : Execution F.clause (· ∈ R) .closed, ∑' d,
        (if F.classDegree R κ = d ∧
            Configuration.mk (Execution.resolvent F.clause (· ∈ R) .closed κ) = D
          then ENNReal.ofReal (F.classWeight R κ / (F.classAutCard R κ : ℝ)) else 0)
      = ∑' κ : Execution F.clause (· ∈ R) .closed,
          {κ | Configuration.mk (Execution.resolvent F.clause (· ∈ R) .closed κ) = D}.indicator
            (fun κ => (clauseProgrammeAtOne σ).classWeight R κ) κ := by
        refine tsum_congr fun κ => ?_
        rw [tsum_eq_single (F.classDegree R κ) fun d hd => ite_eq_right fun h => hd h.1.symm]
        by_cases hD : Configuration.mk (Execution.resolvent F.clause (· ∈ R) .closed κ) = D
        · rw [ite_eq_left ⟨rfl, hD⟩, hclass κ]
          exact (Set.indicator_of_mem hD _).symm
        · rw [ite_eq_right fun h => hD h.2]
          exact (Set.indicator_of_notMem hD _).symm
    _ = _ := (tsum_subtype _ _).symm

end Series

end Contraction.AtOne
