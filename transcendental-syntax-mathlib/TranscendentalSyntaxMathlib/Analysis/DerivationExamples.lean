import TranscendentalSyntaxMathlib.Analysis.RealDerivation
import TranscendentalSyntaxMathlib.Analysis.MeasurementDerivations
import TranscendentalSyntaxMathlib.Analysis.MeasurementRegularity

/-!
# Derivations: the examples of the classification, unconditionally

The reals have a nonzero derivation over `ℚ` (`Words.exists_derivation_ne_zero`), so the
examples that rest on one hold outright.

- Paper II (Algebra) at main 1bc4e5e9, Remark 7.18 (ALG-123), *Derivations*, and Remark
  "Derivations", being placed in Paper II Section 7.4: a derivation `D` satisfies (Adm)
  (`Words.admissible_derivation`), its measurement is `m_D(x) = D(x) / (1 - x)`
  (`Words.hasSum_derivation_pow`), merging keeps it (`Words.mergingKeeps_derivation`), and for
  `D ≠ 0` it is not `-c log(1 - x)` (`Words.derivation_measurement_ne_log`), nor bounded on one
  side near `0` (`Words.derivation_measurement_not_le_near_zero`,
  `Words.derivation_measurement_not_ge_near_zero`). So merging keeps a function that is not a
  multiple of `-log(1 - x)` (`Words.exists_mergingKeeps_ne_neg_log`).
- Example "A composite of derivations", being placed in Paper II Section 7.4 (Example E of the
  classification): the measurement of `D ∘ D` is neither `-c log(1 - x)` nor
  `-c log(1 - x) + D'(x) / (1 - x)`, now for an actual `D` (`Words.exists_composite_ne`).
- Example "Bounds on sets that are not measurable", being placed in Paper II Section 7.4: for
  `D ≠ 0`, the set `P` where `D ≤ 0` in `(0, 1)` (`Words.derivationNonpos`), on which
  `m_D ≤ 0`, and its complement in `(0, 1)`, on which `m_D > 0`, contain no measurable set of
  positive measure (`Words.volume_eq_zero_of_subset_derivationNonpos`,
  `Words.volume_eq_zero_of_subset_derivationPos`), have full outer measure
  (`Words.volume_derivationNonpos`, `Words.volume_derivationPos`) and are not meagre
  (`Words.not_isMeagre_derivationNonpos`, `Words.not_isMeagre_derivationPos`); neither is
  measurable nor has the property of Baire (`Words.not_nullMeasurableSet_derivationNonpos`,
  `Words.not_baireMeasurableSet_derivationNonpos`, and the same for the complement). So in
  Theorem "Regularity" the measurability, or the property of Baire, of the set cannot be dropped
  (`Words.exists_mergingKeeps_le_of_not_measurable`).

The example states one half of this, for `P`; the complement has the same properties, by the
same argument with the bound from below.

Uses `Words.exists_derivation_ne_zero` of `RealDerivation`; `Words.derivation_half`,
`Words.derivation_wordWeight`, `Words.abs_list_sum_le`, `Words.summable_wordWeight_mul_length_pow`,
`Words.derivationMeasurement`, `Words.mergingKeeps_derivationMeasurement` and
`Words.derivationMeasurement_ne` of `MeasurementDerivations`; `Words.Admissible`,
`Words.mergingKeeps_iff_additive` of `MeasurementClassification`; `Words.wordWeight_pos` and
`Words.MergingKeeps` of `MeasurementWords`; and `Words.MergingKeeps.eq_neg_log_of_le_of_measure`,
`Words.MergingKeeps.eq_neg_log_of_ge_of_measure`, `Words.MergingKeeps.eq_neg_log_of_le_of_baire`,
`Words.MergingKeeps.eq_neg_log_of_ge_of_baire`, `Words.MergingKeeps.eq_neg_log_of_le_near_zero`,
`Words.MergingKeeps.neg` and `Words.eq_neg_log_of_neg` of `MeasurementRegularity`. No declaration
of the core is used.
-/

namespace Contraction
namespace Words

open Filter Topology Set MeasureTheory

/-! ## The measurement of a derivation -/

section Measurement

variable (D : Derivation ℚ ℝ ℝ)

/-- A derivation that vanishes on `(0, 1)` is zero. -/
theorem derivation_eq_zero_of_eq_zero_on_Ioo (h : ∀ x, 0 < x → x < 1 → D x = 0) : D = 0 := by
  ext y
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |y|)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hz : |y / N| < 1 / 2 := by
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hN0]
    linarith
  have hz' := abs_lt.mp hz
  have hzq : D (y / N + 1 / 2) = 0 := h _ (by linarith) (by linarith)
  rw [map_add, derivation_half D, add_zero] at hzq
  have hy : y = N • (y / N) := by
    rw [nsmul_eq_mul]
    field_simp
  rw [hy, map_nsmul, hzq, smul_zero]
  simp

/-- (Adm) for a derivation: `|D(w_u)| ≤ K |u| w_u`, with `K = ∑_i |D(w_i) / w_i|`. -/
theorem admissible_derivation : Admissible D := by
  intro k hk w hw hS
  set K := ∑ i, |D (w i) / w i| with hKdef
  have hK : ∀ i, |D (w i) / w i| ≤ K := fun i =>
    Finset.single_le_sum (f := fun i => |D (w i) / w i|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h0 := summable_wordWeight_mul_length_pow hw hS 0
  refine Summable.of_nonneg_of_le (fun u => by positivity) (fun u => ?_) (h0.mul_left K)
  have hW := wordWeight_pos hw u
  rcases Nat.eq_zero_or_pos u.length with hu | hu
  · rw [hu, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hu), derivation_wordWeight D (fun i => (hw i).ne') u,
      abs_mul, abs_of_pos hW]
    have hs := abs_list_sum_le (fun i => D (w i) / w i) hK u
    calc wordWeight w u * |(u.map fun i => D (w i) / w i).sum|
        ≤ wordWeight w u * (u.length * K) := by gcongr
      _ = K * (wordWeight w u * (u.length : ℝ) ^ 0) * u.length := by ring

/-- The measurement of a derivation: `∑_{n ≥ 1} D(x ^ n) / n = D(x) / (1 - x)`. -/
theorem hasSum_derivation_pow {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => D (x ^ n) / n) (D x / (1 - x)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Derivation.map_one_eq_zero,
    Nat.cast_zero, div_zero, sub_zero]
  have hterm : (fun n : ℕ => D (x ^ (n + 1)) / ((n + 1 : ℕ) : ℝ)) = fun n : ℕ => x ^ n * D x := by
    funext n
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    field_simp
  rw [hterm]
  have h := (hasSum_geometric_of_lt_one hx0.le hx1).mul_right (D x)
  convert h using 1
  have hx1' : 1 - x ≠ 0 := by linarith
  field_simp

/-- The additive map underlying a derivation. -/
def derivationAdditive : ℝ →+ ℝ := AddMonoidHom.mk' (fun y => D y) fun a b => map_add D a b

/-- Paper II (Algebra) at main 1bc4e5e9, Remark 7.18 (ALG-123), *Derivations*, and Remark
"Derivations", being placed in Paper II Section 7.4: merging keeps `m_D(x) = D(x) / (1 - x)`. -/
theorem mergingKeeps_derivation : MergingKeeps fun x => D x / (1 - x) :=
  mergingKeeps_iff_additive.mpr ⟨derivationAdditive D, admissible_derivation D,
    fun _ hx0 hx1 => (hasSum_derivation_pow D hx0 hx1).tsum_eq.symm⟩

/-- Paper II (Algebra) at main 1bc4e5e9, Remark 7.18 (ALG-123), *Derivations*: for `D ≠ 0`,
`m_D(x) = D(x) / (1 - x)` is not `-c log(1 - x)`. -/
theorem derivation_measurement_ne_log {D : Derivation ℚ ℝ ℝ} (hD : D ≠ 0) :
    ¬∃ c : ℝ, ∀ x, 0 < x → x < 1 → D x / (1 - x) = -c * Real.log (1 - x) := by
  rintro ⟨c, h⟩
  have hc : c = 0 := by
    have h12 := h (1 / 2) (by norm_num) (by norm_num)
    rw [derivation_half D, zero_div] at h12
    have hl : Real.log (1 - 1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rcases mul_eq_zero.mp h12.symm with h0 | h0
    · linarith
    · exact absurd h0 hl.ne
  refine hD (derivation_eq_zero_of_eq_zero_on_Ioo D fun x hx0 hx1 => ?_)
  have hx := h x hx0 hx1
  rw [hc, neg_zero, zero_mul, div_eq_zero_iff] at hx
  rcases hx with hx | hx
  · exact hx
  · exact absurd hx (by linarith)

/-- Remark 7.18 (ALG-123): for `D ≠ 0`, `m_D` is not bounded above near `0`. -/
theorem derivation_measurement_not_le_near_zero {D : Derivation ℚ ℝ ℝ} (hD : D ≠ 0) {x₀ M : ℝ}
    (hx₀ : 0 < x₀) : ¬∀ x, 0 < x → x < x₀ → D x / (1 - x) ≤ M := fun hM =>
  derivation_measurement_ne_log hD ((mergingKeeps_derivation D).eq_neg_log_of_le_near_zero hx₀ hM)

/-- Remark 7.18 (ALG-123): for `D ≠ 0`, `m_D` is not bounded below near `0`. -/
theorem derivation_measurement_not_ge_near_zero {D : Derivation ℚ ℝ ℝ} (hD : D ≠ 0) {x₀ M : ℝ}
    (hx₀ : 0 < x₀) : ¬∀ x, 0 < x → x < x₀ → M ≤ D x / (1 - x) := fun hM =>
  derivation_measurement_ne_log hD (eq_neg_log_of_neg
    ((mergingKeeps_derivation D).neg.eq_neg_log_of_le_near_zero hx₀ (M := -M)
      fun x hx0 hx1 => neg_le_neg (hM x hx0 hx1)))

end Measurement

/-! ## Unconditional examples -/

/-- Paper II (Algebra) at main 1bc4e5e9, Remark 7.18 (ALG-123), *Derivations*, unconditionally:
merging keeps a function that is not a multiple of `-log(1 - x)`. -/
theorem exists_mergingKeeps_ne_neg_log : ∃ m : ℝ → ℝ, MergingKeeps m ∧
    ¬∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) := by
  obtain ⟨D, hD⟩ := exists_derivation_ne_zero
  exact ⟨_, mergingKeeps_derivation D, derivation_measurement_ne_log hD⟩

/-- Example "A composite of derivations", being placed in Paper II Section 7.4, unconditionally:
for some derivation `D`, merging keeps `D(x)² / (1 - x)² + D(D(x)) / (1 - x)`, which is not
`-c log(1 - x) + D'(x) / (1 - x)` for any `c` and any derivation `D'`. -/
theorem exists_composite_ne : ∃ D : Derivation ℚ ℝ ℝ, MergingKeeps (derivationMeasurement D) ∧
    ¬∃ (c : ℝ) (D' : Derivation ℚ ℝ ℝ), ∀ x, 0 < x → x < 1 →
      derivationMeasurement D x = -c * Real.log (1 - x) + D' x / (1 - x) := by
  obtain ⟨D, hD⟩ := exists_derivation_ne_zero
  exact ⟨D, mergingKeeps_derivationMeasurement D, derivationMeasurement_ne D hD⟩

/-! ## Bounds on sets that are not measurable -/

section Sharpness

/-- The set of Example "Bounds on sets that are not measurable": the points of `(0, 1)` where
`D ≤ 0`, so where `m_D ≤ 0`. -/
def derivationNonpos (D : Derivation ℚ ℝ ℝ) : Set ℝ := {x | x ∈ Ioo 0 1 ∧ D x ≤ 0}

variable {D : Derivation ℚ ℝ ℝ}

theorem derivationNonpos_subset : derivationNonpos D ⊆ Ioo 0 1 := fun _ hx => hx.1

theorem measurement_nonpos_of_mem {x : ℝ} (hx : x ∈ derivationNonpos D) :
    D x / (1 - x) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg hx.2 (by linarith [hx.1.2])

theorem measurement_nonneg_of_mem_diff {x : ℝ} (hx : x ∈ Ioo 0 1 \ derivationNonpos D) :
    0 ≤ D x / (1 - x) := by
  have hpos : 0 < D x := lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩
  exact div_nonneg hpos.le (by linarith [hx.1.2])

/-- A subset of `(0, 1)` whose complement in `(0, 1)` contains no measurable set of positive
measure has full outer measure. -/
theorem volume_eq_one_of_diff {Q : Set ℝ} (hQ : Q ⊆ Ioo 0 1)
    (h : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Ioo 0 1 \ Q → volume E = 0) : volume Q = 1 := by
  have hI : volume (Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
  refine le_antisymm ((measure_mono hQ).trans hI.le) ?_
  have hT := measurableSet_toMeasurable volume Q
  have hQT := subset_toMeasurable volume Q
  have h0 : volume (Ioo 0 1 \ toMeasurable volume Q) = 0 :=
    h _ (measurableSet_Ioo.diff hT) fun x hx => ⟨hx.1, fun hxQ => hx.2 (hQT hxQ)⟩
  calc (1 : ENNReal) = volume (Ioo (0 : ℝ) 1) := hI.symm
    _ ≤ volume (toMeasurable volume Q ∪ (Ioo 0 1 \ toMeasurable volume Q)) :=
        measure_mono fun x hx => by
          by_cases hxT : x ∈ toMeasurable volume Q
          · exact Or.inl hxT
          · exact Or.inr ⟨hx, hxT⟩
    _ ≤ volume (toMeasurable volume Q) + volume (Ioo 0 1 \ toMeasurable volume Q) :=
        measure_union_le _ _
    _ = volume Q := by rw [h0, add_zero, measure_toMeasurable]

/-- Of a set `Q ⊆ (0, 1)` and its complement in `(0, 1)`, at most one is meagre, and if one is,
the other has the property of Baire and is not meagre. -/
theorem baire_of_isMeagre {Q : Set ℝ} (hQ : IsMeagre Q) :
    BaireMeasurableSet (Ioo 0 1 \ Q) ∧ ¬IsMeagre (Ioo 0 1 \ Q) := by
  refine ⟨isOpen_Ioo.baireMeasurableSet.diff hQ.baireMeasurableSet, fun h => ?_⟩
  refine not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one) ((hQ.union h).mono ?_)
  intro x hx
  by_cases hxQ : x ∈ Q
  · exact Or.inl hxQ
  · exact Or.inr ⟨hx, hxQ⟩

variable (hD : D ≠ 0)
include hD

/-- Example "Bounds on sets that are not measurable": `P` contains no measurable set of positive
measure. -/
theorem volume_eq_zero_of_subset_derivationNonpos {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (hEP : E ⊆ derivationNonpos D) : volume E = 0 := by
  by_contra hne
  exact derivation_measurement_ne_log hD ((mergingKeeps_derivation D).eq_neg_log_of_le_of_measure
    hE (hEP.trans derivationNonpos_subset) (pos_iff_ne_zero.mpr hne) (M := 0)
    fun x hx => measurement_nonpos_of_mem (hEP hx))

/-- Example "Bounds on sets that are not measurable": the complement of `P` in `(0, 1)` contains
no measurable set of positive measure. -/
theorem volume_eq_zero_of_subset_derivationPos {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (hEP : E ⊆ Ioo 0 1 \ derivationNonpos D) : volume E = 0 := by
  by_contra hne
  exact derivation_measurement_ne_log hD ((mergingKeeps_derivation D).eq_neg_log_of_ge_of_measure
    hE (hEP.trans sdiff_subset) (pos_iff_ne_zero.mpr hne) (M := 0)
    fun x hx => measurement_nonneg_of_mem_diff (hEP hx))

/-- Example "Bounds on sets that are not measurable": `P` has full outer measure. -/
theorem volume_derivationNonpos : volume (derivationNonpos D) = 1 :=
  volume_eq_one_of_diff derivationNonpos_subset fun _ hE hEP =>
    volume_eq_zero_of_subset_derivationPos hD hE.nullMeasurableSet hEP

/-- The complement of `P` in `(0, 1)` has full outer measure too. -/
theorem volume_derivationPos : volume (Ioo 0 1 \ derivationNonpos D) = 1 :=
  volume_eq_one_of_diff sdiff_subset fun _ hE hEP =>
    volume_eq_zero_of_subset_derivationNonpos hD hE.nullMeasurableSet fun _ hx =>
      by_contra fun h => (hEP hx).2 ⟨(hEP hx).1, h⟩

/-- Example "Bounds on sets that are not measurable": `P` is not meagre. -/
theorem not_isMeagre_derivationNonpos : ¬IsMeagre (derivationNonpos D) := fun hP =>
  derivation_measurement_ne_log hD ((mergingKeeps_derivation D).eq_neg_log_of_ge_of_baire
    (baire_of_isMeagre hP).1 (baire_of_isMeagre hP).2 sdiff_subset (M := 0)
    fun _ hx => measurement_nonneg_of_mem_diff hx)

omit hD in
theorem diff_derivationPos :
    Ioo 0 1 \ (Ioo 0 1 \ derivationNonpos D) = derivationNonpos D := by
  rw [sdiff_sdiff_cancel_left derivationNonpos_subset]

/-- The complement of `P` in `(0, 1)` is not meagre either. -/
theorem not_isMeagre_derivationPos : ¬IsMeagre (Ioo 0 1 \ derivationNonpos D) := fun hQ => by
  have h := baire_of_isMeagre hQ
  rw [diff_derivationPos] at h
  exact derivation_measurement_ne_log hD ((mergingKeeps_derivation D).eq_neg_log_of_le_of_baire
    h.1 h.2 derivationNonpos_subset (M := 0) fun _ hx => measurement_nonpos_of_mem hx)

/-- `P` is not Lebesgue measurable. -/
theorem not_nullMeasurableSet_derivationNonpos : ¬NullMeasurableSet (derivationNonpos D) volume :=
  fun h => by
    have h0 := volume_eq_zero_of_subset_derivationNonpos hD h subset_rfl
    rw [volume_derivationNonpos hD] at h0
    exact one_ne_zero h0

/-- `P` does not have the property of Baire. -/
theorem not_baireMeasurableSet_derivationNonpos : ¬BaireMeasurableSet (derivationNonpos D) :=
  fun h => derivation_measurement_ne_log hD ((mergingKeeps_derivation D).eq_neg_log_of_le_of_baire
    h (not_isMeagre_derivationNonpos hD) derivationNonpos_subset (M := 0)
    fun _ hx => measurement_nonpos_of_mem hx)

/-- The complement of `P` in `(0, 1)` is not Lebesgue measurable. -/
theorem not_nullMeasurableSet_derivationPos :
    ¬NullMeasurableSet (Ioo 0 1 \ derivationNonpos D) volume := fun h => by
  have h0 := volume_eq_zero_of_subset_derivationPos hD h subset_rfl
  rw [volume_derivationPos hD] at h0
  exact one_ne_zero h0

/-- The complement of `P` in `(0, 1)` does not have the property of Baire. -/
theorem not_baireMeasurableSet_derivationPos :
    ¬BaireMeasurableSet (Ioo 0 1 \ derivationNonpos D) := fun h =>
  derivation_measurement_ne_log hD ((mergingKeeps_derivation D).eq_neg_log_of_ge_of_baire
    h (not_isMeagre_derivationPos hD) sdiff_subset (M := 0)
    fun _ hx => measurement_nonneg_of_mem_diff hx)

omit hD in
/-- Example "Bounds on sets that are not measurable", being placed in Paper II Section 7.4: in
Theorem "Regularity", the measurability, or the property of Baire, of the set cannot be dropped.
Merging keeps a function that is at most `0` on a set of full outer measure in `(0, 1)` that is
not meagre, and that is not a multiple of `-log(1 - x)`. -/
theorem exists_mergingKeeps_le_of_not_measurable : ∃ m : ℝ → ℝ, MergingKeeps m ∧
    (¬∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x)) ∧
    ∃ E ⊆ Ioo (0 : ℝ) 1, volume E = 1 ∧ ¬IsMeagre E ∧ ∀ x ∈ E, m x ≤ 0 := by
  obtain ⟨D, hD⟩ := exists_derivation_ne_zero
  exact ⟨_, mergingKeeps_derivation D, derivation_measurement_ne_log hD, derivationNonpos D,
    derivationNonpos_subset, volume_derivationNonpos hD, not_isMeagre_derivationNonpos hD,
    fun _ hx => measurement_nonpos_of_mem hx⟩

end Sharpness

end Words
end Contraction
