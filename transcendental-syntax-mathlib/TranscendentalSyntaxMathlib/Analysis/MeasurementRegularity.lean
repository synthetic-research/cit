import TranscendentalSyntaxMathlib.Analysis.LogarithmicLaw
import TranscendentalSyntaxMathlib.Analysis.MeasurementClassification
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Regularity of measurements that merging keeps

Paper II (Algebra) at main c21fa109, Theorem 7.25 (*Regularity*, ALG-182): a function `m` that
passes the test (`Words.MergingKeeps`) is `-c log(1 - x)` on `(0, 1)` as soon as it is bounded
above, or bounded below, on
- a Lebesgue measurable set of positive measure in `(0, 1)`
  (`Words.MergingKeeps.eq_neg_log_of_le_of_measure`,
  `Words.MergingKeeps.eq_neg_log_of_ge_of_measure`), (2) ⇒ (1), or
- a non-meagre set with the Baire property in `(0, 1)`
  (`Words.MergingKeeps.eq_neg_log_of_le_of_baire`,
  `Words.MergingKeeps.eq_neg_log_of_ge_of_baire`), (3) ⇒ (1).

With the converses, (1), (2) and (3) are equivalent (`Words.MergingKeeps.regularity_tfae`), and
(1) gives (4): `m` restricted to `(0, 1)` is measurable for the Lebesgue measure
(`Words.exists_nullMeasurable_restrict_of_eq_neg_log`), and conversely (4) gives (1)
(`Words.MergingKeeps.eq_neg_log_of_nullMeasurable_restrict`), for a Lebesgue measurable set and
a restriction measurable for the Lebesgue measure, as in the theorem; for a Borel measurable set
and a Borel measurable restriction also `Words.MergingKeeps.eq_neg_log_of_measurable_restrict`.

Paper II, Theorem 7.24 (*The logarithmic law*, ALG-181), its second sentence: the law holds
exactly when `m(x) = Λ(-log(1 - x))` on `(0, 1)` for exactly one additive `Λ : ℝ → ℝ`
(`Words.logarithmic_law_iff`, `Words.MergingKeeps.existsUnique_logarithm`).

The proof of Theorem 7.25 is the one sketched with it: by Theorem 7.24, `Λ(s) = m(1 - e ^ (-s))`
is additive on `(0, ∞)` (`Words.MergingKeeps.add_oneSubExpNeg`); the bound carries over to the
set `E' = φ(E)`, `φ(x) = -log(1 - x)`, which keeps measurability and positive measure (the
inverse `t ↦ 1 - e ^ (-t)` does not increase distances on `[0, ∞)`,
`Words.volume_le_volume_preimage_oneSubExpNeg`), and the Baire property and non-meagreness (it
is an open embedding); `E' + E'` is a neighbourhood of a point, by Steinhaus's theorem
(`Words.exists_add_mem_nhds_of_measure`, from Mathlib's `E - E` form through a set
`F ∩ (c - F)` of positive measure, `Words.exists_pos_volume_inter_sub`) or by Piccard's theorem
(`Words.exists_add_mem_nhds_of_baire`); and an additive function on `(0, ∞)` bounded above on an
interval is linear (`Words.eq_mul_of_add_of_le`).

Consequences, each a corollary of Theorem 7.25:
- Paper II (Algebra) at main c21fa109, Corollary 7.26 (*Measurements of any sign*, ALG-122),
  with its power bound used only as a bound above near `0`
  (`Words.MergingKeeps.measurements_any_sign_of_regularity`,
  `Words.MergingKeeps.eq_neg_log_of_le_near_zero`);
- Paper II (Algebra) at main c21fa109, Proposition 7.19 (*The determinant is forced*, ALG-111),
  in the finite-valued case (`Words.determinant_forced_of_finite`);
- a bound on an interval, continuity at one point, monotonicity on one interval, or
  measurability on one Borel set of positive measure each suffices
  (`Words.MergingKeeps.eq_neg_log_of_le_on_interval`,
  `Words.MergingKeeps.eq_neg_log_of_continuousAt`, `Words.MergingKeeps.eq_neg_log_of_monotoneOn`,
  `Words.MergingKeeps.eq_neg_log_of_measurable_restrict`).

Uses `Words.MergingKeeps.logarithmic_law` of `LogarithmicLaw`, `Words.additiveBelowOne_iff` and
`Words.addMonoidHom_ext_Ioo` of `MeasurementClassification`, `Words.AdditiveBelowOne` of
`MeasurementGenerator`, `Words.MergingKeeps` and `Words.weight_mem_Ioo` of `MeasurementWords`,
and `Words.PrimitiveCycle` and `Words.weight` of `PrimitiveWords`; from Mathlib, Steinhaus's
theorem `MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top`. No declaration of the
core is used.
-/
namespace Contraction
namespace Words

open Filter Topology Set
open scoped Pointwise

/-! ## Additive functions on the positive reals -/

section Cauchy

variable {Λ : ℝ → ℝ}

theorem add_nat_mul (hadd : ∀ s t, 0 < s → 0 < t → Λ (s + t) = Λ s + Λ t) {s : ℝ} (hs : 0 < s) :
    ∀ n : ℕ, 0 < n → Λ (n * s) = n * Λ s := by
  intro n hn
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp
    have hns : 0 < (n : ℝ) * s := by positivity
    push_cast
    rw [add_mul, one_mul, hadd _ _ hns hs, ih hn']
    ring

/-- An additive function on the positive reals that is bounded above on an interval is linear. -/
theorem eq_mul_of_add_of_le (hadd : ∀ s t, 0 < s → 0 < t → Λ (s + t) = Λ s + Λ t)
    {α β M : ℝ} (hα : 0 < α) (hαβ : α < β) (hM : ∀ t ∈ Ioo α β, Λ t ≤ M) :
    ∀ s, 0 < s → Λ s = Λ 1 * s := by
  set g : ℝ → ℝ := fun s => Λ s - Λ 1 * s with hg
  have gadd : ∀ s t, 0 < s → 0 < t → g (s + t) = g s + g t := by
    intro s t hs ht
    simp only [hg, hadd s t hs ht]
    ring
  have gnat : ∀ n : ℕ, 0 < n → ∀ s, 0 < s → g (n * s) = n * g s := by
    intro n hn s hs
    exact add_nat_mul gadd hs n hn
  have grat : ∀ q : ℚ, 0 < q → g q = 0 := by
    intro q hq
    have hnum : 0 < q.num := Rat.num_pos.mpr hq
    have hden : 0 < q.den := q.den_pos
    have hq' : (q : ℝ) = (q.num.natAbs : ℝ) / q.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hnum)]
      exact_mod_cast (Rat.num_div_den q).symm
    have h1 : g 1 = 0 := by simp [hg]
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have h2 := gnat q.den hden q hqpos
    have h3 : (q.den : ℝ) * q = q.num.natAbs * 1 := by
      rw [hq', mul_one]
      field_simp
    rw [h3, gnat _ (Int.natAbs_pos.mpr hnum.ne') 1 one_pos, h1, mul_zero] at h2
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    exact (mul_eq_zero.mp h2.symm).resolve_left hd
  set δ := β - α with hδ
  have hδ0 : 0 < δ := by linarith
  set K := M - Λ α + |Λ 1| * δ with hK
  have gsmall : ∀ t, 0 < t → t < δ → g t ≤ K := by
    intro t ht htδ
    have h1 : Λ (α + t) = Λ α + Λ t := hadd α t hα ht
    have h2 : Λ (α + t) ≤ M := hM _ ⟨by linarith, by linarith⟩
    have h3 : -(Λ 1 * t) ≤ |Λ 1| * δ := by
      calc -(Λ 1 * t) ≤ |Λ 1 * t| := neg_le_abs _
        _ = |Λ 1| * t := by rw [abs_mul, abs_of_pos ht]
        _ ≤ |Λ 1| * δ := by gcongr
    simp only [hg, hK]
    linarith
  have gbound : ∀ s, 0 < s → g s ≤ K := by
    intro s hs
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt (show (0 : ℝ) < s by exact hs)
      (show s - δ < s by linarith))
    have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr1
    have hsr : s - δ < r := lt_of_le_of_lt (le_max_right _ _) hr1
    have hdecomp : s = (s - r) + r := by ring
    rw [hdecomp, gadd _ _ (by linarith) hr0, grat r (by exact_mod_cast hr0), add_zero]
    exact gsmall _ (by linarith) (by linarith)
  have gle : ∀ s, 0 < s → g s ≤ 0 := by
    intro s hs
    by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (K / g s)
    have := gbound ((n + 1 : ℕ) * s) (by positivity)
    rw [gnat (n + 1) (Nat.succ_pos n) s hs] at this
    rw [div_lt_iff₀ hpos] at hn
    push_cast at this
    nlinarith
  intro s hs
  have hge : 0 ≤ g s := by
    obtain ⟨r, hr⟩ := exists_rat_gt s
    have hr0 : (0 : ℝ) < r := hs.trans hr
    have h := gadd s (r - s) hs (by linarith)
    rw [show s + (r - s) = (r : ℝ) by ring, grat r (by exact_mod_cast hr0)] at h
    have := gle (r - s) (by linarith)
    linarith
  have := gle s hs
  have hgs : g s = 0 := le_antisymm this hge
  simp only [hg] at hgs
  linarith

end Cauchy

/-! ## The logarithmic coordinate -/

/-- The map `t ↦ 1 - e ^ (-t)`, from `(0, ∞)` onto `(0, 1)`, inverse to `x ↦ -log(1 - x)`. -/
noncomputable def oneSubExpNeg (t : ℝ) : ℝ := 1 - Real.exp (-t)

theorem oneSubExpNeg_pos {t : ℝ} (ht : 0 < t) : 0 < oneSubExpNeg t := by
  unfold oneSubExpNeg
  have : Real.exp (-t) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_zero] at this
  linarith

theorem oneSubExpNeg_lt_one (t : ℝ) : oneSubExpNeg t < 1 := by
  unfold oneSubExpNeg
  linarith [Real.exp_pos (-t)]

theorem pos_of_oneSubExpNeg_pos {t : ℝ} (h : 0 < oneSubExpNeg t) : 0 < t := by
  unfold oneSubExpNeg at h
  by_contra ht
  push Not at ht
  have : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
  linarith

theorem oneSubExpNeg_neg_log {x : ℝ} (hx : x < 1) : oneSubExpNeg (-Real.log (1 - x)) = x := by
  unfold oneSubExpNeg
  rw [neg_neg, Real.exp_log (by linarith)]
  ring

theorem oneSubExpNeg_add (s t : ℝ) :
    oneSubExpNeg (s + t) = oneSubExpNeg s + oneSubExpNeg t - oneSubExpNeg s * oneSubExpNeg t := by
  unfold oneSubExpNeg
  rw [neg_add, Real.exp_add]
  ring

theorem isOpenEmbedding_oneSubExpNeg : Topology.IsOpenEmbedding oneSubExpNeg := by
  have h := ((Homeomorph.subLeft (1 : ℝ)).isOpenEmbedding.comp Real.isOpenEmbedding_exp).comp
    (Homeomorph.neg ℝ).isOpenEmbedding
  convert h using 1
  funext t
  simp [oneSubExpNeg]

theorem continuous_oneSubExpNeg : Continuous oneSubExpNeg :=
  isOpenEmbedding_oneSubExpNeg.continuous

/-- `t ↦ 1 - e ^ (-t)` does not increase distances on `[0, ∞)`. -/
theorem lipschitzOnWith_oneSubExpNeg : LipschitzOnWith 1 oneSubExpNeg (Ici 0) := by
  have key : ∀ s t : ℝ, 0 ≤ t → t ≤ s → |oneSubExpNeg s - oneSubExpNeg t| ≤ |s - t| := by
    intro s t ht hts
    unfold oneSubExpNeg
    have h1 : Real.exp (-s) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : 1 - (s - t) ≤ Real.exp (-(s - t)) := by
      have := Real.add_one_le_exp (-(s - t))
      linarith
    have h4 : Real.exp (-s) = Real.exp (-t) * Real.exp (-(s - t)) := by
      rw [← Real.exp_add]; ring_nf
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have h5 : Real.exp (-t) - Real.exp (-s) ≤ s - t := by
      rw [h4]
      have hexp0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      nlinarith
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total t s with hts | hst
  · exact key s t ht hts
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact key t s hs hst

variable {m : ℝ → ℝ}

/-- Theorem 7.24 in the logarithmic coordinate: `Λ(s) = m(1 - e ^ (-s))` is additive on
`(0, ∞)`. -/
theorem MergingKeeps.add_oneSubExpNeg (hm : MergingKeeps m) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    m (oneSubExpNeg (s + t)) = m (oneSubExpNeg s) + m (oneSubExpNeg t) := by
  rw [oneSubExpNeg_add]
  exact hm.logarithmic_law (oneSubExpNeg_pos hs) (oneSubExpNeg_lt_one s) (oneSubExpNeg_pos ht)
    (oneSubExpNeg_lt_one t)

/-- Paper II (Algebra) at main c21fa109, **Theorem 7.24** (*The logarithmic law*, ALG-181), the
equivalence: `m(a + b - a b) = m(a) + m(b)` on `(0, 1)` exactly when `m(x) = Λ(-log(1 - x))` on
`(0, 1)` for exactly one additive `Λ : ℝ → ℝ`. -/
theorem logarithmic_law_iff :
    (∀ a b, 0 < a → a < 1 → 0 < b → b < 1 → m (a + b - a * b) = m a + m b) ↔
      ∃! Λ : ℝ →+ ℝ, ∀ x, 0 < x → x < 1 → m x = Λ (-Real.log (1 - x)) := by
  constructor
  · intro hlaw
    have hadd : ∀ s t, 0 < s → 0 < t →
        m (oneSubExpNeg (s + t)) = m (oneSubExpNeg s) + m (oneSubExpNeg t) := by
      intro s t hs ht
      rw [oneSubExpNeg_add]
      exact hlaw _ _ (oneSubExpNeg_pos hs) (oneSubExpNeg_lt_one s) (oneSubExpNeg_pos ht)
        (oneSubExpNeg_lt_one t)
    obtain ⟨B, hB⟩ := additiveBelowOne_iff.mp
      (show AdditiveBelowOne fun s => m (oneSubExpNeg s) from fun a b ha hb _ => hadd a b ha hb)
    have hBpos : ∀ s, 0 < s → B s = m (oneSubExpNeg s) := by
      intro s hs
      obtain ⟨n, hn⟩ := exists_nat_gt s
      have hn0' : (0 : ℝ) < n := hs.trans hn
      have hn0 : 0 < n := by exact_mod_cast hn0'
      have hsn : 0 < s / n := div_pos hs hn0'
      have hsn1 : s / n < 1 := by
        rw [div_lt_one hn0']
        exact hn
      have hmul := add_nat_mul (Λ := fun s => m (oneSubExpNeg s)) hadd hsn n hn0
      have hs' : (n : ℝ) * (s / n) = s := by field_simp
      simp only [hs'] at hmul
      calc B s = B (n • (s / n)) := by rw [nsmul_eq_mul, hs']
        _ = n * m (oneSubExpNeg (s / n)) := by rw [map_nsmul, nsmul_eq_mul, hB _ hsn hsn1]
        _ = m (oneSubExpNeg s) := hmul.symm
    have hlog : ∀ y, -Real.log (1 - oneSubExpNeg y) = y := fun y => by
      unfold oneSubExpNeg
      rw [sub_sub_cancel, Real.log_exp, neg_neg]
    refine ⟨B, fun x hx0 hx1 => ?_, fun Λ hΛ => addMonoidHom_ext_Ioo fun y hy0 hy1 => ?_⟩
    · have hpos : 0 < -Real.log (1 - x) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
      rw [hBpos _ hpos, oneSubExpNeg_neg_log hx1]
    · have h := hΛ (oneSubExpNeg y) (oneSubExpNeg_pos hy0) (oneSubExpNeg_lt_one y)
      rw [hlog] at h
      rw [← h, hBpos y hy0]
  · rintro ⟨Λ, hΛ, -⟩ a b ha0 ha1 hb0 hb1
    have hab0 : 0 < a + b - a * b := by nlinarith
    have hab1 : a + b - a * b < 1 := by nlinarith
    rw [hΛ _ hab0 hab1, hΛ a ha0 ha1, hΛ b hb0 hb1, ← map_add]
    congr 1
    rw [show 1 - (a + b - a * b) = (1 - a) * (1 - b) by ring,
      Real.log_mul (by linarith) (by linarith)]
    ring

/-- **Theorem 7.24**, its second sentence: for `m` that passes the test, `m(x) = Λ(-log(1 - x))`
on `(0, 1)` for exactly one additive `Λ : ℝ → ℝ`. -/
theorem MergingKeeps.existsUnique_logarithm (hm : MergingKeeps m) :
    ∃! Λ : ℝ →+ ℝ, ∀ x, 0 < x → x < 1 → m x = Λ (-Real.log (1 - x)) :=
  logarithmic_law_iff.mp fun _ _ ha0 ha1 hb0 hb1 => hm.logarithmic_law ha0 ha1 hb0 hb1

/-- Theorem 7.25 on an interval of the logarithmic coordinate. -/
theorem MergingKeeps.eq_neg_log_of_le_on_Ioo (hm : MergingKeeps m) {α β M : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hM : ∀ t ∈ Ioo α β, m (oneSubExpNeg t) ≤ M) :
    ∀ x, 0 < x → x < 1 → m x = -m (oneSubExpNeg 1) * Real.log (1 - x) := by
  have hlin := eq_mul_of_add_of_le (Λ := fun s => m (oneSubExpNeg s))
    (fun s t hs ht => hm.add_oneSubExpNeg hs ht) hα hαβ hM
  intro x hx0 hx1
  have hs : 0 < -Real.log (1 - x) := by
    have : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have h := hlin _ hs
  simp only [oneSubExpNeg_neg_log hx1] at h
  rw [h]
  ring

/-- Theorem 7.25 when the bound holds on a set of the logarithmic coordinate whose sum set is a
neighbourhood of a point. -/
theorem MergingKeeps.eq_neg_log_of_le_of_add_mem_nhds (hm : MergingKeeps m) {E : Set ℝ}
    (hE : E ⊆ Ioi 0) {c : ℝ} (hc : E + E ∈ 𝓝 c) {M : ℝ} (hM : ∀ t ∈ E, m (oneSubExpNeg t) ≤ M) :
    ∀ x, 0 < x → x < 1 → m x = -m (oneSubExpNeg 1) * Real.log (1 - x) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hc
  have hsum : ∀ t ∈ E + E, 0 < t ∧ m (oneSubExpNeg t) ≤ 2 * M := by
    intro t ht
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp ht
    have hx0 : 0 < x := hE hx
    have hy0 : 0 < y := hE hy
    refine ⟨by linarith, ?_⟩
    rw [hm.add_oneSubExpNeg hx0 hy0]
    linarith [hM x hx, hM y hy]
  have hmem : ∀ t, |t - c| < ε → t ∈ E + E := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq]; exact ht)
  have hα : 0 < c - ε / 2 :=
    (hsum _ (hmem _ (by rw [show c - ε / 2 - c = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]; linarith))).1
  refine hm.eq_neg_log_of_le_on_Ioo (M := 2 * M) hα (show c - ε / 2 < c + ε / 2 by linarith)
    fun t ht => ?_
  refine (hsum t (hmem t ?_)).2
  rw [abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-! ## Sum sets: Steinhaus's and Piccard's theorems -/

section SumSets

open MeasureTheory

/-- For a measurable set `F` of positive measure, some `F ∩ (c - F)` has positive measure: the
measures of these sets integrate to `vol(F) ^ 2`. -/
theorem exists_pos_volume_inter_sub {F : Set ℝ} (hF : MeasurableSet F) (hpos : 0 < volume F) :
    ∃ c : ℝ, 0 < volume (F ∩ {x | c - x ∈ F}) := by
  by_contra! h
  set S : Set (ℝ × ℝ) := {p | p.2 ∈ F ∧ p.1 - p.2 ∈ F} with hSdef
  have hS : MeasurableSet S :=
    (measurable_snd hF).inter ((measurable_fst.sub measurable_snd) hF)
  have h1 : (volume.prod volume) S = 0 := by
    rw [Measure.prod_apply hS]
    have : ∀ c : ℝ, volume (Prod.mk c ⁻¹' S) = 0 := by
      intro c
      have hc : Prod.mk c ⁻¹' S = F ∩ {x | c - x ∈ F} := by
        ext x
        simp [hSdef]
      rw [hc]
      exact nonpos_iff_eq_zero.mp (h c)
    simp [this]
  have h2 : (volume.prod volume) S = volume F * volume F := by
    rw [Measure.prod_apply_symm hS]
    have : ∀ x : ℝ, volume ((fun c => (c, x)) ⁻¹' S) = F.indicator (fun _ => volume F) x := by
      intro x
      by_cases hx : x ∈ F
      · rw [Set.indicator_of_mem hx]
        have hpre : (fun c => (c, x)) ⁻¹' S = (fun c => c + -x) ⁻¹' F := by
          ext c
          simp [hSdef, hx, sub_eq_add_neg]
        rw [hpre, measure_preimage_add_right]
      · rw [Set.indicator_of_notMem hx]
        have hpre : (fun c => (c, x)) ⁻¹' S = ∅ := by
          ext c
          simp [hSdef, hx]
        rw [hpre, measure_empty]
    simp_rw [this]
    rw [lintegral_indicator_const hF]
  rw [h1] at h2
  exact hpos.ne' (mul_self_eq_zero.mp h2.symm)

/-- **Steinhaus's theorem** for sums: the sum set of a measurable set of positive measure is a
neighbourhood of a point. -/
theorem exists_add_mem_nhds_of_measure {E : Set ℝ} (hE : MeasurableSet E) (hpos : 0 < volume E) :
    ∃ c : ℝ, E + E ∈ 𝓝 c := by
  obtain ⟨F, hFm, hFE, hFpos, hFfin⟩ := Measure.exists_subset_measure_lt_top hE hpos
  obtain ⟨c, hc⟩ := exists_pos_volume_inter_sub hFm hFpos
  set G := F ∩ {x | c - x ∈ F} with hGdef
  have hGm : MeasurableSet G := hFm.inter ((measurable_const.sub measurable_id) hFm)
  have hGfin : volume G ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hFfin).ne
  have hGG : G - G ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume G hGm hc hGfin
  refine ⟨c, ?_⟩
  have hpre : (fun t => t - c) ⁻¹' (G - G) ∈ 𝓝 c :=
    (continuous_sub_right c).continuousAt.preimage_mem_nhds (by rwa [sub_self])
  refine Filter.mem_of_superset hpre fun t ht => ?_
  obtain ⟨g1, hg1, g2, hg2, h⟩ := Set.mem_sub.mp ht
  exact Set.mem_add.mpr ⟨g1, hFE hg1.1, c - g2, hFE hg2.2, by linarith⟩

/-- **Piccard's theorem** for sums: the sum set of a non-meagre set with the Baire property is a
neighbourhood of a point. -/
theorem exists_add_mem_nhds_of_baire {E : Set ℝ} (hE : BaireMeasurableSet E)
    (hnm : ¬IsMeagre E) : ∃ c : ℝ, E + E ∈ 𝓝 c := by
  obtain ⟨U, hU, hEU⟩ := hE.residualEq_isOpen
  have hdiff : IsMeagre (U \ E) :=
    Filter.mem_of_superset hEU fun x hx hxUE => hxUE.2 (hx.mpr hxUE.1)
  have hUne : U.Nonempty := by
    by_contra hU0
    rw [Set.not_nonempty_iff_eq_empty] at hU0
    subst hU0
    exact hnm (Filter.mem_of_superset hEU fun x hx hxE => (hx.mp hxE : x ∈ (∅ : Set ℝ)))
  obtain ⟨p, hp⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  refine ⟨2 * p, Filter.mem_of_superset (Metric.ball_mem_nhds (2 * p) hr) fun t ht => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at ht
  set V := Metric.ball p r ∩ (fun x => t - x) ⁻¹' Metric.ball p r with hV
  have hVo : IsOpen V :=
    Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (continuous_const.sub continuous_id))
  have hVne : t / 2 ∈ V := by
    have h2 : |t / 2 - p| < r := by
      rw [show t / 2 - p = (t - 2 * p) / 2 by ring, abs_div, abs_two]
      linarith [abs_nonneg (t - 2 * p)]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]; exact h2
    · simp only [mem_preimage, Metric.mem_ball, Real.dist_eq]
      rw [show t - t / 2 = t / 2 by ring]; exact h2
  have hbad : IsMeagre ((U \ E) ∪ (fun x => t - x) ⁻¹' (U \ E)) :=
    hdiff.union (hdiff.preimage_of_isOpenMap (continuous_const.sub continuous_id)
      (Homeomorph.subLeft t).isOpenMap)
  by_contra hnot
  have hsub : V ⊆ (U \ E) ∪ (fun x => t - x) ⁻¹' (U \ E) := by
    intro x hx
    by_cases hxE : x ∈ E
    · right
      exact ⟨hball hx.2, fun htx => hnot (Set.mem_add.mpr ⟨x, hxE, t - x, htx, by ring⟩)⟩
    · left
      exact ⟨hball hx.1, hxE⟩
  exact not_isMeagre_of_isOpen hVo ⟨t / 2, hVne⟩ (hbad.mono hsub)

end SumSets

/-! ## Theorem 7.25 -/

section Regularity

open MeasureTheory

variable {m : ℝ → ℝ}

/-- The merging test is linear, so `-m` passes it with `m`. -/
theorem MergingKeeps.neg (hm : MergingKeeps m) : MergingKeeps fun x => -m x := by
  intro k hk w hw hS
  obtain ⟨hs, heq⟩ := hm k hk w hw hS
  refine ⟨by simpa only [abs_neg] using hs, ?_⟩
  rw [tsum_neg, heq]

theorem image_oneSubExpNeg_preimage {E : Set ℝ} (hE : E ⊆ Ioo 0 1) :
    oneSubExpNeg '' (oneSubExpNeg ⁻¹' E) = E :=
  Set.image_preimage_eq_of_subset fun x hx =>
    ⟨-Real.log (1 - x), oneSubExpNeg_neg_log (hE hx).2⟩

theorem preimage_oneSubExpNeg_subset {E : Set ℝ} (hE : E ⊆ Ioo 0 1) :
    oneSubExpNeg ⁻¹' E ⊆ Ioi 0 :=
  fun _ ht => pos_of_oneSubExpNeg_pos (hE ht).1

/-- The logarithmic coordinate does not decrease measure: `vol(E) ≤ vol(φ(E))` with
`φ(x) = -log(1 - x)`. -/
theorem volume_le_volume_preimage_oneSubExpNeg {E : Set ℝ} (hE : E ⊆ Ioo 0 1) :
    volume E ≤ volume (oneSubExpNeg ⁻¹' E) := by
  have hL := lipschitzOnWith_oneSubExpNeg.mono
    ((preimage_oneSubExpNeg_subset hE).trans Ioi_subset_Ici_self)
  have h := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [image_oneSubExpNeg_preimage hE, hausdorffMeasure_real] at h
  simpa using h

/-- Paper II (Algebra) at main c21fa109, **Theorem 7.25** (*Regularity*, ALG-182), (2) ⇒ (1),
bounded above: a function that passes the test and that is bounded above on a Lebesgue measurable
set of positive measure in `(0, 1)` is `-c log(1 - x)` on `(0, 1)`. -/
theorem MergingKeeps.eq_neg_log_of_le_of_measure (hm : MergingKeeps m) {E : Set ℝ}
    (hE : NullMeasurableSet E volume) (hE01 : E ⊆ Ioo 0 1) (hpos : 0 < volume E) {M : ℝ}
    (hM : ∀ x ∈ E, m x ≤ M) : ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) := by
  obtain ⟨E₀, hE₀E, hE₀m, hE₀ae⟩ := hE.exists_measurable_subset_ae_eq
  have hpos₀ : 0 < volume E₀ := by rwa [measure_congr hE₀ae]
  have hE₀01 : E₀ ⊆ Ioo 0 1 := hE₀E.trans hE01
  have hE'm : MeasurableSet (oneSubExpNeg ⁻¹' E₀) := continuous_oneSubExpNeg.measurable hE₀m
  obtain ⟨c, hc⟩ := exists_add_mem_nhds_of_measure hE'm
    (hpos₀.trans_le (volume_le_volume_preimage_oneSubExpNeg hE₀01))
  exact ⟨_, hm.eq_neg_log_of_le_of_add_mem_nhds (preimage_oneSubExpNeg_subset hE₀01) hc
    fun t ht => hM _ (hE₀E ht)⟩

/-- **Theorem 7.25**, (3) ⇒ (1), bounded above: a function that passes the test and that is
bounded above on a non-meagre set with the Baire property in `(0, 1)` is `-c log(1 - x)` on
`(0, 1)`. -/
theorem MergingKeeps.eq_neg_log_of_le_of_baire (hm : MergingKeeps m) {E : Set ℝ}
    (hE : BaireMeasurableSet E) (hnm : ¬IsMeagre E) (hE01 : E ⊆ Ioo 0 1) {M : ℝ}
    (hM : ∀ x ∈ E, m x ≤ M) : ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) := by
  have hE'b : BaireMeasurableSet (oneSubExpNeg ⁻¹' E) :=
    hE.preimage continuous_oneSubExpNeg isOpenEmbedding_oneSubExpNeg.isOpenMap
  have hE'nm : ¬IsMeagre (oneSubExpNeg ⁻¹' E) := by
    intro h
    have h' := isOpenEmbedding_oneSubExpNeg.isInducing.isMeagre_image h
    rw [image_oneSubExpNeg_preimage hE01] at h'
    exact hnm h'
  obtain ⟨c, hc⟩ := exists_add_mem_nhds_of_baire hE'b hE'nm
  exact ⟨_, hm.eq_neg_log_of_le_of_add_mem_nhds (preimage_oneSubExpNeg_subset hE01) hc
    fun t ht => hM _ ht⟩

theorem eq_neg_log_of_neg {m : ℝ → ℝ}
    (h : ∃ c : ℝ, ∀ x, 0 < x → x < 1 → -m x = -c * Real.log (1 - x)) :
    ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, fun x hx0 hx1 => by linarith [hc x hx0 hx1]⟩

/-- **Theorem 7.25**, (2) ⇒ (1), bounded below. -/
theorem MergingKeeps.eq_neg_log_of_ge_of_measure (hm : MergingKeeps m) {E : Set ℝ}
    (hE : NullMeasurableSet E volume) (hE01 : E ⊆ Ioo 0 1) (hpos : 0 < volume E) {M : ℝ}
    (hM : ∀ x ∈ E, M ≤ m x) : ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) :=
  eq_neg_log_of_neg (hm.neg.eq_neg_log_of_le_of_measure hE hE01 hpos (M := -M)
    fun x hx => neg_le_neg (hM x hx))

/-- **Theorem 7.25**, (3) ⇒ (1), bounded below. -/
theorem MergingKeeps.eq_neg_log_of_ge_of_baire (hm : MergingKeeps m) {E : Set ℝ}
    (hE : BaireMeasurableSet E) (hnm : ¬IsMeagre E) (hE01 : E ⊆ Ioo 0 1) {M : ℝ}
    (hM : ∀ x ∈ E, M ≤ m x) : ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) :=
  eq_neg_log_of_neg (hm.neg.eq_neg_log_of_le_of_baire hE hnm hE01 (M := -M)
    fun x hx => neg_le_neg (hM x hx))

/-- A one-sided bound on an interval suffices. -/
theorem MergingKeeps.eq_neg_log_of_le_on_interval (hm : MergingKeeps m) {α β M : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) (hM : ∀ x ∈ Ioo α β, m x ≤ M) :
    ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) := by
  refine hm.eq_neg_log_of_le_of_measure measurableSet_Ioo.nullMeasurableSet ?_ ?_ hM
  · exact Ioo_subset_Ioo hα hβ
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)

end Regularity

/-! ## Consequences: Corollary 7.26 and Proposition 7.19, sufficient conditions, and the
equivalence of Theorem 7.25 -/

section Consequences

open MeasureTheory

variable {m : ℝ → ℝ}

/-- A one-sided bound near `0` suffices. -/
theorem MergingKeeps.eq_neg_log_of_le_near_zero (hm : MergingKeeps m) {x₀ M : ℝ} (hx₀ : 0 < x₀)
    (hM : ∀ x, 0 < x → x < x₀ → m x ≤ M) :
    ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) :=
  hm.eq_neg_log_of_le_on_interval (α := 0) (β := min x₀ 1) le_rfl (lt_min hx₀ one_pos)
    (min_le_right _ _) fun x hx => hM x hx.1 (lt_of_lt_of_le hx.2 (min_le_left _ _))

/-- Paper II (Algebra) at main c21fa109, Corollary 7.26 (*Measurements of any sign*, ALG-122), as
a corollary of Theorem 7.25: the power bound `|m(x)| ≤ C x ^ α` near `0` is used only as a bound
above near `0`. -/
theorem MergingKeeps.measurements_any_sign_of_regularity (hm : MergingKeeps m) {C α x₀ : ℝ}
    (hα : 0 < α) (hx₀ : 0 < x₀) (hD : ∀ x, 0 < x → x ≤ x₀ → |m x| ≤ C * x ^ α) :
    ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) := by
  refine hm.eq_neg_log_of_le_near_zero (x₀ := min x₀ 1) (M := |C|) (lt_min hx₀ one_pos)
    fun x hx0 hx1 => ?_
  have hxx₀ : x ≤ x₀ := (lt_of_lt_of_le hx1 (min_le_left _ _)).le
  have hx1' : x ≤ 1 := (lt_of_lt_of_le hx1 (min_le_right _ _)).le
  have hpow0 : 0 ≤ x ^ α := Real.rpow_nonneg hx0.le α
  have hpow1 : x ^ α ≤ 1 := Real.rpow_le_one hx0.le hx1' hα.le
  calc m x ≤ |m x| := le_abs_self _
    _ ≤ C * x ^ α := hD x hx0 hxx₀
    _ ≤ |C| * x ^ α := by gcongr; exact le_abs_self C
    _ ≤ |C| * 1 := by gcongr
    _ = |C| := mul_one _

/-- Paper II (Algebra) at main c21fa109, Proposition 7.19 (*The determinant is forced*, ALG-111),
the finite-valued case, as a corollary of Theorem 7.25: a measurement `m : (0, 1) → [0, ∞)` that
merging keeps is `-c log(1 - x)` with `c ≥ 0`. -/
theorem determinant_forced_of_finite (m : ℝ → ENNReal) (hfin : ∀ x, 0 < x → x < 1 → m x ≠ ⊤)
    (h : ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
      m (∑ i, w i) = ∑' c : PrimitiveCycle (Fin k), m (weight w c.1)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, 0 < x → x < 1 → m x = ENNReal.ofReal (-c * Real.log (1 - x)) := by
  set m' : ℝ → ℝ := fun x => (m x).toReal with hm'
  have hkeep : MergingKeeps m' := by
    intro k hk w hw hS
    have hterm : ∀ c : PrimitiveCycle (Fin k), m (weight w c.1) ≠ ⊤ := fun c =>
      hfin _ (weight_mem_Ioo hw c).1 (weight_mem_Ioo hw c).2
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    have hS0 : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => (hw i).1) hne
    have htop : ∑' c : PrimitiveCycle (Fin k), m (weight w c.1) ≠ ⊤ := by
      rw [← h k hk w hw hS]
      exact hfin _ hS0 hS
    refine ⟨?_, ?_⟩
    · simp only [hm', abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.summable_toReal htop
    · simp only [hm']
      rw [← ENNReal.tsum_toReal_eq hterm, ← h k hk w hw hS]
  obtain ⟨c, hc⟩ := eq_neg_log_of_neg (hkeep.neg.eq_neg_log_of_le_on_interval (α := 0) (β := 1)
    (M := 0) le_rfl one_pos le_rfl fun x _ => by simp [hm', ENNReal.toReal_nonneg])
  have hc0 : 0 ≤ c := by
    have h2 := hc (1 / 2) (by norm_num) (by norm_num)
    have hlog : Real.log (1 - 1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hnn : 0 ≤ m' (1 / 2) := ENNReal.toReal_nonneg
    rw [h2] at hnn
    nlinarith
  refine ⟨c, hc0, fun x hx0 hx1 => ?_⟩
  rw [← hc x hx0 hx1, hm', ENNReal.ofReal_toReal (hfin x hx0 hx1)]

/-- Continuity at one point suffices. -/
theorem MergingKeeps.eq_neg_log_of_continuousAt (hm : MergingKeeps m) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) (hc : ContinuousAt m x₀) :
    ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  set α := max 0 (x₀ - δ / 2)
  set β := min 1 (x₀ + δ / 2)
  refine hm.eq_neg_log_of_le_on_interval (α := α) (β := β) (M := m x₀ + 1) (le_max_left _ _)
    ?_ (min_le_left _ _) fun x hx => ?_
  · exact max_lt (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith))
  · have hxα := lt_of_le_of_lt (le_max_right _ _) hx.1
    have hxβ := lt_of_lt_of_le hx.2 (min_le_right _ _)
    have hd : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have := hball hd
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.2]

/-- Monotonicity on one interval suffices. -/
theorem MergingKeeps.eq_neg_log_of_monotoneOn (hm : MergingKeeps m) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) (hmono : MonotoneOn m (Ioo α β) ∨ AntitoneOn m (Ioo α β)) :
    ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) := by
  set γ := (α + β) / 2
  have hγ : γ ∈ Ioo α β := ⟨by simp only [γ]; linarith, by simp only [γ]; linarith⟩
  rcases hmono with hmono | hanti
  · refine hm.eq_neg_log_of_le_on_interval (α := α) (β := γ) (M := m γ) hα hγ.1
      (by linarith [hγ.2]) fun x hx => ?_
    exact hmono ⟨hx.1, hx.2.trans hγ.2⟩ hγ hx.2.le
  · refine hm.eq_neg_log_of_le_on_interval (α := γ) (β := β) (M := m γ) (by linarith [hγ.1])
      hγ.2 hβ fun x hx => ?_
    exact hanti hγ ⟨hγ.1.trans hx.1, hx.2⟩ hx.1.le

/-- Measurability on one measurable set of positive measure suffices: Theorem 7.25, (4) ⇒ (1),
for a Borel measurable set and a Borel measurable restriction. -/
theorem MergingKeeps.eq_neg_log_of_measurable_restrict (hm : MergingKeeps m) {E : Set ℝ}
    (hE : MeasurableSet E) (hE01 : E ⊆ Ioo 0 1) (hpos : 0 < volume E)
    (hmeas : Measurable (E.domRestrict m)) :
    ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) := by
  set F : ℕ → Set ℝ := fun n => Subtype.val '' ((E.domRestrict m) ⁻¹' Iic (n : ℝ)) with hF
  have hFm : ∀ n, MeasurableSet (F n) := fun n => hE.subtype_image (hmeas measurableSet_Iic)
  have hcover : E = ⋃ n, F n := by
    ext x
    simp only [hF, mem_iUnion, mem_image, mem_preimage, mem_Iic]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge (m x)
      exact ⟨n, ⟨x, hx⟩, hn, rfl⟩
    · rintro ⟨n, ⟨y, hy⟩, -, rfl⟩
      exact hy
  have : ∃ n, 0 < volume (F n) := by
    by_contra! h0
    have : volume E = 0 := by
      rw [hcover]
      exact measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (h0 n)
    exact hpos.ne' this
  obtain ⟨n, hn⟩ := this
  refine hm.eq_neg_log_of_le_of_measure (hFm n).nullMeasurableSet ?_ hn (M := n) ?_
  · rintro _ ⟨y, -, rfl⟩
    exact hE01 y.2
  · rintro _ ⟨y, hy, rfl⟩
    exact hy

/-- `|-c log(1 - x)| ≤ |c| log 2` for `0 < x < 1/2`: a function `-c log(1 - x)` is bounded on
`(0, 1/2)`, which gives (1) ⇒ (2) and (1) ⇒ (3) of Theorem 7.25. -/
theorem abs_neg_mul_log_le {c x : ℝ} (hx0 : 0 < x) (hx : x < 1 / 2) :
    |-c * Real.log (1 - x)| ≤ |c| * Real.log 2 := by
  have h1 : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
  have h2 : -Real.log 2 < Real.log (1 - x) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by norm_num; linarith)
  rw [abs_mul, abs_neg, abs_of_neg h1]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)

/-- Paper II (Algebra) at main c21fa109, **Theorem 7.25** (*Regularity*, ALG-182), the
equivalence of (1), (2) and (3), for `m` that passes the test: (1) `m(x) = -c log(1 - x)` on
`(0, 1)`; (2) `m` is bounded above, or bounded below, on a Lebesgue measurable set of positive
measure in `(0, 1)`; (3) `m` is bounded above, or bounded below, on a non-meagre set with the
Baire property in `(0, 1)`. -/
theorem MergingKeeps.regularity_tfae (hm : MergingKeeps m) :
    List.TFAE [∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x),
      ∃ E : Set ℝ, NullMeasurableSet E volume ∧ E ⊆ Ioo 0 1 ∧ 0 < volume E ∧
        ((∃ M, ∀ x ∈ E, m x ≤ M) ∨ ∃ M, ∀ x ∈ E, M ≤ m x),
      ∃ E : Set ℝ, BaireMeasurableSet E ∧ ¬IsMeagre E ∧ E ⊆ Ioo 0 1 ∧
        ((∃ M, ∀ x ∈ E, m x ≤ M) ∨ ∃ M, ∀ x ∈ E, M ≤ m x)] := by
  have hbound : ∀ c : ℝ, (∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x)) →
      ∀ x ∈ Ioo (0 : ℝ) (1 / 2), m x ≤ |c| * Real.log 2 := fun c hc x hx => by
    rw [hc x hx.1 (by linarith [hx.2])]
    exact (le_abs_self _).trans (abs_neg_mul_log_le hx.1 hx.2)
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (by norm_num)
  tfae_have 1 → 2 := by
    rintro ⟨c, hc⟩
    refine ⟨Ioo 0 (1 / 2), measurableSet_Ioo.nullMeasurableSet, hsub, ?_,
      Or.inl ⟨_, hbound c hc⟩⟩
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  tfae_have 1 → 3 := by
    rintro ⟨c, hc⟩
    exact ⟨Ioo 0 (1 / 2), isOpen_Ioo.baireMeasurableSet,
      not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.mpr (by norm_num)), hsub,
      Or.inl ⟨_, hbound c hc⟩⟩
  tfae_have 2 → 1 := by
    rintro ⟨E, hE, hE01, hpos, ⟨M, hM⟩ | ⟨M, hM⟩⟩
    · exact hm.eq_neg_log_of_le_of_measure hE hE01 hpos hM
    · exact hm.eq_neg_log_of_ge_of_measure hE hE01 hpos hM
  tfae_have 3 → 1 := by
    rintro ⟨E, hE, hnm, hE01, ⟨M, hM⟩ | ⟨M, hM⟩⟩
    · exact hm.eq_neg_log_of_le_of_baire hE hnm hE01 hM
    · exact hm.eq_neg_log_of_ge_of_baire hE hnm hE01 hM
  tfae_finish

/-- **Theorem 7.25**, (1) ⇒ (4): if `m(x) = -c log(1 - x)` on `(0, 1)`, then `m` restricted to a
Lebesgue measurable set of positive measure, `(0, 1)`, is measurable for the Lebesgue measure. -/
theorem exists_nullMeasurable_restrict_of_eq_neg_log {c : ℝ}
    (h : ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x)) :
    ∃ E : Set ℝ, NullMeasurableSet E volume ∧ E ⊆ Ioo 0 1 ∧ 0 < volume E ∧
      NullMeasurable m (volume.restrict E) := by
  refine ⟨Ioo 0 1, measurableSet_Ioo.nullMeasurableSet, subset_rfl, ?_, ?_⟩
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  · have hg : Measurable fun x : ℝ => -c * Real.log (1 - x) := by fun_prop
    have hEq : m =ᵐ[volume.restrict (Ioo 0 1)] fun x => -c * Real.log (1 - x) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => h x hx.1 hx.2
    exact (hg.aemeasurable.congr hEq.symm).nullMeasurable

/-- **Theorem 7.25**, (4) ⇒ (1) (Paper II (Algebra) at main c21fa109, ALG-182), for a Lebesgue
measurable set and a restriction measurable for the Lebesgue measure: if `m` passes the test and
is measurable for the Lebesgue measure restricted to a Lebesgue measurable set `E ⊆ (0, 1)` of
positive measure, then `m(x) = -c log(1 - x)` on `(0, 1)`. The sets `{x ∈ E : m(x) ≤ n}` cover
`E`, so one of them has positive measure, and (2) ⇒ (1) applies to it. -/
theorem MergingKeeps.eq_neg_log_of_nullMeasurable_restrict (hm : MergingKeeps m) {E : Set ℝ}
    (hE : NullMeasurableSet E volume) (hE01 : E ⊆ Ioo 0 1) (hpos : 0 < volume E)
    (hmeas : NullMeasurable m (volume.restrict E)) :
    ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) := by
  have hF : ∀ n : ℕ, NullMeasurableSet (m ⁻¹' Iic (n : ℝ) ∩ E) volume := fun n =>
    (nullMeasurableSet_restrict hE).mp (hmeas measurableSet_Iic)
  have hcover : E = ⋃ n : ℕ, m ⁻¹' Iic (n : ℝ) ∩ E := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_Iic]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge (m x)
      exact ⟨n, hn, hx⟩
    · rintro ⟨n, -, hx⟩
      exact hx
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < volume (m ⁻¹' Iic (n : ℝ) ∩ E) := by
    by_contra! h0
    have : volume E = 0 := by
      rw [hcover]
      exact measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (h0 n)
    exact hpos.ne' this
  exact hm.eq_neg_log_of_le_of_measure (hF n) (fun x hx => hE01 hx.2) hn (M := n)
    fun x hx => hx.1

end Consequences

end Words
end Contraction
