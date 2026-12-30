import TranscendentalSyntaxMathlib.Analysis.BanachMeasurements
import TranscendentalSyntaxMathlib.Analysis.MeasurementClassification

/-!
# The general solution with values in a real Banach space

Theorem 7.20 (*The general solution*, ALG-180) of Paper II (Algebra) at main c21fa109, for values
in a real Banach space `E`, as Remark 7.31 (*Values in a Banach space*, ALG-187) states it:
`m : ℝ → E` passes the test read in norm (`Words.MergingKeepsIn`) exactly when
`m(x) = ∑_{n ≥ 1} A(x ^ n) / n` on `(0, 1)` (`Words.ofGeneratorIn`) for an additive map
`A : ℝ → E` that is summable in norm, condition (Adm) in norm (`Words.AdmissibleIn`)
(`Words.mergingKeepsIn_iff_additive`); and then `A(y) = ∑_d μ(d) m(y ^ d) / d` on `(0, 1)`
(`Words.generatorIn`, `Words.eq_generatorIn_of_eq_ofGeneratorIn`). These generalise the real
case (`Words.mergingKeeps_iff_additive`).

The proof reads the remark's "since their proofs use only sums that converge absolutely" in two
parts.

- The decay along words uses only the summability half of the test, so it holds for the norm of
  `m`: Lemmas A.17 (doubling) and A.18 (blocks), in the forms of `MeasurementWords`, and Lemma
  A.19(2) with the weight `1` are restated for a real function `g` whose absolute values are
  summable over the primitive words up to rotation (`Words.CycleSummable`), which both `m` for
  real values (`Words.MergingKeeps.cycleSummable`) and `‖m‖`
  (`Words.MergingKeepsIn.cycleSummable_norm`) are. The proofs are those of `MeasurementWords`
  and `MeasurementGenerator` for `MergingKeeps`, word for word.
- The identities (Möbius inversion, additivity of the generator, Lemma A.19(1), the test for
  `m_A`) pass to `E` through the continuous linear functionals, which commute with the
  absolutely convergent sums and separate the points of `E` (Hahn-Banach). The additive
  extension of a map additive below one is built by the formula of `MeasurementClassification`
  (`Words.additiveExtensionIn`).

Uses `Words.MergingKeepsIn`, `Words.MergingKeepsIn.comp` of `BanachMeasurements`;
`Words.Admissible`, `Words.Admissible.summable_pow`, `Words.ofGenerator`,
`Words.mergingKeeps_iff_additive`, `Words.eq_generator_of_eq_ofGenerator_additive`,
`Words.additiveExtension`, `Words.oddNearZero`, `Words.AdditiveBelowOne.additiveExtension_add`
and `Words.AdditiveBelowOne.additiveExtension_eq_self` of `MeasurementClassification`;
`Words.generator`, `Words.AdditiveBelowOne`, `Words.MergingKeeps.generator_add`,
`Words.MergingKeeps.hasSum_generator`, `Words.div_nat_le_self` and
`Words.eq_of_power_eq_power_same` of `MeasurementGenerator`; `Words.MergingKeeps`,
`Words.wordWeight`, `Words.weight_mem_Ioo`, `Words.wordWeight_pos`, `Words.wordWeight_lt_one`,
`Words.lt_one_of_sum_lt_one`, `Words.primitiveCycleEquiv`, `Words.weight_map_equiv`,
`Words.summable_primitiveWords_of_summable`, `Words.hasSum_cycles_of_hasSum_words`,
`Words.natCard_fibre_primitive_length`, `Words.le_cycleCount_two`, `Words.Block`, `Words.glue`,
`Words.exists_glue`, `Words.wordWeight_glue`, `Words.sum_vector_wordWeight` and
`Words.wordWeight_power` of `MeasurementWords`; `Words.PrimitiveCycle`, `Words.IsPrimitive`,
`Words.IsPrimitive.of_map`, `Words.weight`, `Words.power`, `Words.length_power`,
`Words.cycleCount` and `Words.cycleCount_zero` of `PrimitiveWords`; and
`Words.tsum_const_of_finite` of `ForcedLogarithm`. No declaration of the core is used.
-/

namespace Contraction
namespace Words

open Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-! ## Values in a real Banach space -/

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem MergingKeepsIn.cycleSummable_norm {m : ℝ → E} (hm : MergingKeepsIn m) :
    CycleSummable fun x => ‖m x‖ :=
  fun k hk w hw hS => by simpa only [abs_norm] using (hm k hk w hw hS).1

omit [NormedSpace ℝ E] in
/-- The test in norm only reads `m` on `(0, 1)`. -/
theorem MergingKeepsIn.congr {m m' : ℝ → E} (hm : MergingKeepsIn m)
    (h : ∀ x, 0 < x → x < 1 → m x = m' x) : MergingKeepsIn m' := by
  intro k hk w hw hS
  obtain ⟨hs, heq⟩ := hm k hk w hw hS
  have hc : ∀ c : PrimitiveCycle (Fin k), m (weight w c.1) = m' (weight w c.1) := fun c =>
    h _ (weight_mem_Ioo hw c).1 (weight_mem_Ioo hw c).2
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hS0 : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => (hw i).1) hne
  simp only [hc] at hs heq
  exact ⟨hs, by rw [heq, h _ hS0 hS]⟩

/-- Condition (Adm) in norm: for every finite family of positive weights with a sum less than
`1`, `∑_u ‖A(w_u)‖ / |u| < ∞`. -/
def AdmissibleIn (A : ℝ → E) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i) → ∑ i, w i < 1 →
    Summable fun u : List (Fin k) => ‖A (wordWeight w u)‖ / u.length

omit [NormedSpace ℝ E] in
/-- (Adm) in norm is (Adm) for the norm. -/
theorem admissibleIn_iff_admissible_norm {A : ℝ → E} :
    AdmissibleIn A ↔ Admissible fun x => ‖A x‖ := by
  simp only [AdmissibleIn, Admissible, abs_norm]

/-- For real values, (Adm) in norm is (Adm). -/
theorem admissibleIn_iff {A : ℝ → ℝ} : AdmissibleIn A ↔ Admissible A := by
  simp only [AdmissibleIn, Admissible, Real.norm_eq_abs]

/-- The measurement of a generator `A : ℝ → E`: `m_A(x) = ∑_{n ≥ 1} A(x ^ n) / n`. -/
noncomputable def ofGeneratorIn (A : ℝ → E) (x : ℝ) : E := ∑' n : ℕ, (n : ℝ)⁻¹ • A (x ^ n)

theorem ofGeneratorIn_real (A : ℝ → ℝ) (x : ℝ) : ofGeneratorIn A x = ofGenerator A x := by
  unfold ofGeneratorIn ofGenerator
  congr 1
  funext n
  rw [smul_eq_mul, inv_mul_eq_div]

/-- The generator of `m : ℝ → E`: `A_m(y) = ∑_{d ≥ 1} μ(d) m(y ^ d) / d`. -/
noncomputable def generatorIn (m : ℝ → E) (y : ℝ) : E := ∑' d : ℕ, ((μ d : ℝ) / d) • m (y ^ d)

theorem generatorIn_real (m : ℝ → ℝ) (y : ℝ) : generatorIn m y = generator m y := by
  unfold generatorIn generator
  congr 1
  funext d
  rw [smul_eq_mul]
  ring

variable {A : ℝ → E}

theorem AdmissibleIn.summable_norm_pow (hadm : AdmissibleIn A) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) : Summable fun n : ℕ => ‖(n : ℝ)⁻¹ • A (x ^ n)‖ := by
  refine ((admissibleIn_iff_admissible_norm.mp hadm).summable_pow hx0 hx1).congr fun n => ?_
  rw [abs_norm, norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]

/-- A continuous linear functional of a generator with (Adm) in norm has (Adm). -/
theorem AdmissibleIn.comp (hadm : AdmissibleIn A) (φ : StrongDual ℝ E) :
    Admissible fun x => φ (A x) := by
  intro k hk w hw hS
  refine Summable.of_nonneg_of_le (fun u => by positivity) (fun u => ?_)
    ((hadm k hk w hw hS).mul_left ‖φ‖)
  rw [mul_div_assoc']
  gcongr
  rw [← Real.norm_eq_abs]
  exact φ.le_opNorm _

theorem AdmissibleIn.norm_ofGeneratorIn_le (hadm : AdmissibleIn A) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) : ‖ofGeneratorIn A x‖ ≤ ∑' n : ℕ, ‖A (x ^ (n + 1))‖ / (n + 1) := by
  have hs := hadm.summable_norm_pow hx0 hx1
  refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, inv_zero, zero_smul, norm_zero, zero_add]
  congr 1
  funext n
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  push_cast
  rfl

/-- A continuous linear functional commutes with the measurement of a generator. -/
theorem AdmissibleIn.dual_ofGeneratorIn [CompleteSpace E] (hadm : AdmissibleIn A)
    (φ : StrongDual ℝ E) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    φ (ofGeneratorIn A x) = ofGenerator (fun y => φ (A y)) x := by
  rw [ofGeneratorIn, φ.map_tsum (hadm.summable_norm_pow hx0 hx1).of_norm, ofGenerator]
  congr 1
  funext n
  rw [map_smul, smul_eq_mul, inv_mul_eq_div]

/-- **Theorem 7.20**(2) in a real Banach space, as Remark 7.31 reads it: for an additive
`A : ℝ → E` with (Adm) in norm, `m_A` passes the test in norm. -/
theorem AdmissibleIn.mergingKeepsIn [CompleteSpace E] {A : ℝ →+ E} (hadm : AdmissibleIn A) :
    MergingKeepsIn (ofGeneratorIn A) := by
  intro k hk w hw hS
  have hpos : ∀ i, 0 < w i := fun i => (hw i).1
  have hs : Summable fun u : List (Fin k) => ‖A (wordWeight w u)‖ / u.length :=
    hadm k (by omega) w hpos hS
  have hW := hasSum_cycles_of_hasSum_words w (fun y => ‖A y‖)
    (by simpa only [abs_norm] using hs) hs.hasSum
  have hnorm : Summable fun c : PrimitiveCycle (Fin k) => ‖ofGeneratorIn A (weight w c.1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun c => hadm.norm_ofGeneratorIn_le (weight_mem_Ioo hw c).1 (weight_mem_Ioo hw c).2)
      hW.summable
  refine ⟨hnorm, ?_⟩
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hS0 : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hpos i) hne
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro φ
  have hφ : MergingKeeps (ofGenerator fun y => φ (A y)) :=
    mergingKeeps_iff_additive.mpr ⟨(φ : E →+ ℝ).comp A, hadm.comp φ, fun _ _ _ => rfl⟩
  rw [φ.map_tsum hnorm.of_norm, hadm.dual_ofGeneratorIn φ hS0 hS, ← (hφ k hk w hw hS).2]
  congr 1
  funext c
  exact hadm.dual_ofGeneratorIn φ (weight_mem_Ioo hw c).1 (weight_mem_Ioo hw c).2

variable {m : ℝ → E}

omit [NormedSpace ℝ E] in
theorem MergingKeepsIn.summable_pow (hm : MergingKeepsIn m) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Summable fun N : ℕ => (N : ℝ) * ‖m (y ^ N)‖ := by
  simpa only [abs_norm] using hm.cycleSummable_norm.summable_pow hy0 hy1

theorem MergingKeepsIn.summable_generatorIn (hm : MergingKeepsIn m) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) : Summable fun d : ℕ => ‖((μ d : ℝ) / d) • m (y ^ d)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) (hm.summable_pow hy0 hy1)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  have h1 : |(μ d : ℝ)| / d ≤ d := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- The norm of the generator: `‖A_m(y)‖ ≤ ∑_{d ≥ 1} ‖m(y ^ d)‖ / d`. -/
theorem MergingKeepsIn.norm_generatorIn_le (hm : MergingKeepsIn m) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) : ‖generatorIn m y‖ ≤ ∑' d : ℕ, ‖m (y ^ (d + 1))‖ / (d + 1) := by
  have hs := hm.summable_generatorIn hy0 hy1
  have hle : ∀ d : ℕ, ‖((μ d : ℝ) / d) • m (y ^ d)‖ ≤ ‖m (y ^ d)‖ / d := fun d => by
    rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
    gcongr
    calc |(μ d : ℝ)| * ‖m (y ^ d)‖ ≤ 1 * ‖m (y ^ d)‖ := by
          gcongr
          exact_mod_cast abs_moebius_le_one
      _ = ‖m (y ^ d)‖ := one_mul _
  have hs' : Summable fun d : ℕ => ‖m (y ^ d)‖ / d :=
    Summable.of_nonneg_of_le (fun d => by positivity)
      (fun d => by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp
        · exact (div_nat_le_self (norm_nonneg _) d).trans
            (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hd)))
      (hm.summable_pow hy0 hy1)
  calc ‖generatorIn m y‖ ≤ ∑' d : ℕ, ‖((μ d : ℝ) / d) • m (y ^ d)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' d : ℕ, ‖m (y ^ d)‖ / d := hs.tsum_le_tsum hle hs'
    _ = ∑' d : ℕ, ‖m (y ^ (d + 1))‖ / (d + 1) := by
        rw [hs'.tsum_eq_zero_add]
        simp

/-- A continuous linear functional commutes with the generator. -/
theorem MergingKeepsIn.dual_generatorIn [CompleteSpace E] (hm : MergingKeepsIn m)
    (φ : StrongDual ℝ E) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    φ (generatorIn m y) = generator (fun x => φ (m x)) y := by
  rw [generatorIn, φ.map_tsum (hm.summable_generatorIn hy0 hy1).of_norm, generator]
  congr 1
  funext d
  rw [map_smul, smul_eq_mul]
  ring

/-- **Theorem 7.20**(1) in a real Banach space, as Remark 7.31 reads it, additivity: the
generator is additive on positive weights with a sum less than `1`. -/
theorem MergingKeepsIn.generatorIn_add [CompleteSpace E] (hm : MergingKeepsIn m) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    generatorIn m (a + b) = generatorIn m a + generatorIn m b := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro φ
  rw [map_add, hm.dual_generatorIn φ (by linarith) hab, hm.dual_generatorIn φ ha (by linarith),
    hm.dual_generatorIn φ hb (by linarith)]
  exact (hm.comp φ).generator_add ha hb hab

/-- The additive extension of a map additive below one, by the formula of
`Words.additiveExtension`: `B(x) = n (A(1/2 + x / n) - A(1/2))` for `n = ⌊4 |x|⌋ + 1`. -/
noncomputable def additiveExtensionIn (A : ℝ → E) (x : ℝ) : E :=
  ((⌊4 * |x|⌋₊ + 1 : ℕ) : ℝ) • (A (1 / 2 + x / (⌊4 * |x|⌋₊ + 1 : ℕ)) - A (1 / 2))

theorem dual_additiveExtensionIn (A : ℝ → E) (φ : StrongDual ℝ E) (x : ℝ) :
    φ (additiveExtensionIn A x) = additiveExtension (fun y => φ (A y)) x := by
  simp only [additiveExtensionIn, additiveExtension, oddNearZero, map_smul, map_sub, smul_eq_mul]

/-- A map into `E` additive on positive weights with a sum less than `1` is the restriction to
`(0, 1)` of an additive map `ℝ → E`. -/
theorem exists_additive_of_add (hA : ∀ a b : ℝ, 0 < a → 0 < b → a + b < 1 → A (a + b) = A a + A b) :
    ∃ B : ℝ →+ E, ∀ y, 0 < y → y < 1 → B y = A y := by
  have hφ : ∀ φ : StrongDual ℝ E, AdditiveBelowOne fun y => φ (A y) := fun φ a b ha hb hab => by
    simp only [hA a b ha hb hab, map_add]
  refine ⟨AddMonoidHom.mk' (additiveExtensionIn A) fun x y => ?_, fun y hy0 hy1 => ?_⟩
  · rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro φ
    rw [map_add, dual_additiveExtensionIn, dual_additiveExtensionIn, dual_additiveExtensionIn]
    exact (hφ φ).additiveExtension_add x y
  · rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro φ
    rw [AddMonoidHom.mk'_apply, dual_additiveExtensionIn]
    exact (hφ φ).additiveExtension_eq_self hy0 hy1

/-- **Lemma A.19(2)** in norm, with the weight `1` in place of `ρ' ^ M`: the generator of a
solution has (Adm) in norm. -/
theorem MergingKeepsIn.summable_generatorIn_words (hm : MergingKeepsIn m) {ι : Type*} [Fintype ι]
    [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) :
    Summable fun u : List ι => ‖generatorIn m (wordWeight w u)‖ := by
  have hw1 : ∀ i, w i < 1 := lt_one_of_sum_lt_one hw hS
  have h := hm.cycleSummable_norm.summable_tsum_words w hw hS
  simp only [abs_norm] at h
  rw [← (Set.finite_singleton ([] : List ι)).summable_compl_iff]
  refine Summable.of_nonneg_of_le (fun u => norm_nonneg _) (fun u => ?_) h
  have hu : u.1 ≠ [] := Set.mem_compl_singleton_iff.mp u.2
  exact hm.norm_generatorIn_le (wordWeight_pos hw u.1) (wordWeight_lt_one hw hw1 hu)

/-- **Lemma A.19(1)** in norm: `m(y) = ∑_{n ≥ 1} A_m(y ^ n) / n` on `(0, 1)`, for a generator `B`
that agrees with `A_m` on `(0, 1)`. -/
theorem MergingKeepsIn.eq_ofGeneratorIn [CompleteSpace E] (hm : MergingKeepsIn m) {B : ℝ → E}
    (hB : AdmissibleIn B) (hBA : ∀ y, 0 < y → y < 1 → B y = generatorIn m y) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    m x = ofGeneratorIn B x := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro φ
  rw [hB.dual_ofGeneratorIn φ hx0 hx1, ← ((hm.comp φ).hasSum_generator hx0 hx1).tsum_eq,
    ofGenerator]
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hxn0 : 0 < x ^ n := pow_pos hx0 n
  have hxn1 : x ^ n < 1 := pow_lt_one₀ hx0.le hx1 hn.ne'
  rw [hBA _ hxn0 hxn1, hm.dual_generatorIn φ hxn0 hxn1]

/-- **Theorem 7.20** in a real Banach space, Paper II (Algebra) at main c21fa109, as Remark 7.31
(ALG-187) reads it: `m : ℝ → E` passes the test in norm exactly when
`m(x) = ∑_{n ≥ 1} A(x ^ n) / n` on `(0, 1)` for an additive map `A : ℝ → E` with (Adm) in
norm. -/
theorem mergingKeepsIn_iff_additive [CompleteSpace E] :
    MergingKeepsIn m ↔ ∃ A : ℝ →+ E, AdmissibleIn A ∧
      ∀ x, 0 < x → x < 1 → m x = ofGeneratorIn A x := by
  constructor
  · intro hm
    obtain ⟨B, hB⟩ := exists_additive_of_add fun a b ha hb hab => hm.generatorIn_add ha hb hab
    have hadm : AdmissibleIn B := by
      intro k hk w hw hS
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      have hw1 : ∀ i, w i < 1 := lt_one_of_sum_lt_one hw hS
      refine Summable.of_nonneg_of_le (fun u => by positivity) (fun u => ?_)
        (hm.summable_generatorIn_words w hw hS)
      by_cases hu : u = []
      · subst hu
        simp
      rw [hB _ (wordWeight_pos hw u) (wordWeight_lt_one hw hw1 hu)]
      exact div_nat_le_self (norm_nonneg _) _
    exact ⟨B, hadm, fun x hx0 hx1 => hm.eq_ofGeneratorIn hadm hB hx0 hx1⟩
  · rintro ⟨A, hadm, h⟩
    exact hadm.mergingKeepsIn.congr fun x hx0 hx1 => (h x hx0 hx1).symm

/-- **Theorem 7.20** in a real Banach space, as Remark 7.31 reads it, uniqueness: the generator
is determined by the measurement, `A(y) = ∑_d μ(d) m(y ^ d) / d` on `(0, 1)`. -/
theorem eq_generatorIn_of_eq_ofGeneratorIn [CompleteSpace E] (A : ℝ →+ E) (hadm : AdmissibleIn A)
    (h : ∀ x, 0 < x → x < 1 → m x = ofGeneratorIn A x) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    A y = generatorIn m y := by
  have hm : MergingKeepsIn m := hadm.mergingKeepsIn.congr fun x hx0 hx1 => (h x hx0 hx1).symm
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro φ
  rw [hm.dual_generatorIn φ hy0 hy1]
  exact eq_generator_of_eq_ofGenerator_additive ((φ : E →+ ℝ).comp A) (hadm.comp φ)
    (fun x hx0 hx1 => by rw [h x hx0 hx1, hadm.dual_ofGeneratorIn φ hx0 hx1]; rfl) hy0 hy1

end Banach

end Words
end Contraction
