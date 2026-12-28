import TranscendentalSyntaxMathlib.Analysis.MeasurementGenerator

/-!
# The general solution of the merging test

Paper II (Algebra) at main c21fa109, Theorem 7.20 (*The general solution*, ALG-180): a function
`m` passes the test (`Words.MergingKeeps`) exactly when `m(x) = ∑_{n ≥ 1} A(x ^ n) / n` on
`(0, 1)` (`Words.ofGenerator`, the paper's `m_A`) for an additive map `A : ℝ → ℝ` with (Adm)
(`Words.Admissible`, the paper's summability) (`Words.mergingKeeps_iff_additive`); `A` is then
`A(y) = ∑_d μ(d) m(y ^ d) / d` on `(0, 1)` (`Words.eq_generator_of_eq_ofGenerator_additive`).

The theorem as stated:
- (1): the series of `A_m(y)` converges absolutely on `(0, 1)`
  (`Words.MergingKeeps.summable_generator_series` of `MeasurementGenerator`); `A_m` extends in
  exactly one way to an additive map on `ℝ`
  (`Words.MergingKeeps.existsUnique_additive_eq_generator`, as additive maps that agree on
  `(0, 1)` are equal, `Words.addMonoidHom_ext_Ioo`), which is summable
  (`Words.MergingKeeps.admissible_of_eq_generator`); and `m = m_{A_m}` on `(0, 1)`
  (`Words.MergingKeeps.eq_ofGenerator_of_eq_generator`);
- (2), its first sentence: for an additive `A` with (Adm), `m_A(x)` converges absolutely on
  `(0, 1)` (`Words.Admissible.summable_pow`), `m_A` passes the test
  (`Words.Admissible.mergingKeeps_ofGenerator`), and `A_{m_A} = A` on `(0, 1)`
  (`Words.Admissible.generator_ofGenerator`). Conversely, if the partial sums of `m_A(x)` converge
  on `(0, 1)` to a function that passes the test, then `A` has (Adm) and `A_{m_A} = A` on `(0, 1)`
  (`Words.admissible_of_tendsto_of_mergingKeeps`): the terms at `ρ y` tend to `0`, which bounds
  `A(y ^ N)` (`Words.AdditiveBelowOne.summable_abs_pow_of_tendsto`), and Möbius inversion
  (`Words.generator_ofGenerator_of_summable`) gives `A_{m_A} = A`;
- the last sentence: `A ↦ m_A` is linear on the additive maps with (Adm), which form a vector
  space (`Words.ofGenerator_add`, `Words.ofGenerator_const_smul`, `Words.Admissible.add`,
  `Words.Admissible.const_smul`), one to one (`Words.Admissible.ext_of_ofGenerator`), and onto the
  functions that pass the test by (1), with the inverse `m ↦ A_m` by (1) and (2).

With Lemma A.19(1) (ALG-190), the series `∑_n A_m(y ^ n) / n` converges absolutely on `(0, 1)`
(`Words.MergingKeeps.summable_abs_generator_pow`).

The proof:
- The same with additivity below one in place of additivity (`Words.mergingKeeps_iff`,
  `Words.eq_generator_of_eq_ofGenerator`). The two agree: a function additive below one is the
  restriction to `(0, 1)` of the additive map `B(x) = n (A(1/2 + x / n) - A(1/2))`, `n > 4 |x|`
  (`Words.additiveBelowOne_iff`).
- The forward direction is the additivity of Theorem 7.20(1) and Lemma A.19, with the weight `1`
  in (2), of `MeasurementGenerator`.
- The converse: by additivity `∑_{|u| = N} A(w_u) = A(S ^ N)`, so `m_A(S) = ∑_u A(w_u) / |u|`,
  which the regrouping of Appendix A.5 turns into `∑_c m_A(w_c)` over the primitive words up to
  rotation, with absolute convergence from (Adm) (`Words.AdditiveBelowOne.mergingKeeps`).
- Uniqueness: (Adm) for the one weight `ρ y`, with `ρ > 1` rational, gives
  `∑_N |A(y ^ N)| < ∞` (`Words.AdditiveBelowOne.summable_abs_pow`), and Möbius inversion gives
  the generator of `m_A` (`Words.AdditiveBelowOne.generator_ofGenerator`).

Uses `Words.generator`, `Words.generator_congr`, `Words.AdditiveBelowOne`,
`Words.AdditiveBelowOne.finset_sum`, `Words.AdditiveBelowOne.nat_mul`,
`Words.AdditiveBelowOne.div_mul`, `Words.MergingKeeps.additiveBelowOne`,
`Words.MergingKeeps.hasSum_generator`, `Words.MergingKeeps.summable_generator_words`,
`Words.hasSum_moebius_sum_n`, `Words.tupleSum`, `Words.sum_prod_eq_pow` and `Words.div_nat_le_self`
of `MeasurementGenerator`, and `Words.MergingKeeps`, `Words.wordWeight`, `Words.wordWeight_ofFn`,
`Words.wordWeight_pos`, `Words.wordWeight_lt_one`, `Words.weight_mem_Ioo`,
`Words.lt_one_of_sum_lt_one` and `Words.hasSum_cycles_of_hasSum_words` of `MeasurementWords`, and
`Words.PrimitiveCycle` and `Words.weight` of `PrimitiveWords`. No declaration of the core is used.
-/
namespace Contraction
namespace Words

open Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Condition (Adm), the summability of Paper II (Algebra) at main c21fa109, the definition before
Theorem 7.20 (ALG-180): for every finite family of positive weights with a sum less than `1`,
`∑_u |A(w_u)| / |u| < ∞` over the words `u`, that is, `∑_N (1 / N) ∑_{|u| = N} |A(w_u)| < ∞`. -/
def Admissible (A : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i) → ∑ i, w i < 1 →
    Summable fun u : List (Fin k) => |A (wordWeight w u)| / u.length

/-- The measurement of a generator `A`: `m_A(x) = ∑_{n ≥ 1} A(x ^ n) / n`. The term of `n = 0`
is `0`. -/
noncomputable def ofGenerator (A : ℝ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, A (x ^ n) / n

variable {A : ℝ → ℝ}

/-- The test only reads `m` on `(0, 1)`. -/
theorem MergingKeeps.congr {m m' : ℝ → ℝ} (hm : MergingKeeps m)
    (h : ∀ x, 0 < x → x < 1 → m x = m' x) : MergingKeeps m' := by
  intro k hk w hw hS
  obtain ⟨hs, heq⟩ := hm k hk w hw hS
  have hc : ∀ c : PrimitiveCycle (Fin k), m (weight w c.1) = m' (weight w c.1) := fun c =>
    h _ (weight_mem_Ioo hw c).1 (weight_mem_Ioo hw c).2
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hS0 : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => (hw i).1) hne
  simp only [hc] at hs heq
  exact ⟨hs, by rw [heq, h _ hS0 hS]⟩

/-- Under (Adm), the series of `m_A(x)` converges absolutely on `(0, 1)`: (Adm) for the one
weight `x`. -/
theorem Admissible.summable_pow (hadm : Admissible A) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun n : ℕ => |A (x ^ n)| / n := by
  have h := hadm 1 one_pos (fun _ => x) (fun _ => hx0) (by simpa using hx1)
  have hinj : Function.Injective (fun n : ℕ => List.replicate n (0 : Fin 1)) := fun a b hab => by
    simpa using congrArg List.length hab
  refine (h.comp_injective hinj).congr fun n => ?_
  simp [wordWeight, List.prod_replicate]

theorem Admissible.summable (hadm : Admissible A) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun n : ℕ => A (x ^ n) / n :=
  Summable.of_abs ((hadm.summable_pow hx0 hx1).congr fun n => by rw [abs_div, Nat.abs_cast])

theorem ofGenerator_eq_tsum_succ (hadm : Admissible A) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ofGenerator A x = ∑' n : ℕ, A (x ^ (n + 1)) / (n + 1) := by
  rw [ofGenerator, (hadm.summable hx0 hx1).tsum_eq_zero_add]
  simp

/-- A series over words, regrouped by length. -/
theorem hasSum_tupleSum_div {ι : Type*} [Fintype ι] (f : ℝ → ℝ) (w : ι → ℝ) {X : ℝ}
    (hX : HasSum (fun u : List ι => f (wordWeight w u) / u.length) X) :
    HasSum (fun N : ℕ => tupleSum f w N / N) X := by
  have h1 := List.equivSigmaTuple.symm.hasSum_iff.mpr hX
  refine h1.sigma (fun N => ?_)
  convert hasSum_fintype (fun u : Fin N → ι => f (∏ i, w (u i)) / N) using 1
  · funext u
    simp [wordWeight_ofFn]
  · rw [tupleSum, Finset.sum_div]

theorem AdditiveBelowOne.tupleSum_eq (hA : AdditiveBelowOne A) {ι : Type*} [Fintype ι]
    [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) {N : ℕ} (hN : 0 < N) :
    tupleSum A w N = A ((∑ i, w i) ^ N) := by
  have hS0 : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  rw [← sum_prod_eq_pow, tupleSum]
  symm
  refine hA.finset_sum Finset.univ Finset.univ_nonempty _
    (fun u _ => Finset.prod_pos fun j _ => hw (u j)) ?_
  rw [sum_prod_eq_pow]
  exact pow_lt_one₀ hS0.le hS hN.ne'

/-- **Theorem 7.20(2)**, the test for `m_A`: for `A` additive below one with (Adm), `m_A` passes
the test. -/
theorem AdditiveBelowOne.mergingKeeps (hA : AdditiveBelowOne A) (hadm : Admissible A) :
    MergingKeeps (ofGenerator A) := by
  intro k hk w hw hS
  have hk0 : 0 < k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hw0 : ∀ i, 0 < w i := fun i => (hw i).1
  have hS0 : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw0 i) Finset.univ_nonempty
  have hs := hadm k hk0 w hw0 hS
  have hsA : Summable fun u : List (Fin k) => A (wordWeight w u) / u.length :=
    Summable.of_abs (hs.congr fun u => by rw [abs_div, Nat.abs_cast])
  have hX := hsA.hasSum
  have hval : ∑' u : List (Fin k), A (wordWeight w u) / u.length =
      ofGenerator A (∑ i, w i) := by
    refine (hasSum_tupleSum_div A w hX).unique ?_
    show HasSum _ (∑' n : ℕ, A ((∑ i, w i) ^ n) / n)
    convert (hadm.summable hS0 hS).hasSum using 1
    funext N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [hA.tupleSum_eq w hw0 hS hN]
  have hcyc := hasSum_cycles_of_hasSum_words w A hs hX
  have hcyc' : HasSum (fun c : PrimitiveCycle (Fin k) => ofGenerator A (weight w c.1))
      (ofGenerator A (∑ i, w i)) := by
    rw [← hval]
    convert hcyc using 1
    funext c
    exact ofGenerator_eq_tsum_succ hadm (weight_mem_Ioo hw c).1 (weight_mem_Ioo hw c).2
  have hsabs : Summable fun u : List (Fin k) =>
      |(fun t => |A t|) (wordWeight w u)| / u.length := by
    simpa only [abs_abs] using hs
  have hcycabs := hasSum_cycles_of_hasSum_words w (fun t => |A t|) hsabs hs.hasSum
  refine ⟨Summable.of_nonneg_of_le (fun c => abs_nonneg _) (fun c => ?_) hcycabs.summable,
    hcyc'.tsum_eq⟩
  have hy0 := (weight_mem_Ioo hw c).1
  have hy1 := (weight_mem_Ioo hw c).2
  rw [ofGenerator_eq_tsum_succ hadm hy0 hy1]
  have hsy : Summable fun n : ℕ => |A (weight w c.1 ^ (n + 1)) / (n + 1)| := by
    have h := (summable_nat_add_iff 1).mpr (hadm.summable_pow hy0 hy1)
    refine h.congr fun n => ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    push_cast
    ring_nf
  calc |∑' n : ℕ, A (weight w c.1 ^ (n + 1)) / (n + 1)|
      ≤ ∑' n : ℕ, |A (weight w c.1 ^ (n + 1)) / (n + 1)| := by
        rw [← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm hsy
    _ = ∑' n : ℕ, |A (weight w c.1 ^ (n + 1))| / (n + 1) := by
        congr 1
        funext n
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]

/-- Under (Adm), `∑_N |A(y ^ N)| < ∞` on `(0, 1)`: (Adm) for the one weight `ρ y`, with `ρ > 1`
rational, and homogeneity. -/
theorem AdditiveBelowOne.summable_abs_pow (hA : AdditiveBelowOne A) (hadm : Admissible A)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) : Summable fun N : ℕ => |A (y ^ N)| := by
  have h1y : 0 < 1 - y := by linarith
  obtain ⟨s, hs⟩ := exists_nat_gt (y / (1 - y))
  have hs' : (0 : ℝ) < s := (div_pos hy0 h1y).trans hs
  have hs0 : 0 < s := by exact_mod_cast hs'
  set ρ : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℕ) with hρ
  have hρ1 : 1 < ρ := by
    rw [hρ, lt_div_iff₀ hs']
    push_cast
    linarith
  have hρy : ρ * y < 1 := by
    rw [div_lt_iff₀ h1y] at hs
    rw [hρ, div_mul_eq_mul_div, div_lt_one hs']
    push_cast
    linarith
  have h := hadm.summable_pow (x := ρ * y) (by positivity) hρy
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ 1 / ρ ^ N) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 hρ1
  have hev : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ 1 / ρ ^ N ≤ 1 :=
    ht.eventually (ge_mem_nhds one_pos)
  refine Summable.of_norm_bounded_eventually h ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0
  rw [Real.norm_eq_abs, abs_abs]
  have hρN : ρ ^ N = (((s + 1) ^ N : ℕ) : ℝ) / ((s ^ N : ℕ) : ℝ) := by
    rw [hρ]; push_cast; rw [div_pow]
  have hyN1 : y ^ N < 1 := pow_lt_one₀ hy0.le hy1 hN0.ne'
  have hhom : A ((ρ * y) ^ N) = ρ ^ N * A (y ^ N) := by
    rw [mul_pow, hρN]
    refine hA.div_mul (by positivity) (by positivity) (pow_pos hy0 N) hyN1 ?_
    rw [← hρN, ← mul_pow]
    exact pow_lt_one₀ (by positivity) hρy hN0.ne'
  have hρpos : 0 < ρ ^ N := by positivity
  rw [hhom, abs_mul, abs_of_pos hρpos]
  rw [pow_one, div_le_one hρpos] at hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [le_div_iff₀ hN']
  nlinarith [abs_nonneg (A (y ^ N))]

/-- **Theorem 7.20(2)**, `A_{m_A} = A`: under (Adm), the generator of `m_A` is `A` on `(0, 1)`. -/
theorem AdditiveBelowOne.generator_ofGenerator (hA : AdditiveBelowOne A) (hadm : Admissible A)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) : generator (ofGenerator A) y = A y := by
  have h := hasSum_moebius_sum_n (a := fun N => A (y ^ N)) (hA.summable_abs_pow hadm hy0 hy1)
  simp only [pow_one] at h
  refine Eq.trans ?_ h.tsum_eq
  unfold generator
  congr 1
  funext d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rw [ofGenerator, ← tsum_mul_left, ← tsum_div_const]
  congr 1
  funext n
  rw [← pow_mul, mul_comm d n]
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- **Theorem 7.20** (the general solution), with additivity below one: `m` passes the test
exactly when `m(x) = ∑_{n ≥ 1} A(x ^ n) / n` on `(0, 1)` for some `A` additive below one with
(Adm). -/
theorem mergingKeeps_iff {m : ℝ → ℝ} :
    MergingKeeps m ↔ ∃ A : ℝ → ℝ, AdditiveBelowOne A ∧ Admissible A ∧
      ∀ x, 0 < x → x < 1 → m x = ofGenerator A x := by
  constructor
  · intro hm
    refine ⟨generator m, hm.additiveBelowOne, ?_,
      fun x hx0 hx1 => (hm.hasSum_generator hx0 hx1).tsum_eq.symm⟩
    intro k hk w hw hS
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact Summable.of_nonneg_of_le (fun u => by positivity)
      (fun u => div_nat_le_self (abs_nonneg _) _) (hm.summable_generator_words w hw hS)
  · rintro ⟨A, hA, hadm, h⟩
    exact (hA.mergingKeeps hadm).congr fun x hx0 hx1 => (h x hx0 hx1).symm

/-- **Theorem 7.20**, with additivity below one, `A = A_m`: the generator is determined by the
measurement, `A(y) = ∑_d μ(d) m(y ^ d) / d` on `(0, 1)`. -/
theorem eq_generator_of_eq_ofGenerator {m : ℝ → ℝ} (hA : AdditiveBelowOne A)
    (hadm : Admissible A) (h : ∀ x, 0 < x → x < 1 → m x = ofGenerator A x) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) : A y = generator m y := by
  rw [← hA.generator_ofGenerator hadm hy0 hy1]
  exact generator_congr (fun x hx0 hx1 => (h x hx0 hx1).symm) hy0 hy1

/-! ## Additive maps on the reals -/

/-- The odd extension near `0` of a function additive below one: `A(1/2 + x) - A(1/2)`. -/
noncomputable def oddNearZero (A : ℝ → ℝ) (x : ℝ) : ℝ := A (1 / 2 + x) - A (1 / 2)

theorem AdditiveBelowOne.oddNearZero_add (hA : AdditiveBelowOne A) {x y : ℝ} (hx : |x| < 1 / 4)
    (hy : |y| < 1 / 4) : oddNearZero A (x + y) = oddNearZero A x + oddNearZero A y := by
  rw [abs_lt] at hx hy
  have hu : 0 < 1 / 4 + x := by linarith
  have hv : 0 < 1 / 4 + y := by linarith
  have h1 := hA _ _ hu hv (by linarith)
  have h2 := hA _ _ hu (by norm_num : (0 : ℝ) < 1 / 4) (by linarith)
  have h3 := hA _ _ hv (by norm_num : (0 : ℝ) < 1 / 4) (by linarith)
  have h4 := hA (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  unfold oddNearZero
  rw [show (1 : ℝ) / 2 + (x + y) = (1 / 4 + x) + (1 / 4 + y) by ring, h1,
    show (1 : ℝ) / 2 + x = (1 / 4 + x) + 1 / 4 by ring, h2,
    show (1 : ℝ) / 2 + y = (1 / 4 + y) + 1 / 4 by ring, h3,
    show (1 : ℝ) / 2 = 1 / 4 + 1 / 4 by norm_num, h4]
  ring

theorem AdditiveBelowOne.oddNearZero_eq (hA : AdditiveBelowOne A) {y : ℝ} (hy0 : 0 < y)
    (hy : y < 1 / 2) : oddNearZero A y = A y := by
  unfold oddNearZero
  rw [hA (1 / 2) y (by norm_num) hy0 (by linarith)]
  ring

theorem oddNearZero_zero (A : ℝ → ℝ) : oddNearZero A 0 = 0 := by
  simp [oddNearZero]

theorem AdditiveBelowOne.oddNearZero_nat_mul (hA : AdditiveBelowOne A) {t : ℝ} :
    ∀ k : ℕ, |k * t| < 1 / 4 → oddNearZero A (k * t) = k * oddNearZero A t := by
  intro k
  induction k with
  | zero => intro _; simp [oddNearZero_zero]
  | succ k ih =>
    intro hk
    have habs : |(k : ℝ) * t| + |t| = |((k + 1 : ℕ) : ℝ) * t| := by
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      push_cast
      ring
    have hkt : |(k : ℝ) * t| < 1 / 4 := by linarith [abs_nonneg t]
    have ht : |t| < 1 / 4 := by linarith [abs_nonneg ((k : ℝ) * t)]
    push_cast
    rw [add_mul, one_mul, hA.oddNearZero_add hkt ht, ih hkt]
    ring

/-- The additive extension: `B(x) = n (A(1/2 + x / n) - A(1/2))` for any `n > 4 |x|`. -/
noncomputable def additiveExtension (A : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((⌊4 * |x|⌋₊ + 1 : ℕ) : ℝ) * oddNearZero A (x / (⌊4 * |x|⌋₊ + 1 : ℕ))

theorem AdditiveBelowOne.mul_oddNearZero_div (hA : AdditiveBelowOne A) {x : ℝ} {n N : ℕ}
    (hn : 4 * |x| < n) (hN : 4 * |x| < N) :
    (N : ℝ) * oddNearZero A (x / N) = n * oddNearZero A (x / n) := by
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set t := x / (n * N) with ht
  have h1 : x / N = n * t := by rw [ht]; field_simp
  have h2 : x / n = N * t := by rw [ht]; field_simp
  have hsmall : ∀ (M : ℝ), 0 < M → 4 * |x| < M → |x / M| < 1 / 4 := by
    intro M hM hxM
    rw [abs_div, abs_of_pos hM, div_lt_iff₀ hM]
    linarith
  rw [h1, hA.oddNearZero_nat_mul n (by rw [← h1]; exact hsmall N hN0 hN), h2,
    hA.oddNearZero_nat_mul N (by rw [← h2]; exact hsmall n hn0 hn)]
  ring

theorem AdditiveBelowOne.additiveExtension_eq (hA : AdditiveBelowOne A) {x : ℝ} {n : ℕ}
    (hn : 4 * |x| < n) : additiveExtension A x = n * oddNearZero A (x / n) :=
  hA.mul_oddNearZero_div hn (by exact_mod_cast Nat.lt_floor_add_one (4 * |x|))

theorem AdditiveBelowOne.additiveExtension_add (hA : AdditiveBelowOne A) (x y : ℝ) :
    additiveExtension A (x + y) = additiveExtension A x + additiveExtension A y := by
  set n : ℕ := ⌊8 * (|x| + |y|)⌋₊ + 1 with hn
  have hn' : 8 * (|x| + |y|) < n := by exact_mod_cast Nat.lt_floor_add_one (8 * (|x| + |y|))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn'
  have hxy : |x + y| ≤ |x| + |y| := abs_add_le x y
  have hx : 4 * |x| < n := by linarith [abs_nonneg y]
  have hy : 4 * |y| < n := by linarith [abs_nonneg x]
  have hsum : 4 * |x + y| < n := by linarith
  have hsx : |x / n| < 1 / 4 := by
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hn0]; linarith [abs_nonneg y]
  have hsy : |y / n| < 1 / 4 := by
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hn0]; linarith [abs_nonneg x]
  rw [hA.additiveExtension_eq hsum, hA.additiveExtension_eq hx, hA.additiveExtension_eq hy,
    add_div, hA.oddNearZero_add hsx hsy]
  ring

theorem AdditiveBelowOne.additiveExtension_eq_self (hA : AdditiveBelowOne A) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) : additiveExtension A y = A y := by
  rw [hA.additiveExtension_eq (n := 4) (by rw [abs_of_pos hy0]; push_cast; linarith),
    hA.oddNearZero_eq (by positivity) (by push_cast; linarith)]
  have h := hA.nat_mul (k := 4) (by norm_num) (t := y / 4) (by positivity) (by push_cast; linarith)
  push_cast at h ⊢
  rw [show (4 : ℝ) * (y / 4) = y by ring] at h
  rw [h]

/-- A function additive below one is the restriction to `(0, 1)` of an additive map
`ℝ → ℝ`, and conversely. -/
theorem additiveBelowOne_iff :
    AdditiveBelowOne A ↔ ∃ B : ℝ →+ ℝ, ∀ y, 0 < y → y < 1 → B y = A y := by
  constructor
  · intro hA
    exact ⟨AddMonoidHom.mk' (additiveExtension A) hA.additiveExtension_add,
      fun y hy0 hy1 => hA.additiveExtension_eq_self hy0 hy1⟩
  · rintro ⟨B, hB⟩ a b ha hb hab
    rw [← hB _ (by linarith) hab, ← hB a ha (by linarith), ← hB b hb (by linarith), map_add]

/-- Additive maps on the reals that agree on `(0, 1)` are equal: `x = n (x / n)` with
`|x / n| < 1`, and an additive map is odd. -/
theorem addMonoidHom_ext_Ioo {E : Type*} [AddCommGroup E] {A B : ℝ →+ E}
    (h : ∀ y, 0 < y → y < 1 → A y = B y) : A = B := by
  have key : ∀ y, |y| < 1 → A y = B y := by
    intro y hy
    rcases lt_trichotomy y 0 with hy0 | rfl | hy0
    · have h' := h (-y) (by linarith) ((neg_le_abs y).trans_lt hy)
      rwa [map_neg, map_neg, neg_inj] at h'
    · simp
    · exact h y hy0 ((le_abs_self y).trans_lt hy)
  ext x
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  have hn0 : (0 : ℝ) < n := (abs_nonneg x).trans_lt hn
  have hx : x = n • (x / n) := by
    rw [nsmul_eq_mul]
    field_simp
  rw [hx, map_nsmul, map_nsmul, key]
  rw [abs_div, Nat.abs_cast, div_lt_one hn0]
  exact hn

theorem Admissible.congr (hadm : Admissible A) {B : ℝ → ℝ}
    (h : ∀ y, 0 < y → y < 1 → B y = A y) : Admissible B := by
  intro k hk w hw hS
  have hw1 : ∀ i, w i < 1 := lt_one_of_sum_lt_one hw hS
  refine (hadm k hk w hw hS).congr fun u => ?_
  by_cases hu : u = []
  · subst hu
    simp
  rw [h _ (wordWeight_pos hw u) (wordWeight_lt_one hw hw1 hu)]

theorem ofGenerator_congr {B : ℝ → ℝ} (h : ∀ y, 0 < y → y < 1 → B y = A y) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) : ofGenerator B x = ofGenerator A x := by
  unfold ofGenerator
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [h _ (pow_pos hx0 n) (pow_lt_one₀ hx0.le hx1 hn.ne')]

/-- **Theorem 7.20** (the general solution) of Paper II (Algebra) at main c21fa109 (ALG-180):
`m` passes the test exactly when `m(x) = ∑_{n ≥ 1} A(x ^ n) / n` on `(0, 1)` for an additive map
`A : ℝ → ℝ` with (Adm); and then `A(y) = ∑_d μ(d) m(y ^ d) / d` on `(0, 1)`. -/
theorem mergingKeeps_iff_additive {m : ℝ → ℝ} :
    MergingKeeps m ↔ ∃ A : ℝ →+ ℝ, Admissible A ∧
      ∀ x, 0 < x → x < 1 → m x = ofGenerator A x := by
  rw [mergingKeeps_iff]
  constructor
  · rintro ⟨A, hA, hadm, h⟩
    obtain ⟨B, hB⟩ := additiveBelowOne_iff.mp hA
    exact ⟨B, hadm.congr hB, fun x hx0 hx1 => by rw [h x hx0 hx1, ofGenerator_congr hB hx0 hx1]⟩
  · rintro ⟨B, hadm, h⟩
    exact ⟨B, additiveBelowOne_iff.mpr ⟨B, fun _ _ _ => rfl⟩, hadm, h⟩

theorem eq_generator_of_eq_ofGenerator_additive {m : ℝ → ℝ} (A : ℝ →+ ℝ) (hadm : Admissible A)
    (h : ∀ x, 0 < x → x < 1 → m x = ofGenerator A x) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    A y = generator m y :=
  eq_generator_of_eq_ofGenerator (additiveBelowOne_iff.mpr ⟨A, fun _ _ _ => rfl⟩) hadm h hy0 hy1

/-! ## Theorem 7.20 as stated -/

section AsStated

variable {m : ℝ → ℝ}

/-- **Theorem 7.20(1)** of Paper II (Algebra) at main c21fa109 (ALG-180), the extension: for `m`
that passes the test, `A_m` extends in exactly one way to an additive map on `ℝ`. -/
theorem MergingKeeps.existsUnique_additive_eq_generator (hm : MergingKeeps m) :
    ∃! A : ℝ →+ ℝ, ∀ y, 0 < y → y < 1 → A y = generator m y := by
  obtain ⟨A, hadm, h⟩ := mergingKeeps_iff_additive.mp hm
  refine ⟨A, fun y hy0 hy1 => eq_generator_of_eq_ofGenerator_additive A hadm h hy0 hy1,
    fun B hB => addMonoidHom_ext_Ioo fun y hy0 hy1 => ?_⟩
  rw [hB y hy0 hy1, eq_generator_of_eq_ofGenerator_additive A hadm h hy0 hy1]

/-- **Theorem 7.20(1)**: the additive extension of `A_m` has (Adm). -/
theorem MergingKeeps.admissible_of_eq_generator (hm : MergingKeeps m) {A : ℝ →+ ℝ}
    (hA : ∀ y, 0 < y → y < 1 → A y = generator m y) : Admissible A := by
  obtain ⟨B, hadm, h⟩ := mergingKeeps_iff_additive.mp hm
  exact hadm.congr fun y hy0 hy1 => by
    rw [hA y hy0 hy1, eq_generator_of_eq_ofGenerator_additive B hadm h hy0 hy1]

/-- **Theorem 7.20(1)**: `m = m_{A_m}` on `(0, 1)`, for the additive extension of `A_m`. -/
theorem MergingKeeps.eq_ofGenerator_of_eq_generator (hm : MergingKeeps m) {A : ℝ →+ ℝ}
    (hA : ∀ y, 0 < y → y < 1 → A y = generator m y) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    m x = ofGenerator A x := by
  rw [ofGenerator_congr hA hx0 hx1]
  exact (hm.hasSum_generator hx0 hx1).tsum_eq.symm

/-- **Lemma A.19(1)** of Paper II (Algebra) at main c21fa109 (ALG-190), the absolute convergence:
`∑_{n ≥ 1} |A_m(y ^ n) / n| < ∞` on `(0, 1)`. -/
theorem MergingKeeps.summable_abs_generator_pow (hm : MergingKeeps m) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) : Summable fun n : ℕ => |generator m (y ^ n) / n| := by
  obtain ⟨A, hA, -⟩ := hm.existsUnique_additive_eq_generator
  refine ((hm.admissible_of_eq_generator hA).summable_pow hy0 hy1).congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, Nat.abs_cast, hA _ (pow_pos hy0 n) (pow_lt_one₀ hy0.le hy1 hn.ne')]

end AsStated

/-- **Theorem 7.20(2)**, the first sentence, the test: for an additive `A` with (Adm), `m_A`
passes the test. -/
theorem Admissible.mergingKeeps_ofGenerator {A : ℝ →+ ℝ} (hadm : Admissible A) :
    MergingKeeps (ofGenerator A) :=
  mergingKeeps_iff_additive.mpr ⟨A, hadm, fun _ _ _ => rfl⟩

/-- **Theorem 7.20(2)**, `A_{m_A} = A`: for an additive `A` with (Adm), the generator of `m_A` is
`A` on `(0, 1)`. -/
theorem Admissible.generator_ofGenerator {A : ℝ →+ ℝ} (hadm : Admissible A) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) : generator (ofGenerator A) y = A y :=
  (additiveBelowOne_iff.mpr ⟨A, fun _ _ _ => rfl⟩).generator_ofGenerator hadm hy0 hy1

/-- **Theorem 7.20**, the last sentence, one to one: additive maps with (Adm) whose measurements
agree on `(0, 1)` are equal. -/
theorem Admissible.ext_of_ofGenerator {A B : ℝ →+ ℝ} (hA : Admissible A) (hB : Admissible B)
    (h : ∀ x, 0 < x → x < 1 → ofGenerator A x = ofGenerator B x) : A = B :=
  addMonoidHom_ext_Ioo fun y hy0 hy1 => by
    rw [← hA.generator_ofGenerator hy0 hy1, ← hB.generator_ofGenerator hy0 hy1,
      generator_congr h hy0 hy1]

/-- **Theorem 7.20**, the last sentence: (Adm) is kept by sums. -/
theorem Admissible.add {A B : ℝ → ℝ} (hA : Admissible A) (hB : Admissible B) :
    Admissible (A + B) := by
  intro k hk w hw hS
  refine Summable.of_nonneg_of_le (fun u => by positivity) (fun u => ?_)
    ((hA k hk w hw hS).add (hB k hk w hw hS))
  rw [Pi.add_apply, ← add_div]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg _)

/-- **Theorem 7.20**, the last sentence: (Adm) is kept by real multiples. -/
theorem Admissible.const_smul {A : ℝ → ℝ} (hA : Admissible A) (c : ℝ) :
    Admissible (c • A) := by
  intro k hk w hw hS
  refine ((hA k hk w hw hS).mul_left |c|).congr fun u => ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_div_assoc]

/-- **Theorem 7.20**, the last sentence, linearity: `m_{A + B} = m_A + m_B` under (Adm). -/
theorem ofGenerator_add {A B : ℝ → ℝ} (hA : Admissible A) (hB : Admissible B) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) : ofGenerator (A + B) x = ofGenerator A x + ofGenerator B x := by
  unfold ofGenerator
  rw [← (hA.summable hx0 hx1).tsum_add (hB.summable hx0 hx1)]
  congr 1
  funext n
  rw [Pi.add_apply, add_div]

/-- **Theorem 7.20**, the last sentence, linearity: `m_{c A} = c m_A`. -/
theorem ofGenerator_const_smul (c : ℝ) (A : ℝ → ℝ) (x : ℝ) :
    ofGenerator (c • A) x = c * ofGenerator A x := by
  unfold ofGenerator
  rw [← tsum_mul_left]
  congr 1
  funext n
  rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-! ## Theorem 7.20(2), the converse -/

/-- `∑_N |A(y ^ N)| < ∞` on `(0, 1)` once the terms `A(x ^ N) / N` tend to `0` at every
`x ∈ (0, 1)`: at `x = ρ y`, with `ρ > 1` rational and `ρ y < 1`, the terms are bounded, and
`A((ρ y) ^ N) = ρ ^ N A(y ^ N)` by homogeneity, so `|A(y ^ N)| ≤ N ρ⁻ᴺ` for large `N`. -/
theorem AdditiveBelowOne.summable_abs_pow_of_tendsto (hA : AdditiveBelowOne A)
    (h : ∀ x, 0 < x → x < 1 → Tendsto (fun N : ℕ => A (x ^ N) / N) atTop (𝓝 0)) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) : Summable fun N : ℕ => |A (y ^ N)| := by
  have h1y : 0 < 1 - y := by linarith
  obtain ⟨s, hs⟩ := exists_nat_gt (y / (1 - y))
  have hs' : (0 : ℝ) < s := (div_pos hy0 h1y).trans hs
  have hs0 : 0 < s := by exact_mod_cast hs'
  set ρ : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℕ) with hρ
  have hρ1 : 1 < ρ := by
    rw [hρ, lt_div_iff₀ hs']
    push_cast
    linarith
  have hρy : ρ * y < 1 := by
    rw [div_lt_iff₀ h1y] at hs
    rw [hρ, div_mul_eq_mul_div, div_lt_one hs']
    push_cast
    linarith
  have hb : ∀ᶠ N : ℕ in atTop, |A ((ρ * y) ^ N) / N| ≤ 1 := by
    have h0 := (h _ (by positivity) hρy).abs
    rw [abs_zero] at h0
    exact h0.eventually (ge_mem_nhds one_pos)
  have hr : ‖ρ⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
    exact inv_lt_one_of_one_lt₀ hρ1
  refine Summable.of_norm_bounded_eventually (summable_pow_mul_geometric_of_norm_lt_one 1 hr) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hb, eventually_gt_atTop 0] with N hN hN0
  rw [Real.norm_eq_abs, abs_abs]
  have hρN : ρ ^ N = (((s + 1) ^ N : ℕ) : ℝ) / ((s ^ N : ℕ) : ℝ) := by
    rw [hρ]; push_cast; rw [div_pow]
  have hyN1 : y ^ N < 1 := pow_lt_one₀ hy0.le hy1 hN0.ne'
  have hhom : A ((ρ * y) ^ N) = ρ ^ N * A (y ^ N) := by
    rw [mul_pow, hρN]
    refine hA.div_mul (by positivity) (by positivity) (pow_pos hy0 N) hyN1 ?_
    rw [← hρN, ← mul_pow]
    exact pow_lt_one₀ (by positivity) hρy hN0.ne'
  have hρpos : 0 < ρ ^ N := by positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [hhom, abs_div, abs_mul, abs_of_pos hρpos, Nat.abs_cast, div_le_one hN'] at hN
  rw [pow_one, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hρpos]
  linarith [mul_comm (ρ ^ N) |A (y ^ N)|]

/-- `A_{m_A}(y) = A(y)` once `∑_N |A(y ^ N)| < ∞`, by Möbius inversion. -/
theorem generator_ofGenerator_of_summable {y : ℝ} (hy : Summable fun N : ℕ => |A (y ^ N)|) :
    generator (ofGenerator A) y = A y := by
  have h := hasSum_moebius_sum_n (a := fun N => A (y ^ N)) hy
  simp only [pow_one] at h
  refine Eq.trans ?_ h.tsum_eq
  unfold generator
  congr 1
  funext d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rw [ofGenerator, ← tsum_mul_left, ← tsum_div_const]
  congr 1
  funext n
  rw [← pow_mul, mul_comm d n]
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- **Theorem 7.20(2)**, the converse (Paper II (Algebra) at main c21fa109, ALG-180): let `A` be
additive. If `m_A(x) = ∑_{n ≥ 1} A(x ^ n) / n` converges, to `m(x)`, for every `x ∈ (0, 1)`, and
`m` passes the test, then `A` is summable, (Adm), and `A_m = A` on `(0, 1)`. The convergence is
that of the partial sums; the terms then tend to `0`, which bounds them at `ρ y`. -/
theorem admissible_of_tendsto_of_mergingKeeps {A : ℝ →+ ℝ} {m : ℝ → ℝ}
    (hconv : ∀ x, 0 < x → x < 1 →
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, A (x ^ n) / n) atTop (𝓝 (m x)))
    (hm : MergingKeeps m) : Admissible A ∧ ∀ y, 0 < y → y < 1 → generator m y = A y := by
  have hA : AdditiveBelowOne A := additiveBelowOne_iff.mpr ⟨A, fun _ _ _ => rfl⟩
  have hterm : ∀ x, 0 < x → x < 1 → Tendsto (fun N : ℕ => A (x ^ N) / N) atTop (𝓝 0) := by
    intro x hx0 hx1
    have h1 := hconv x hx0 hx1
    have h2 := (h1.comp (tendsto_add_atTop_nat 1)).sub h1
    rw [sub_self] at h2
    refine h2.congr fun N => ?_
    simp [Finset.sum_range_succ]
  have habs : ∀ y, 0 < y → y < 1 → Summable fun N : ℕ => |A (y ^ N)| := fun y hy0 hy1 =>
    hA.summable_abs_pow_of_tendsto hterm hy0 hy1
  have hmA : ∀ x, 0 < x → x < 1 → m x = ofGenerator A x := by
    intro x hx0 hx1
    have hs : Summable fun n : ℕ => A (x ^ n) / n :=
      Summable.of_norm_bounded (habs x hx0 hx1) fun n => by
        rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
        exact div_nat_le_self (abs_nonneg _) n
    exact tendsto_nhds_unique (hconv x hx0 hx1) hs.hasSum.tendsto_sum_nat
  have hgen : ∀ y, 0 < y → y < 1 → generator m y = A y := fun y hy0 hy1 => by
    rw [generator_congr hmA hy0 hy1]
    exact generator_ofGenerator_of_summable (habs y hy0 hy1)
  exact ⟨hm.admissible_of_eq_generator fun y hy0 hy1 => (hgen y hy0 hy1).symm, hgen⟩

end Words
end Contraction
