import TranscendentalSyntaxMathlib.Analysis.MeasurementGenerator

/-!
# The logarithmic law of a measurement that merging keeps

Theorem L (the logarithmic law), being placed in Paper II Section 7: every measurement that
merging keeps (`Words.MergingKeeps`, the test of Paper II (Algebra) at main 1bc4e5e9,
Proposition 7.17 (ALG-122)) satisfies `m(a + b - a b) = m(a) + m(b)` for `a, b ∈ (0, 1)`
(`Words.MergingKeeps.logarithmic_law`); so `m(x) = Λ(-log(1 - x))` with `Λ` additive on
`(0, ∞)`.

The proof sketched with Theorem L splits the test for `(a, b (1 - a))` into blocks and passes to
the limit through tests with more and more letters. The proof here goes through the generator
`A` of Theorem G instead:
- `A` is additive with multiplicities and homogeneous for positive rationals
  (`Words.MergingKeeps.generator_finset_sum`, `Words.MergingKeeps.generator_nat_mul`,
  `Words.MergingKeeps.generator_div_mul`);
- along a geometric sequence `A(z a ^ p)` decays geometrically, by Lemma 3′ for the two weights
  `z / k` and `ρ a` with `ρ > 1` rational (`Words.MergingKeeps.exists_summable_geometric`); so
  `A` is countably additive along geometric series
  (`Words.MergingKeeps.hasSum_generator_geometric`), and
  `A(z (1 - a) ^ -(n + 1)) = ∑_p C(n + p, p) A(z a ^ p)`
  (`Words.MergingKeeps.hasSum_generator_binomial`);
- with `c = b (1 - a)`, both sides of the law are the double series
  `∑_{i, p} C(p + i, i) A(c ^ i a ^ p) / (p + i)`, absolutely convergent by Lemma 3′ for the
  weights `a, c` and the count of words by letters (`Words.sum_fin_two_words`): grouped by
  `p + i`, by the binomial theorem and Lemma 3, it is `m(a + c)`; grouped by `i`, by
  `C(p + i, i) / (p + i) = C(i - 1 + p, p) / i` and the binomial series for
  `b ^ i = c ^ i (1 - a) ^ -i`, it is `m(a) + m(b)`.

Uses `Words.generator`, `Words.MergingKeeps.generator_add`, `Words.MergingKeeps.hasSum_generator`,
`Words.MergingKeeps.summable_generator_words`, `Words.summable_tupleSum_abs` and
`Words.div_nat_le_self` of `MeasurementGenerator`, and `Words.MergingKeeps`,
`Words.wordWeight`, `Words.wordWeight_lt_one` and `Words.lt_one_of_sum_lt_one` of
`MeasurementWords`. No declaration of the core is used.
-/
namespace Contraction
namespace Words

open Filter Topology Finset

variable {m : ℝ → ℝ}

/-! ## Additivity of the generator, with multiplicities -/

/-- Finite additivity of the generator over a nonempty finite family of positive weights with a
sum less than `1`. -/
theorem MergingKeeps.generator_finset_sum (hm : MergingKeeps m) {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (f : α → ℝ) (hf : ∀ j ∈ s, 0 < f j) (h1 : ∑ j ∈ s, f j < 1) :
    generator m (∑ j ∈ s, f j) = ∑ j ∈ s, generator m (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert j t hj ih =>
    rw [Finset.sum_insert hj] at h1 ⊢
    rw [Finset.sum_insert hj]
    have hfj : 0 < f j := hf j (Finset.mem_insert_self j t)
    have hpos : ∀ x ∈ t, 0 < f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    have ht0 : 0 < ∑ x ∈ t, f x := Finset.sum_pos hpos ht
    rw [hm.generator_add hfj ht0 h1, ih ht hpos (by linarith)]

theorem MergingKeeps.generator_nat_mul (hm : MergingKeeps m) {k : ℕ} (hk : 0 < k) {t : ℝ}
    (ht : 0 < t) (hkt : k * t < 1) : generator m (k * t) = k * generator m t := by
  have h := hm.generator_finset_sum (Finset.range k) (Finset.nonempty_range_iff.mpr hk.ne')
    (fun _ => t) (fun _ _ => ht) (by simpa using hkt)
  simpa using h

/-- Rational homogeneity of the generator. -/
theorem MergingKeeps.generator_div_mul (hm : MergingKeeps m) {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (hrt : r / s * t < 1) :
    generator m (r / s * t) = r / s * generator m t := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have e : (r : ℝ) / s * t = r * (t / s) := by ring
  have h1 := hm.generator_nat_mul hr (t := t / s) (by positivity) (by rwa [← e])
  have h2 := hm.generator_nat_mul hs (t := t / s) (by positivity)
    (by rwa [mul_div_cancel₀ t hs'.ne'])
  rw [mul_div_cancel₀ t hs'.ne'] at h2
  rw [e, h1, h2]
  field_simp

/-! ## Geometric decay along geometric sequences -/

/-- Along a geometric sequence, the generator decays geometrically: by the test with two letters
`z / k` and `ρ a`, with `ρ > 1` rational. -/
theorem MergingKeeps.exists_summable_geometric (hm : MergingKeeps m) {z a : ℝ} (hz0 : 0 < z)
    (hz1 : z < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ ρ : ℝ, 1 < ρ ∧ Summable fun P : ℕ => ρ ^ P * |generator m (z * a ^ P)| := by
  have h1a : 0 < 1 - a := by linarith
  obtain ⟨s, hs⟩ := exists_nat_gt (a / (1 - a))
  have hs' : (0 : ℝ) < s := (div_pos ha0 h1a).trans hs
  have hs0 : 0 < s := by exact_mod_cast hs'
  set ρ : ℝ := ((s + 1 : ℕ) : ℝ) / (s : ℕ) with hρ
  have hρ1 : 1 < ρ := by
    rw [hρ, lt_div_iff₀ hs']
    push_cast
    linarith
  have hρa : ρ * a < 1 := by
    rw [div_lt_iff₀ h1a] at hs
    rw [hρ, div_mul_eq_mul_div, div_lt_one hs']
    push_cast
    linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (z / (1 - ρ * a))
  have hk' : (0 : ℝ) < k := (div_pos hz0 (by linarith)).trans hk
  have hk0 : 0 < k := by exact_mod_cast hk'
  have hzk : z / k < 1 - ρ * a := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - ρ * a)] at hk
    rw [div_lt_iff₀ hk']
    linarith
  set w : Fin 2 → ℝ := ![z / k, ρ * a] with hw
  have hw0 : ∀ i, 0 < w i := by
    intro i
    fin_cases i
    · simp only [hw, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      positivity
    · simp only [hw, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      positivity
  have hwS : ∑ i, w i < 1 := by
    simp only [hw, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith
  have hG := hm.summable_generator_words w hw0 hwS
  have hinj : Function.Injective (fun P : ℕ => (0 : Fin 2) :: List.replicate P 1) := by
    intro P Q h
    simpa using congrArg List.length h
  refine ⟨ρ, hρ1, ((hG.comp_injective hinj).mul_left (k : ℝ)).congr fun P => ?_⟩
  have hww : wordWeight w ((0 : Fin 2) :: List.replicate P 1) = (ρ ^ P : ℝ) * (z / k * a ^ P) := by
    simp only [wordWeight, List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate,
      hw, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hzP : 0 < z / k * a ^ P := by positivity
  have hzP1 : z / k * a ^ P < 1 := by
    have : z / k * a ^ P ≤ z / k := mul_le_of_le_one_right (by positivity) (pow_le_one₀ ha0.le ha1.le)
    have : z / k < 1 := by linarith [mul_pos hρ0 ha0]
    linarith
  have hρP : (ρ ^ P : ℝ) = (((s + 1) ^ P : ℕ) : ℝ) / ((s ^ P : ℕ) : ℝ) := by
    rw [hρ]; push_cast; rw [div_pow]
  have hdiv := hm.generator_div_mul (r := (s + 1) ^ P) (s := s ^ P) (by positivity)
    (by positivity) hzP hzP1 (by
      rw [← hρP, ← hww]
      exact wordWeight_lt_one hw0 (lt_one_of_sum_lt_one hw0 hwS) (List.cons_ne_nil _ _))
  have hkz : (k : ℝ) * (z / k * a ^ P) = z * a ^ P := by field_simp
  have hzaP : z * a ^ P < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right hz0.le (pow_le_one₀ ha0.le ha1.le)) hz1
  have hnat := hm.generator_nat_mul hk0 hzP (by rw [hkz]; exact hzaP)
  simp only [Function.comp_apply]
  rw [← hρP] at hdiv
  rw [hww, hdiv]
  rw [hkz] at hnat
  rw [hnat, abs_mul, abs_mul, abs_of_pos (pow_pos hρ0 P), abs_of_pos hk']
  ring

/-- Geometric decay beats every binomial weight. -/
theorem summable_choose_mul_of_geometric {g : ℕ → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hg : Summable fun P : ℕ => ρ ^ P * |g P|) (n : ℕ) :
    Summable fun P : ℕ => ((n + P).choose P : ℝ) * |g P| := by
  have hρ0 : 0 < ρ := by linarith
  have ht : Tendsto (fun P : ℕ => ((P + n : ℕ) : ℝ) ^ n / ρ ^ (P + n)) atTop (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt n hρ).comp (tendsto_add_atTop_nat n)
  have hev : ∀ᶠ P in atTop, ((P + n : ℕ) : ℝ) ^ n / ρ ^ (P + n) ≤ (ρ ^ n)⁻¹ :=
    ht.eventually (ge_mem_nhds (by positivity))
  refine Summable.of_norm_bounded_eventually hg ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with P hP
  rw [Real.norm_eq_abs, abs_mul, abs_abs, Nat.abs_cast]
  gcongr
  have h1 : ((n + P).choose P : ℝ) ≤ ((P + n : ℕ) : ℝ) ^ n := by
    rw [← Nat.choose_symm_add, add_comm n P]
    exact_mod_cast Nat.choose_le_pow (P + n) n
  have h2 : ((P + n : ℕ) : ℝ) ^ n ≤ ρ ^ P := by
    rw [div_le_iff₀ (by positivity), pow_add] at hP
    calc ((P + n : ℕ) : ℝ) ^ n ≤ (ρ ^ n)⁻¹ * (ρ ^ P * ρ ^ n) := hP
      _ = ρ ^ P := by field_simp
  exact h1.trans h2

/-! ## Countable additivity along geometric series -/

/-- The generator is countably additive along a geometric series:
`A(z / (1 - a)) = ∑_{p ≥ 0} A(z a ^ p)`. -/
theorem MergingKeeps.hasSum_generator_geometric (hm : MergingKeeps m) {z a : ℝ} (hz0 : 0 < z)
    (ha0 : 0 < a) (ha1 : a < 1) (hz1 : z / (1 - a) < 1) :
    HasSum (fun p : ℕ => generator m (z * a ^ p)) (generator m (z / (1 - a))) := by
  have h1a : 0 < 1 - a := by linarith
  have hzz : z ≤ z / (1 - a) := le_div_self hz0.le h1a (by linarith)
  obtain ⟨ρ, hρ, hdec⟩ := hm.exists_summable_geometric hz0 (by linarith) ha0 ha1
  have habs : Summable fun p : ℕ => |generator m (z * a ^ p)| :=
    Summable.of_nonneg_of_le (fun p => abs_nonneg _)
      (fun p => le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hρ.le)) hdec
  set Z := z / (1 - a) with hZ
  have hZ0 : 0 < Z := by positivity
  obtain ⟨ρ', hρ', hdec'⟩ := hm.exists_summable_geometric hZ0 hz1 ha0 ha1
  have habs' : Summable fun p : ℕ => |generator m (Z * a ^ p)| :=
    Summable.of_nonneg_of_le (fun p => abs_nonneg _)
      (fun p => le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hρ'.le)) hdec'
  have htail : Tendsto (fun P : ℕ => generator m (Z * a ^ P)) atTop (𝓝 0) :=
    habs'.of_abs.tendsto_atTop_zero
  rw [habs.of_abs.hasSum_iff_tendsto_nat]
  have hpart : ∀ P : ℕ, 0 < P →
      ∑ p ∈ range P, generator m (z * a ^ p) = generator m Z - generator m (Z * a ^ P) := by
    intro P hP
    have hne : (range P).Nonempty := nonempty_range_iff.mpr hP.ne'
    have hgeom : ∑ p ∈ range P, z * a ^ p = Z - Z * a ^ P := by
      have hne1 : a - 1 ≠ 0 := (by linarith : a - 1 < 0).ne
      rw [← Finset.mul_sum, geom_sum_eq ha1.ne, hZ]
      field_simp
      ring
    have hpos : 0 < Z * a ^ P := by positivity
    have hlt : Z - Z * a ^ P < 1 := by linarith
    have hsum_pos : 0 < ∑ p ∈ range P, z * a ^ p := Finset.sum_pos (fun p _ => by positivity) hne
    have hadd := hm.generator_add hsum_pos hpos (by rw [hgeom]; linarith)
    rw [hgeom, sub_add_cancel] at hadd
    rw [← hm.generator_finset_sum _ hne _ (fun p _ => by positivity) (by rw [hgeom]; exact hlt),
      hgeom, hadd]
    ring
  have hlim : Tendsto (fun P : ℕ => generator m Z - generator m (Z * a ^ P)) atTop
      (𝓝 (generator m Z)) := by
    simpa using tendsto_const_nhds.sub htail
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  exact (hpart P hP).symm

/-- The binomial series: `A(z / (1 - a) ^ (n + 1)) = ∑_{p ≥ 0} C(n + p, p) A(z a ^ p)`. -/
theorem MergingKeeps.hasSum_generator_binomial (hm : MergingKeeps m) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (n : ℕ) : ∀ z : ℝ, 0 < z → z / (1 - a) ^ (n + 1) < 1 →
      HasSum (fun p : ℕ => ((n + p).choose p : ℝ) * generator m (z * a ^ p))
        (generator m (z / (1 - a) ^ (n + 1))) := by
  have h1a : 0 < 1 - a := by linarith
  induction n with
  | zero =>
    intro z hz hz1
    simpa using hm.hasSum_generator_geometric hz ha0 ha1 (by simpa using hz1)
  | succ n ih =>
    intro z hz hz1
    set y := z / (1 - a) ^ (n + 1) with hy
    have hy0 : 0 < y := by positivity
    have hyz : z / (1 - a) ^ (n + 1 + 1) = y / (1 - a) := by rw [hy, pow_succ, div_div]
    have hy1 : y / (1 - a) < 1 := by rwa [← hyz]
    have hyy : y ≤ y / (1 - a) := le_div_self hy0.le h1a (by linarith)
    have hzy : z ≤ y := le_div_self hz.le (by positivity) (pow_le_one₀ h1a.le (by linarith))
    have hgeo := hm.hasSum_generator_geometric hy0 ha0 ha1 hy1
    have hin : ∀ q : ℕ, HasSum (fun p : ℕ => ((n + p).choose p : ℝ) *
        generator m (z * a ^ (q + p))) (generator m (y * a ^ q)) := by
      intro q
      have haq : a ^ q ≤ 1 := pow_le_one₀ ha0.le ha1.le
      have hq := ih (z * a ^ q) (by positivity) (by
        rw [mul_div_right_comm]
        calc z / (1 - a) ^ (n + 1) * a ^ q ≤ y := mul_le_of_le_one_right hy0.le haq
          _ < 1 := by linarith)
      rw [mul_div_right_comm] at hq
      convert hq using 3 with p
      rw [pow_add, mul_assoc]
    -- the double series and its absolute convergence
    obtain ⟨ρ, hρ, hdec⟩ := hm.exists_summable_geometric hz (by linarith) ha0 ha1
    have hpoly := summable_choose_mul_of_geometric hρ hdec (n + 1)
    set f : ℕ × ℕ → ℝ := fun qp => ((n + qp.2).choose qp.2 : ℝ) *
      generator m (z * a ^ (qp.1 + qp.2)) with hf
    have hfib : ∀ r : ℕ, ∀ x ∈ antidiagonal r,
        f x = ((n + x.2).choose x.2 : ℝ) * generator m (z * a ^ r) := by
      intro r x hx
      rw [mem_antidiagonal] at hx
      simp only [hf, hx]
    have hcount : ∀ r : ℕ, ∑ x ∈ antidiagonal r, ((n + x.2).choose x.2 : ℝ) =
        ((n + 1 + r).choose r : ℝ) := by
      intro r
      rw [← Finset.Nat.sum_antidiagonal_swap]
      simp only [Prod.snd_swap]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => ((n + i).choose i : ℝ)) r]
      have hh : ∀ i, (n + i).choose i = (i + n).choose n := by
        intro i
        rw [add_comm n i, ← Nat.choose_symm_add, add_comm]
      simp only [hh]
      rw [← Nat.cast_sum, Nat.sum_range_add_choose, ← Nat.choose_symm_add]
      congr 2
      ring
    let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
    have hsumfib : ∀ r : ℕ, ∑ x : antidiagonal r, f (e ⟨r, x⟩) =
        ((n + 1 + r).choose r : ℝ) * generator m (z * a ^ r) := by
      intro r
      simp only [e, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
      rw [Finset.sum_coe_sort (antidiagonal r) f, Finset.sum_congr rfl (hfib r), ← Finset.sum_mul,
        hcount r]
    have hsumfib' : ∀ r : ℕ, ∑ x : antidiagonal r, |f (e ⟨r, x⟩)| =
        ((n + 1 + r).choose r : ℝ) * |generator m (z * a ^ r)| := by
      intro r
      simp only [e, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
      rw [Finset.sum_coe_sort (antidiagonal r) (fun x => |f x|),
        Finset.sum_congr rfl (fun x hx => by rw [hfib r x hx, abs_mul, Nat.abs_cast]),
        ← Finset.sum_mul, hcount r]
    have hfs : Summable fun qp : ℕ × ℕ => |f qp| := by
      rw [← e.summable_iff]
      change Summable fun x : (Σ r : ℕ, antidiagonal r) => |f (e x)|
      rw [summable_sigma_of_nonneg (fun x => abs_nonneg _)]
      refine ⟨fun r => (hasSum_fintype _).summable, ?_⟩
      refine hpoly.congr fun r => ?_
      rw [tsum_fintype, hsumfib' r]
    have hfsum : HasSum f (∑' qp, f qp) := hfs.of_abs.hasSum
    have h1 : HasSum (fun q : ℕ => generator m (y * a ^ q)) (∑' qp, f qp) :=
      hfsum.prod_fiberwise fun q => hin q
    have hval : ∑' qp, f qp = generator m (y / (1 - a)) := h1.unique hgeo
    have h2 : HasSum (fun x : (Σ r : ℕ, antidiagonal r) => f (e x)) (∑' qp, f qp) :=
      e.hasSum_iff.mpr hfsum
    have h3 := h2.sigma (fun r => hasSum_fintype _)
    rw [hyz, ← hval]
    convert h3 using 1
    funext r
    rw [hsumfib r]

/-! ## Words with two letters, counted by their letters -/

/-- The words of length `n` on two letters, with weights `a` and `c`, grouped by the number `k`
of letters `c`: there are `C(n, k)` of them, each of weight `c ^ k a ^ (n - k)`. -/
theorem sum_fin_two_words (f : ℝ → ℝ) (a c : ℝ) (n : ℕ) :
    ∑ u : Fin n → Fin 2, f (∏ j, ![a, c] (u j)) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * f (c ^ k * a ^ (n - k)) := by
  classical
  let e : Finset (Fin n) ≃ (Fin n → Fin 2) :=
    { toFun := fun t j => if j ∈ t then 1 else 0
      invFun := fun u => univ.filter (fun j => u j = 1)
      left_inv := fun t => by ext j; simp
      right_inv := fun u => by
        funext j
        by_cases h : u j = 1
        · simp [h]
        · have h0 : u j = 0 := by omega
          simp [h0] }
  rw [← e.sum_comp]
  have hprod : ∀ t : Finset (Fin n), ∏ j, ![a, c] (e t j) = c ^ t.card * a ^ (n - t.card) := by
    intro t
    have h : ∀ j, ![a, c] (e t j) = t.piecewise (fun _ => c) (fun _ => a) j := by
      intro j
      simp only [e, Equiv.coe_fn_mk, Finset.piecewise]
      split_ifs <;> simp
    simp_rw [h]
    rw [Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, Finset.prod_const,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
  simp_rw [hprod]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset from
    Finset.powerset_univ.symm, Finset.sum_powerset_apply_card
    (fun k => f (c ^ k * a ^ (n - k))), Finset.card_univ, Fintype.card_fin]
  simp [nsmul_eq_mul]

/-! ## Theorem L -/

/-- **Theorem L** (the logarithmic law), being placed in Paper II Section 7: every measurement
that merging keeps satisfies `m(a + b - a b) = m(a) + m(b)` on `(0, 1)`. -/
theorem MergingKeeps.logarithmic_law (hm : MergingKeeps m) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : m (a + b - a * b) = m a + m b := by
  set A := generator m with hA
  have h1a : 0 < 1 - a := by linarith
  set c := b * (1 - a) with hc
  have hc0 : 0 < c := by positivity
  have hx : a + b - a * b = a + c := by rw [hc]; ring
  have hx1 : a + c < 1 := by rw [hc]; nlinarith
  have hx0 : 0 < a + c := by positivity
  have hbc : c / (1 - a) = b := by rw [hc]; field_simp
  rw [hx]
  -- the double series over the numbers `(i, p)` of letters `c` and `a`
  set T : ℕ × ℕ → ℝ := fun ip => ((ip.2 + ip.1).choose ip.1 : ℝ) *
    A (c ^ ip.1 * a ^ ip.2) / ((ip.2 + ip.1 : ℕ) : ℝ) with hT
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hrange : ∀ (g : ℕ → ℕ → ℝ) (n : ℕ),
      ∑ x : antidiagonal n, g (e ⟨n, x⟩).1 (e ⟨n, x⟩).2 =
        ∑ k ∈ range (n + 1), g k (n - k) := by
    intro g n
    simp only [e, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal n) (fun x => g x.1 x.2),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ g n]
  -- absolute convergence, by Lemma 3′ for the two letters
  have hcount : Summable fun n : ℕ =>
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * |A (c ^ k * a ^ (n - k))| := by
    have hw0 : ∀ i, 0 < (![a, c] : Fin 2 → ℝ) i := by
      intro i; fin_cases i <;> simp [ha0, hc0]
    have hwS : ∑ i, (![a, c] : Fin 2 → ℝ) i < 1 := by simpa [Fin.sum_univ_two] using hx1
    have h := summable_tupleSum_abs A ![a, c] (hm.summable_generator_words ![a, c] hw0 hwS)
    refine h.congr fun n => ?_
    rw [sum_fin_two_words (fun t => |A t|) a c n]
  have hTabs : Summable fun ip : ℕ × ℕ => |T ip| := by
    rw [← e.summable_iff]
    change Summable fun x : (Σ r : ℕ, antidiagonal r) => |T (e x)|
    rw [summable_sigma_of_nonneg (fun x => abs_nonneg _)]
    refine ⟨fun r => (hasSum_fintype _).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => abs_nonneg _) (fun n => ?_)
      hcount
    rw [tsum_fintype, hrange (fun i p => |T (i, p)|) n]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn : n - k + k = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    simp only [hT, hkn, abs_div, abs_mul, Nat.abs_cast]
    exact div_nat_le_self (by positivity) _
  -- each antidiagonal is a binomial expansion of `A((a + c) ^ n) / n`
  have hAD : ∀ n : ℕ, ∑ x : antidiagonal n, T (e ⟨n, x⟩) = A ((a + c) ^ n) / n := by
    intro n
    rw [hrange (fun i p => T (i, p)) n]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hT]
    have hterm : ∀ k ∈ range (n + 1),
        T (k, n - k) = (n.choose k : ℝ) * A (c ^ k * a ^ (n - k)) / n := by
      intro k hk
      have hkn : n - k + k = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      simp only [hT, hkn]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    congr 1
    have hpos : ∀ k ∈ range (n + 1), 0 < c ^ k * a ^ (n - k) * (n.choose k : ℝ) := by
      intro k hk
      have := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      positivity
    have hpow : (a + c) ^ n = ∑ k ∈ range (n + 1), c ^ k * a ^ (n - k) * (n.choose k : ℝ) := by
      rw [add_comm, add_pow]
    have hlt : (a + c) ^ n < 1 := pow_lt_one₀ hx0.le hx1 hn.ne'
    have hadd := hm.generator_finset_sum _ (nonempty_range_iff.mpr (by omega)) _ hpos
      (by rw [← hpow]; exact hlt)
    rw [← hA] at hadd
    rw [hpow, hadd]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hck : 0 < c ^ k * a ^ (n - k) := by positivity
    have hch : 0 < n.choose k := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hle : c ^ k * a ^ (n - k) * (n.choose k : ℝ) ≤ (a + c) ^ n := by
      rw [hpow]; exact Finset.single_le_sum (fun i hi => (hpos i hi).le) hk
    have hnat := hm.generator_nat_mul hch hck (by rw [mul_comm]; exact hle.trans_lt hlt)
    rw [← hA] at hnat
    rw [mul_comm _ (n.choose k : ℝ), hnat]
  -- the double series sums to `m(a + c)`
  have hmx := hm.hasSum_generator hx0 hx1
  have hTsum : HasSum T (∑' ip, T ip) := hTabs.of_abs.hasSum
  have hT1 : HasSum (fun x : (Σ r : ℕ, antidiagonal r) => T (e x)) (∑' ip, T ip) :=
    e.hasSum_iff.mpr hTsum
  have hT2 := hT1.sigma (fun r => hasSum_fintype _)
  have hTval : ∑' ip, T ip = m (a + c) := by
    refine HasSum.unique ?_ hmx
    convert hT2 using 1
    funext n
    rw [hAD n]
  rw [hTval] at hTsum
  -- the fibres over the number of letters `c`
  have hfib : ∀ i : ℕ, HasSum (fun p : ℕ => T (i, p)) (if i = 0 then m a else A (b ^ i) / i) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [ite_eq_left rfl]
      convert hm.hasSum_generator ha0 ha1 using 1
      funext p
      simp [hT, hA]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [ite_eq_right (by omega)]
      have hz : 0 < c ^ (j + 1) := by positivity
      have hzb : c ^ (j + 1) / (1 - a) ^ (j + 1) = b ^ (j + 1) := by rw [← div_pow, hbc]
      have hbin := hm.hasSum_generator_binomial ha0 ha1 j (c ^ (j + 1)) hz
        (by rw [hzb]; exact pow_lt_one₀ hb0.le hb1 (by omega))
      rw [hzb] at hbin
      have hdiv := hbin.div_const ((j + 1 : ℕ) : ℝ)
      convert hdiv using 1
      funext p
      have keyN : (p + (j + 1)).choose (j + 1) * (j + 1) = (j + p).choose p * (p + (j + 1)) := by
        have h := Nat.add_one_mul_choose_eq (p + j) j
        have h2 : (p + j).choose j = (j + p).choose p := by
          rw [add_comm p j, Nat.choose_symm_add]
        rw [h2] at h
        rw [show p + (j + 1) = p + j + 1 by omega, mul_comm ((j + p).choose p)]
        exact h.symm
      have key : ((p + (j + 1)).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((j + p).choose p : ℝ) * ((p + (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast keyN
      simp only [hT]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination A (c ^ (j + 1) * a ^ p) * key
  have hg := hTsum.prod_fiberwise hfib
  have hmb := hm.hasSum_generator hb0 hb1
  rw [← hA] at hmb
  have hsum2 : HasSum (fun i : ℕ => A (b ^ i) / i + if i = 0 then m a else 0) (m b + m a) :=
    hmb.add (hasSum_ite_eq 0 (m a))
  have heq : (fun i : ℕ => if i = 0 then m a else A (b ^ i) / (i : ℝ)) =
      fun i : ℕ => A (b ^ i) / (i : ℝ) + if i = 0 then m a else 0 := by
    funext i
    split_ifs with h
    · simp [h]
    · simp
  rw [heq] at hg
  rw [hg.unique hsum2, add_comm]

end Words
end Contraction
