import TranscendentalSyntaxMathlib.Analysis.ForcedLogarithm

/-!
# The determinant is forced

The forcing direction of Paper II (Algebra) at main 02a3ca34, Proposition 7.16 (ALG-111),
*The determinant is forced*: a measurement `m : (0, 1) → [0, ∞]` that merging of parallel edges
keeps is `∞` on `(0, 1)` or `-c log(1 - x)` with `c ≥ 0` (`Words.determinant_forced`). A
measurement is a function `ℝ → [0, ∞]` here, of which only the values on `(0, 1)` are used.

The proof is the paper's. Two edges make `m` superadditive (`Words.superadditive_of_merging`),
hence monotone; superadditivity gives the linear bound (`Words.le_mul_of_superadditive`) and the
derivative at `0` as an infimum (`Words.tendsto_div_of_superadditive`); and the identity of `k`
edges of equal weight, regrouped by length (`Words.equal_weights_of_merging`), gives the
logarithm by Tannery's theorem (`Words.eq_neg_log_smul`). The proof uses only superadditivity
and, at each point, the identity of `k` edges of equal weight for infinitely many `k`; the
theorem under these hypotheses is `Words.forced_of_superadditive`.

Uses `Words.PrimitiveCycle`, `Words.weight`, `Words.weight_const`, `Words.weight_coe`,
`Words.primitiveCycle_singleton_ne`, `Words.cycleCount`, `Words.cycleCount_zero` and
`Words.mul_cycleCount_le` of `PrimitiveWords`, and `Words.tsum_by_length`,
`Words.hasSum_pow_div_nat` and `Words.eq_neg_log_smul` of `ForcedLogarithm`. No declaration of
the core is used.
-/
namespace Contraction
namespace Words

open Filter Topology
open scoped ENNReal

/-! ## Superadditive functions -/

section Superadditive

variable (f : ℝ → ℝ) {x₀ : ℝ}

theorem superadditive_mul_le
    (hsup : ∀ a b, 0 < a → 0 < b → a + b ≤ x₀ → f a + f b ≤ f (a + b)) :
    ∀ n : ℕ, ∀ y, 0 < y → ((n : ℝ) + 1) * y ≤ x₀ → ((n : ℝ) + 1) * f y ≤ f (((n : ℝ) + 1) * y)
  | 0, y, _, _ => by simp
  | n + 1, y, hy, hny => by
    push_cast at hny ⊢
    have h1 : ((n : ℝ) + 1) * y ≤ x₀ := by nlinarith
    have ih := superadditive_mul_le hsup n y hy h1
    have h2 := hsup (((n : ℝ) + 1) * y) y (by positivity) hy (by nlinarith)
    calc ((n : ℝ) + 1 + 1) * f y = ((n : ℝ) + 1) * f y + f y := by ring
      _ ≤ f (((n : ℝ) + 1) * y) + f y := by linarith
      _ ≤ f (((n : ℝ) + 1) * y + y) := h2
      _ = f (((n : ℝ) + 1 + 1) * y) := by ring_nf

/-- For a nonnegative, superadditive and monotone `f`, and `0 < x < y ≤ x₀`,
`f(x) / x ≤ f(y) / (y - x)`: the proof of Proposition 7.16, with `n = ⌊y / x⌋`. -/
theorem div_le_div_sub_of_superadditive
    (hnonneg : ∀ y, 0 < y → y ≤ x₀ → 0 ≤ f y)
    (hsup : ∀ a b, 0 < a → 0 < b → a + b ≤ x₀ → f a + f b ≤ f (a + b))
    (hmono : ∀ a b, 0 < a → a ≤ b → b ≤ x₀ → f a ≤ f b)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ x₀) :
    f x / x ≤ f y / (y - x) := by
  have hyx : 0 < y / x := div_pos (hx.trans hxy) hx
  set n := ⌊y / x⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hx]; linarith)
  have hnx : (n : ℝ) * x ≤ y := by
    have := Nat.floor_le hyx.le
    rwa [le_div_iff₀ hx] at this
  have hnx' : y < ((n : ℝ) + 1) * x := by
    have := Nat.lt_floor_add_one (y / x)
    rwa [div_lt_iff₀ hx] at this
  obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [hj] at hnx hnx'
  push_cast at hnx hnx'
  have h1 := superadditive_mul_le f hsup j x hx (by linarith)
  have h2 := hmono (((j : ℝ) + 1) * x) y (by positivity) hnx hy
  have hfx : 0 ≤ f x := hnonneg x hx (by linarith)
  rw [div_le_div_iff₀ hx (by linarith)]
  calc f x * (y - x) ≤ f x * (((j : ℝ) + 1) * x) := by gcongr; linarith
    _ = ((j : ℝ) + 1) * f x * x := by ring
    _ ≤ f y * x := by gcongr; linarith

/-- The linear bound of the proof of Proposition 7.16: `f(y) ≤ (2 f(x₀) / x₀) y`. -/
theorem le_mul_of_superadditive (hx₀ : 0 < x₀)
    (hnonneg : ∀ y, 0 < y → y ≤ x₀ → 0 ≤ f y)
    (hsup : ∀ a b, 0 < a → 0 < b → a + b ≤ x₀ → f a + f b ≤ f (a + b))
    (hmono : ∀ a b, 0 < a → a ≤ b → b ≤ x₀ → f a ≤ f b)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ x₀) :
    f y ≤ 2 * f x₀ / x₀ * y := by
  have hfx₀ : 0 ≤ f x₀ := hnonneg x₀ hx₀ le_rfl
  rcases le_or_gt y (x₀ / 2) with hy | hy
  · have h := div_le_div_sub_of_superadditive f hnonneg hsup hmono hy0 (by linarith) le_rfl
    rw [div_le_iff₀ hy0] at h
    calc f y ≤ f x₀ / (x₀ - y) * y := h
      _ ≤ 2 * f x₀ / x₀ * y := by
        apply mul_le_mul_of_nonneg_right _ hy0.le
        rw [div_le_div_iff₀ (by linarith) hx₀]
        nlinarith
  · calc f y ≤ f x₀ := hmono y x₀ hy0 hy1 le_rfl
      _ ≤ 2 * f x₀ / x₀ * y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hx₀]
        nlinarith

/-- The derivative at `0` of the proof of Proposition 7.16: `f(y) / y` tends to the infimum
of its values on `(0, x₀]`. -/
theorem tendsto_div_of_superadditive (hx₀ : 0 < x₀)
    (hnonneg : ∀ y, 0 < y → y ≤ x₀ → 0 ≤ f y)
    (hsup : ∀ a b, 0 < a → 0 < b → a + b ≤ x₀ → f a + f b ≤ f (a + b))
    (hmono : ∀ a b, 0 < a → a ≤ b → b ≤ x₀ → f a ≤ f b) :
    Tendsto (fun y => f y / y) (𝓝[>] 0) (𝓝 (sInf ((fun y => f y / y) '' Set.Ioc 0 x₀))) := by
  set c := sInf ((fun y => f y / y) '' Set.Ioc 0 x₀) with hc
  have hbdd : BddBelow ((fun y => f y / y) '' Set.Ioc 0 x₀) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
    exact div_nonneg (hnonneg y hy0 hy1) hy0.le
  have hne : ((fun y => f y / y) '' Set.Ioc 0 x₀).Nonempty :=
    ⟨_, x₀, ⟨hx₀, le_rfl⟩, rfl⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [Ioc_mem_nhdsGT hx₀] with y hy
    exact lt_of_lt_of_le ha (csInf_le hbdd ⟨y, hy, rfl⟩)
  · intro b hb
    obtain ⟨_, ⟨y, ⟨hy0, hy1⟩, rfl⟩, hyb⟩ := exists_lt_of_csInf_lt hne hb
    have hcont : Tendsto (fun x => f y / (y - x)) (𝓝[>] 0) (𝓝 (f y / (y - 0))) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      exact tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id) (by simp; linarith)
    rw [sub_zero] at hcont
    filter_upwards [hcont.eventually (gt_mem_nhds hyb), Ioo_mem_nhdsGT hy0] with x hx1 hx2
    exact (div_le_div_sub_of_superadditive f hnonneg hsup hmono hx2.1 hx2.2 hy1).trans_lt hx1

end Superadditive

/-! ## Merging -/

/-- Two distinct terms of a sum in `[0, ∞]` are at most the sum. -/
theorem add_le_tsum_of_ne {β : Type*} (f : β → ℝ≥0∞) {b₀ b₁ : β} (hne : b₀ ≠ b₁) :
    f b₀ + f b₁ ≤ ∑' b, f b := by
  classical
  calc f b₀ + f b₁ = ∑ b ∈ ({b₀, b₁} : Finset β), f b := (Finset.sum_pair hne).symm
    _ ≤ ∑' b, f b := sum_le_tsum _

/-- Superadditivity, from merging two edges of weights `a` and `b`: the words `a` and `b`
give the terms `m(a)` and `m(b)`, and the other terms are nonnegative. -/
theorem superadditive_of_merging (m : ℝ → ℝ≥0∞)
    (h : ∀ w : Fin 2 → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
      m (∑ i, w i) = ∑' c : PrimitiveCycle (Fin 2), m (weight w c.1))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    m a + m b ≤ m (a + b) := by
  have hw : ∀ i, 0 < (![a, b] : Fin 2 → ℝ) i ∧ (![a, b] : Fin 2 → ℝ) i < 1 := by
    intro i
    fin_cases i
    · exact ⟨ha, by simp; linarith⟩
    · exact ⟨hb, by simp; linarith⟩
  have hs : ∑ i, (![a, b] : Fin 2 → ℝ) i = a + b := by simp [Fin.sum_univ_two]
  have h2 := h ![a, b] hw (by rw [hs]; exact hab)
  rw [hs] at h2
  rw [h2]
  have key := add_le_tsum_of_ne (fun c : PrimitiveCycle (Fin 2) => m (weight ![a, b] c.1))
    primitiveCycle_singleton_ne
  simp only [weight_coe, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  exact key

/-- The identity of `k` edges of weight `x / k`, regrouped by length:
`m(x) = ∑_n M_k(n) m((x / k) ^ n)`. -/
theorem equal_weights_of_merging (m : ℝ → ℝ≥0∞) {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
      m (∑ i, w i) = ∑' c : PrimitiveCycle (Fin k), m (weight w c.1))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    m x = ∑' n, (cycleCount k n : ℝ≥0∞) * m ((x / k) ^ n) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hw : ∀ i : Fin k, 0 < (fun _ : Fin k => x / k) i ∧ (fun _ : Fin k => x / k) i < 1 := by
    intro _
    refine ⟨div_pos hx0 hk0, ?_⟩
    rw [div_lt_one hk0]
    linarith
  have hsum : ∑ _i : Fin k, x / k = x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h' := h (fun _ => x / k) hw (by rw [hsum]; exact hx1)
  rw [hsum] at h'
  rw [h']
  simp_rw [weight_const]
  exact tsum_by_length k (fun n => m ((x / k) ^ n))

/-- The forcing direction of Proposition 7.16 under the hypotheses its proof uses: `m` is
superadditive on `(0, 1)`, and at each `x ∈ (0, 1)` the identity
`m(x) = ∑_n M_k(n) m((x / k) ^ n)` of `k` edges of weight `x / k` holds for infinitely many
`k`. -/
theorem forced_of_superadditive (m : ℝ → ℝ≥0∞)
    (hsup : ∀ a b, 0 < a → 0 < b → a + b < 1 → m a + m b ≤ m (a + b))
    (heq : ∀ x, 0 < x → x < 1 →
      ∃ᶠ k : ℕ in atTop, m x = ∑' n, (cycleCount k n : ℝ≥0∞) * m ((x / k) ^ n)) :
    (∀ x, 0 < x → x < 1 → m x = ⊤) ∨
      ∃ c : ℝ, 0 ≤ c ∧ ∀ x, 0 < x → x < 1 → m x = ENNReal.ofReal (-c * Real.log (1 - x)) := by
  -- monotonicity
  have hmono : ∀ x y, 0 < x → x ≤ y → y < 1 → m x ≤ m y := by
    intro x y hx hxy hy
    rcases hxy.lt_or_eq with hlt | rfl
    · calc m x ≤ m x + m (y - x) := le_self_add
        _ ≤ m (x + (y - x)) := hsup x (y - x) hx (by linarith) (by linarith)
        _ = m y := by ring_nf
    · exact le_rfl
  by_cases htop : ∀ x, 0 < x → x < 1 → m x = ⊤
  · exact Or.inl htop
  right
  push Not at htop
  obtain ⟨x', hx'0, hx'1, hx'top⟩ := htop
  set x₀ := min x' (1 / 2) with hx₀
  have hx₀0 : 0 < x₀ := lt_min hx'0 (by norm_num)
  have hx₀x' : x₀ ≤ x' := min_le_left _ _
  have hx₀1 : x₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hfin0 : ∀ y, 0 < y → y ≤ x₀ → m y ≠ ⊤ := fun y hy0 hy1 =>
    ne_top_of_le_ne_top hx'top (hmono y x' hy0 (hy1.trans hx₀x') hx'1)
  -- the real function on `(0, x₀]`
  set f : ℝ → ℝ := fun y => (m y).toReal with hf
  have hf_nonneg : ∀ y, 0 < y → y ≤ x₀ → 0 ≤ f y := fun y _ _ => ENNReal.toReal_nonneg
  have hfsup : ∀ a b, 0 < a → 0 < b → a + b ≤ x₀ → f a + f b ≤ f (a + b) := by
    intro a b ha hb hab
    rw [hf, ← ENNReal.toReal_add (hfin0 a ha (by linarith)) (hfin0 b hb (by linarith))]
    exact ENNReal.toReal_mono (hfin0 _ (by linarith) hab) (hsup a b ha hb (by linarith))
  have hfmono : ∀ a b, 0 < a → a ≤ b → b ≤ x₀ → f a ≤ f b := fun a b ha hab hb =>
    ENNReal.toReal_mono (hfin0 b (by linarith) hb) (hmono a b ha hab (by linarith))
  -- the linear bound
  set C := 2 * f x₀ / x₀ with hC
  have hlin : ∀ y, 0 < y → y ≤ x₀ → f y ≤ C * y := fun y hy0 hy1 =>
    le_mul_of_superadditive f hx₀0 hf_nonneg hfsup hfmono hy0 hy1
  have hC0 : 0 ≤ C := by
    have := (hf_nonneg x₀ hx₀0 le_rfl).trans (hlin x₀ hx₀0 le_rfl)
    exact nonneg_of_mul_nonneg_left this hx₀0
  have hmlin : ∀ y, 0 < y → y ≤ x₀ → m y ≤ ENNReal.ofReal (C * y) := fun y hy0 hy1 => by
    rw [← ENNReal.ofReal_toReal (hfin0 y hy0 hy1)]
    exact ENNReal.ofReal_le_ofReal (hlin y hy0 hy1)
  -- every term of the equal-weight identity is at most `C x ^ n / n`, so `m` is finite
  have hterm : ∀ (k : ℕ), 2 ≤ k → ∀ x, 0 < x → x < 1 → x ≤ k * x₀ → ∀ n,
      (cycleCount k n : ℝ≥0∞) * m ((x / k) ^ n) ≤ ENNReal.ofReal (C * (x ^ n / n)) := by
    intro k hk x hx0 hx1 hxk n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cycleCount_zero]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hxk1 : x / k ≤ 1 := by
      rw [div_le_one hk0]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hy0 : 0 < (x / k) ^ n := pow_pos (div_pos hx0 hk0) n
    have hy1 : (x / k) ^ n ≤ x₀ :=
      (pow_le_of_le_one (div_nonneg hx0.le hk0.le) hxk1 hn.ne').trans
        (by rw [div_le_iff₀ hk0]; linarith)
    have hM : (n : ℝ) * cycleCount k n ≤ (k : ℝ) ^ n := by
      exact_mod_cast mul_cycleCount_le k n
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    calc (cycleCount k n : ℝ≥0∞) * m ((x / k) ^ n)
        ≤ (cycleCount k n : ℝ≥0∞) * ENNReal.ofReal (C * (x / k) ^ n) := by
          gcongr; exact hmlin _ hy0 hy1
      _ = ENNReal.ofReal (cycleCount k n * (C * (x / k) ^ n)) := by
          rw [ENNReal.ofReal_mul (p := (cycleCount k n : ℝ)) (q := C * (x / k) ^ n)
            (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (C * (x ^ n / n)) := by
          apply ENNReal.ofReal_le_ofReal
          calc (cycleCount k n : ℝ) * (C * (x / k) ^ n)
              = C * ((n * cycleCount k n) * (x ^ n / (k ^ n * n))) := by
                rw [div_pow]; field_simp
            _ ≤ C * ((k : ℝ) ^ n * (x ^ n / (k ^ n * n))) := by gcongr
            _ = C * (x ^ n / n) := by field_simp
  have hbigk : ∀ x : ℝ, ∃ k : ℕ, 2 ≤ k ∧ x ≤ k * x₀ := by
    intro x
    obtain ⟨k, hk⟩ := exists_nat_ge (max 2 (x / x₀))
    refine ⟨k, by exact_mod_cast (le_max_left _ _).trans hk, ?_⟩
    have := (le_max_right _ _).trans hk
    rwa [div_le_iff₀ hx₀0] at this
  have hfin : ∀ x, 0 < x → x < 1 → m x ≠ ⊤ := by
    intro x hx0 hx1
    obtain ⟨k₀, hk₀2, hxk₀⟩ := hbigk x
    obtain ⟨k, he, hk2, hkk₀⟩ := ((heq x hx0 hx1).and_eventually
      ((eventually_ge_atTop 2).and (eventually_ge_atTop k₀))).exists
    have hxk : x ≤ k * x₀ := hxk₀.trans (by gcongr)
    rw [he]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (hterm k hk2 x hx0 hx1 hxk))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((hasSum_pow_div_nat hx0.le hx1).summable.mul_left C)]
    exact ENNReal.ofReal_ne_top
  -- the identity of `k` edges of equal weight, in `ℝ`
  have hhas : ∀ k : ℕ, 2 ≤ k → ∀ x, 0 < x → x < 1 →
      m x = ∑' n, (cycleCount k n : ℝ≥0∞) * m ((x / k) ^ n) →
      HasSum (fun n => (cycleCount k n : ℝ) • f ((x / k) ^ n)) (f x) := by
    intro k hk x hx0 hx1 he
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hterm_ne : ∀ n, (cycleCount k n : ℝ≥0∞) * m ((x / k) ^ n) ≠ ⊤ := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [cycleCount_zero]
      refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hfin _ (pow_pos (div_pos hx0 hk0) n) ?_)
      have hxk : x / k < 1 := by
        rw [div_lt_one hk0]
        have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      exact pow_lt_one₀ (div_nonneg hx0.le hk0.le) hxk hn.ne'
    have hs : ∑' n, (cycleCount k n : ℝ≥0∞) * m ((x / k) ^ n) ≠ ⊤ := he ▸ hfin x hx0 hx1
    have h1 := (ENNReal.summable_toReal hs).hasSum
    rw [← ENNReal.tsum_toReal_eq hterm_ne, ← he] at h1
    convert h1 using 1
    funext n
    simp [f, ENNReal.toReal_mul, smul_eq_mul]
  -- the derivative at `0`
  have hderiv := tendsto_div_of_superadditive f hx₀0 hf_nonneg hfsup hfmono
  set c := sInf ((fun y => f y / y) '' Set.Ioc 0 x₀) with hc
  have hc0 : 0 ≤ c := by
    refine le_csInf (Set.Nonempty.image _ ⟨x₀, hx₀0, le_rfl⟩) ?_
    rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
    exact div_nonneg (hf_nonneg y hy0 hy1) hy0.le
  have hderiv' : Tendsto (fun y => y⁻¹ • f y) (𝓝[>] 0) (𝓝 c) := by
    refine hderiv.congr fun y => ?_
    rw [smul_eq_mul, inv_mul_eq_div]
  refine ⟨c, hc0, fun x hx0 hx1 => ?_⟩
  have hlog := eq_neg_log_smul f hx₀0
    (fun y hy0 hy1 => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg y hy0 hy1)]; exact hlin y hy0 hy1)
    hderiv' hx0 hx1
    ((heq x hx0 hx1).mp ((eventually_ge_atTop 2).mono fun k hk he => hhas k hk x hx0 hx1 he))
  rw [← ENNReal.ofReal_toReal (hfin x hx0 hx1)]
  change ENNReal.ofReal (f x) = _
  rw [hlog, smul_eq_mul]
  ring_nf

/-- **The determinant is forced**, the forcing direction of Paper II (Algebra) at main 02a3ca34,
Proposition 7.16 (ALG-111). Let `m : (0, 1) → [0, ∞]` keep the measurement when `k` parallel
edges of weights `w₁, …, w_k` in `(0, 1)` with a sum less than `1` are merged, for every
`k ≥ 2`: `m(w₁ + ⋯ + w_k)` is the sum of `m` over the primitive words up to rotation, at their
weights. Then `m = ∞` on `(0, 1)`, or `m(x) = -c log(1 - x)` there for some `c ≥ 0`. -/
theorem determinant_forced (m : ℝ → ℝ≥0∞)
    (h : ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
      m (∑ i, w i) = ∑' c : PrimitiveCycle (Fin k), m (weight w c.1)) :
    (∀ x, 0 < x → x < 1 → m x = ⊤) ∨
      ∃ c : ℝ, 0 ≤ c ∧ ∀ x, 0 < x → x < 1 → m x = ENNReal.ofReal (-c * Real.log (1 - x)) :=
  forced_of_superadditive m
    (fun _ _ ha hb hab => superadditive_of_merging m (h 2 le_rfl) ha hb hab)
    (fun _ hx0 hx1 => ((eventually_ge_atTop 2).mono fun k hk =>
      equal_weights_of_merging m hk (h k hk) hx0 hx1).frequently)

end Words
end Contraction
