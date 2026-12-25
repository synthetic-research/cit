import Mathlib.Analysis.SpecificLimits.Normed
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Category
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Components

/-!
# Where the exponential is injective

Paper III (Logic) at main 0e8f3800, Theorem 8.3 (4) (LOG-127): the exponential from `Prog` to
`Cfg` is injective on the morphisms with finite weights and on the morphisms with one output, and
it is not faithful.

* **Finite weights** (`CalculusCfg.exponential_injective_of_ne_top`). The proof follows Paper III's.
  Write `f = λ [ ] + f₊`; then `e^f = e^λ · e^{f₊}`, and `e^f([ ]) = e^λ` determines `λ`
  (`CfgSeries.expScalar_injective`). Then `e^{f₊}(E) = f₊(E) + r(E)`, where `r(E)` collects the
  powers `f₊^k` with `k ≥ 2`; these see only the configurations with fewer components than `E`
  (`CfgSeries.pow_apply_eq_of_eqOn`), and `r(E)` is finite, as `E` has finitely many
  factorisations (`Configuration.finite_factorisations`). Paper III counts expressions; the
  induction here counts components (`Configuration.rank`), which add up under the product as
  expressions do, and are `0` only on `[ ]`.
* **One output** (`CalculusCfg.exponential_injective_of_oneOutput`): if every configuration of `f`
  has exactly one literal on the target, those of `f^k` have `k`, so `e^f` and `f` agree on the
  configurations with one literal on the target (`CfgSeries.exp_apply_of_literalsOn_eq_one`). Paper
  III reads this off `w_S ∘ e^f` by (E3); the count gives it directly.
* **The witness** (`CalculusCfg.exponential_witness`): for the points `f := ∞ [a⁺]` and
  `f' := f + [a⁺, a⁺]` of `{a}`, with `a⁺ := a⁺(nil)` as in Paper III, `e^f = e^{f'}` and
  `f ≠ f'`.

One output is counted as in Paper III's Lemma 5.38 (LOG-057, `Cappings.lean`): a configuration `E`
has exactly one literal on `A` when `(literalsOn A E.out).length = 1`; the count adds up under
the product (`length_literalsOn_out_mul`).

Package declarations used: `Configuration.components`, `Configuration.components_mul`,
`Configuration.prod_components`, `Configuration.mk_mul_mk_of_apart`, `Configuration.mk_eq_mk`,
`Configuration.mk_out`, `literalsOn`, `IsLiteralOn`, `isLiteralOn_rename`,
`CalculusCfg.exponential`, `CfgSeries.exp`.
-/

namespace Contraction

open TranscendentalSyntax AtOne

universe u

/-! ## Components and literals as counts -/

section Counts

variable {S : Type u}

/-- **The rank** of a configuration: the number of its components. It adds up under the product,
and is `0` only on `[ ]`. -/
noncomputable def Configuration.rank (E : Configuration S) : ℕ :=
  Multiset.card (Configuration.components E)

theorem Configuration.rank_mul (E E' : Configuration S) : (E * E').rank = E.rank + E'.rank := by
  rw [Configuration.rank, Configuration.rank, Configuration.rank, Configuration.components_mul,
    Multiset.card_add]

theorem Configuration.rank_one : (1 : Configuration S).rank = 0 := by
  rw [Configuration.rank, Configuration.components_one, Multiset.card_zero]

theorem Configuration.eq_one_of_rank_eq_zero {E : Configuration S} (h : E.rank = 0) : E = 1 := by
  rw [← Configuration.prod_components E, Multiset.card_eq_zero.1 h, Multiset.prod_zero]

theorem Configuration.one_le_rank {E : Configuration S} (h : E ≠ 1) : 1 ≤ E.rank :=
  Nat.one_le_iff_ne_zero.2 (mt Configuration.eq_one_of_rank_eq_zero h)

/-- **Finitely many factorisations**: by unique factorisation, a factorisation `E = K · K'` is a
choice of a part of the components of `E`. -/
theorem Configuration.finite_factorisations (E : Configuration S) :
    {p : Configuration S × Configuration S | p.1 * p.2 = E}.Finite := by
  have hinj : Set.InjOn (fun p : Configuration S × Configuration S => p.1.components)
      {p | p.1 * p.2 = E} := by
    rintro ⟨K, K'⟩ hK ⟨L, L'⟩ hL h
    simp only [Set.mem_ofPred_eq] at h hK hL
    have h1 : K = L := by
      rw [← Configuration.prod_components K, ← Configuration.prod_components L, h]
    subst h1
    have h2 : K'.components = L'.components := by
      have := congrArg Configuration.components (hK.trans hL.symm)
      rw [Configuration.components_mul, Configuration.components_mul] at this
      exact add_left_cancel this
    rw [← Configuration.prod_components K', ← Configuration.prod_components L', h2]
  classical
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Multiset.powerset E.components).toFinset.finite_toSet.subset ?_
  rintro _ ⟨⟨K, K'⟩, hK, rfl⟩
  simp only [Set.mem_ofPred_eq] at hK
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
  rw [← hK, Configuration.components_mul]
  exact Multiset.le_add_right _ _

open Classical in
/-- The literals on `A` of a list are its items that are literals on `A`. -/
theorem AtOne.length_literalsOn (A : Set S) (L : List (Item S)) :
    (AtOne.literalsOn A L).length = L.countP fun x => decide (IsLiteralOn A x) := by
  rw [AtOne.literalsOn, List.length_filterMap_eq_countP]
  congr 1
  funext x
  cases x with
  | term t => exact (decide_eq_false (p := IsLiteralOn A (Item.term t)) not_false).symm
  | literal a => by_cases h : a.symbol ∈ A <;> simp [h, IsLiteralOn]

open Classical in
/-- **The literals on `A` of a configuration**, as in Paper III's Lemma 5.38
(`literalsOn A E.out`), are those of any of its lists. -/
theorem AtOne.length_literalsOn_out_mk (A : Set S) (L : List (Item S)) :
    (AtOne.literalsOn A (Configuration.mk L).out).length =
      L.countP fun x => decide (IsLiteralOn A x) := by
  obtain ⟨σ, hσ⟩ := Configuration.mk_eq_mk.1 (Configuration.mk_out (Configuration.mk L))
  rw [AtOne.length_literalsOn, ← hσ.countP_eq, List.countP_map]
  congr 1
  funext x
  simp only [Function.comp_apply, isLiteralOn_rename]

/-- The literals on `A` of a product are those of its factors. -/
theorem AtOne.length_literalsOn_out_mul (A : Set S) (E E' : Configuration S) :
    (AtOne.literalsOn A (E * E').out).length =
      (AtOne.literalsOn A E.out).length + (AtOne.literalsOn A E'.out).length := by
  classical
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  obtain ⟨L', rfl⟩ := Configuration.mk_surjective E'
  rw [Configuration.mk_mul_mk, AtOne.length_literalsOn_out_mk, AtOne.length_literalsOn_out_mk,
    AtOne.length_literalsOn_out_mk, Configuration.mulRep, List.countP_append, List.countP_map]
  congr 2
  funext x
  simp only [Function.comp_apply, isLiteralOn_rename]

theorem AtOne.length_literalsOn_out_one (A : Set S) :
    (AtOne.literalsOn A (1 : Configuration S).out).length = 0 := by
  rw [Configuration.one_def, AtOne.length_literalsOn_out_mk, List.countP_nil]

end Counts

/-! ## Series -/

namespace AtOne.CfgSeries

open scoped ENNReal

variable {S : Type u}

/-! ### Supports by rank and by count -/

theorem SupportedOn.mul_rank {σ τ : CfgSeries S} {a b : ℕ}
    (hσ : σ.SupportedOn fun E => a ≤ E.rank) (hτ : τ.SupportedOn fun E => b ≤ E.rank) :
    (σ * τ).SupportedOn fun E => a + b ≤ E.rank := fun E hE => by
  obtain ⟨K, K', rfl, hK, hK'⟩ := exists_of_mul_ne_zero hE
  rw [Configuration.rank_mul]
  exact Nat.add_le_add (hσ K hK) (hτ K' hK')

theorem SupportedOn.pow_rank {σ : CfgSeries S} {a : ℕ} (hσ : σ.SupportedOn fun E => a ≤ E.rank) :
    ∀ n : ℕ, (σ ^ n).SupportedOn fun E => n * a ≤ E.rank
  | 0 => fun E _ => by rw [zero_mul]; exact Nat.zero_le _
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (SupportedOn.pow_rank hσ n).mul_rank hσ

theorem supportedOn_one_le_rank {σ : CfgSeries S} (h1 : σ 1 = 0) :
    σ.SupportedOn fun E => 1 ≤ E.rank :=
  fun E hE => Configuration.one_le_rank fun h => hE (by rw [h]; exact h1)

theorem SupportedOn.mul_literalsOn {A : Set S} {σ τ : CfgSeries S} {a b : ℕ}
    (hσ : σ.SupportedOn fun E => (literalsOn A E.out).length = a)
    (hτ : τ.SupportedOn fun E => (literalsOn A E.out).length = b) :
    (σ * τ).SupportedOn fun E => (literalsOn A E.out).length = a + b := fun E hE => by
  obtain ⟨K, K', rfl, hK, hK'⟩ := exists_of_mul_ne_zero hE
  rw [length_literalsOn_out_mul, hσ K hK, hτ K' hK']

theorem SupportedOn.pow_literalsOn {A : Set S} {σ : CfgSeries S}
    (hσ : σ.SupportedOn fun E => (literalsOn A E.out).length = 1) :
    ∀ n : ℕ, (σ ^ n).SupportedOn fun E => (literalsOn A E.out).length = n
  | 0 => by
    rw [pow_zero]
    exact supportedOn_one (length_literalsOn_out_one A)
  | n + 1 => by
    rw [pow_succ]
    exact (SupportedOn.pow_literalsOn hσ n).mul_literalsOn hσ

/-! ### Finite weights -/

theorem mul_apply_ne_top {σ τ : CfgSeries S} (hσ : ∀ K, σ K ≠ ∞) (hτ : ∀ K, τ K ≠ ∞)
    (E : Configuration S) : (σ * τ) E ≠ ∞ := by
  have : Finite {p : Configuration S × Configuration S // p.1 * p.2 = E} :=
    (Configuration.finite_factorisations E).to_subtype
  have := Fintype.ofFinite {p : Configuration S × Configuration S // p.1 * p.2 = E}
  rw [mul_apply, tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun p _ => ENNReal.mul_ne_top (hσ _) (hτ _)

theorem one_apply_ne_top (E : Configuration S) : (1 : CfgSeries S) E ≠ ∞ := by
  by_cases h : E = 1
  · rw [h, one_apply_one]
    exact ENNReal.one_ne_top
  · rw [one_apply_of_ne h]
    exact ENNReal.zero_ne_top

theorem pow_apply_ne_top {σ : CfgSeries S} (hσ : ∀ K, σ K ≠ ∞) :
    ∀ (n : ℕ) (E : Configuration S), (σ ^ n) E ≠ ∞
  | 0, E => by
    rw [pow_zero]
    exact one_apply_ne_top E
  | n + 1, E => by
    rw [pow_succ]
    exact mul_apply_ne_top (pow_apply_ne_top hσ n) hσ E

theorem tsum_ne_top_of_eventually_zero {f : ℕ → ℝ≥0∞} (N : ℕ) (hf : ∀ n, N ≤ n → f n = 0)
    (hfin : ∀ n, f n ≠ ∞) : ∑' n, f n ≠ ∞ := by
  rw [_root_.tsum_eq_sum (s := Finset.range N) fun n hn => hf n (by simpa using hn)]
  exact ENNReal.sum_ne_top.2 fun n _ => hfin n

theorem inv_factorial_ne_top (n : ℕ) : ((n.factorial : ℝ≥0∞))⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))

/-! ### Powers see smaller ranks -/

/-- The part of a series on the configurations of rank below `r`. -/
noncomputable def belowRank (r : ℕ) (σ : CfgSeries S) : CfgSeries S :=
  fun E => if E.rank < r then σ E else 0

/-- The part of a series on the configurations of rank at least `r`. -/
noncomputable def fromRank (r : ℕ) (σ : CfgSeries S) : CfgSeries S :=
  fun E => if E.rank < r then 0 else σ E

theorem eq_belowRank_add_fromRank (r : ℕ) (σ : CfgSeries S) :
    σ = belowRank r σ + fromRank r σ := by
  ext K
  rw [add_apply]
  unfold belowRank fromRank
  split_ifs <;> simp

/-- For `n ≥ 2`, the weight of `σ^n` at `E ≠ [ ]`, for `σ` without weight at `[ ]`, sees only the
configurations of smaller rank: each factor has rank at least `1`. -/
theorem pow_apply_eq_belowRank {σ : CfgSeries S} (h1 : σ 1 = 0) {E : Configuration S}
    (hE : E ≠ 1) {n : ℕ} (hn : 2 ≤ n) : (σ ^ n) E = (belowRank E.rank σ ^ n) E := by
  set r := E.rank with hr_def
  have hr : 1 ≤ r := Configuration.one_le_rank hE
  have h' : (belowRank r σ).SupportedOn fun K => 1 ≤ K.rank := fun K hK => by
    unfold belowRank at hK
    split_ifs at hK with h
    · exact supportedOn_one_le_rank h1 K hK
    · exact absurd rfl hK
  have h'' : (fromRank r σ).SupportedOn fun K => r ≤ K.rank := fun K hK => by
    unfold fromRank at hK
    split_ifs at hK with h
    · exact absurd rfl hK
    · exact not_lt.1 h
  have hc : ∀ c : ℕ, (c : CfgSeries S).SupportedOn fun K => 0 ≤ K.rank :=
    fun _ K _ => Nat.zero_le _
  conv_lhs => rw [eq_belowRank_add_fromRank r σ]
  rw [add_pow, sum_apply, Finset.sum_eq_single n]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
  · intro m hm hmn
    have hm' : m < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) hmn
    have hsupp := ((h'.pow_rank m).mul_rank (h''.pow_rank (n - m))).mul_rank (hc (n.choose m))
    have key : r < m * 1 + (n - m) * r + 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have : 2 * r ≤ (n - 0) * r := Nat.mul_le_mul_right r (by omega)
        omega
      · have : 1 * r ≤ (n - m) * r := Nat.mul_le_mul_right r (by omega)
        omega
    by_contra hne
    exact absurd (hsupp E hne) (not_le.2 key)
  · intro hn'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) hn'

/-- **Powers see smaller ranks**: two series without weight at `[ ]` that agree below the rank of
`E ≠ [ ]` have the same powers `n ≥ 2` at `E`. -/
theorem pow_apply_eq_of_eqOn {σ τ : CfgSeries S} (hσ1 : σ 1 = 0) (hτ1 : τ 1 = 0)
    {E : Configuration S} (hE : E ≠ 1) (h : ∀ K, K.rank < E.rank → σ K = τ K) {n : ℕ}
    (hn : 2 ≤ n) : (σ ^ n) E = (τ ^ n) E := by
  have hb : belowRank E.rank σ = belowRank E.rank τ := by
    ext K
    unfold belowRank
    split_ifs with hK
    · exact h K hK
    · rfl
  rw [pow_apply_eq_belowRank hσ1 hE hn, pow_apply_eq_belowRank hτ1 hE hn, hb]

theorem exp_apply_of_ne_one (σ : CfgSeries S) {E : Configuration S} (hE : E ≠ 1) :
    exp σ E = σ E + ∑' n : ℕ, ((n + 1 + 1).factorial : ℝ≥0∞)⁻¹ * (σ ^ (n + 1 + 1)) E := by
  rw [exp_apply, tsum_eq_zero_add' CompleteLattice.summable,
    tsum_eq_zero_add' CompleteLattice.summable,
    pow_zero, one_apply_of_ne hE, mul_zero, zero_add, zero_add, pow_one, Nat.factorial_one,
    Nat.cast_one, inv_one, one_mul]

theorem tsum_pow_ne_top {σ : CfgSeries S} (hσ : ∀ K, σ K ≠ ∞) (h1 : σ 1 = 0)
    (E : Configuration S) :
    ∑' n : ℕ, ((n + 1 + 1).factorial : ℝ≥0∞)⁻¹ * (σ ^ (n + 1 + 1)) E ≠ ∞ := by
  refine tsum_ne_top_of_eventually_zero E.rank (fun n hn => ?_) fun n =>
    ENNReal.mul_ne_top (inv_factorial_ne_top _) (pow_apply_ne_top hσ _ E)
  have hz : (σ ^ (n + 1 + 1)) E = 0 := by
    by_contra hne
    have := (supportedOn_one_le_rank h1).pow_rank (n + 1 + 1) E hne
    omega
  rw [hz, mul_zero]

/-- **Injectivity without weight at `[ ]`**: two series without weight at `[ ]` with the same
exponential are equal when one of them has finite weights; by induction on the rank. -/
theorem eq_of_exp_eq_of_apply_one {σ τ : CfgSeries S} (hτ : ∀ E, τ E ≠ ∞) (hσ1 : σ 1 = 0)
    (hτ1 : τ 1 = 0) (h : exp σ = exp τ) : σ = τ := by
  have key : ∀ r (E : Configuration S), E.rank = r → σ E = τ E := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro E hr
      by_cases hE : E = 1
      · rw [hE, hσ1, hτ1]
      have hagree : ∀ K, K.rank < E.rank → σ K = τ K := fun K hK => ih K.rank (hr ▸ hK) K rfl
      have hrest : ∑' n : ℕ, ((n + 1 + 1).factorial : ℝ≥0∞)⁻¹ * (σ ^ (n + 1 + 1)) E =
          ∑' n : ℕ, ((n + 1 + 1).factorial : ℝ≥0∞)⁻¹ * (τ ^ (n + 1 + 1)) E :=
        tsum_congr fun n => by rw [pow_apply_eq_of_eqOn hσ1 hτ1 hE hagree (by omega)]
      have hE' := congrFun h E
      rw [exp_apply_of_ne_one σ hE, exp_apply_of_ne_one τ hE, hrest] at hE'
      exact (ENNReal.add_left_inj (tsum_pow_ne_top hτ hτ1 E)).1 hE'
  ext E
  exact key _ E rfl

/-! ### The weight at `[ ]` -/

/-- The exponential of a number: `∑ c^n / n!`. -/
noncomputable def expScalar (c : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, ((n.factorial : ℝ≥0∞))⁻¹ * c ^ n

theorem expScalar_ne_top {c : ℝ≥0∞} (hc : c ≠ ∞) : expScalar c ≠ ∞ := by
  lift c to NNReal using hc
  have h : ∀ n : ℕ, ((n.factorial : ℝ≥0∞))⁻¹ * (c : ℝ≥0∞) ^ n =
      (((n.factorial : NNReal))⁻¹ * c ^ n : NNReal) := fun n => by
    rw [ENNReal.coe_mul, ENNReal.coe_pow,
      ENNReal.coe_inv (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)), ENNReal.coe_natCast]
  rw [expScalar, tsum_congr h]
  refine ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 ?_)
  refine (Real.summable_pow_div_factorial (c : ℝ)).congr fun n => ?_
  push_cast
  rw [div_eq_inv_mul]

theorem one_le_expScalar (c : ℝ≥0∞) : 1 ≤ expScalar c := by
  refine le_trans (le_of_eq ?_) (le_tsum _ 0)
  simp

theorem le_expScalar (c : ℝ≥0∞) : c ≤ expScalar c := by
  refine le_trans (le_of_eq ?_) (le_tsum _ 1)
  simp

theorem expScalar_lt {c d : ℝ≥0∞} (hc : c ≠ ∞) (hcd : c < d) : expScalar c < expScalar d := by
  refine ENNReal.tsum_lt_tsum (i := 1) (expScalar_ne_top hc)
    (fun n => by gcongr) ?_
  simpa using hcd

theorem expScalar_injective {c d : ℝ≥0∞} (hc : c ≠ ∞) (hd : d ≠ ∞)
    (h : expScalar c = expScalar d) : c = d := by
  rcases lt_trichotomy c d with hcd | hcd | hcd
  · exact absurd h (expScalar_lt hc hcd).ne
  · exact hcd
  · exact absurd h.symm (expScalar_lt hd hcd).ne

theorem single_one_mul (c : ℝ≥0∞) (τ : CfgSeries S) : single 1 c * τ = c • τ := by
  rw [single_eq_smul, single_one_one, smul_mul', one_mul]

theorem exp_single_one (c : ℝ≥0∞) :
    exp (single (1 : Configuration S) c) = single 1 (expScalar c) := by
  ext E
  rw [exp_apply]
  by_cases hE : E = 1
  · subst hE
    rw [single_apply_self, expScalar]
    exact tsum_congr fun n => by rw [single_pow, one_pow, single_apply_self]
  · rw [single_apply_of_ne hE]
    exact tsum_eq_zero_iff.2 fun n => by
      rw [single_pow, one_pow, single_apply_of_ne hE, mul_zero]

open Classical in
/-- The part of a series away from `[ ]`. -/
noncomputable def awayFromOne (σ : CfgSeries S) : CfgSeries S :=
  fun E => if E = 1 then 0 else σ E

theorem awayFromOne_apply_one (σ : CfgSeries S) : awayFromOne σ 1 = 0 := by
  unfold awayFromOne
  simp

theorem eq_single_add_awayFromOne (σ : CfgSeries S) : σ = single 1 (σ 1) + awayFromOne σ := by
  ext E
  rw [add_apply]
  unfold awayFromOne
  by_cases hE : E = 1
  · subst hE
    simp
  · simp [single_apply_of_ne hE, hE]

theorem exp_eq_smul (σ : CfgSeries S) : exp σ = expScalar (σ 1) • exp (awayFromOne σ) := by
  conv_lhs => rw [eq_single_add_awayFromOne σ]
  rw [exp_add, exp_single_one, single_one_mul]

theorem exp_awayFromOne_apply_one (σ : CfgSeries S) : exp (awayFromOne σ) 1 = 1 := by
  rw [exp_apply, tsum_eq_single 0 fun n hn => ?_]
  · simp
  · have hz : (awayFromOne σ ^ n) 1 = 0 := by
      by_contra hne
      have : n * 1 ≤ (1 : Configuration S).rank :=
        (supportedOn_one_le_rank (awayFromOne_apply_one σ)).pow_rank n 1 hne
      rw [Configuration.rank_one] at this
      omega
    rw [hz, mul_zero]

/-- **The exponential is injective on finite weights** (Paper III at main 0e8f3800,
Theorem 8.3 (4), LOG-127), for series at 1 under the product: two series with the same
exponential are equal when one of them has finite weights. -/
theorem exp_injective_of_ne_top {σ τ : CfgSeries S} (hτ : ∀ E, τ E ≠ ∞)
    (h : exp σ = exp τ) : σ = τ := by
  have h1 : σ 1 = τ 1 := by
    have := congrFun h 1
    rw [exp_eq_smul, exp_eq_smul τ, smul_apply, smul_apply, exp_awayFromOne_apply_one,
      exp_awayFromOne_apply_one, mul_one, mul_one] at this
    have hσ1 : σ 1 ≠ ∞ := ne_top_of_le_ne_top (expScalar_ne_top (hτ 1))
      ((le_expScalar _).trans this.le)
    exact expScalar_injective hσ1 (hτ 1) this
  have hfin : ∀ ρ : CfgSeries S, (∀ E, ρ E ≠ ∞) → ∀ E, awayFromOne ρ E ≠ ∞ := fun ρ hρ E => by
    unfold awayFromOne
    split_ifs
    · exact ENNReal.zero_ne_top
    · exact hρ E
  have h2 : exp (awayFromOne σ) = exp (awayFromOne τ) := by
    ext E
    have := congrFun h E
    rw [exp_eq_smul, exp_eq_smul τ, smul_apply, smul_apply, h1] at this
    have hne0 : expScalar (τ 1) ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_expScalar _)).ne'
    exact (ENNReal.mul_right_inj hne0 (expScalar_ne_top (hτ 1))).1 this
  have h3 := eq_of_exp_eq_of_apply_one (hfin τ hτ) (awayFromOne_apply_one σ)
    (awayFromOne_apply_one τ) h2
  rw [eq_single_add_awayFromOne σ, eq_single_add_awayFromOne τ, h1, h3]

/-! ### One literal on a set -/

/-- On the configurations with one literal on `A`, the exponential of a series whose
configurations all have one literal on `A` is the series: those of `σ^n` have `n`. -/
theorem exp_apply_of_literalsOn_eq_one {A : Set S} {σ : CfgSeries S}
    (hσ : σ.SupportedOn fun E => (literalsOn A E.out).length = 1) {E : Configuration S}
    (hE : (literalsOn A E.out).length = 1) : exp σ E = σ E := by
  rw [exp_apply, tsum_eq_single 1 fun n hn => ?_]
  · simp
  · have hz : (σ ^ n) E = 0 := by
      by_contra hne
      exact hn ((SupportedOn.pow_literalsOn hσ n E hne).symm.trans hE)
    rw [hz, mul_zero]

/-- **The exponential is injective on one literal** (Paper III at main 0e8f3800, Theorem 8.3 (4),
LOG-127): on the series whose configurations all have exactly one literal on `A`. -/
theorem exp_injective_of_literalsOn {A : Set S} {σ τ : CfgSeries S}
    (hσ : σ.SupportedOn fun E => (literalsOn A E.out).length = 1)
    (hτ : τ.SupportedOn fun E => (literalsOn A E.out).length = 1) (h : exp σ = exp τ) :
    σ = τ := by
  ext E
  by_cases hE : (literalsOn A E.out).length = 1
  · rw [← exp_apply_of_literalsOn_eq_one hσ hE, ← exp_apply_of_literalsOn_eq_one hτ hE, h]
  · have hσE : σ E = 0 := by
      by_contra hne
      exact hE (hσ E hne)
    have hτE : τ E = 0 := by
      by_contra hne
      exact hE (hτ E hne)
    rw [hσE, hτE]

/-! ### The witness -/

/-- `e^σ` without its weight at `[ ]`, for `σ` of one configuration `K` with the weight `1`. -/
theorem exp_single_eq_one_add (K : Configuration S) :
    exp (single K 1) = 1 + ∑' j : ℕ, ((j + 1).factorial : ℝ≥0∞)⁻¹ • single (K ^ (j + 1)) 1 := by
  ext E
  rw [exp_single, tsum_apply, add_apply, tsum_apply,
    tsum_eq_zero_add' CompleteLattice.summable, pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, single_one_one]

theorem supportedOn_exp_single (L : Configuration S) (w : ℝ≥0∞) :
    (exp (single L w)).SupportedOn fun E => ∃ m, E = L ^ m := by
  rw [exp]
  exact SupportedOn.tsum fun n => by
    rw [single_pow]
    exact (supportedOn_single ⟨n, rfl⟩ _).smul _

theorem exp_single_top_apply_pow (L : Configuration S) {m : ℕ} (hm : 1 ≤ m) :
    exp (single L ∞) (L ^ m) = ∞ := by
  rw [exp_apply]
  refine eq_top_iff.2 (le_trans (le_of_eq ?_) (le_tsum _ m))
  rw [single_pow, single_apply_self, ENNReal.top_pow (by omega),
    ENNReal.mul_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))]

/-- **The weight `∞` absorbs**: `e^{∞ L} · e^{L · L} = e^{∞ L}`, as `e^{∞ L}` has the weight `∞`
at every `L^m` with `m ≥ 1`. -/
theorem exp_single_top_mul_exp_single (L : Configuration S) :
    exp (single L ∞) * exp (single (L * L) 1) = exp (single L ∞) := by
  rw [exp_single_eq_one_add, mul_add, mul_one]
  have hsupp : (exp (single L ∞) * ∑' j : ℕ, ((j + 1).factorial : ℝ≥0∞)⁻¹ •
      single ((L * L) ^ (j + 1)) 1).SupportedOn fun E => ∃ m, 1 ≤ m ∧ E = L ^ m := by
    have hB : (∑' j : ℕ, ((j + 1).factorial : ℝ≥0∞)⁻¹ • single ((L * L) ^ (j + 1)) 1).SupportedOn
        fun E => ∃ m, 1 ≤ m ∧ E = L ^ m :=
      SupportedOn.tsum fun j => (supportedOn_single ⟨2 * (j + 1), by omega, by
        rw [← sq, ← pow_mul]⟩ _).smul _
    intro E hE
    obtain ⟨K, K', rfl, hK, hK'⟩ := exists_of_mul_ne_zero hE
    obtain ⟨a, rfl⟩ := supportedOn_exp_single L ∞ K hK
    obtain ⟨b, hb, rfl⟩ := hB K' hK'
    exact ⟨a + b, by omega, (pow_add L a b).symm⟩
  ext E
  rw [add_apply]
  by_cases hE : ∃ m, 1 ≤ m ∧ E = L ^ m
  · obtain ⟨m, hm, rfl⟩ := hE
    rw [exp_single_top_apply_pow L hm, top_add]
  · have hz : (exp (single L ∞) * ∑' j : ℕ, ((j + 1).factorial : ℝ≥0∞)⁻¹ •
        single ((L * L) ^ (j + 1)) 1) E = 0 := by
      by_contra hne
      exact hE (hsupp E hne)
    rw [hz, add_zero]

end AtOne.CfgSeries

/-! ## Morphisms -/

namespace AtOne.CalculusCfg

open CategoryTheory Contraction.Logic CalculusProg
open scoped ENNReal

variable {Γ : Type u} {R S : CalculusProg Γ}

/-- **The exponential is injective on finite weights** (Paper III at main 0e8f3800,
Theorem 8.3 (4), LOG-127): two morphisms of `Prog` with the same exponential are equal when one
of them has finite weights. -/
theorem exponential_injective_of_ne_top {f f' : R ⟶ S} (hf' : ∀ E, f'.series.1 E ≠ ∞)
    (h : exponential f = exponential f') : f = f' := by
  have hs : CfgSeries.exp (CfgSeries.ofSeries f.series.1) =
      CfgSeries.exp (CfgSeries.ofSeries f'.series.1) := by
    rw [← exponential_series_val, ← exponential_series_val, h]
  exact Prog.hom_ext (Subtype.ext (CfgSeries.exp_injective_of_ne_top hf' hs))

/-- A morphism of `Prog` **has one output** when each of its configurations has exactly one
literal on its target. -/
def OneOutput (f : R ⟶ S) : Prop :=
  ∀ E, f.series.1 E ≠ 0 → (literalsOn (Sum.inl '' Set.range Sum.inr) E.out).length = 1

/-- **The exponential is injective on the morphisms with one output** (Paper III at main
0e8f3800, Theorem 8.3 (4), LOG-127). -/
theorem exponential_injective_of_oneOutput {f f' : R ⟶ S} (hf : OneOutput f)
    (hf' : OneOutput f') (h : exponential f = exponential f') : f = f' := by
  have hs : CfgSeries.exp (CfgSeries.ofSeries f.series.1) =
      CfgSeries.exp (CfgSeries.ofSeries f'.series.1) := by
    rw [← exponential_series_val, ← exponential_series_val, h]
  exact Prog.hom_ext (Subtype.ext (CfgSeries.exp_injective_of_literalsOn hf hf' hs))

/-! ### The witness -/

/-- The interface `{a}`: one port, with the sign `+`. -/
def positivePort (Γ : Type u) : CalculusProg Γ :=
  ⟨PUnit, fun _ => .pos⟩

/-- The literal `a⁺ := a⁺(nil)` on the port of `{a}`, for a symbol `nil` of the terms, as in
Paper III, Section 2. -/
def plusLiteral (nil : Γ) :
    Item (((Prog.unit : CalculusProg Γ).ports ⊕ (positivePort Γ).ports) ⊕ Γ) :=
  .literal ⟨.pos, Sum.inl (Sum.inr PUnit.unit), .symbol (Sum.inr nil)⟩

/-- The configurations whose items are all `a⁺`. -/
def PlusOnly (nil : Γ)
    (E : Configuration (((Prog.unit : CalculusProg Γ).ports ⊕ (positivePort Γ).ports) ⊕ Γ)) :
    Prop :=
  ∃ L, E = Configuration.mk L ∧ ∀ x ∈ L, x = plusLiteral nil

/-- A point of `{a}` made of copies of `a⁺`. -/
noncomputable def plusPoint (nil : Γ)
    (σ : Series (((Prog.unit : CalculusProg Γ).ports ⊕ (positivePort Γ).ports) ⊕ Γ))
    (hσ : ∀ E, σ E ≠ 0 → PlusOnly nil E) : (Prog.unit : CalculusProg Γ) ⟶ positivePort Γ where
  series := ⟨σ, mem_sortedSubmonoid.2 fun E hE => by
    obtain ⟨L, rfl, hL⟩ := hσ E hE
    rw [Configuration.sorted_mk]
    intro x hx
    rw [hL x hx]
    exact ⟨⟨_, rfl⟩, ⟨nil, rfl⟩⟩⟩
  liesOn x s h := by
    obtain ⟨E, hE, hp⟩ := h
    obtain ⟨L, rfl, hL⟩ := hσ E hE
    rw [Configuration.heads_mk] at hp
    obtain ⟨y, hy, hhead⟩ := hp
    rw [hL y hy] at hhead
    simp only [plusLiteral, Item.head, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at hhead
    obtain ⟨rfl, rfl⟩ := hhead
    rfl

/-- The configuration `[a⁺]`. -/
abbrev plusConfiguration (nil : Γ) :
    Configuration (((Prog.unit : CalculusProg Γ).ports ⊕ (positivePort Γ).ports) ⊕ Γ) :=
  Configuration.mk [plusLiteral nil]

/-- `[a⁺] · [a⁺] = [a⁺, a⁺]`: `a⁺` has no variable. -/
theorem plusConfiguration_mul (nil : Γ) :
    plusConfiguration nil * plusConfiguration nil =
      Configuration.mk [plusLiteral nil, plusLiteral nil] :=
  Configuration.mk_mul_mk_of_apart fun x ⟨e, he, hx⟩ => by
    rw [List.mem_singleton] at he
    subst he
    simp [plusLiteral, Item.vars, Term.vars] at hx

/-- The point `f := ∞ [a⁺]` of `{a}`. -/
noncomputable def witness (nil : Γ) : (Prog.unit : CalculusProg Γ) ⟶ positivePort Γ :=
  plusPoint nil (Series.single (plusConfiguration nil) ∞) fun _ hE =>
    ⟨[plusLiteral nil], (Series.single_apply_ne_zero_iff ENNReal.top_ne_zero).1 hE,
      fun _ hx => List.mem_singleton.1 hx⟩

/-- The point `f' := f + [a⁺, a⁺]` of `{a}`. -/
noncomputable def witness' (nil : Γ) : (Prog.unit : CalculusProg Γ) ⟶ positivePort Γ :=
  plusPoint nil (Series.single (plusConfiguration nil) ∞ +
      Series.single (Configuration.mk [plusLiteral nil, plusLiteral nil]) 1) fun E hE => by
    by_cases h : Series.single (plusConfiguration nil) ∞ E = 0
    · have hE' : Series.single (Configuration.mk [plusLiteral nil, plusLiteral nil]) 1 E ≠ 0 :=
        fun h' => hE (by rw [Pi.add_apply, h, h', add_zero])
      refine ⟨[plusLiteral nil, plusLiteral nil],
        (Series.single_apply_ne_zero_iff one_ne_zero).1 hE', fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
      exact hx
    · exact ⟨[plusLiteral nil], (Series.single_apply_ne_zero_iff ENNReal.top_ne_zero).1 h,
        fun x hx => List.mem_singleton.1 hx⟩

/-- **The exponential is not faithful** (Paper III at main 0e8f3800, Theorem 8.3 (4), LOG-127):
for the points `f := ∞ [a⁺]` and `f' := f + [a⁺, a⁺]` of `{a}`, with the sign `+` and
`a⁺ := a⁺(nil)`, `e^f = e^{f'}`, and `f ≠ f'`. -/
theorem exponential_witness (nil : Γ) :
    exponential (witness nil) = exponential (witness' nil) ∧ witness nil ≠ witness' nil := by
  constructor
  · apply Prog.hom_ext
    apply SortedCfgSeries.ext
    rw [exponential_series_val, exponential_series_val]
    show CfgSeries.exp (CfgSeries.single (plusConfiguration nil) ∞) =
      CfgSeries.exp (CfgSeries.single (plusConfiguration nil) ∞ +
        CfgSeries.single (Configuration.mk [plusLiteral nil, plusLiteral nil]) 1)
    rw [← plusConfiguration_mul, CfgSeries.exp_add, CfgSeries.exp_single_top_mul_exp_single]
  · intro h
    have h2 := congrArg (fun f : (Prog.unit : CalculusProg Γ) ⟶ positivePort Γ =>
      f.series.1 (Configuration.mk [plusLiteral nil, plusLiteral nil])) h
    have hne : Configuration.mk [plusLiteral nil, plusLiteral nil] ≠ plusConfiguration nil := by
      intro h'
      have := congrArg (fun E => (literalsOn Set.univ E.out).length) h'
      simp only [length_literalsOn_out_mk] at this
      simp [plusLiteral, IsLiteralOn] at this
    have h3 : CfgSeries.single (plusConfiguration nil) ∞
          (Configuration.mk [plusLiteral nil, plusLiteral nil]) =
        CfgSeries.single (plusConfiguration nil) ∞
            (Configuration.mk [plusLiteral nil, plusLiteral nil]) +
          CfgSeries.single (Configuration.mk [plusLiteral nil, plusLiteral nil]) 1
            (Configuration.mk [plusLiteral nil, plusLiteral nil]) := h2
    rw [CfgSeries.single_apply_of_ne hne, CfgSeries.single_apply_self, zero_add] at h3
    exact zero_ne_one h3

end AtOne.CalculusCfg

end Contraction
