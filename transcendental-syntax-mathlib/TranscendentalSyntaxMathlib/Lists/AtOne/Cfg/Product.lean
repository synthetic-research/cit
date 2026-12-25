import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TranscendentalSyntaxMathlib.Lists.AtOne.Scalars
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Symbols

/-!
# The product of series at 1

Paper III (Logic) at main 0e8f3800: the product of series of Section 7 (*Lifts*,
`copying:lifts`), `σ · σ' := ∑ σ(E) σ'(E') E E'`, and the exponential of Section 8, before
Definition 8.1 (LOG-125), `e^σ := ∑ σ^k / k!` with `σ^0 := [ ]`.

* **The product** (`CfgSeries`): the series at 1, weights in `[0, ∞]` on configurations, with
  the product `(σ · τ)(E) = ∑ σ(K) τ(K')` over the factorisations `E = K · K'`, form a
  commutative semiring, with the empty configuration `[ ]` of weight `1` as its unit
  (`CfgSeries.instCommSemiring`), and an algebra over `[0, ∞]` by the multiples. The product
  keeps all sums, also infinite ones, in each argument (`CfgSeries.mul_tsum`,
  `CfgSeries.tsum_mul`).
* **The exponential** (`CfgSeries.exp`): the binomial theorem gives `e^{σ + τ} = e^σ · e^τ`
  (`CfgSeries.exp_add`), and `e^0 = [ ]` (`CfgSeries.exp_zero`).
* **Images.** The image of a series along a map of configurations that keeps products and `[ ]`
  keeps products and exponentials (`CfgSeries.pushforward_mul`, `CfgSeries.pushforward_exp`);
  the image of configurations along maps of symbols is such a map
  (`Configuration.mapSymbols_mul`).

`CfgSeries Symbol` is the type `Configuration Symbol → ℝ≥0∞` of `Series Symbol`, with the product
of series in place of the pointwise product; `CfgSeries.ofSeries` reads a series in it.
-/

namespace Contraction

open TranscendentalSyntax AtOne

universe u v

section MapSymbols

variable {S : Type u} {S' : Type v}

theorem Term.vars_mapSymbols (f : S → S') (t : Term S) : (Term.mapSymbols f t).vars = t.vars := by
  induction t with
  | var x => rfl
  | symbol a => rfl
  | pair a b ha hb => simp [Term.mapSymbols, Term.vars, ha, hb]

theorem Item.vars_mapSymbols (φ ψ : S → S') (x : Item S) :
    (Item.mapSymbols φ ψ x).vars = x.vars := by
  cases x with
  | term t => exact Term.vars_mapSymbols ψ t
  | literal a => exact Term.vars_mapSymbols ψ a.arg

theorem varOf_mapSymbols (φ ψ : S → S') {x : ℕ} {L : List (Item S)} :
    VarOf x (Clause.mapSymbols φ ψ L) ↔ VarOf x L := by
  simp only [VarOf, Clause.mapSymbols, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    exact ⟨e, he, by rwa [Item.vars_mapSymbols] at hx⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨_, ⟨e, he, rfl⟩, by rwa [Item.vars_mapSymbols]⟩

/-- The image of configurations along maps of symbols keeps products. -/
theorem Configuration.mapSymbols_mul (φ ψ : S → S') (E E' : Configuration S) :
    (E * E').mapSymbols φ ψ = E.mapSymbols φ ψ * E'.mapSymbols φ ψ := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  obtain ⟨L', rfl⟩ := Configuration.mk_surjective E'
  obtain ⟨L'', hL'', hap⟩ := Configuration.exists_apart L' L
  rw [← hL'', Configuration.mk_mul_mk_of_apart hap, Configuration.mapSymbols_mk,
    Configuration.mapSymbols_mk, Configuration.mapSymbols_mk,
    Configuration.mk_mul_mk_of_apart fun x hx hx' =>
      hap x ((varOf_mapSymbols φ ψ).1 hx) ((varOf_mapSymbols φ ψ).1 hx'),
    Clause.mapSymbols, Clause.mapSymbols, Clause.mapSymbols, List.map_append]

/-- The image of the empty configuration is empty. -/
theorem Configuration.mapSymbols_one (φ ψ : S → S') :
    (1 : Configuration S).mapSymbols φ ψ = 1 :=
  rfl

end MapSymbols

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u v

/-! ## Series under the product -/

/-- **Series under the product** (Paper III at main 0e8f3800, Section 7, *Lifts*): the series at
1, a weight in `[0, ∞]` for each configuration, with the product of series in place of the
pointwise product. -/
def CfgSeries (Symbol : Type u) : Type u := Configuration Symbol → ℝ≥0∞

namespace CfgSeries

variable {Symbol : Type u}

noncomputable instance : AddCommMonoid (CfgSeries Symbol) :=
  inferInstanceAs (AddCommMonoid (Configuration Symbol → ℝ≥0∞))

noncomputable instance : Module ℝ≥0∞ (CfgSeries Symbol) :=
  inferInstanceAs (Module ℝ≥0∞ (Configuration Symbol → ℝ≥0∞))

instance : TopologicalSpace (CfgSeries Symbol) :=
  inferInstanceAs (TopologicalSpace (Configuration Symbol → ℝ≥0∞))

instance : T2Space (CfgSeries Symbol) :=
  inferInstanceAs (T2Space (Configuration Symbol → ℝ≥0∞))

/-- A series at 1, read under the product. -/
def ofSeries (σ : Series Symbol) : CfgSeries Symbol := σ

/-- A series under the product, read as a series at 1. -/
def toSeries (σ : CfgSeries Symbol) : Series Symbol := σ

@[simp] theorem toSeries_ofSeries (σ : Series Symbol) : toSeries (ofSeries σ) = σ := rfl

@[simp] theorem ofSeries_toSeries (σ : CfgSeries Symbol) : ofSeries (toSeries σ) = σ := rfl

@[simp] theorem ofSeries_apply (σ : Series Symbol) (E : Configuration Symbol) :
    ofSeries σ E = σ E := rfl

@[ext] theorem ext {σ τ : CfgSeries Symbol} (h : ∀ E, σ E = τ E) : σ = τ :=
  funext h

@[simp] theorem add_apply (σ τ : CfgSeries Symbol) (E : Configuration Symbol) :
    (σ + τ) E = σ E + τ E :=
  rfl

@[simp] theorem zero_apply (E : Configuration Symbol) : (0 : CfgSeries Symbol) E = 0 :=
  rfl

@[simp] theorem smul_apply (c : ℝ≥0∞) (σ : CfgSeries Symbol) (E : Configuration Symbol) :
    (c • σ) E = c * σ E :=
  rfl

@[simp] theorem ofSeries_add (σ τ : Series Symbol) :
    ofSeries (σ + τ) = ofSeries σ + ofSeries τ :=
  rfl

@[simp] theorem ofSeries_zero : ofSeries (0 : Series Symbol) = 0 :=
  rfl

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → CfgSeries Symbol)
    (E : Configuration Symbol) : (∑ i ∈ s, f i) E = ∑ i ∈ s, f i E :=
  Finset.sum_apply (M := fun _ => ℝ≥0∞) E s f

/-- Sums of series are taken configuration by configuration. -/
@[simp] theorem tsum_apply {ι : Type*} (f : ι → CfgSeries Symbol) (E : Configuration Symbol) :
    (∑' i, f i) E = ∑' i, f i E :=
  ENNReal.tsum_apply

/-! ### The product -/

/-- **The product of series** (Section 7, *Lifts*): at `E`, the sum of `σ(K) τ(K')` over the
factorisations `E = K · K'`. -/
noncomputable instance : Mul (CfgSeries Symbol) :=
  ⟨fun σ τ E => ∑' p : {p : Configuration Symbol × Configuration Symbol // p.1 * p.2 = E},
    σ p.1.1 * τ p.1.2⟩

theorem mul_apply (σ τ : CfgSeries Symbol) (E : Configuration Symbol) :
    (σ * τ) E =
      ∑' p : {p : Configuration Symbol × Configuration Symbol // p.1 * p.2 = E},
        σ p.1.1 * τ p.1.2 :=
  rfl

/-- The empty configuration `[ ]` with the weight `1`, the unit of the product. -/
noncomputable instance : One (CfgSeries Symbol) :=
  ⟨Series.single 1 1⟩

theorem one_eq : (1 : CfgSeries Symbol) = ofSeries (Series.single 1 1) :=
  rfl

@[simp] theorem one_apply_one : (1 : CfgSeries Symbol) 1 = 1 := by
  simp [one_eq, Series.single]

theorem one_apply_of_ne {E : Configuration Symbol} (h : E ≠ 1) :
    (1 : CfgSeries Symbol) E = 0 := by
  simp [one_eq, Series.single, h]

/-- A triple product as a sum over the factorisations into three. -/
theorem mul_mul_apply (σ τ ρ : CfgSeries Symbol) (E : Configuration Symbol) :
    (σ * τ * ρ) E = ∑' t : {t : Configuration Symbol × Configuration Symbol ×
      Configuration Symbol // t.1 * t.2.1 * t.2.2 = E}, σ t.1.1 * τ t.1.2.1 * ρ t.1.2.2 := by
  let e : (Σ p : {p : Configuration Symbol × Configuration Symbol // p.1 * p.2 = E},
      {q : Configuration Symbol × Configuration Symbol // q.1 * q.2 = p.1.1}) ≃
      {t : Configuration Symbol × Configuration Symbol × Configuration Symbol //
        t.1 * t.2.1 * t.2.2 = E} :=
    { toFun := fun x => ⟨(x.2.1.1, x.2.1.2, x.1.1.2), by
        show x.2.1.1 * x.2.1.2 * x.1.1.2 = E
        rw [x.2.2]
        exact x.1.2⟩
      invFun := fun t => ⟨⟨(t.1.1 * t.1.2.1, t.1.2.2), t.2⟩, ⟨(t.1.1, t.1.2.1), rfl⟩⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, h⟩, ⟨⟨c, d⟩, h'⟩⟩
        obtain rfl : c * d = a := h'
        rfl
      right_inv := fun _ => rfl }
  rw [mul_apply]
  simp only [mul_apply, ← ENNReal.tsum_mul_right]
  refine (_root_.tsum_sigma' (fun x : (Σ p : {p : Configuration Symbol × Configuration Symbol //
      p.1 * p.2 = E}, {q : Configuration Symbol × Configuration Symbol // q.1 * q.2 = p.1.1}) =>
      σ x.2.1.1 * τ x.2.1.2 * ρ x.1.1.2)).symm.trans ?_
  exact e.tsum_eq fun t => σ t.1.1 * τ t.1.2.1 * ρ t.1.2.2

theorem mul_mul_apply' (σ τ ρ : CfgSeries Symbol) (E : Configuration Symbol) :
    (σ * (τ * ρ)) E = ∑' t : {t : Configuration Symbol × Configuration Symbol ×
      Configuration Symbol // t.1 * (t.2.1 * t.2.2) = E}, σ t.1.1 * (τ t.1.2.1 * ρ t.1.2.2) := by
  let e : (Σ p : {p : Configuration Symbol × Configuration Symbol // p.1 * p.2 = E},
      {q : Configuration Symbol × Configuration Symbol // q.1 * q.2 = p.1.2}) ≃
      {t : Configuration Symbol × Configuration Symbol × Configuration Symbol //
        t.1 * (t.2.1 * t.2.2) = E} :=
    { toFun := fun x => ⟨(x.1.1.1, x.2.1.1, x.2.1.2), by
        show x.1.1.1 * (x.2.1.1 * x.2.1.2) = E
        rw [x.2.2]
        exact x.1.2⟩
      invFun := fun t => ⟨⟨(t.1.1, t.1.2.1 * t.1.2.2), t.2⟩, ⟨(t.1.2.1, t.1.2.2), rfl⟩⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, h⟩, ⟨⟨c, d⟩, h'⟩⟩
        obtain rfl : c * d = b := h'
        rfl
      right_inv := fun _ => rfl }
  rw [mul_apply]
  simp only [mul_apply, ← ENNReal.tsum_mul_left]
  refine (_root_.tsum_sigma' (fun x : (Σ p : {p : Configuration Symbol × Configuration Symbol //
      p.1 * p.2 = E}, {q : Configuration Symbol × Configuration Symbol // q.1 * q.2 = p.1.2}) =>
      σ x.1.1.1 * (τ x.2.1.1 * ρ x.2.1.2))).symm.trans ?_
  exact e.tsum_eq fun t => σ t.1.1 * (τ t.1.2.1 * ρ t.1.2.2)

theorem mul_assoc' (σ τ ρ : CfgSeries Symbol) : σ * τ * ρ = σ * (τ * ρ) := by
  ext E
  rw [mul_mul_apply, mul_mul_apply']
  let e : {t : Configuration Symbol × Configuration Symbol × Configuration Symbol //
        t.1 * t.2.1 * t.2.2 = E} ≃
      {t : Configuration Symbol × Configuration Symbol × Configuration Symbol //
        t.1 * (t.2.1 * t.2.2) = E} :=
    Equiv.subtypeEquivRight fun t => by rw [mul_assoc]
  refine Eq.trans ?_ (e.tsum_eq fun t => σ t.1.1 * (τ t.1.2.1 * ρ t.1.2.2))
  exact tsum_congr fun t => mul_assoc _ _ _

theorem mul_comm' (σ τ : CfgSeries Symbol) : σ * τ = τ * σ := by
  ext E
  rw [mul_apply, mul_apply]
  let e : {p : Configuration Symbol × Configuration Symbol // p.1 * p.2 = E} ≃
      {p : Configuration Symbol × Configuration Symbol // p.1 * p.2 = E} :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), (mul_comm p.1.2 p.1.1).trans p.2⟩
      invFun := fun p => ⟨(p.1.2, p.1.1), (mul_comm p.1.2 p.1.1).trans p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Eq.trans ?_ (e.tsum_eq fun p => τ p.1.1 * σ p.1.2)
  exact tsum_congr fun p => mul_comm _ _

theorem one_mul' (σ : CfgSeries Symbol) : 1 * σ = σ := by
  ext E
  rw [mul_apply, tsum_eq_single (⟨(1, E), one_mul E⟩ :
    {p : Configuration Symbol × Configuration Symbol // p.1 * p.2 = E}) fun p hp => ?_]
  · show (1 : CfgSeries Symbol) 1 * σ E = σ E
    rw [one_apply_one, one_mul]
  · have h1 : p.1.1 ≠ 1 := by
      intro h
      apply hp
      apply Subtype.ext
      have h2 : p.1.2 = E := by
        have h3 := p.2
        rwa [h, one_mul] at h3
      exact Prod.ext h h2
    rw [one_apply_of_ne h1, zero_mul]

theorem zero_mul' (σ : CfgSeries Symbol) : 0 * σ = 0 := by
  ext E
  simp [mul_apply]

theorem left_distrib' (σ τ ρ : CfgSeries Symbol) : σ * (τ + ρ) = σ * τ + σ * ρ := by
  ext E
  simp only [mul_apply, add_apply, mul_add]
  exact _root_.tsum_add

/-- **Series form a commutative semiring under the product** (Section 7, *Lifts*), with unit the
empty configuration `[ ]` of weight `1`. -/
noncomputable instance instCommSemiring : CommSemiring (CfgSeries Symbol) :=
  { (inferInstance : AddCommMonoid (CfgSeries Symbol)) with
    mul := (· * ·)
    one := 1
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := fun σ => (mul_comm' σ 1).trans (one_mul' σ)
    zero_mul := zero_mul'
    mul_zero := fun σ => (mul_comm' σ 0).trans (zero_mul' σ)
    left_distrib := left_distrib'
    right_distrib := fun σ τ ρ => by
      rw [mul_comm' (σ + τ), left_distrib', mul_comm' ρ, mul_comm' ρ]
    mul_comm := mul_comm' }

theorem smul_mul' (c : ℝ≥0∞) (σ τ : CfgSeries Symbol) : (c • σ) * τ = c • (σ * τ) := by
  ext E
  simp only [mul_apply, smul_apply, ← ENNReal.tsum_mul_left, mul_assoc]

theorem mul_smul' (c : ℝ≥0∞) (σ τ : CfgSeries Symbol) : σ * (c • τ) = c • (σ * τ) := by
  rw [mul_comm, smul_mul', mul_comm]

/-- The multiples by numbers in `[0, ∞]` make the series an algebra over `[0, ∞]`. -/
noncomputable instance : Algebra ℝ≥0∞ (CfgSeries Symbol) :=
  Algebra.ofModule smul_mul' mul_smul'

/-- The product keeps all sums in its second argument. -/
theorem mul_tsum {ι : Type*} (σ : CfgSeries Symbol) (f : ι → CfgSeries Symbol) :
    σ * ∑' i, f i = ∑' i, σ * f i := by
  ext E
  simp only [mul_apply, tsum_apply, ← ENNReal.tsum_mul_left]
  exact _root_.tsum_comm

/-- The product keeps all sums in its first argument. -/
theorem tsum_mul {ι : Type*} (f : ι → CfgSeries Symbol) (σ : CfgSeries Symbol) :
    (∑' i, f i) * σ = ∑' i, f i * σ := by
  rw [mul_comm, mul_tsum]
  exact tsum_congr fun i => mul_comm _ _

theorem tsum_smul {ι : Type*} (c : ℝ≥0∞) (f : ι → CfgSeries Symbol) :
    ∑' i, c • f i = c • ∑' i, f i := by
  ext E
  simp only [tsum_apply, smul_apply, ENNReal.tsum_mul_left]

theorem tsum_add {ι : Type*} (f g : ι → CfgSeries Symbol) :
    ∑' i, (f i + g i) = ∑' i, f i + ∑' i, g i := by
  ext E
  simp only [tsum_apply, add_apply]
  exact _root_.tsum_add

theorem tsum_comm {ι κ : Type*} (f : ι → κ → CfgSeries Symbol) :
    ∑' i, ∑' j, f i j = ∑' j, ∑' i, f i j := by
  ext E
  simp only [tsum_apply]
  exact _root_.tsum_comm

theorem tsum_prod {ι κ : Type*} (f : ι × κ → CfgSeries Symbol) :
    ∑' p, f p = ∑' i, ∑' j, f (i, j) := by
  ext E
  simp only [tsum_apply]
  exact _root_.tsum_prod'

theorem tsum_sigma {ι : Type*} {κ : ι → Type*} (f : (Σ i, κ i) → CfgSeries Symbol) :
    ∑' p, f p = ∑' i, ∑' j, f ⟨i, j⟩ := by
  ext E
  simp only [tsum_apply]
  exact _root_.tsum_sigma' _

theorem tsum_eq_sum {ι : Type*} (s : Finset ι) (f : ι → CfgSeries Symbol) :
    ∑' i : s, f i = ∑ i ∈ s, f i := by
  ext E
  rw [tsum_apply, sum_apply]
  exact Finset.tsum_subtype s fun i => f i E

/-! ### Series of one configuration -/

/-- The series with the weight `w` at `K`, read under the product. -/
noncomputable def single (K : Configuration Symbol) (w : ℝ≥0∞) : CfgSeries Symbol :=
  ofSeries (Series.single K w)

@[simp] theorem single_apply_self (K : Configuration Symbol) (w : ℝ≥0∞) :
    single K w K = w := by
  simp [single, Series.single]

theorem single_apply_of_ne {K E : Configuration Symbol} (h : E ≠ K) (w : ℝ≥0∞) :
    single K w E = 0 := by
  simp [single, Series.single, h]

theorem single_one_one : single (1 : Configuration Symbol) 1 = 1 :=
  rfl

theorem single_eq_smul (K : Configuration Symbol) (w : ℝ≥0∞) : single K w = w • single K 1 := by
  ext E
  by_cases h : E = K
  · subst h
    simp
  · simp [single_apply_of_ne h]

/-- The product of two series of one configuration has one configuration, the product. -/
theorem single_mul_single (K K' : Configuration Symbol) (w w' : ℝ≥0∞) :
    single K w * single K' w' = single (K * K') (w * w') := by
  ext E
  rw [mul_apply]
  by_cases hE : K * K' = E
  · subst hE
    rw [tsum_eq_single (⟨(K, K'), rfl⟩ :
      {p : Configuration Symbol × Configuration Symbol // p.1 * p.2 = K * K'}) fun p hp => ?_]
    · simp
    · by_cases h1 : p.1.1 = K
      · have h2 : p.1.2 ≠ K' := fun h2 => hp (Subtype.ext (Prod.ext h1 h2))
        rw [single_apply_of_ne h2, mul_zero]
      · rw [single_apply_of_ne h1, zero_mul]
  · rw [single_apply_of_ne (Ne.symm hE)]
    refine tsum_eq_zero_iff.2 fun p => ?_
    by_cases h1 : p.1.1 = K
    · have h2 : p.1.2 ≠ K' := fun h2 => hE (by rw [← h1, ← h2]; exact p.2)
      rw [single_apply_of_ne h2, mul_zero]
    · rw [single_apply_of_ne h1, zero_mul]

theorem single_pow (K : Configuration Symbol) (w : ℝ≥0∞) (n : ℕ) :
    single K w ^ n = single (K ^ n) (w ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, single_one_one]
  | succ n ih =>
    rw [pow_succ (single K w) n, ih, single_mul_single, ← pow_succ K n, ← pow_succ w n]

/-- A series is the sum of its configurations with their weights. -/
theorem tsum_single (σ : CfgSeries Symbol) : ∑' K, σ K • single K 1 = σ := by
  ext E
  rw [tsum_apply, tsum_eq_single E fun K hK => by
    rw [smul_apply, single_apply_of_ne (Ne.symm hK), mul_zero]]
  rw [smul_apply, single_apply_self, mul_one]

theorem tsum_smul_left {ι : Type*} (a : ι → ℝ≥0∞) (σ : CfgSeries Symbol) :
    (∑' i, a i) • σ = ∑' i, a i • σ := by
  ext E
  simp only [smul_apply, tsum_apply, ENNReal.tsum_mul_right]

/-- The product of two series, configuration by configuration. -/
theorem mul_eq_tsum (σ τ : CfgSeries Symbol) :
    σ * τ = ∑' K, ∑' K', (σ K * τ K') • single (K * K') 1 := by
  conv_lhs => rw [← tsum_single σ, ← tsum_single τ]
  rw [tsum_mul]
  refine tsum_congr fun K => ?_
  rw [mul_tsum]
  refine tsum_congr fun K' => ?_
  rw [smul_mul_smul_comm, single_mul_single, one_mul]

/-! ### Supports -/

/-- A series is *supported on* a property of configurations when its configurations of nonzero
weight have the property. -/
def SupportedOn (σ : CfgSeries Symbol) (P : Configuration Symbol → Prop) : Prop :=
  ∀ E, σ E ≠ 0 → P E

theorem exists_of_mul_ne_zero {σ τ : CfgSeries Symbol} {E : Configuration Symbol}
    (h : (σ * τ) E ≠ 0) : ∃ K K', K * K' = E ∧ σ K ≠ 0 ∧ τ K' ≠ 0 := by
  rw [mul_apply] at h
  obtain ⟨p, hp⟩ := not_forall.1 (mt tsum_eq_zero_iff.2 h)
  exact ⟨p.1.1, p.1.2, p.2, left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩

theorem exists_of_tsum_ne_zero {ι : Type*} {f : ι → CfgSeries Symbol} {E : Configuration Symbol}
    (h : (∑' i, f i) E ≠ 0) : ∃ i, f i E ≠ 0 := by
  rw [tsum_apply] at h
  exact not_forall.1 (mt tsum_eq_zero_iff.2 h)

section SupportedOn

variable {P Q : Configuration Symbol → Prop} {σ τ : CfgSeries Symbol}

theorem SupportedOn.mono (h : σ.SupportedOn P) (hPQ : ∀ E, P E → Q E) : σ.SupportedOn Q :=
  fun E hE => hPQ E (h E hE)

theorem supportedOn_zero : (0 : CfgSeries Symbol).SupportedOn P := fun _ hE => (hE rfl).elim

theorem supportedOn_single {K : Configuration Symbol} (hK : P K) (w : ℝ≥0∞) :
    (single K w).SupportedOn P := fun E hE => by
  by_contra h
  refine hE (single_apply_of_ne (fun hEK => h ?_) w)
  rw [hEK]
  exact hK

theorem supportedOn_one (h1 : P 1) : (1 : CfgSeries Symbol).SupportedOn P :=
  supportedOn_single h1 1

theorem SupportedOn.add (hσ : σ.SupportedOn P) (hτ : τ.SupportedOn P) :
    (σ + τ).SupportedOn P := fun E hE => by
  by_cases h : σ E = 0
  · exact hτ E fun h' => hE (by rw [add_apply, h, h', add_zero])
  · exact hσ E h

theorem SupportedOn.smul (h : σ.SupportedOn P) (c : ℝ≥0∞) : (c • σ).SupportedOn P :=
  fun E hE => h E (right_ne_zero_of_mul hE)

theorem SupportedOn.tsum {ι : Type*} {f : ι → CfgSeries Symbol} (h : ∀ i, (f i).SupportedOn P) :
    (∑' i, f i).SupportedOn P := fun E hE => by
  obtain ⟨i, hi⟩ := exists_of_tsum_ne_zero hE
  exact h i E hi

variable (hP : ∀ K K', P K → P K' → P (K * K'))
include hP

theorem SupportedOn.mul (hσ : σ.SupportedOn P) (hτ : τ.SupportedOn P) :
    (σ * τ).SupportedOn P := fun E hE => by
  obtain ⟨K, K', rfl, hK, hK'⟩ := exists_of_mul_ne_zero hE
  exact hP K K' (hσ K hK) (hτ K' hK')

theorem SupportedOn.pow (h1 : P 1) (hσ : σ.SupportedOn P) (n : ℕ) : (σ ^ n).SupportedOn P := by
  induction n with
  | zero => rw [pow_zero]; exact supportedOn_one h1
  | succ n ih => rw [pow_succ]; exact ih.mul hP hσ

theorem SupportedOn.prod (h1 : P 1) {ι : Type*} (s : Finset ι) {f : ι → CfgSeries Symbol}
    (h : ∀ i ∈ s, (f i).SupportedOn P) : (∏ i ∈ s, f i).SupportedOn P := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact supportedOn_one h1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul hP
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end SupportedOn

/-! ### The exponential -/

/-- **The exponential** of a series (Section 8, before Definition 8.1):
`e^σ = ∑ σ^k / k!`, with `σ^0 = [ ]`. -/
noncomputable def exp (σ : CfgSeries Symbol) : CfgSeries Symbol :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ • σ ^ n

theorem exp_apply (σ : CfgSeries Symbol) (E : Configuration Symbol) :
    exp σ E = ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * (σ ^ n) E := by
  rw [exp, tsum_apply]
  rfl

@[simp] theorem exp_zero : exp (0 : CfgSeries Symbol) = 1 := by
  rw [exp, tsum_eq_single 0 fun n hn => by rw [zero_pow hn, smul_zero]]
  simp

theorem factorial_inv_mul_choose {j l : ℕ} :
    ((j + l).factorial : ℝ≥0∞)⁻¹ * ((j + l).choose j : ℝ≥0∞) =
      (j.factorial : ℝ≥0∞)⁻¹ * (l.factorial : ℝ≥0∞)⁻¹ := by
  have hfac : ((j + l).factorial : ℝ≥0∞) =
      ((j + l).choose j : ℝ≥0∞) * (j.factorial : ℝ≥0∞) * (l.factorial : ℝ≥0∞) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j l)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h.symm
  have hc0 : ((j + l).choose j : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right j l)).ne'
  have hj0 : (j.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hcT : ((j + l).choose j : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hjT : (j.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hfac, ENNReal.mul_inv (Or.inl (mul_ne_zero hc0 hj0)) (Or.inl (ENNReal.mul_ne_top hcT hjT)),
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hcT)]
  calc _ = ((j + l).choose j : ℝ≥0∞)⁻¹ * ((j + l).choose j : ℝ≥0∞) *
        ((j.factorial : ℝ≥0∞)⁻¹ * (l.factorial : ℝ≥0∞)⁻¹) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hc0 hcT, one_mul]

/-- The sums over the antidiagonals of `ℕ × ℕ` add up to the sum over `ℕ × ℕ`. -/
theorem tsum_antidiagonal (f : ℕ × ℕ → CfgSeries Symbol) :
    ∑' n, ∑ p ∈ Finset.antidiagonal n, f p = ∑' p, f p := by
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd :
    (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ).tsum_eq f, tsum_sigma]
  refine tsum_congr fun n => ?_
  rw [← tsum_eq_sum]
  rfl

/-- **The exponential turns sums into products**: `e^{σ + τ} = e^σ · e^τ`, by the binomial
theorem, as the product of series is commutative. -/
theorem exp_add (σ τ : CfgSeries Symbol) : exp (σ + τ) = exp σ * exp τ := by
  have h : ∀ n, (n.factorial : ℝ≥0∞)⁻¹ • (σ + τ) ^ n = ∑ p ∈ Finset.antidiagonal n,
      ((p.1.factorial : ℝ≥0∞)⁻¹ • σ ^ p.1) * ((p.2.factorial : ℝ≥0∞)⁻¹ • τ ^ p.2) := by
    intro n
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    dsimp only
    have hmn : m + (n - m) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
    rw [smul_mul_smul_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
    congr 1
    conv_lhs => rw [← hmn]
    exact factorial_inv_mul_choose
  rw [exp, exp, exp]
  simp_rw [h]
  rw [tsum_antidiagonal, tsum_prod]
  dsimp only
  rw [tsum_mul]
  refine tsum_congr fun i => ?_
  rw [mul_tsum]

/-- The exponential of a series of one configuration of weight `1`. -/
theorem exp_single (K : Configuration Symbol) :
    exp (single K 1) = ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ • single (K ^ n) 1 := by
  rw [exp]
  exact tsum_congr fun n => by rw [single_pow, one_pow]

theorem exp_sum {ι : Type*} (s : Finset ι) (f : ι → CfgSeries Symbol) :
    exp (∑ i ∈ s, f i) = ∏ i ∈ s, exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, exp_add, ih, Finset.prod_insert hi]

/-- A series lies under its exponential, by the term `k = 1`. -/
theorem le_exp (σ : CfgSeries Symbol) (E : Configuration Symbol) : σ E ≤ exp σ E := by
  rw [exp_apply]
  refine le_trans (le_of_eq ?_)
    (le_tsum (fun n : ℕ => ((n.factorial : ℝ≥0∞))⁻¹ * (σ ^ n) E) 1)
  simp

/-- The exponential of a series supported on a property closed under products, which `[ ]` has,
is supported on it. -/
theorem SupportedOn.exp {P : Configuration Symbol → Prop}
    (hP : ∀ K K', P K → P K' → P (K * K')) (h1 : P 1) {σ : CfgSeries Symbol}
    (hσ : σ.SupportedOn P) : (exp σ).SupportedOn P :=
  SupportedOn.tsum fun n => (hσ.pow hP h1 n).smul _

/-! ### Images of series -/

section Images

variable {Symbol' : Type v}

/-- The image of a series along a map of configurations, under the product. -/
noncomputable def pushforward (F : Configuration Symbol → Configuration Symbol')
    (σ : CfgSeries Symbol) : CfgSeries Symbol' :=
  ofSeries (Series.pushforward F (toSeries σ))

theorem pushforward_apply (F : Configuration Symbol → Configuration Symbol')
    (σ : CfgSeries Symbol) (D : Configuration Symbol') :
    pushforward F σ D = ∑' E : {E // F E = D}, σ E :=
  rfl

theorem pushforward_add (F : Configuration Symbol → Configuration Symbol')
    (σ τ : CfgSeries Symbol) : pushforward F (σ + τ) = pushforward F σ + pushforward F τ :=
  Series.pushforward_add F σ τ

theorem pushforward_smul (F : Configuration Symbol → Configuration Symbol') (c : ℝ≥0∞)
    (σ : CfgSeries Symbol) : pushforward F (c • σ) = c • pushforward F σ := by
  ext D
  simp only [pushforward_apply, smul_apply, ENNReal.tsum_mul_left]

theorem pushforward_tsum {ι : Type*} (F : Configuration Symbol → Configuration Symbol')
    (f : ι → CfgSeries Symbol) : pushforward F (∑' i, f i) = ∑' i, pushforward F (f i) := by
  ext D
  simp only [pushforward_apply, tsum_apply]
  exact _root_.tsum_comm

theorem pushforward_single (F : Configuration Symbol → Configuration Symbol')
    (K : Configuration Symbol) (w : ℝ≥0∞) : pushforward F (single K w) = single (F K) w := by
  ext D
  by_cases hD : F K = D
  · subst hD
    rw [pushforward_apply, tsum_eq_single (⟨K, rfl⟩ : {E' // F E' = F K}) fun E' hE' =>
      single_apply_of_ne (fun h => hE' (Subtype.ext h)) w]
    exact (single_apply_self K w).trans (single_apply_self (F K) w).symm
  · rw [single_apply_of_ne (Ne.symm hD)]
    exact tsum_eq_zero_iff.2 fun E' => single_apply_of_ne (fun h => hD (by rw [← h]; exact E'.2)) w

variable {F : Configuration Symbol → Configuration Symbol'}

/-- **Images keep products**, along a map of configurations that keeps products. -/
theorem pushforward_mul (hF : ∀ E E', F (E * E') = F E * F E') (σ τ : CfgSeries Symbol) :
    pushforward F (σ * τ) = pushforward F σ * pushforward F τ := by
  ext D
  -- both sides are the sum over the pairs `(E, E')` with `F (E * E') = D`
  have hL : pushforward F (σ * τ) D =
      ∑' q : {q : Configuration Symbol × Configuration Symbol // F (q.1 * q.2) = D},
        σ q.1.1 * τ q.1.2 := by
    rw [pushforward_apply]
    simp only [mul_apply]
    exact (tsum_fibre (fun q : Configuration Symbol × Configuration Symbol => q.1 * q.2) F
      (fun q => σ q.1 * τ q.2) D).symm
  have hR : (pushforward F σ * pushforward F τ) D =
      ∑' q : {q : Configuration Symbol × Configuration Symbol // F (q.1 * q.2) = D},
        σ q.1.1 * τ q.1.2 := by
    rw [mul_apply]
    simp only [pushforward_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    let e : (Σ p : {p : Configuration Symbol' × Configuration Symbol' // p.1 * p.2 = D},
        {E : Configuration Symbol // F E = p.1.1} × {E' : Configuration Symbol // F E' = p.1.2}) ≃
        {q : Configuration Symbol × Configuration Symbol // F (q.1 * q.2) = D} :=
      { toFun := fun x => ⟨(x.2.1.1, x.2.2.1), by rw [hF, x.2.1.2, x.2.2.2]; exact x.1.2⟩
        invFun := fun q => ⟨⟨(F q.1.1, F q.1.2), by rw [← hF]; exact q.2⟩,
          (⟨q.1.1, rfl⟩, ⟨q.1.2, rfl⟩)⟩
        left_inv := by
          rintro ⟨⟨⟨A, B⟩, h⟩, ⟨⟨E, hE⟩, ⟨E', hE'⟩⟩⟩
          obtain rfl : F E = A := hE
          obtain rfl : F E' = B := hE'
          rfl
        right_inv := fun _ => rfl }
    refine Eq.trans ?_ (e.tsum_eq fun q => σ q.1.1 * τ q.1.2)
    refine Eq.trans ?_ (_root_.tsum_sigma' (fun x : (Σ p : {p : Configuration Symbol' ×
        Configuration Symbol' // p.1 * p.2 = D}, {E : Configuration Symbol // F E = p.1.1} ×
        {E' : Configuration Symbol // F E' = p.1.2}) => σ (e x).1.1 * τ (e x).1.2)).symm
    exact tsum_congr fun p => _root_.tsum_comm.trans (_root_.tsum_prod' (f := fun j :
      {E : Configuration Symbol // F E = p.1.1} × {E' : Configuration Symbol // F E' = p.1.2} =>
        σ j.1.1 * τ j.2.1)).symm
  rw [hL, hR]

theorem pushforward_one (h1 : F 1 = 1) : pushforward F (1 : CfgSeries Symbol) = 1 := by
  rw [← single_one_one, pushforward_single, h1, single_one_one]

theorem pushforward_pow (hF : ∀ E E', F (E * E') = F E * F E') (h1 : F 1 = 1)
    (σ : CfgSeries Symbol) (n : ℕ) : pushforward F (σ ^ n) = pushforward F σ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pushforward_one h1]
  | succ n ih => rw [pow_succ, pushforward_mul hF, ih, pow_succ]

/-- **Images keep exponentials**, along a map of configurations that keeps products and `[ ]`. -/
theorem pushforward_exp (hF : ∀ E E', F (E * E') = F E * F E') (h1 : F 1 = 1)
    (σ : CfgSeries Symbol) : pushforward F (exp σ) = exp (pushforward F σ) := by
  rw [exp, pushforward_tsum, exp]
  exact tsum_congr fun n => by rw [pushforward_smul, pushforward_pow hF h1]

end Images

end CfgSeries

end Contraction.AtOne
