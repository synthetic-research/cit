import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Finset.Finsupp
import Mathlib.RingTheory.PowerSeries.Trunc
import TranscendentalSyntaxMathlib.Algebra.PowerSeries

/-!
# The series of families of classes

Paper II (Algebra) at main c21fa109, Lemma 4.8(1) (ALG-032), "Copies": for a groupoid `X` over
`R_k` with degrees at least `1`, finite in each degree, `μ(Fam(X)) = e^{μ(X)}`, where
`μ(Y) = ∑_{[y]} w(y)/|Aut y| z^{n(y)} C_y`. The module reads the classes of `Fam(X)` as the
paragraph after Lemma 4.6 did at main 1bc4e5e9 (the proof at c21fa109 uses the fibres over finite
sets): a family with `mᵢ` members in each class `i` of `X` has the automorphism group
`∏ᵢ Aut(xᵢ) ≀ 𝔖_{mᵢ}`, of order `∏ᵢ |Aut xᵢ|^{mᵢ} mᵢ!`, its weight is `∏ᵢ w(xᵢ)^{mᵢ}`, its degree
`∑ᵢ mᵢ n(xᵢ)` and its configuration `∏ᵢ C_{xᵢ}^{mᵢ}`. So, with `cᵢ := w(xᵢ)/|Aut xᵢ| C_{xᵢ}`, the
term of the family is `∏ᵢ cᵢ^{mᵢ} / mᵢ! z^{∑ mᵢ nᵢ}`, and the lemma is the identity of this module.
The groupoids, and the count of the classes and automorphisms of `Fam(X)`, are not formalised here.

* `classSeries n hfin c`: the series `∑ᵢ cᵢ z^{nᵢ}` of classes `i` with degrees `nᵢ` and
  coefficients `cᵢ` in a commutative `ℚ`-algebra, finitely many of each degree at most `d`
  (`hfin`).
* `familiesOfDegree n hfin d`: the multiplicities `m`, finitely many of them nonzero, with
  `∑ᵢ mᵢ nᵢ = d`; with degrees at least `1` these are all the multiplicities of total degree `d`
  (`mem_familiesOfDegree`). `familySeries n hfin c`: in degree `d`, the sum over them of
  `∏ᵢ cᵢ^{mᵢ} / mᵢ!`.
* `seriesExp_classSeries`: `e^{classSeries n hfin c} = familySeries n hfin c` for degrees at least
  `1`. The proof truncates to the classes of degree at most `d` (`coeff_seriesExp_congr`), writes
  the exponential of their sum as the product of the exponentials of the terms
  (`seriesExp_sum`), with `e^{c z^n}` in degree `e` equal to `c^{e/n} / (e/n)!` when `n` divides
  `e` and to `0` otherwise (`coeff_seriesExp_monomial`), and matches the terms of the product with
  the families by `mᵢ ↦ mᵢ nᵢ` (`scaleBy`).

The package declarations used are `seriesExp`, `coeff_seriesExp` and `seriesExp_sum`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`). No core declaration is used.
-/

namespace Contraction

open PowerSeries Finset

section Congr

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- `e^F` in degree `d` depends only on `F` in degrees at most `d`. -/
theorem coeff_seriesExp_congr {F G : PowerSeries B} (hF : constantCoeff F = 0)
    (hG : constantCoeff G = 0) {d : ℕ} (h : ∀ e ≤ d, coeff e F = coeff e G) :
    coeff d (seriesExp F) = coeff d (seriesExp G) := by
  have ht : trunc (d + 1) F = trunc (d + 1) G := by
    ext e
    rw [coeff_trunc, coeff_trunc]
    split_ifs with he
    · exact h e (Nat.lt_succ_iff.1 he)
    · rfl
  have hpow : ∀ j, coeff d (F ^ j) = coeff d (G ^ j) := fun j => by
    have hF' : coeff d (F ^ j) = (trunc (d + 1) (F ^ j)).coeff d := by
      rw [coeff_trunc, ite_eq_left (Nat.lt_succ_self d)]
    have hG' : coeff d (G ^ j) = (trunc (d + 1) (G ^ j)).coeff d := by
      rw [coeff_trunc, ite_eq_left (Nat.lt_succ_self d)]
    rw [hF', hG', ← trunc_trunc_pow, ht, trunc_trunc_pow]
  rw [coeff_seriesExp hF, coeff_seriesExp hG]
  exact sum_congr rfl fun j _ => by rw [hpow j]

/-- `e^{c z^n}` for `n ≥ 1`: in degree `e`, `c^{e/n} / (e/n)!` when `n` divides `e`, and `0`
otherwise. -/
theorem coeff_seriesExp_monomial {n : ℕ} (hn : 1 ≤ n) (c : B) (e : ℕ) :
    coeff e (seriesExp (monomial n c)) =
      if n ∣ e then ((e / n).factorial : ℚ)⁻¹ • c ^ (e / n) else 0 := by
  have h0 : constantCoeff (monomial n c) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right (by omega)]
  rw [coeff_seriesExp h0]
  simp only [monomial_pow, coeff_monomial]
  split_ifs with hd
  · obtain ⟨j, rfl⟩ := hd
    have hj : (n * j) / n = j := Nat.mul_div_cancel_left j (by omega)
    rw [hj, sum_eq_single j (fun i _ hij => by
        rw [ite_eq_right (fun h => hij (Nat.eq_of_mul_eq_mul_left (by omega)
          (h.trans (Nat.mul_comm i n)).symm)), mul_zero])
      (fun h => absurd (mem_range.2 (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left j (by omega)))) h),
      ite_eq_left (Nat.mul_comm n j), Algebra.smul_def, one_div]
  · refine sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (fun h => hd ⟨j, h.trans (Nat.mul_comm j n)⟩), mul_zero]

end Congr

/-! ## The series of classes and of their families -/

section Classes

variable {B : Type*} [CommRing B] [Algebra ℚ B] {κ : Type*} (n : κ → ℕ)
  (hfin : ∀ d, {i | n i ≤ d}.Finite)

/-- The classes of degree at most `d`, finitely many. -/
noncomputable def classesUpTo (d : ℕ) : Finset κ := (hfin d).toFinset

theorem mem_classesUpTo {d : ℕ} {i : κ} : i ∈ classesUpTo n hfin d ↔ n i ≤ d :=
  Set.Finite.mem_toFinset _

/-- The series of a groupoid read off its classes `κ`: the class `i` has degree `n i` and
coefficient `c i`, its weight over the order of its automorphism group times its configuration;
in degree `d` the series sums the coefficients of the classes of degree `d`. -/
noncomputable def classSeries (c : κ → B) : PowerSeries B :=
  PowerSeries.mk fun d => ∑ i ∈ classesUpTo n hfin d with n i = d, c i

/-- The families of classes of degree `d`: the multiplicities `m`, finitely many of them nonzero,
with `∑ᵢ mᵢ nᵢ = d`. -/
noncomputable def familiesOfDegree (d : ℕ) : Finset (κ →₀ ℕ) :=
  {m ∈ (classesUpTo n hfin d).finsupp fun _ => range (d + 1) | (m.sum fun i j => j * n i) = d}

variable {n hfin}

/-- With degrees at least `1`, every multiplicity of total degree `d` is a family of degree `d`. -/
theorem mem_familiesOfDegree (hn : ∀ i, 1 ≤ n i) {d : ℕ} {m : κ →₀ ℕ} :
    m ∈ familiesOfDegree n hfin d ↔ (m.sum fun i j => j * n i) = d := by
  classical
  refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_finsupp_iff.2 ⟨?_, ?_⟩, h⟩⟩
  all_goals
    have hle : ∀ i, m i * n i ≤ d := fun i => by
      by_cases hi : i ∈ m.support
      · rw [← h]
        exact single_le_sum (f := fun j => m j * n j) (fun j _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.1 hi, zero_mul]
        exact Nat.zero_le _
  · intro i hi
    rw [mem_classesUpTo]
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)))
      (hle i)
  · intro i _
    rw [mem_range, Nat.lt_succ_iff]
    exact le_trans (Nat.le_mul_of_pos_right _ (hn i)) (hle i)

variable (n hfin)

/-- The series of the families of classes: the family with multiplicities `m` has coefficient
`∏ᵢ cᵢ^{mᵢ} / mᵢ!` and degree `∑ᵢ mᵢ nᵢ`. -/
noncomputable def familySeries (c : κ → B) : PowerSeries B :=
  PowerSeries.mk fun d =>
    ∑ m ∈ familiesOfDegree n hfin d, m.prod fun i j => ((j.factorial : ℚ)⁻¹ • c i ^ j)

end Classes

section Count

variable {B : Type*} [CommRing B] [Algebra ℚ B] {κ : Type*} {n : κ → ℕ}
  {hfin : ∀ d, {i | n i ≤ d}.Finite}

omit [Algebra ℚ B] in
theorem constantCoeff_classSeries (hn : ∀ i, 1 ≤ n i) (c : κ → B) :
    constantCoeff (classSeries n hfin c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, classSeries, coeff_mk]
  exact sum_eq_zero fun i hi => absurd (mem_filter.1 hi).2 (by have := hn i; omega)

/-- The multiplicities `m` scaled by the degrees: `i ↦ mᵢ nᵢ`. -/
noncomputable def scaleBy (n : κ → ℕ) (m : κ →₀ ℕ) : κ →₀ ℕ :=
  Finsupp.onFinset m.support (fun i => m i * n i) fun _ h =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul h)

@[simp] theorem scaleBy_apply (m : κ →₀ ℕ) (i : κ) : scaleBy n m i = m i * n i := rfl

theorem support_subset_of_mem_familiesOfDegree {d : ℕ} {m : κ →₀ ℕ}
    (hm : m ∈ familiesOfDegree n hfin d) : m.support ⊆ classesUpTo n hfin d :=
  (mem_finsupp_iff.1 (mem_filter.1 hm).1).1

/-- **Lemma 4.8(1) (ALG-032), the count of families**: `e^{μ(X)} = μ(Fam(X))` read off the
classes. For classes `κ` with degrees at least `1`, finitely many of each degree, the exponential
of their series is the series of their families: in degree `d`, the sum over the multiplicities
`m` with `∑ᵢ mᵢ nᵢ = d` of `∏ᵢ cᵢ^{mᵢ} / mᵢ!`. -/
theorem seriesExp_classSeries (hn : ∀ i, 1 ≤ n i) (c : κ → B) :
    seriesExp (classSeries n hfin c) = familySeries n hfin c := by
  classical
  ext d
  have hmono : ∀ i, constantCoeff (monomial (n i) (c i)) = 0 := fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial,
      ite_eq_right (by have := hn i; omega)]
  have hU0 : constantCoeff (∑ i ∈ classesUpTo n hfin d, monomial (n i) (c i)) = 0 := by
    rw [map_sum]
    exact sum_eq_zero fun i _ => hmono i
  rw [coeff_seriesExp_congr (constantCoeff_classSeries hn c) hU0 (fun e he => ?_),
    seriesExp_sum _ (fun i _ => hmono i), coeff_prod]
  · simp only [coeff_seriesExp_monomial (hn _)]
    rw [familySeries, coeff_mk]
    set U := classesUpTo n hfin d
    -- the term of a family is the term of its scaled multiplicities
    have hfg : ∀ m ∈ familiesOfDegree n hfin d,
        (m.prod fun i j => ((j.factorial : ℚ)⁻¹ • c i ^ j)) =
          ∏ i ∈ U, (if n i ∣ scaleBy n m i then
            ((scaleBy n m i / n i).factorial : ℚ)⁻¹ • c i ^ (scaleBy n m i / n i) else 0) := by
      intro m hm
      rw [Finsupp.prod_of_support_subset m (support_subset_of_mem_familiesOfDegree hm) _
        (fun i _ => by simp)]
      refine prod_congr rfl fun i _ => ?_
      rw [scaleBy_apply, ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ (hn i)]
    symm
    refine sum_bij_ne_zero (fun m _ _ => scaleBy n m) (fun m hm _ => ?_)
      (fun m _ _ m' _ _ h => ?_) (fun l hl hne => ?_) (fun m hm _ => hfg m hm)
    · -- scaled multiplicities sum to `d`
      have hsupp := support_subset_of_mem_familiesOfDegree hm
      refine mem_finsuppAntidiag.2 ⟨?_, (Finsupp.support_onFinset_subset).trans hsupp⟩
      rw [← (mem_familiesOfDegree hn).1 hm, Finsupp.sum_of_support_subset m hsupp
        (fun i j => j * n i) (fun i _ => zero_mul _)]
      rfl
    · -- scaling is injective
      ext i
      have := DFunLike.congr_fun h i
      rw [scaleBy_apply, scaleBy_apply] at this
      exact Nat.eq_of_mul_eq_mul_right (hn i) this
    · -- every term that is not `0` comes from a family
      obtain ⟨hlsum, hlsupp⟩ := mem_finsuppAntidiag.1 hl
      have hdvd : ∀ i, n i ∣ l i := fun i => by
        by_cases hi : i ∈ U
        · by_contra h
          exact hne (prod_eq_zero hi (ite_eq_right h))
        · rw [Finsupp.notMem_support_iff.1 (fun h => hi (hlsupp h))]
          exact dvd_zero _
      let m : κ →₀ ℕ := Finsupp.onFinset l.support (fun i => l i / n i) fun i h =>
        Finsupp.mem_support_iff.2 fun h0 => h (by rw [h0, Nat.zero_div])
      have hm : scaleBy n m = l := by
        ext i
        exact Nat.div_mul_cancel (hdvd i)
      have hmsupp : m.support ⊆ U := (Finsupp.support_onFinset_subset).trans hlsupp
      have hmmem : m ∈ familiesOfDegree n hfin d := by
        rw [mem_familiesOfDegree hn, Finsupp.sum_of_support_subset m hmsupp
          (fun i j => j * n i) (fun i _ => zero_mul _), ← hlsum]
        exact sum_congr rfl fun i _ => DFunLike.congr_fun hm i
      exact ⟨m, hmmem, by rw [hfg m hmmem, hm]; exact hne, hm⟩
  · rw [classSeries, coeff_mk, map_sum]
    simp only [coeff_monomial]
    rw [← sum_filter]
    refine sum_congr (ext fun i => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_classesUpTo]
    omega

end Count

end Contraction
