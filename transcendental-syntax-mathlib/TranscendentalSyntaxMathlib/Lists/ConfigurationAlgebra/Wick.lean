import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Expectation
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.GroundConfigurations

/-!
# Wick's theorem

Paper II (Algebra) at main 53df42cb, Theorem 7.2, *Wick* (ALG-097), its first two displays, on the
ground algebra `Alg_gr` of `GroundConfigurations.lean`, with `E_A = cp_A e^{D_A}` the expectation
under completeness of Definition 4.1 (ALG-027) on the unlabelled algebra.

* **The first display.** On `Alg_gr`, `E_A` is the formal Gaussian expectation:
  `E_A [p] = [(e^{Δ_A} p)|_{φ_λ = φ̄_λ = 0 (λ on A)}]`, with `[p]` the image of a polynomial `p`
  under `groundAlgHom` and `Δ_A = ∑_{λ on A} ∂²/∂φ_λ ∂φ̄_λ` (`expectationMap_groundAlgHom`); and on
  `Alg_gr[[z]]`, coefficientwise (`expectation_powerSeriesMap_groundAlgHom`). As in the paper,
  this is the definition of `E_A` with Proposition 7.1(2): `Δ_A` is locally nilpotent
  (`locallyNilpotent_groundLaplacian`), so `locExp` gives its exponential `e^{Δ_A}`, and
  `groundAlgHom` carries it to `e^{D_A}` (`locExp_intertwine`) and the evaluation to `cp_A`.
* **The second display.** Over a field of characteristic `0`, for a finite set `U` of locations on
  `A`, a ground configuration `K` with no literal on `A` and exponents `a` and `b`,
  `E_A[K ∏_{λ ∈ U} φ_λ^{a_λ} φ̄_λ^{b_λ}] = (∏_{λ ∈ U} δ_{a_λ b_λ} a_λ!) K`
  (`expectationMap_ground_moment`). The paper counts the matchings that Proposition 4.2 (ALG-028)
  sums over. Here the proof computes with the first display instead.
  - On a polynomial whose locations on `A` lie in `U`, `e^{Δ_A}` is the exponential of
    `∑_{λ ∈ U} ∂²/∂φ_λ ∂φ̄_λ` (`locExp_groundLaplacian_eq`). Its terms commute
    (`commute_pairLaplacian`), so it acts location by location (`locExp_laplacianOn_mul_prod`,
    through `locExp_add_of_commute`), since each `e^{∂²/∂φ_λ ∂φ̄_λ}` is linear over the polynomials
    in which neither `φ_λ` nor `φ̄_λ` occurs (`Avoids`, `locExp_pairLaplacian_mul_left`).
  - At one location, `(∂²/∂φ ∂φ̄)^n (φ^a φ̄^b)` is `φ^{a-n} φ̄^{b-n}` times the falling
    factorials `a (a - 1) ⋯ (a - n + 1)` and `b (b - 1) ⋯ (b - n + 1)`
    (`pow_pairLaplacian_pairMonomial`). So `(e^{∂²/∂φ ∂φ̄} φ^a φ̄^b)|_{φ = φ̄ = 0} = δ_{ab} a!`
    (`groundEval_locExp_pairLaplacian`).
  - `groundEval_locExp_groundLaplacian_moment` is the resulting identity on the polynomials.
* These Laplacians are locally nilpotent because they lower the total degree
  (`lowersDegree_pairLaplacian`, `locallyNilpotent_pairLaplacian`,
  `locallyNilpotent_laplacianOn`), and they create no variable (`keepsVars_pairLaplacian`,
  `keepsVars_laplacianOn`).

The third display, the Gaussian integral over `ℂ^U` for `k ⊆ ℂ`, is not formalised.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`Configuration.Free`, `ConfigurationAlgebra` and `IsLiteralOn` (`Algebra.lean`); `Configuration` and
`Configuration.mk` (`Configuration.lean`); `expectation` and `expectationMap` (`Expectation.lean`);
`closure_groundAlgHom`, `Configuration.Ground`, `contraction_comp_groundAlgHom`,
`free_groundConfiguration`, `ground_iff_exists`, `groundAlgHom`, `groundAlgHom_multiset_prod_X`,
`groundAlgHom_X`, `groundConfiguration`, `groundEval`, `groundEval_of_forall_vars`,
`groundEval_X_literal`, `GroundItem`, `groundLaplacian`, `groundLaplacian_eq_laplacianOn`,
`GroundLocation`, `GroundLocation.literal`, `GroundLocation.literal_eq_literal_iff`,
`GroundLocation.literal_ne_literal`, `GroundTerm`, `isLiteralOn_literal`, `laplacianOn`,
`locallyNilpotent_groundLaplacian`, `mem_of_mem_vars_multiset_prod_X` and `pairLaplacian`
(`GroundConfigurations.lean`); `closureMap`, `contraction` and `locallyNilpotent_contraction`
(`Operator.lean`); and `coeff_coeffwise` and `coeffwise` (`Series.lean`). From
`TranscendentalSyntaxMathlib/Algebra/`: `expSum`, `LocallyNilpotent`, `locExp`,
`locExp_add_of_commute`, `locExp_apply`, `locExp_apply_congr` and `locExp_apply_of_apply_eq_zero`
(`Exponential.lean`); `locExp_intertwine` (`ExponentialMaps.lean`); and
`commute_pderiv_toLinearMap`, `KeepsVars`, `KeepsVars.locExp`, `KeepsVars.mul`, `KeepsVars.pow`,
`KeepsVars.sum`, `keepsVars_pderiv`, `LowersDegree`, `LowersDegree.locallyNilpotent`,
`LowersDegree.mul`, `LowersDegree.sum` and `lowersDegree_pderiv` (`PolynomialDerivatives.lean`). The
core declarations used are `Item`, `Item.vars`, `Sign`, `Sign.neg`, `Sign.pos`, `Term` and
`Term.vars`.
-/

namespace Contraction

open TranscendentalSyntax Configuration

universe u

section PairLaplacian

open MvPolynomial

variable {Symbol : Type u} {k : Type*} [Field k]

theorem keepsVars_pairLaplacian (l : GroundLocation Symbol) :
    KeepsVars (pairLaplacian (k := k) l) :=
  (keepsVars_pderiv _).mul (keepsVars_pderiv _)

theorem lowersDegree_pairLaplacian (l : GroundLocation Symbol) :
    LowersDegree (pairLaplacian (k := k) l) :=
  (lowersDegree_pderiv _).mul (lowersDegree_pderiv _)

theorem locallyNilpotent_pairLaplacian (l : GroundLocation Symbol) :
    LocallyNilpotent (pairLaplacian (k := k) l) :=
  (lowersDegree_pairLaplacian l).locallyNilpotent

theorem keepsVars_laplacianOn (U : Finset (GroundLocation Symbol)) :
    KeepsVars (laplacianOn (k := k) U) :=
  KeepsVars.sum U _ fun l _ => keepsVars_pairLaplacian l

theorem locallyNilpotent_laplacianOn (U : Finset (GroundLocation Symbol)) :
    LocallyNilpotent (laplacianOn (k := k) U) :=
  (LowersDegree.sum U _ fun l _ => lowersDegree_pairLaplacian l).locallyNilpotent

theorem commute_pairLaplacian (l l' : GroundLocation Symbol) :
    Commute (pairLaplacian (k := k) l) (pairLaplacian l') :=
  ((commute_pderiv_toLinearMap _ _).mul_right (commute_pderiv_toLinearMap _ _)).mul_left
    ((commute_pderiv_toLinearMap _ _).mul_right (commute_pderiv_toLinearMap _ _))

theorem commute_pairLaplacian_laplacianOn (l : GroundLocation Symbol)
    (U : Finset (GroundLocation Symbol)) :
    Commute (pairLaplacian (k := k) l) (laplacianOn U) :=
  Commute.sum_right _ _ _ fun l' _ => commute_pairLaplacian l l'

end PairLaplacian

/-! ## The first display: the formal Gaussian expectation -/

section Wick

open MvPolynomial

variable {Symbol : Type u} {k : Type*} [Field k]

/-- **Theorem 7.2** (Wick), the first display, on the ground algebra: `E_A = cp_A e^{D_A}` is
`e^{Δ_A}` followed by the evaluation at `φ_λ = φ̄_λ = 0` for the locations `λ` on `A`. -/
theorem expectationMap_groundAlgHom (A : Set Symbol) (p : MvPolynomial (GroundItem Symbol) k) :
    expectationMap k A (groundAlgHom k Symbol p) =
      groundAlgHom k Symbol (groundEval A (locExp (groundLaplacian A) p)) := by
  have h := locExp_intertwine (groundAlgHom k Symbol).toLinearMap
    (locallyNilpotent_groundLaplacian A) (locallyNilpotent_contraction k A)
    (contraction_comp_groundAlgHom A).symm p
  simp only [AlgHom.toLinearMap_apply] at h
  rw [expectationMap, mul_apply_eq_comp, ← h]
  exact closure_groundAlgHom A _

/-- **Theorem 7.2** (Wick), the first display, on series, coefficientwise. -/
theorem expectation_powerSeriesMap_groundAlgHom (A : Set Symbol)
    (F : PowerSeries (MvPolynomial (GroundItem Symbol) k)) :
    expectation k A (PowerSeries.map (groundAlgHom k Symbol).toRingHom F) =
      PowerSeries.map (groundAlgHom k Symbol).toRingHom
        (PowerSeries.mk fun n =>
          groundEval A (locExp (groundLaplacian A) (PowerSeries.coeff n F))) := by
  refine PowerSeries.ext fun n => ?_
  rw [expectation, coeff_coeffwise, PowerSeries.coeff_map, PowerSeries.coeff_map,
    PowerSeries.coeff_mk]
  exact expectationMap_groundAlgHom (k := k) A _

end Wick

/-! ## The moments of the formal Gaussian expectation -/

section Moments

open MvPolynomial

variable {Symbol : Type u} {k : Type*} [Field k]

/-- A polynomial *avoids* a location when neither `φ_λ` nor `φ̄_λ` is among its variables. -/
def Avoids (l : GroundLocation Symbol) (p : MvPolynomial (GroundItem Symbol) k) : Prop :=
  l.literal .pos ∉ p.vars ∧ l.literal .neg ∉ p.vars

theorem Avoids.mul {l : GroundLocation Symbol} {p q : MvPolynomial (GroundItem Symbol) k}
    (hp : Avoids l p) (hq : Avoids l q) : Avoids l (p * q) := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
  · rcases Finset.mem_union.1 (vars_mul p q h) with h' | h'
    · first | exact hp.1 h' | exact hp.2 h'
    · first | exact hq.1 h' | exact hq.2 h'

theorem Avoids.prod {ι : Type*} {l : GroundLocation Symbol} (s : Finset ι)
    (f : ι → MvPolynomial (GroundItem Symbol) k) (hf : ∀ i ∈ s, Avoids l (f i)) :
    Avoids l (∏ i ∈ s, f i) := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
  · obtain ⟨i, hi, h'⟩ := Finset.mem_biUnion.1 (vars_prod f h)
    first | exact (hf i hi).1 h' | exact (hf i hi).2 h'

theorem Avoids.of_keepsVars {l : GroundLocation Symbol} {p : MvPolynomial (GroundItem Symbol) k}
    {T : Module.End k (MvPolynomial (GroundItem Symbol) k)} (hT : KeepsVars T) (hp : Avoids l p) :
    Avoids l (T p) :=
  ⟨fun h => hp.1 (hT p h), fun h => hp.2 (hT p h)⟩

/-- `φ_μ^a φ̄_μ^b`. -/
noncomputable abbrev pairMonomial (μ : GroundLocation Symbol) (a b : ℕ) :
    MvPolynomial (GroundItem Symbol) k :=
  X (μ.literal .pos) ^ a * X (μ.literal .neg) ^ b

theorem mem_vars_pairMonomial {μ : GroundLocation Symbol} {a b : ℕ} {x : GroundItem Symbol}
    (h : x ∈ (pairMonomial (k := k) μ a b).vars) :
    x = μ.literal .pos ∨ x = μ.literal .neg := by
  classical
  rcases Finset.mem_union.1 (vars_mul _ _ h) with h' | h'
  · exact Or.inl (Finset.mem_singleton.1 (vars_X_subset ((vars_pow _ _) h')))
  · exact Or.inr (Finset.mem_singleton.1 (vars_X_subset ((vars_pow _ _) h')))

theorem avoids_pairMonomial {l μ : GroundLocation Symbol} (h : l ≠ μ) (a b : ℕ) :
    Avoids l (pairMonomial (k := k) μ a b) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩ <;>
  · rcases mem_vars_pairMonomial hx with h' | h' <;>
    exact h (GroundLocation.literal_eq_literal_iff.1 h').2

/-- `∂²/∂φ_λ ∂φ̄_λ` is linear over the polynomials that avoid `λ`. -/
theorem pairLaplacian_mul_left {l : GroundLocation Symbol} {q : MvPolynomial (GroundItem Symbol) k}
    (hq : Avoids l q) (r : MvPolynomial (GroundItem Symbol) k) :
    pairLaplacian l (q * r) = q * pairLaplacian l r := by
  simp only [pairLaplacian_apply, pderiv_mul, pderiv_eq_zero_of_notMem_vars hq.1,
    pderiv_eq_zero_of_notMem_vars hq.2, zero_mul, zero_add]

theorem pow_pairLaplacian_mul_left {l : GroundLocation Symbol}
    {q : MvPolynomial (GroundItem Symbol) k} (hq : Avoids l q)
    (r : MvPolynomial (GroundItem Symbol) k) (n : ℕ) :
    (pairLaplacian l ^ n) (q * r) = q * (pairLaplacian l ^ n) r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, pairLaplacian_mul_left hq,
      mul_apply_eq_comp]

theorem locExp_pairLaplacian_mul_left {l : GroundLocation Symbol}
    {q : MvPolynomial (GroundItem Symbol) k} (hq : Avoids l q)
    (r : MvPolynomial (GroundItem Symbol) k) :
    locExp (pairLaplacian l) (q * r) = q * locExp (pairLaplacian l) r := by
  obtain ⟨n, hn⟩ := locallyNilpotent_pairLaplacian (k := k) l r
  rw [locExp_apply (locallyNilpotent_pairLaplacian l) (n := n)
      (by rw [pow_pairLaplacian_mul_left hq, hn, mul_zero]),
    locExp_apply (locallyNilpotent_pairLaplacian l) hn, expSum, expSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [pow_pairLaplacian_mul_left hq, mul_smul_comm]

theorem pairLaplacian_pairMonomial (l : GroundLocation Symbol) (a b : ℕ) :
    pairLaplacian l (pairMonomial (k := k) l a b) =
      ((a * b : ℕ) : MvPolynomial (GroundItem Symbol) k) * pairMonomial l (a - 1) (b - 1) := by
  have hne : l.literal .pos ≠ l.literal .neg :=
    GroundLocation.literal_ne_literal (by decide) l l
  simp only [pairLaplacian_apply, pairMonomial, pderiv_mul, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne hne, pderiv_X_of_ne hne.symm, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, Nat.cast_mul]
  have h : pderiv (l.literal .pos) ((b : MvPolynomial (GroundItem Symbol) k)) = 0 := by
    rw [← map_natCast (C (σ := GroundItem Symbol)) b]
    exact pderiv_C
  simp only [h, zero_mul, mul_zero, add_zero]
  ring

theorem pow_pairLaplacian_pairMonomial (l : GroundLocation Symbol) (a b n : ℕ) :
    (pairLaplacian l ^ n) (pairMonomial (k := k) l a b) =
      ((a.descFactorial n * b.descFactorial n : ℕ) : MvPolynomial (GroundItem Symbol) k) *
        pairMonomial l (a - n) (b - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, ← nsmul_eq_mul, map_nsmul, pairLaplacian_pairMonomial,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.sub_sub, Nat.sub_sub]
    congr 2
    ring

/-- **The moment at one location**: `(e^{∂²/∂φ ∂φ̄} φ^a φ̄^b)|_{φ = φ̄ = 0} = δ_{ab} a!`. -/
theorem groundEval_locExp_pairLaplacian [CharZero k] {A : Set Symbol} {l : GroundLocation Symbol}
    (hl : l.1 ∈ A) (a b : ℕ) :
    groundEval A (locExp (pairLaplacian l) (pairMonomial (k := k) l a b)) =
      C (if a = b then (a.factorial : k) else 0) := by
  rw [locExp_apply (locallyNilpotent_pairLaplacian l) (n := a + 1)
      (by rw [pow_pairLaplacian_pairMonomial, Nat.descFactorial_eq_zero_iff_lt.2 (by omega),
        zero_mul, Nat.cast_zero, zero_mul]),
    expSum, map_sum]
  simp only [map_smul, pow_pairLaplacian_pairMonomial, map_mul, map_natCast, pairMonomial, map_pow,
    groundEval_X_literal hl]
  rw [Finset.sum_eq_single_of_mem a (Finset.self_mem_range_succ a) fun i hi hia => by
    rw [zero_pow (by have := Finset.mem_range.1 hi; omega), zero_mul, mul_zero, smul_zero]]
  rw [Nat.sub_self, pow_zero, one_mul, Nat.descFactorial_self, smul_eq_C_mul, ← map_natCast C]
  by_cases hab : a = b
  · subst hab
    rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self, ite_eq_left rfl, ← C_mul]
    congr 1
    have : (a.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
    push_cast
    field_simp
  · rw [ite_eq_right hab, map_zero]
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · rw [zero_pow (by omega), mul_zero, mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h, mul_zero, Nat.cast_zero, map_zero, zero_mul,
        mul_zero]

end Moments

section MomentsU

open MvPolynomial

variable {Symbol : Type u} {k : Type*} [Field k]

/-- On a polynomial `q` that avoids every location of a finite set `U`, times
`∏_{λ ∈ U} φ_λ^{a_λ} φ̄_λ^{b_λ}`, the exponential of `∑_{λ ∈ U} ∂²/∂φ_λ ∂φ̄_λ` acts location by
location. -/
theorem locExp_laplacianOn_mul_prod [CharZero k] (U : Finset (GroundLocation Symbol))
    (a b : GroundLocation Symbol → ℕ) (q : MvPolynomial (GroundItem Symbol) k)
    (hq : ∀ l ∈ U, Avoids l q) :
    locExp (laplacianOn U) (q * ∏ l ∈ U, pairMonomial (k := k) l (a l) (b l)) =
      q * ∏ l ∈ U, locExp (pairLaplacian l) (pairMonomial l (a l) (b l)) := by
  classical
  induction U using Finset.induction_on generalizing q with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    exact locExp_apply_of_apply_eq_zero (locallyNilpotent_laplacianOn ∅) (by simp [laplacianOn])
  | insert μ U hμ ih =>
    have hL : laplacianOn (insert μ U) = pairLaplacian μ + laplacianOn (k := k) U := by
      rw [laplacianOn, Finset.sum_insert hμ]
      rfl
    have hne : ∀ l ∈ U, l ≠ μ := fun l hl h => hμ (h ▸ hl)
    have hq' : ∀ l ∈ U, Avoids l (q * pairMonomial (k := k) μ (a μ) (b μ)) := fun l hl =>
      (hq l (Finset.mem_insert_of_mem hl)).mul (avoids_pairMonomial (hne l hl) _ _)
    have hP : Avoids μ
        (q * ∏ l ∈ U, locExp (pairLaplacian l) (pairMonomial (k := k) l (a l) (b l))) :=
      (hq μ (Finset.mem_insert_self μ U)).mul (Avoids.prod U _ fun l hl =>
        Avoids.of_keepsVars ((keepsVars_pairLaplacian l).locExp (locallyNilpotent_pairLaplacian l))
          (avoids_pairMonomial (hne l hl).symm _ _))
    rw [hL, locExp_add_of_commute (locallyNilpotent_pairLaplacian μ)
      (locallyNilpotent_laplacianOn U) (commute_pairLaplacian_laplacianOn μ U), mul_apply_eq_comp,
      Finset.prod_insert hμ, Finset.prod_insert hμ, ← mul_assoc, ih _ hq',
      show q * pairMonomial μ (a μ) (b μ) *
          ∏ l ∈ U, locExp (pairLaplacian l) (pairMonomial (k := k) l (a l) (b l)) =
        (q * ∏ l ∈ U, locExp (pairLaplacian l) (pairMonomial (k := k) l (a l) (b l))) *
          pairMonomial μ (a μ) (b μ) by ring,
      locExp_pairLaplacian_mul_left hP]
    ring

/-- `e^{Δ_A}` on a polynomial whose locations on `A` lie in `U` is `e^{∑_{λ ∈ U} ∂²/∂φ_λ ∂φ̄_λ}`. -/
theorem locExp_groundLaplacian_eq {A : Set Symbol} {U : Finset (GroundLocation Symbol)}
    (hUA : ∀ l ∈ U, l.1 ∈ A) {p : MvPolynomial (GroundItem Symbol) k}
    (hU : ∀ l : GroundLocation Symbol, l.1 ∈ A → l.literal .pos ∈ p.vars → l ∈ U) :
    locExp (groundLaplacian A) p = locExp (laplacianOn U) p := by
  refine locExp_apply_congr (locallyNilpotent_groundLaplacian A) (locallyNilpotent_laplacianOn U)
    fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp,
      groundLaplacian_eq_laplacianOn hUA fun l hl hv =>
        hU l hl ((keepsVars_laplacianOn U).pow n p hv)]

/-- **Theorem 7.2** (Wick), the second display, on the polynomials: for a finite set `U` of
locations on `A` and a polynomial `q` with no literal on `A` among its variables,
`(e^{Δ_A} q ∏_{λ ∈ U} φ_λ^{a_λ} φ̄_λ^{b_λ})|_{φ = φ̄ = 0} = q ∏_{λ ∈ U} δ_{a_λ b_λ} a_λ!`. -/
theorem groundEval_locExp_groundLaplacian_moment [CharZero k] {A : Set Symbol}
    {U : Finset (GroundLocation Symbol)} (hUA : ∀ l ∈ U, l.1 ∈ A) (a b : GroundLocation Symbol → ℕ)
    {q : MvPolynomial (GroundItem Symbol) k} (hq : ∀ x ∈ q.vars, ¬ IsLiteralOn A x.1) :
    groundEval A (locExp (groundLaplacian A) (q * ∏ l ∈ U, pairMonomial l (a l) (b l))) =
      C (∏ l ∈ U, if a l = b l then ((a l).factorial : k) else 0) * q := by
  classical
  have hqU : ∀ l ∈ U, Avoids l q := fun l hl =>
    ⟨fun h => hq _ h (isLiteralOn_literal.2 (hUA l hl)),
      fun h => hq _ h (isLiteralOn_literal.2 (hUA l hl))⟩
  rw [locExp_groundLaplacian_eq hUA (U := U) fun l hl hv => ?_,
    locExp_laplacianOn_mul_prod U a b q hqU, map_mul, map_prod, groundEval_of_forall_vars hq,
    Finset.prod_congr rfl fun l hl => groundEval_locExp_pairLaplacian (hUA l hl) (a l) (b l),
    ← map_prod, mul_comm]
  rcases Finset.mem_union.1 (vars_mul _ _ hv) with h | h
  · exact absurd (isLiteralOn_literal.2 hl) (hq _ h)
  · obtain ⟨l', hl', h'⟩ := Finset.mem_biUnion.1 (vars_prod _ h)
    rcases mem_vars_pairMonomial h' with h'' | h''
    · exact (GroundLocation.literal_eq_literal_iff.1 h'').2 ▸ hl'
    · exact absurd (GroundLocation.literal_eq_literal_iff.1 h'').1 (by decide)

end MomentsU

/-! ## The second display on ground configurations -/

section GroundMoments

open MvPolynomial

variable {Symbol : Type u} {k : Type*} [Field k]

/-- **Theorem 7.2** (Wick), the second display: for a finite set `U` of locations on `A` and a
ground configuration `K` with no literal on `A`,
`E_A[K ∏_{λ ∈ U} φ_λ^{a_λ} φ̄_λ^{b_λ}] = K ∏_{λ ∈ U} δ_{a_λ b_λ} a_λ!`. -/
theorem expectationMap_ground_moment [CharZero k] (A : Set Symbol)
    {U : Finset (GroundLocation Symbol)} (hUA : ∀ l ∈ U, l.1 ∈ A)
    (a b : GroundLocation Symbol → ℕ) {K : Configuration Symbol}
    (hK : K.Ground) (hKA : K.Free A) :
    expectationMap k A (MonoidAlgebra.single K 1 *
        ∏ l ∈ U, MonoidAlgebra.single (mk [(l.literal .pos).1]) 1 ^ a l *
          MonoidAlgebra.single (mk [(l.literal .neg).1]) 1 ^ b l) =
      (∏ l ∈ U, if a l = b l then ((a l).factorial : k) else 0) • MonoidAlgebra.single K 1 := by
  obtain ⟨m, rfl⟩ := ground_iff_exists.1 hK
  have hq : ∀ x ∈ ((m.map X).prod : MvPolynomial (GroundItem Symbol) k).vars,
      ¬ IsLiteralOn A x.1 := fun x hx =>
    free_groundConfiguration.1 hKA x (mem_of_mem_vars_multiset_prod_X hx)
  have hg : MonoidAlgebra.single (groundConfiguration m) (1 : k) *
      ∏ l ∈ U, MonoidAlgebra.single (mk [(l.literal .pos).1]) 1 ^ a l *
        MonoidAlgebra.single (mk [(l.literal .neg).1]) 1 ^ b l =
      groundAlgHom k Symbol ((m.map X).prod * ∏ l ∈ U, pairMonomial l (a l) (b l)) := by
    rw [map_mul, map_prod, groundAlgHom_multiset_prod_X]
    simp only [pairMonomial, map_mul, map_pow, groundAlgHom_X]
  rw [hg, expectationMap_groundAlgHom, groundEval_locExp_groundLaplacian_moment hUA a b hq,
    ← smul_eq_C_mul, map_smul, groundAlgHom_multiset_prod_X]

end GroundMoments

end Contraction
