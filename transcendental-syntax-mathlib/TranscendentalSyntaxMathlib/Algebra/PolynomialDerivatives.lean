import Mathlib.Algebra.MvPolynomial.PDeriv
import TranscendentalSyntaxMathlib.Algebra.Exponential

/-!
# Partial derivatives of polynomials: variables, degrees and local nilpotence

General facts on the polynomials `MvPolynomial σ R` over a commutative semiring `R`, and over a
field `k` from `KeepsVars` on, used for the Laplacians of Wick's theorem
(`Lists/ConfigurationAlgebra/GroundConfigurations.lean` and `Lists/ConfigurationAlgebra/Wick.lean`).

* `pderiv_prod_X`: the product rule for a product of indeterminates: `∂_x ∏_{i ∈ s} X_{e i}` is the
  sum, over the `j ∈ s` with `e j = x`, of the product of the `X_{e i}` with `i ∈ s` other than
  `j`.
* `vars_pderiv_subset`: a partial derivative has no variable that the polynomial does not have.
  `vars_smul_subset`: neither has a scalar multiple.
* `KeepsVars T`: the operator `T` creates no variable. Partial derivatives keep the variables
  (`keepsVars_pderiv`), and so do products, powers and finite sums of operators that keep them
  and the exponential of a locally nilpotent one (`KeepsVars.mul`, `KeepsVars.pow`,
  `KeepsVars.sum`, `KeepsVars.locExp`).
* `LowersDegree T`: the operator `T` lowers the total degree of every polynomial that it does not
  send to `0`. Such an operator is locally nilpotent (`LowersDegree.locallyNilpotent`). A nonzero
  partial derivative has a smaller total degree (`totalDegree_pderiv_lt`), so partial derivatives
  lower the degree (`lowersDegree_pderiv`), and so do products and finite sums of operators that
  lower it (`LowersDegree.mul`, `LowersDegree.sum`).
* `commute_pderiv_toLinearMap`: partial derivatives commute, as linear maps. This restates
  Mathlib's `MvPolynomial.pderiv_comm` and `MvPolynomial.commute_pderiv` as `Commute` in
  `Module.End`.

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`: `expSum`,
`LocallyNilpotent`, `locExp` and `locExp_apply` (`Exponential.lean`). No core declaration is used.
-/

namespace Contraction

section Derivatives

open MvPolynomial

/-- The product rule for a product of indeterminates. -/
theorem pderiv_prod_X {σ R ι : Type*} [CommSemiring R] [DecidableEq σ] [DecidableEq ι]
    (e : ι → σ) (s : Finset ι) (x : σ) :
    pderiv x (∏ i ∈ s, (X (e i) : MvPolynomial σ R)) =
      ∑ j ∈ s with e j = x, ∏ i ∈ s.erase j, X (e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have key : ∀ j ∈ s.filter (fun j => e j = x),
        X (e a) * ∏ i ∈ s.erase j, (X (e i) : MvPolynomial σ R) =
        ∏ i ∈ (insert a s).erase j, X (e i) := fun j hj => by
      have hja : a ≠ j := fun h => ha (h ▸ (Finset.mem_filter.1 hj).1)
      rw [Finset.erase_insert_of_ne hja,
        Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h)]
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.mul_sum, Finset.sum_congr rfl key,
      Finset.filter_insert]
    by_cases hx : e a = x
    · rw [ite_eq_left hx, Finset.sum_insert fun h => ha (Finset.mem_filter.1 h).1, hx,
        pderiv_X_self, one_mul, Finset.erase_insert ha]
    · rw [ite_eq_right hx, pderiv_X_of_ne hx, zero_mul, zero_add]

/-- The variables of a partial derivative are variables of the polynomial. -/
theorem vars_pderiv_subset {σ R : Type*} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).vars ⊆ p.vars := by
  classical
  intro j hj
  obtain ⟨d, hd, hjd⟩ := (MvPolynomial.mem_vars_iff_mem_support j).1 hj
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  refine (MvPolynomial.mem_vars_iff_mem_support j).2
    ⟨d + Finsupp.single i 1, MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hd), ?_⟩
  rw [Finsupp.mem_support_iff] at hjd ⊢
  rw [add_apply]
  omega

end Derivatives

/-! ## Variables and degrees under derivatives -/

section Degrees

open MvPolynomial

variable {σ : Type*} {k : Type*} [Field k]

/-- An operator on polynomials that creates no variable. -/
def KeepsVars (T : Module.End k (MvPolynomial σ k)) : Prop := ∀ p, (T p).vars ⊆ p.vars

theorem keepsVars_pderiv (i : σ) :
    KeepsVars (pderiv i : Derivation k (MvPolynomial σ k) _).toLinearMap :=
  fun p => vars_pderiv_subset i p

theorem KeepsVars.mul {T T' : Module.End k (MvPolynomial σ k)} (hT : KeepsVars T)
    (hT' : KeepsVars T') : KeepsVars (T * T') :=
  fun p => (hT (T' p)).trans (hT' p)

theorem KeepsVars.pow {T : Module.End k (MvPolynomial σ k)} (hT : KeepsVars T) (n : ℕ) :
    KeepsVars (T ^ n) := by
  induction n with
  | zero => exact fun p => le_of_eq (by rw [pow_zero]; rfl)
  | succ n ih => rw [pow_succ]; exact ih.mul hT

theorem KeepsVars.sum {ι : Type*} (s : Finset ι) (T : ι → Module.End k (MvPolynomial σ k))
    (hT : ∀ i ∈ s, KeepsVars (T i)) : KeepsVars (∑ i ∈ s, T i) := by
  classical
  intro p
  rw [LinearMap.sum_apply]
  exact Finset.Subset.trans (vars_sum_subset _ _) (Finset.biUnion_subset.2 fun i hi => hT i hi p)

theorem vars_smul_subset (c : k) (p : MvPolynomial σ k) : (c • p).vars ⊆ p.vars := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [smul_eq_C_mul, vars_C_mul c hc]

theorem KeepsVars.locExp {T : Module.End k (MvPolynomial σ k)} (hT : KeepsVars T)
    (hTn : LocallyNilpotent T) : KeepsVars (locExp T) := by
  classical
  intro p
  obtain ⟨n, hn⟩ := hTn p
  rw [locExp_apply hTn hn, expSum]
  exact Finset.Subset.trans (vars_sum_subset _ _)
    (Finset.biUnion_subset.2 fun i _ => (vars_smul_subset _ _).trans (hT.pow i p))

/-- An operator on polynomials that lowers the total degree of what it does not kill. -/
def LowersDegree (T : Module.End k (MvPolynomial σ k)) : Prop :=
  ∀ p, T p ≠ 0 → (T p).totalDegree < p.totalDegree

theorem LowersDegree.locallyNilpotent {T : Module.End k (MvPolynomial σ k)}
    (hT : LowersDegree T) : LocallyNilpotent T := by
  have key : ∀ n p, p.totalDegree < n → (T ^ n) p = 0 := by
    intro n
    induction n with
    | zero => intro p hp; omega
    | succ n ih =>
      intro p hp
      rw [pow_succ, mul_apply_eq_comp]
      by_cases h : T p = 0
      · rw [h, map_zero]
      · exact ih _ (by have := hT p h; omega)
  exact fun p => ⟨_, key _ p (Nat.lt_succ_self _)⟩

theorem totalDegree_pderiv_lt {i : σ} {p : MvPolynomial σ k} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have h' := le_totalDegree (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm))
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at h'
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.2 h
  have hpos : 0 < p.totalDegree := by have := key m₀ hm₀; omega
  rw [totalDegree, Finset.sup_lt_iff hpos]
  intro m hm
  have := key m hm
  omega

theorem lowersDegree_pderiv (i : σ) :
    LowersDegree (pderiv i : Derivation k (MvPolynomial σ k) _).toLinearMap :=
  fun _ h => totalDegree_pderiv_lt h

theorem LowersDegree.mul {T T' : Module.End k (MvPolynomial σ k)} (hT : LowersDegree T)
    (hT' : LowersDegree T') : LowersDegree (T * T') := by
  intro p h
  rw [mul_apply_eq_comp] at h ⊢
  have h' : T' p ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  exact (hT _ h).trans (hT' p h')

theorem LowersDegree.sum {ι : Type*} (s : Finset ι) (T : ι → Module.End k (MvPolynomial σ k))
    (hT : ∀ i ∈ s, LowersDegree (T i)) : LowersDegree (∑ i ∈ s, T i) := by
  intro p h
  rw [LinearMap.sum_apply] at h ⊢
  obtain ⟨i, hi, hTi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hlt := hT i hi p hTi
  refine lt_of_le_of_lt (totalDegree_finsetSum_le (d := p.totalDegree - 1) fun j hj => ?_)
    (by omega)
  by_cases hj' : T j p = 0
  · rw [hj', totalDegree_zero]
    exact Nat.zero_le _
  · have := hT j hj p hj'
    omega

/-- Partial derivatives commute, as linear maps: `MvPolynomial.pderiv_comm` as `Commute` in
`Module.End`. -/
theorem commute_pderiv_toLinearMap (i j : σ) :
    Commute (pderiv i : Derivation k (MvPolynomial σ k) _).toLinearMap (pderiv j).toLinearMap :=
  LinearMap.ext fun p => pderiv_comm i j p

end Degrees

end Contraction
