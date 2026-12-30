import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.GroundConfigurations

/-!
# The ground Laplacian against the literals

Paper II (Algebra) at main 34894defa, Section 7.1: the commutation relations with the literals of
`e^{Δ_A}`, the exponential of the Laplacian in the formal Gaussian expectation of Theorem 7.2
(ALG-097), *Wick*, the expectation being the evaluation after it. They are tools for a Lean proof
of Theorem 7.6 (ALG-099), *Determinant and execution formula*, on the ground algebra, other than
the paper's proof through Lemma 7.7. Here `Δ_A = ∑_{λ on A} ∂²/∂φ_λ ∂φ̄_λ` (`groundLaplacian`),
`φ_λ = [λ⁺]` and `φ̄_λ = [λ⁻]`.

* `groundLaplacian_X_neg_mul` and `groundLaplacian_X_pos_mul`:
  `Δ_A (φ̄_λ p) = φ̄_λ Δ_A p + [λ on A] ∂p/∂φ_λ` and `Δ_A (φ_λ p) = φ_λ Δ_A p + [λ on A] ∂p/∂φ̄_λ`,
  from the same at one location (`pairLaplacian_X_neg_mul`, `pairLaplacian_X_pos_mul`) and on a
  finite set of locations (`laplacianOn_X_neg_mul`, `laplacianOn_X_pos_mul`), through
  `groundLaplacian_eq_laplacianOn_insert`; as operators, `groundLaplacian_mul_mulLeft_neg` and
  `groundLaplacian_mul_mulLeft_pos`.
* The partial derivatives commute with `Δ_A` (`pairLaplacian_pderiv`, `groundLaplacian_pderiv`,
  `commute_pderiv_groundLaplacian`), so, over a field of characteristic `0`, `e^{Δ_A}` moves past
  a literal by `locExp_mul_of_commutator`:
  `e^{Δ_A} (φ̄_λ p) = φ̄_λ e^{Δ_A} p + [λ on A] ∂(e^{Δ_A} p)/∂φ_λ` and
  `e^{Δ_A} (φ_λ p) = φ_λ e^{Δ_A} p + [λ on A] ∂(e^{Δ_A} p)/∂φ̄_λ`
  (`locExp_groundLaplacian_X_neg_mul`, `locExp_groundLaplacian_X_pos_mul`; as operators,
  `locExp_groundLaplacian_mul_mulLeft_neg` and `locExp_groundLaplacian_mul_mulLeft_pos`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`GroundItem`, `GroundLocation`, `GroundLocation.literal`, `GroundLocation.literal_injective`,
`GroundLocation.literal_ne_literal`, `groundLaplacian`, `groundLaplacian_eq_laplacianOn`,
`laplacianOn`, `locallyNilpotent_groundLaplacian`, `locationsOn`, `mem_locationsOn`,
`pairLaplacian` and `pairLaplacian_apply` (`GroundConfigurations.lean`); and from
`TranscendentalSyntaxMathlib/Algebra/`: `locExp` and `locExp_mul_of_commutator`
(`Exponential.lean`). The core declarations used are `Sign.neg` and `Sign.pos`.
-/

namespace Contraction

open Finset MvPolynomial

universe u

variable {Symbol : Type u} {k : Type*} [Field k]

/-! ## The Laplacians against a literal -/

/-- At one location `m`: `∂²/∂φ_m ∂φ̄_m (φ̄_λ p) = φ̄_λ ∂²/∂φ_m ∂φ̄_m p + [m = λ] ∂p/∂φ_λ`. -/
theorem pairLaplacian_X_neg_mul [DecidableEq (GroundLocation Symbol)]
    (m l : GroundLocation Symbol) (p : MvPolynomial (GroundItem Symbol) k) :
    pairLaplacian m (X (l.literal .neg) * p) =
      X (l.literal .neg) * pairLaplacian m p + if m = l then pderiv (l.literal .pos) p else 0 := by
  have hne : l.literal .neg ≠ m.literal .pos := GroundLocation.literal_ne_literal (by decide) l m
  rw [pairLaplacian_apply, pairLaplacian_apply, pderiv_mul, map_add, pderiv_mul, pderiv_mul,
    pderiv_X_of_ne hne, zero_mul, zero_add]
  by_cases hml : m = l
  · subst hml
    simp [add_comm]
  · have hne' : l.literal .neg ≠ m.literal .neg := fun h =>
      hml (GroundLocation.literal_injective _ h).symm
    simp [pderiv_X_of_ne hne', hml]

/-- At one location `m`: `∂²/∂φ_m ∂φ̄_m (φ_λ p) = φ_λ ∂²/∂φ_m ∂φ̄_m p + [m = λ] ∂p/∂φ̄_λ`. -/
theorem pairLaplacian_X_pos_mul [DecidableEq (GroundLocation Symbol)]
    (m l : GroundLocation Symbol) (p : MvPolynomial (GroundItem Symbol) k) :
    pairLaplacian m (X (l.literal .pos) * p) =
      X (l.literal .pos) * pairLaplacian m p + if m = l then pderiv (l.literal .neg) p else 0 := by
  have hne : l.literal .pos ≠ m.literal .neg := GroundLocation.literal_ne_literal (by decide) l m
  rw [pairLaplacian_apply, pairLaplacian_apply, pderiv_mul, pderiv_X_of_ne hne, zero_mul,
    zero_add, pderiv_mul]
  by_cases hml : m = l
  · subst hml
    simp [add_comm]
  · have hne' : l.literal .pos ≠ m.literal .pos := fun h =>
      hml (GroundLocation.literal_injective _ h).symm
    simp [pderiv_X_of_ne hne', hml]

/-- The partial derivatives commute with the Laplacian at one location. -/
theorem pairLaplacian_pderiv (m : GroundLocation Symbol) (i : GroundItem Symbol)
    (p : MvPolynomial (GroundItem Symbol) k) :
    pairLaplacian m (pderiv i p) = pderiv i (pairLaplacian m p) := by
  rw [pairLaplacian_apply, pairLaplacian_apply, pderiv_comm (m.literal .neg) i,
    pderiv_comm (m.literal .pos) i]

/-- On a finite set `U` of locations: `Δ_U (φ̄_λ p) = φ̄_λ Δ_U p + [λ ∈ U] ∂p/∂φ_λ`. -/
theorem laplacianOn_X_neg_mul [DecidableEq (GroundLocation Symbol)]
    (U : Finset (GroundLocation Symbol)) (l : GroundLocation Symbol)
    (p : MvPolynomial (GroundItem Symbol) k) :
    laplacianOn U (X (l.literal .neg) * p) =
      X (l.literal .neg) * laplacianOn U p + if l ∈ U then pderiv (l.literal .pos) p else 0 := by
  simp only [laplacianOn, LinearMap.sum_apply, pairLaplacian_X_neg_mul, sum_add_distrib, mul_sum,
    sum_ite_eq']

/-- On a finite set `U` of locations: `Δ_U (φ_λ p) = φ_λ Δ_U p + [λ ∈ U] ∂p/∂φ̄_λ`. -/
theorem laplacianOn_X_pos_mul [DecidableEq (GroundLocation Symbol)]
    (U : Finset (GroundLocation Symbol)) (l : GroundLocation Symbol)
    (p : MvPolynomial (GroundItem Symbol) k) :
    laplacianOn U (X (l.literal .pos) * p) =
      X (l.literal .pos) * laplacianOn U p + if l ∈ U then pderiv (l.literal .neg) p else 0 := by
  simp only [laplacianOn, LinearMap.sum_apply, pairLaplacian_X_pos_mul, sum_add_distrib, mul_sum,
    sum_ite_eq']

open Classical in
/-- `Δ_A` is, on `q`, the Laplacian on the locations on `A` of `p` and of `λ`, when each location
of a positive literal of `q` is one of `p` or `λ`. -/
theorem groundLaplacian_eq_laplacianOn_insert (A : Set Symbol) (l : GroundLocation Symbol)
    (p : MvPolynomial (GroundItem Symbol) k) {q : MvPolynomial (GroundItem Symbol) k}
    (hq : ∀ m : GroundLocation Symbol, m.literal .pos ∈ q.vars →
      m.literal .pos ∈ p.vars ∨ m = l) :
    groundLaplacian A q = laplacianOn ((insert l (locationsOn A p)).filter fun m => m.1 ∈ A) q :=
  groundLaplacian_eq_laplacianOn (fun _ hm => (mem_filter.1 hm).2) fun m hm hv =>
    mem_filter.2 ⟨(hq m hv).elim (fun h => mem_insert_of_mem (mem_locationsOn.2 ⟨hm, h⟩))
      fun h => by rw [h]; exact mem_insert_self _ _, hm⟩

open Classical in
/-- `Δ_A (φ̄_λ p) = φ̄_λ Δ_A p + [λ on A] ∂p/∂φ_λ`. -/
theorem groundLaplacian_X_neg_mul (A : Set Symbol) (l : GroundLocation Symbol)
    (p : MvPolynomial (GroundItem Symbol) k) :
    groundLaplacian A (X (l.literal .neg) * p) =
      X (l.literal .neg) * groundLaplacian A p +
        if l.1 ∈ A then pderiv (l.literal .pos) p else 0 := by
  have hq : ∀ m : GroundLocation Symbol, m.literal .pos ∈ (X (l.literal .neg) * p).vars →
      m.literal .pos ∈ p.vars ∨ m = l := fun m hv => by
    rcases mem_union.1 (vars_mul _ _ hv) with h | h
    · rw [vars_X, mem_singleton] at h
      exact absurd h (GroundLocation.literal_ne_literal (by decide) m l)
    · exact Or.inl h
  rw [groundLaplacian_eq_laplacianOn_insert A l p hq,
    groundLaplacian_eq_laplacianOn_insert A l p (q := p) fun _ h => Or.inl h,
    laplacianOn_X_neg_mul]
  by_cases hl : l.1 ∈ A <;> simp [hl]

open Classical in
/-- `Δ_A (φ_λ p) = φ_λ Δ_A p + [λ on A] ∂p/∂φ̄_λ`. -/
theorem groundLaplacian_X_pos_mul (A : Set Symbol) (l : GroundLocation Symbol)
    (p : MvPolynomial (GroundItem Symbol) k) :
    groundLaplacian A (X (l.literal .pos) * p) =
      X (l.literal .pos) * groundLaplacian A p +
        if l.1 ∈ A then pderiv (l.literal .neg) p else 0 := by
  have hq : ∀ m : GroundLocation Symbol, m.literal .pos ∈ (X (l.literal .pos) * p).vars →
      m.literal .pos ∈ p.vars ∨ m = l := fun m hv => by
    rcases mem_union.1 (vars_mul _ _ hv) with h | h
    · rw [vars_X, mem_singleton] at h
      exact Or.inr (GroundLocation.literal_injective _ h)
    · exact Or.inl h
  rw [groundLaplacian_eq_laplacianOn_insert A l p hq,
    groundLaplacian_eq_laplacianOn_insert A l p (q := p) fun _ h => Or.inl h,
    laplacianOn_X_pos_mul]
  by_cases hl : l.1 ∈ A <;> simp [hl]

/-- The partial derivatives commute with `Δ_A`. -/
theorem groundLaplacian_pderiv (A : Set Symbol) (i : GroundItem Symbol)
    (p : MvPolynomial (GroundItem Symbol) k) :
    groundLaplacian A (pderiv i p) = pderiv i (groundLaplacian A p) := by
  classical
  have hUA : ∀ m ∈ locationsOn A p ∪ locationsOn A (pderiv i p), m.1 ∈ A := fun m hm => by
    rcases mem_union.1 hm with h | h <;> exact (mem_locationsOn.1 h).1
  rw [groundLaplacian_eq_laplacianOn hUA
      fun m hm hv => mem_union_right _ (mem_locationsOn.2 ⟨hm, hv⟩),
    groundLaplacian_eq_laplacianOn hUA
      fun m hm hv => mem_union_left _ (mem_locationsOn.2 ⟨hm, hv⟩)]
  simp only [laplacianOn, LinearMap.sum_apply, pairLaplacian_pderiv, map_sum]

/-- The partial derivatives commute with `Δ_A`, as operators. -/
theorem commute_pderiv_groundLaplacian (A : Set Symbol) (i : GroundItem Symbol) :
    Commute (pderiv i).toLinearMap (groundLaplacian (k := k) A) := by
  show (pderiv i).toLinearMap * groundLaplacian A = groundLaplacian A * (pderiv i).toLinearMap
  exact LinearMap.ext fun q => (groundLaplacian_pderiv A i q).symm

open Classical in
/-- `Δ_A φ̄_λ = φ̄_λ Δ_A + [λ on A] ∂/∂φ_λ`, as operators. -/
theorem groundLaplacian_mul_mulLeft_neg (A : Set Symbol) (l : GroundLocation Symbol) :
    groundLaplacian A * LinearMap.mulLeft k (X (l.literal .neg)) =
      LinearMap.mulLeft k (X (l.literal .neg)) * groundLaplacian A +
        if l.1 ∈ A then (pderiv (l.literal .pos)).toLinearMap else 0 := by
  refine LinearMap.ext fun q => ?_
  rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, groundLaplacian_X_neg_mul]
  by_cases hl : l.1 ∈ A <;> simp [hl]

open Classical in
/-- `Δ_A φ_λ = φ_λ Δ_A + [λ on A] ∂/∂φ̄_λ`, as operators. -/
theorem groundLaplacian_mul_mulLeft_pos (A : Set Symbol) (l : GroundLocation Symbol) :
    groundLaplacian A * LinearMap.mulLeft k (X (l.literal .pos)) =
      LinearMap.mulLeft k (X (l.literal .pos)) * groundLaplacian A +
        if l.1 ∈ A then (pderiv (l.literal .neg)).toLinearMap else 0 := by
  refine LinearMap.ext fun q => ?_
  rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, groundLaplacian_X_pos_mul]
  by_cases hl : l.1 ∈ A <;> simp [hl]

/-! ## The exponential against a literal -/

open Classical in
/-- `e^{Δ_A} φ̄_λ = (φ̄_λ + [λ on A] ∂/∂φ_λ) e^{Δ_A}`, as operators. -/
theorem locExp_groundLaplacian_mul_mulLeft_neg [CharZero k] (A : Set Symbol)
    (l : GroundLocation Symbol) :
    locExp (groundLaplacian A) * LinearMap.mulLeft k (X (l.literal .neg)) =
      (LinearMap.mulLeft k (X (l.literal .neg)) +
        if l.1 ∈ A then (pderiv (l.literal .pos)).toLinearMap else 0) *
          locExp (groundLaplacian A) :=
  locExp_mul_of_commutator (locallyNilpotent_groundLaplacian A)
    (groundLaplacian_mul_mulLeft_neg A l)
    (by split_ifs; exacts [commute_pderiv_groundLaplacian A _, Commute.zero_left _])

open Classical in
/-- `e^{Δ_A} φ_λ = (φ_λ + [λ on A] ∂/∂φ̄_λ) e^{Δ_A}`, as operators. -/
theorem locExp_groundLaplacian_mul_mulLeft_pos [CharZero k] (A : Set Symbol)
    (l : GroundLocation Symbol) :
    locExp (groundLaplacian A) * LinearMap.mulLeft k (X (l.literal .pos)) =
      (LinearMap.mulLeft k (X (l.literal .pos)) +
        if l.1 ∈ A then (pderiv (l.literal .neg)).toLinearMap else 0) *
          locExp (groundLaplacian A) :=
  locExp_mul_of_commutator (locallyNilpotent_groundLaplacian A)
    (groundLaplacian_mul_mulLeft_pos A l)
    (by split_ifs; exacts [commute_pderiv_groundLaplacian A _, Commute.zero_left _])

open Classical in
/-- `e^{Δ_A} (φ̄_λ p) = φ̄_λ e^{Δ_A} p + [λ on A] ∂(e^{Δ_A} p)/∂φ_λ`. -/
theorem locExp_groundLaplacian_X_neg_mul [CharZero k] (A : Set Symbol) (l : GroundLocation Symbol)
    (p : MvPolynomial (GroundItem Symbol) k) :
    locExp (groundLaplacian A) (X (l.literal .neg) * p) =
      X (l.literal .neg) * locExp (groundLaplacian A) p +
        if l.1 ∈ A then pderiv (l.literal .pos) (locExp (groundLaplacian A) p) else 0 := by
  have h := LinearMap.congr_fun (locExp_groundLaplacian_mul_mulLeft_neg A l) p
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply] at h
  rw [h]
  by_cases hl : l.1 ∈ A <;> simp [hl]

open Classical in
/-- `e^{Δ_A} (φ_λ p) = φ_λ e^{Δ_A} p + [λ on A] ∂(e^{Δ_A} p)/∂φ̄_λ`. -/
theorem locExp_groundLaplacian_X_pos_mul [CharZero k] (A : Set Symbol) (l : GroundLocation Symbol)
    (p : MvPolynomial (GroundItem Symbol) k) :
    locExp (groundLaplacian A) (X (l.literal .pos) * p) =
      X (l.literal .pos) * locExp (groundLaplacian A) p +
        if l.1 ∈ A then pderiv (l.literal .neg) (locExp (groundLaplacian A) p) else 0 := by
  have h := LinearMap.congr_fun (locExp_groundLaplacian_mul_mulLeft_pos A l) p
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply] at h
  rw [h]
  by_cases hl : l.1 ∈ A <;> simp [hl]

end Contraction
