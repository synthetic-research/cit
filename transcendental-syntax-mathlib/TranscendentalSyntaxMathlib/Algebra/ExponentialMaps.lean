import Mathlib.Algebra.Algebra.Basic
import TranscendentalSyntaxMathlib.Algebra.Exponential

/-!
# Exponentials along linear maps and restricted scalars

The exponential `e^D` of a locally nilpotent operator (`Exponential.lean`) along linear maps and
under restriction of scalars. Paper II (Algebra) reads its matching identity and contraction
correspondence for marks in `k[τ]` through the field of fractions `k(τ)`
(`ContractionSystems/PolynomialMarks.lean`), and the list model compares its operators with those
of a linear contraction system (`Lists/ConfigurationAlgebra/ForgetPositions.lean`).

* `pow_apply_intertwine`: a linear map that intertwines two operators intertwines their powers.
* `locExp_intertwine`: a linear map that intertwines two locally nilpotent operators intertwines
  their exponentials.
* `LocallyNilpotent.of_injective`: an operator that an injective linear map intertwines with a
  locally nilpotent operator is locally nilpotent.
* `restrictScalars_pow_apply`: an operator over a ring `R`, read over `k`, has the same powers.
* `LocallyNilpotent.restrictScalars` and `locExp_restrictScalars`: an operator over a field `L`
  that contains `k`, read over `k`, is locally nilpotent when it is over `L`, and then has the
  same exponential.

The package declarations used are `LocallyNilpotent`, `expSum`, `locExp` and `locExp_apply`
(`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`). No core declaration is used.
-/

namespace Contraction

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- A linear map that intertwines two operators intertwines their powers. -/
theorem pow_apply_intertwine (φ : V →ₗ[k] W) {D : Module.End k V} {D' : Module.End k W}
    (h : φ ∘ₗ D = D' ∘ₗ φ) (n : ℕ) (x : V) : φ ((D ^ n) x) = (D' ^ n) (φ x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih,
      ← LinearMap.comp_apply, h, LinearMap.comp_apply]

/-- A linear map that intertwines two locally nilpotent operators intertwines their
exponentials. -/
theorem locExp_intertwine (φ : V →ₗ[k] W) {D : Module.End k V} {D' : Module.End k W}
    (hD : LocallyNilpotent D) (hD' : LocallyNilpotent D') (h : φ ∘ₗ D = D' ∘ₗ φ) (x : V) :
    φ (locExp D x) = locExp D' (φ x) := by
  obtain ⟨n, hn⟩ := hD x
  rw [locExp_apply hD hn,
    locExp_apply hD' (n := n) (by rw [← pow_apply_intertwine φ h, hn, map_zero]), expSum,
    expSum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, pow_apply_intertwine φ h]

/-- An operator that an injective linear map intertwines with a locally nilpotent operator is
locally nilpotent. -/
theorem LocallyNilpotent.of_injective (φ : V →ₗ[k] W) (hφ : Function.Injective φ)
    {D : Module.End k V} {D' : Module.End k W} (hD' : LocallyNilpotent D')
    (h : φ ∘ₗ D = D' ∘ₗ φ) : LocallyNilpotent D := fun x => by
  obtain ⟨n, hn⟩ := hD' (φ x)
  exact ⟨n, hφ (by rw [pow_apply_intertwine φ h, hn, map_zero])⟩

/-- The powers of an operator over a ring `R`, read as a `k`-linear operator, are its powers. -/
theorem restrictScalars_pow_apply {R : Type*} [Semiring R] [Module R W]
    [LinearMap.CompatibleSMul W W k R] (D : Module.End R W) (n : ℕ) (x : W) :
    ((D.restrictScalars k) ^ n) x = (D ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
    rfl

variable {L : Type*} [Field L] [Algebra k L] [Module L W] [IsScalarTower k L W]

/-- An operator over a field `L` that contains `k`, locally nilpotent over `L`, is locally
nilpotent over `k`. -/
theorem LocallyNilpotent.restrictScalars {D : Module.End L W} (hD : LocallyNilpotent D) :
    LocallyNilpotent (D.restrictScalars k) := fun x => by
  obtain ⟨n, hn⟩ := hD x
  exact ⟨n, by rw [restrictScalars_pow_apply, hn]⟩

/-- The exponential over `k` of a locally nilpotent operator over `L` is its exponential over
`L`. -/
theorem locExp_restrictScalars {D : Module.End L W} (hD : LocallyNilpotent D) (x : W) :
    locExp (D.restrictScalars k) x = locExp D x := by
  obtain ⟨n, hn⟩ := hD x
  rw [locExp_apply hD.restrictScalars (n := n) (by rw [restrictScalars_pow_apply, hn]),
    locExp_apply hD hn, expSum, expSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [restrictScalars_pow_apply, ← algebraMap_smul L, map_inv₀, map_natCast]

end Contraction
