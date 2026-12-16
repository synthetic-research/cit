import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Regrouping degree and charge

A finitely supported joint degree-charge algebra is a polynomial
algebra over the charge algebra. Use Mathlib's existing currying
and polynomial equivalences, followed by polynomial inclusion.
Charge projection of the resulting series is additive, not in
general multiplicative.
-/

namespace Contraction
namespace DegreeCharge

universe u v w
variable {K : Type u} {L : Type v} [Semiring K] [AddMonoid L]

/-- Separate the nonnegative degree from the additive charge. -/
noncomputable def polynomialEquiv :
    AddMonoidAlgebra K (Nat × L) ≃+* Polynomial (AddMonoidAlgebra K L) :=
  AddMonoidAlgebra.curryRingEquiv.trans
    (Polynomial.toFinsuppIso (AddMonoidAlgebra K L)).symm

/-- Regard a finite joint degree-charge element as a formal series
whose coefficients are finitely supported charge polynomials. -/
noncomputable def regroup :
    AddMonoidAlgebra K (Nat × L) →+* PowerSeries (AddMonoidAlgebra K L) :=
  Polynomial.coeToPowerSeries.ringHom.comp polynomialEquiv.toRingHom

/-- The algebra map is injective; regrouping loses no information. -/
theorem regroup_injective : Function.Injective (regroup (K := K) (L := L)) :=
  (Polynomial.coe_injective (AddMonoidAlgebra K L)).comp polynomialEquiv.injective

/-- Reading a degree coefficient and then a charge coefficient is
exactly reading the original pair coefficient. -/
theorem coeff_regroup (f : AddMonoidAlgebra K (Nat × L)) (m : Nat) (b : L) :
    ((regroup f).coeff m).coeff b = f.coeff (m, b) := by
  change (PowerSeries.coeff m
    ((polynomialEquiv f : Polynomial (AddMonoidAlgebra K L)) :
      PowerSeries (AddMonoidAlgebra K L))).coeff b = _
  rw [Polynomial.coeff_coe, ← Polynomial.toFinsupp_apply]
  change (((Polynomial.toFinsuppIso (AddMonoidAlgebra K L))
    ((Polynomial.toFinsuppIso (AddMonoidAlgebra K L)).symm
      (AddMonoidAlgebra.curryRingEquiv f))).coeff m).coeff b = _
  rw [RingEquiv.apply_symm_apply]; rfl

/-- A single marked edge becomes one ordinary monomial with a
charge-algebra coefficient. -/
theorem regroup_single (m : Nat) (b : L) (c : K) :
    regroup (AddMonoidAlgebra.single (m, b) c) =
      PowerSeries.monomial m (AddMonoidAlgebra.single b c) := by
  change ((polynomialEquiv (AddMonoidAlgebra.single (m, b) c) :
    Polynomial (AddMonoidAlgebra K L)) : PowerSeries (AddMonoidAlgebra K L)) = _
  rw [← Polynomial.coe_monomial]
  apply congrArg (fun p : Polynomial (AddMonoidAlgebra K L) =>
    (p : PowerSeries (AddMonoidAlgebra K L)))
  apply (Polynomial.toFinsuppIso (AddMonoidAlgebra K L)).injective
  change (Polynomial.toFinsuppIso (AddMonoidAlgebra K L))
    ((Polynomial.toFinsuppIso (AddMonoidAlgebra K L)).symm
      (AddMonoidAlgebra.curryRingEquiv (AddMonoidAlgebra.single (m, b) c))) = _
  rw [RingEquiv.apply_symm_apply, AddMonoidAlgebra.curryRingEquiv_single]
  exact (Polynomial.toFinsupp_monomial m (AddMonoidAlgebra.single b c)).symm

/-- Coefficientwise charge projection. In particular projection at
zero is the formal Laurent constant-term operation. -/
noncomputable def chargeProjection (b : L) :
    PowerSeries (AddMonoidAlgebra K L) →+ PowerSeries K where
  toFun f := PowerSeries.mk (fun m => (f.coeff m).coeff b)
  map_zero' := by
    apply PowerSeries.ext
    intro m
    simp
  map_add' f g := by
    apply PowerSeries.ext
    intro m
    simp [AddMonoidAlgebra.coeff_add]

@[simp] theorem coeff_chargeProjection (b : L)
    (f : PowerSeries (AddMonoidAlgebra K L)) (m : Nat) :
    (chargeProjection b f).coeff m = (f.coeff m).coeff b := by
  change (PowerSeries.mk (fun k => (f.coeff k).coeff b)).coeff m = _
  exact PowerSeries.coeff_mk m _

variable {n : Type w} [Fintype n] [DecidableEq n]

/-- The degree-charge map commutes with matrix powers and traces.
The two coefficient extractions therefore recover the original
joint coefficient of every finite trace power. -/
theorem coeff_trace_regroup_pow
    (A : Matrix n n (AddMonoidAlgebra K (Nat × L))) (k m : Nat) (b : L) :
    ((Matrix.trace (A.map regroup ^ k)).coeff m).coeff b =
      (Matrix.trace (A ^ k)).coeff (m, b) := by
  have hp : A.map regroup ^ k = (A ^ k).map regroup := by
    exact (map_pow (regroup (K := K) (L := L)).mapMatrix A k).symm
  rw [hp]
  have ht : ((A ^ k).map regroup).trace = regroup (A ^ k).trace := by
    change (∑ i, regroup ((A ^ k) i i)) = regroup (∑ i, (A ^ k) i i)
    rw [map_sum]
  rw [ht, coeff_regroup]

end DegreeCharge
end Contraction
