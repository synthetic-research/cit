import TranscendentalSyntaxMathlib.Algebra.Matrix.LogLeadingCoefficient
import TranscendentalSyntaxMathlib.Algebra.Matrix.DegreeCharge

/-!
# Recovering a Laurent-valued response from scalar observations

The charge shift is an actual degree-one unit-weight monomial.
All projected logarithms of these shifted series determine the
original series. Induction on degree avoids a least-witness choice.
-/

namespace Contraction
namespace DegreeCharge

universe u v
variable {K : Type u} {L : Type v} [Field K] [AddCommGroup L]

open PowerSeries

/-- Degree-one, unit-weight probe with opposite charge. -/
noncomputable def probeScalar (b : L) : PowerSeries (AddMonoidAlgebra K L) :=
  PowerSeries.X * PowerSeries.C (AddMonoidAlgebra.single (-b) (1 : K))

theorem constantCoeff_probeScalar (b : L) :
    (probeScalar (K := K) b).constantCoeff = 0 := by
  simp [probeScalar, map_mul]

theorem coeff_probeScalar_mul_succ (b : L)
    (f : PowerSeries (AddMonoidAlgebra K L)) (m : Nat) :
    (probeScalar b * f).coeff (m + 1) =
      AddMonoidAlgebra.single (-b) (1 : K) * f.coeff m := by
  unfold probeScalar
  rw [mul_assoc]
  have h := PowerSeries.coeff_X_pow_mul
    (PowerSeries.C (AddMonoidAlgebra.single (-b) (1 : K)) * f) 1 m
  simpa only [pow_one, PowerSeries.coeff_C_mul] using h

/-- The probe transfers the selected charge coefficient to charge zero
one degree later, without a nonzero scalar normalization. -/
theorem coeff_probeScalar_mul_chargeZero (b : L)
    (f : PowerSeries (AddMonoidAlgebra K L)) (m : Nat) :
    ((probeScalar b * f).coeff (m + 1)).coeff 0 = (f.coeff m).coeff b := by
  rw [coeff_probeScalar_mul_succ, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

variable [CharZero K]

/-- All opposite-charge logarithmic probes recover the full original
series, even if it has nonzero constant coefficient. -/
theorem eq_of_projected_log_probes
    (f g : PowerSeries (AddMonoidAlgebra K L))
    (h : ∀ b : L, chargeProjection 0 (MatrixSeries.negLogOneSub (probeScalar b * f)) =
      chargeProjection 0 (MatrixSeries.negLogOneSub (probeScalar b * g))) :
    f = g := by
  apply PowerSeries.ext
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro b
    have hf : (probeScalar b * f).constantCoeff = 0 := by
      rw [map_mul, constantCoeff_probeScalar, zero_mul]
    have hg : (probeScalar b * g).constantCoeff = 0 := by
      rw [map_mul, constantCoeff_probeScalar, zero_mul]
    have hbelow : ∀ j < m + 1, (probeScalar b * f).coeff j =
        (probeScalar b * g).coeff j := by
      intro j hj
      cases j with
      | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
      | succ j =>
        rw [coeff_probeScalar_mul_succ, coeff_probeScalar_mul_succ, ih j (by omega)]
    have hd := FormalSeries.coeff_negLogOneSub_sub_eq
      (probeScalar b * f) (probeScalar b * g) (m + 1) (by omega) hf hg hbelow
    have he := congrArg (PowerSeries.coeff (m + 1)) (h b)
    simp only [coeff_chargeProjection] at he
    have hc := congrArg (fun x : AddMonoidAlgebra K L => x.coeff 0) hd
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_probeScalar_mul_chargeZero] at hc
    rw [he, sub_self] at hc
    exact sub_eq_zero.mp hc.symm

end DegreeCharge
end Contraction
