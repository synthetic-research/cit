import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.ChargeProbe

/-!
# Finite charge observations

Only the charges occurring in a finite response prefix need to be
probed. This sparse certificate does not need an a priori norm bound
on the charge group. The support is extracted from both responses.
-/

namespace Contraction
namespace DegreeCharge

variable {K L : Type*} [Field K] [AddCommGroup L]

/-- All charges occurring in either response through degree N. -/
noncomputable def prefixCharges
    (f g : PowerSeries (AddMonoidAlgebra K L)) (N : Nat) : Finset L := by
  classical
  exact (Finset.range (N + 1)).biUnion
    (fun m => (f.coeff m).coeff.support ∪ (g.coeff m).coeff.support)

/-- Charges outside the finite support cannot distinguish any
coefficient in the selected prefix. -/
theorem coeff_eq_zero_outside_prefixCharges
    (f g : PowerSeries (AddMonoidAlgebra K L)) (N m : Nat) (hm : m ≤ N)
    (b : L) (hb : b ∉ prefixCharges f g N) :
    (f.coeff m).coeff b = 0 ∧ (g.coeff m).coeff b = 0 := by
  classical
  have hnot : b ∉ (f.coeff m).coeff.support ∪ (g.coeff m).coeff.support := by
    intro h
    apply hb
    unfold prefixCharges
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), h⟩
  exact ⟨Finsupp.notMem_support_iff.mp
    (fun h => hnot (Finset.mem_union.mpr (Or.inl h))),
    Finsupp.notMem_support_iff.mp
      (fun h => hnot (Finset.mem_union.mpr (Or.inr h)))⟩

variable [CharZero K]

/-- Recovery through a finite degree cutoff using a finite set of
charges. No equality of observations outside the chosen degrees or
charges is assumed. -/
theorem coeff_eq_of_finite_log_probes
    (f g : PowerSeries (AddMonoidAlgebra K L)) (N : Nat) (charges : Finset L)
    (hs : ∀ m ≤ N, ∀ b ∉ charges, (f.coeff m).coeff b = (g.coeff m).coeff b)
    (h : ∀ b ∈ charges, ∀ m ≤ N,
      (chargeProjection 0 (MatrixSeries.negLogOneSub (probeScalar b * f))).coeff (m + 1) =
      (chargeProjection 0 (MatrixSeries.negLogOneSub (probeScalar b * g))).coeff (m + 1)) :
    ∀ m ≤ N, f.coeff m = g.coeff m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro b
    by_cases hb : b ∈ charges
    · have hf : (probeScalar b * f).constantCoeff = 0 := by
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
          rw [coeff_probeScalar_mul_succ, coeff_probeScalar_mul_succ,
            ih j (by omega) (by omega)]
      have hd := FormalSeries.coeff_negLogOneSub_sub_eq
        (probeScalar b * f) (probeScalar b * g) (m + 1) (by omega) hf hg hbelow
      have he := h b hb m hm
      simp only [coeff_chargeProjection] at he
      have hc := congrArg (fun x : AddMonoidAlgebra K L => x.coeff 0) hd
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        coeff_probeScalar_mul_chargeZero] at hc
      rw [he, sub_self] at hc
      exact sub_eq_zero.mp hc.symm
    · exact hs m hm b hb

/-- In particular, the finite union of the two response supports
is sufficient for the finite collection of logarithmic probes. -/
theorem coeff_eq_of_prefixCharges_log_probes
    (f g : PowerSeries (AddMonoidAlgebra K L)) (N : Nat)
    (h : ∀ b ∈ prefixCharges f g N, ∀ m ≤ N,
      (chargeProjection 0 (MatrixSeries.negLogOneSub (probeScalar b * f))).coeff (m + 1) =
      (chargeProjection 0 (MatrixSeries.negLogOneSub (probeScalar b * g))).coeff (m + 1)) :
    ∀ m ≤ N, f.coeff m = g.coeff m := by
  apply coeff_eq_of_finite_log_probes f g N (prefixCharges f g N) _ h
  intro m hm b hb
  obtain ⟨hf, hg⟩ := coeff_eq_zero_outside_prefixCharges f g N m hm b hb
  rw [hf, hg]

end DegreeCharge
end Contraction
