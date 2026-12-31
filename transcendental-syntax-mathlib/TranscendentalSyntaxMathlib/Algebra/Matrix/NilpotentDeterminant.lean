import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Determinant

/-!
# Determinants of one minus a nilpotent

For a nilpotent square matrix `N` over a field, `det(1 - N) = 1` (`det_one_sub_of_isNilpotent`):
the reversed characteristic polynomial `det(1 - X N)` is a unit polynomial, so a constant, and
its constant coefficient is `1`; its value at `1` is `det(1 - N)`.

For endomorphisms `f` and `s` of a finite-dimensional space over a field that commute, with
`f - s` nilpotent, as for `f` and its semisimple part, `det(1 - f) = det(1 - s)`
(`det_one_sub_eq_of_commute_nilpotent`). If `1 - s` is invertible, `1 - f` is `1 - s` times `1`
minus a nilpotent; otherwise neither `1 - s` nor `1 - f` is invertible, and both determinants
are `0`.
-/

namespace Contraction
namespace CyclicWord
namespace Spectral

/-- **`det(1 - N) = 1`** for a nilpotent square matrix `N` over a field: the reversed
characteristic polynomial `det(1 - X N)` is a unit, so the constant `1`, and its value at `1` is
`det(1 - N)`. -/
theorem det_one_sub_of_isNilpotent {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {N : Matrix X X K} (hN : IsNilpotent N) : (1 - N).det = 1 := by
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp (Matrix.isUnit_charpolyRev_of_isNilpotent hN)
  have h0 := Matrix.eval_charpolyRev (M := N)
  rw [← hr, Polynomial.eval_C] at h0
  have h1 : Polynomial.eval 1 N.charpolyRev = (1 - N).det := by
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [hij]
  rw [← h1, ← hr, h0, Polynomial.eval_C]

/-- **`det(1 - f) = det(1 - s)`** for commuting endomorphisms `f` and `s` of a
finite-dimensional space over a field with `f - s` nilpotent, as for `f` and its semisimple
part. -/
theorem det_one_sub_eq_of_commute_nilpotent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {f s : Module.End K V} (hc : Commute f s)
    (hn : IsNilpotent (f - s)) : LinearMap.det (1 - f) = LinearMap.det (1 - s) := by
  have hfs : Commute (f - s) s := hc.sub_left (Commute.refl s)
  by_cases hu : IsUnit (1 - s)
  · obtain ⟨u, hu'⟩ := hu
    have hcu : Commute (↑u⁻¹ : Module.End K V) (f - s) := by
      apply Commute.units_inv_left
      rw [hu']
      exact ((Commute.one_right _).sub_right hfs).symm
    have hnil : IsNilpotent ((↑u⁻¹ : Module.End K V) * (f - s)) :=
      Commute.isNilpotent_mul_left hcu hn
    have hdet : LinearMap.det (1 - (↑u⁻¹ : Module.End K V) * (f - s)) = 1 := by
      let b := Module.finBasis K V
      rw [← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_one]
      exact det_one_sub_of_isNilpotent (hnil.map (LinearMap.toMatrixAlgEquiv b))
    have hsplit : 1 - f = (u : Module.End K V) * (1 - (↑u⁻¹ : Module.End K V) * (f - s)) := by
      rw [mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu']
      abel
    rw [hsplit, map_mul, hdet, mul_one, hu']
  · have hf : ¬IsUnit (1 - f) := fun h => hu (by
      simpa only [sub_add_sub_cancel] using hn.isUnit_add_left_of_commute h
        ((Commute.one_right _).sub_right ((Commute.refl f).sub_left hc.symm)))
    have h1 := (LinearMap.isUnit_iff_isUnit_det (1 - f)).not.mp hf
    have h2 := (LinearMap.isUnit_iff_isUnit_det (1 - s)).not.mp hu
    rw [isUnit_iff_ne_zero, not_not] at h1 h2
    rw [h1, h2]

end Spectral
end CyclicWord
end Contraction
