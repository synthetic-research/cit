import TranscendentalSyntaxMathlib.Algebra.Matrix.FormalGeometric

/-!
# Finite equality certificates for rational formal series

The cross-multiplied numerator bounds the number of coefficients
needed to compare two rational formal series. No field hypothesis
is necessary: denominators have constant coefficient one.
-/

namespace Contraction
namespace FormalSeries

universe u
variable {R : Type u} [CommRing R]

/-- A series annihilated by a normalized denominator up to a
bounded polynomial numerator is zero if its initial coefficients
through the numerator bound are zero. -/
theorem eq_zero_of_polynomial_mul_prefix
    (f q : PowerSeries R) (p : Polynomial R) (N : Nat)
    (hq : q.constantCoeff = 1)
    (hp : p.natDegree ≤ N)
    (h : q * f = (p : PowerSeries R))
    (hz : ∀ m ≤ N, f.coeff m = 0) :
    f = 0 := by
  have hp0 : (p : PowerSeries R) = 0 := by
    apply PowerSeries.ext
    intro m
    by_cases hm : m ≤ N
    · rw [← h]
      calc
        (q * f).coeff m = (q * 0).coeff m := by
          apply coeff_mul_congr
          · intro j _
            rfl
          · intro j hj
            rw [hz j (le_trans hj hm), map_zero]
        _ = (0 : PowerSeries R).coeff m := by rw [mul_zero]
    · rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt hp (Nat.lt_of_not_ge hm)), map_zero]
  have hq0 : (1 - q).constantCoeff = 0 := by
    rw [map_sub, map_one, hq, sub_self]
  have hi := geometric_mul_one_sub (1 - q) hq0
  rw [sub_sub_cancel] at hi
  calc
    f = 1 * f := (one_mul _).symm
    _ = geometric (1 - q) * (q * f) := by rw [← mul_assoc, hi]
    _ = 0 := by rw [h, hp0, mul_zero]

/-- Equality of coefficients up to a bound on the degree of the
cross-multiplied numerator implies exact equality of rational formal
series. -/
theorem eq_of_rational_prefix_bound
    (f g : PowerSeries R) (p₁ p₂ q₁ q₂ : Polynomial R) (N : Nat)
    (hq₁ : q₁.coeff 0 = 1) (hq₂ : q₂.coeff 0 = 1)
    (hf : (q₁ : PowerSeries R) * f = (p₁ : PowerSeries R))
    (hg : (q₂ : PowerSeries R) * g = (p₂ : PowerSeries R))
    (hN : (q₂ * p₁ - q₁ * p₂).natDegree ≤ N)
    (h : ∀ m ≤ N, f.coeff m = g.coeff m) :
    f = g := by
  have hq : (((q₁ : PowerSeries R) * (q₂ : PowerSeries R))).constantCoeff = 1 := by
    rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
      hq₁, hq₂, one_mul]
  have hp : ((q₁ : PowerSeries R) * (q₂ : PowerSeries R)) * (f - g) =
      ((q₂ * p₁ - q₁ * p₂ : Polynomial R) : PowerSeries R) := by
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, mul_sub]
    have h₁ : ((q₁ : PowerSeries R) * (q₂ : PowerSeries R)) * f =
        (q₂ : PowerSeries R) * ((q₁ : PowerSeries R) * f) := by ac_rfl
    have h₂ : ((q₁ : PowerSeries R) * (q₂ : PowerSeries R)) * g =
        (q₁ : PowerSeries R) * ((q₂ : PowerSeries R) * g) := by ac_rfl
    rw [h₁, h₂, hf, hg]
  apply sub_eq_zero.mp
  apply eq_zero_of_polynomial_mul_prefix (f - g)
    ((q₁ : PowerSeries R) * (q₂ : PowerSeries R)) _ N hq hN hp
  intro m hm
  rw [map_sub, h m hm, sub_self]

/-- A bound using only the degrees of the four supplied polynomials.
It can be computed without first expanding the cross numerator. -/
theorem rational_eq_iff_prefix
    (f g : PowerSeries R) (p₁ p₂ q₁ q₂ : Polynomial R)
    (hq₁ : q₁.coeff 0 = 1) (hq₂ : q₂.coeff 0 = 1)
    (hf : (q₁ : PowerSeries R) * f = (p₁ : PowerSeries R))
    (hg : (q₂ : PowerSeries R) * g = (p₂ : PowerSeries R)) :
    f = g ↔
      ∀ m ≤ max (q₂.natDegree + p₁.natDegree) (q₁.natDegree + p₂.natDegree),
        f.coeff m = g.coeff m := by
  constructor
  · rintro rfl m _
    rfl
  · intro h
    apply eq_of_rational_prefix_bound f g p₁ p₂ q₁ q₂ _ hq₁ hq₂ hf hg _ h
    exact Polynomial.natDegree_sub_le_of_le
      Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le

end FormalSeries
end Contraction
