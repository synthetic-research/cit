import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# A nonzero derivation of the reals

Paper II (Algebra) at main c21fa109, Remark 7.21 (*Derivations*, ALG-123): nonzero derivations
of `ℝ` over `ℚ` exist. Here there is one with `D(π) = 1` (`Words.exists_derivation_pi`), so
`D ≠ 0` (`Words.exists_derivation_ne_zero`). A derivation as the remark defines it, an additive map
`A : ℝ → ℝ` with the product rule, is a Mathlib derivation over `ℚ` with the same values
(`Words.derivationOfAdditive`, `Words.coe_derivationOfAdditive`), so it vanishes on `ℚ`
(`Words.additive_ratCast_eq_zero`).

The proof is the remark's: a transcendence basis `T` of `ℝ` over `ℚ` that contains `π`
(`Words.exists_transcendenceBasis_pi`, by Lindemann's theorem), the partial derivative in `π` on
`ℚ[T]` (`Words.polynomialDerivation`), and its extension to `ℝ`, which is algebraic over `ℚ(T)`.
The extension needs no choice beyond the basis and no gluing by hand: `ℝ` is formally étale over
`ℚ[T]`, as a separable algebraic extension of the fraction field `ℚ(T)` of `ℚ[T]`
(`Words.formallyEtale_adjoin`), so the module of differentials of `ℝ` is the base change of that
of `ℚ[T]`, and a derivation of `ℚ[T]` into `ℝ` extends in exactly one way
(`Words.extendDerivation`, `Words.extendDerivation_algebraMap`).

From Mathlib: `Real.transcendental_pi` (Lindemann), `exists_isTranscendenceBasis_superset`,
`IsTranscendenceBasis.isAlgebraic`, `Algebra.FormallyEtale.of_isLocalization`,
`Algebra.FormallyEtale.of_isSeparable`, `Algebra.FormallyEtale.comp`,
`KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`, `AddMonoidHom.toRatLinearMap`,
`Derivation.mk'` and `Derivation.map_algebraMap`. No declaration of the core or of this package is
used.
-/

namespace Contraction
namespace Words

open scoped IntermediateField.algebraAdjoinAdjoin

/-- `π` is transcendental over `ℚ`, by Lindemann's theorem. -/
theorem transcendental_pi : Transcendental ℚ Real.pi :=
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic _ (nonZeroDivisors ℤ)
  Real.transcendental_pi.extendScalars ℚ

/-- A transcendence basis of `ℝ` over `ℚ` that contains `π`. -/
theorem exists_transcendenceBasis_pi :
    ∃ t : Set ℝ, Real.pi ∈ t ∧ IsTranscendenceBasis ℚ ((↑) : t → ℝ) := by
  have h : AlgebraicIndepOn ℚ id ({Real.pi} : Set ℝ) := by
    rw [AlgebraicIndepOn, algebraicIndependent_unique_type_iff]
    exact transcendental_pi
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset h
  exact ⟨t, hst rfl, ht⟩

/-! ## Extension along a formally étale algebra -/

section Extension

variable (S : Type*) [CommRing S] [Algebra ℚ S] [Algebra S ℝ] [IsScalarTower ℚ S ℝ]
  [Algebra.FormallyEtale S ℝ]

open KaehlerDifferential in
/-- A derivation of `S` into `ℝ` extends to `ℝ` when `ℝ` is formally étale over `S`: the
differentials of `ℝ` are those of `S`, base-changed to `ℝ`. -/
noncomputable def extendDerivation (d : Derivation ℚ S ℝ) : Derivation ℚ ℝ ℝ :=
  ((d.liftKaehlerDifferential.liftBaseChange ℝ).comp
    (tensorKaehlerEquivOfFormallyEtale ℚ S ℝ).symm.toLinearMap).compDer (KaehlerDifferential.D ℚ ℝ)

/-- The extension agrees with `d` on `S`. -/
theorem extendDerivation_algebraMap (d : Derivation ℚ S ℝ) (s : S) :
    extendDerivation S d (algebraMap S ℝ s) = d s := by
  simp [extendDerivation, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

end Extension

/-! ## The partial derivative on the polynomials in a transcendence basis -/

section Polynomials

theorem IsTranscendenceBasis.algebraicIndependent_coe {t : Set ℝ}
    (ht : IsTranscendenceBasis ℚ ((↑) : t → ℝ)) : AlgebraicIndependent ℚ ((↑) : t → ℝ) :=
  (isTranscendenceBasis_iff_maximal.mp ht).prop

variable {t : Set ℝ} (ht : AlgebraicIndependent ℚ ((↑) : t → ℝ))

/-- The partial derivative in `i ∈ t` on `ℚ[t] ⊆ ℝ`, for an algebraically independent `t`:
`ℚ[t]` is the ring of polynomials in `t`. -/
noncomputable def polynomialDerivation (i : t) :
    Derivation ℚ (Algebra.adjoin ℚ (Set.range ((↑) : t → ℝ))) ℝ :=
  Derivation.mk' (((MvPolynomial.aeval ((↑) : t → ℝ)).toLinearMap.comp
    (MvPolynomial.pderiv i).toLinearMap).comp ht.aevalEquiv.symm.toLinearMap) (by
      intro a b
      have ha : (a : ℝ) = MvPolynomial.aeval ((↑) : t → ℝ) (ht.aevalEquiv.symm a) := by
        have h := ht.algebraMap_aevalEquiv (ht.aevalEquiv.symm a)
        rw [AlgEquiv.apply_symm_apply] at h
        exact h
      have hb : (b : ℝ) = MvPolynomial.aeval ((↑) : t → ℝ) (ht.aevalEquiv.symm b) := by
        have h := ht.algebraMap_aevalEquiv (ht.aevalEquiv.symm b)
        rw [AlgEquiv.apply_symm_apply] at h
        exact h
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
        AlgHom.toLinearMap_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_mul, map_add]
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, ha, hb]
      ring)

/-- The partial derivative in `i` takes the element `j` of the basis to `1` if `j = i`, and to
`0` otherwise. -/
theorem polynomialDerivation_apply (i j : t) :
    polynomialDerivation ht i ⟨(j : ℝ), Algebra.subset_adjoin ⟨j, rfl⟩⟩ =
      if j = i then 1 else 0 := by
  have hj : ht.aevalEquiv.symm ⟨(j : ℝ), Algebra.subset_adjoin ⟨j, rfl⟩⟩ = MvPolynomial.X j := by
    rw [AlgEquiv.symm_apply_eq]
    ext
    simp
  change MvPolynomial.aeval ((↑) : t → ℝ) (MvPolynomial.pderiv i (ht.aevalEquiv.symm _)) = _
  rw [hj, MvPolynomial.pderiv_X]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

end Polynomials

/-- `ℝ` is formally étale over the ring `ℚ[T]` of polynomials in a transcendence basis `T`: it is
a separable algebraic extension of the fraction field `ℚ(T)`, which is a localization of
`ℚ[T]`. -/
theorem formallyEtale_adjoin {t : Set ℝ} (ht : IsTranscendenceBasis ℚ ((↑) : t → ℝ)) :
    Algebra.FormallyEtale (Algebra.adjoin ℚ (Set.range ((↑) : t → ℝ))) ℝ := by
  let S := Algebra.adjoin ℚ (Set.range ((↑) : t → ℝ))
  let F := IntermediateField.adjoin ℚ (Set.range ((↑) : t → ℝ))
  have : Algebra.FormallyEtale S F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  have : Algebra.IsAlgebraic S ℝ := ht.isAlgebraic
  have : Algebra.IsAlgebraic F ℝ :=
    Algebra.IsAlgebraic.extendScalars (FaithfulSMul.algebraMap_injective S F)
  have : Algebra.FormallyEtale F ℝ := Algebra.FormallyEtale.of_isSeparable F ℝ
  exact Algebra.FormallyEtale.comp S F ℝ

/-- Paper II (Algebra) at main c21fa109, Remark 7.21 (*Derivations*, ALG-123): the reals have a
derivation over `ℚ` with `D(π) = 1`. -/
theorem exists_derivation_pi : ∃ D : Derivation ℚ ℝ ℝ, D Real.pi = 1 := by
  obtain ⟨t, hπ, ht⟩ := exists_transcendenceBasis_pi
  have := formallyEtale_adjoin ht
  have hind := IsTranscendenceBasis.algebraicIndependent_coe ht
  refine ⟨extendDerivation _ (polynomialDerivation hind ⟨Real.pi, hπ⟩), ?_⟩
  have h := extendDerivation_algebraMap _ (polynomialDerivation hind ⟨Real.pi, hπ⟩)
    ⟨Real.pi, Algebra.subset_adjoin ⟨⟨Real.pi, hπ⟩, rfl⟩⟩
  rw [polynomialDerivation_apply hind ⟨Real.pi, hπ⟩ ⟨Real.pi, hπ⟩] at h
  simpa using h

/-- Paper II (Algebra) at main c21fa109, Remark 7.21 (*Derivations*, ALG-123): the reals have a
nonzero derivation over `ℚ`. -/
theorem exists_derivation_ne_zero : ∃ D : Derivation ℚ ℝ ℝ, D ≠ 0 := by
  obtain ⟨D, hD⟩ := exists_derivation_pi
  exact ⟨D, fun h => by simp [h] at hD⟩

/-- Paper II (Algebra) at main c21fa109, Remark 7.21 (*Derivations*, ALG-123): a derivation as
the remark defines it, an additive map `A : ℝ → ℝ` with the product rule, is a derivation of `ℝ`
over `ℚ` in Mathlib, a `ℚ`-linear map with the product rule, with the same values
(`coe_derivationOfAdditive`). -/
noncomputable def derivationOfAdditive (A : ℝ → ℝ) (hadd : ∀ x y, A (x + y) = A x + A y)
    (hmul : ∀ x y, A (x * y) = x * A y + y * A x) : Derivation ℚ ℝ ℝ :=
  Derivation.mk' (AddMonoidHom.mk' A hadd).toRatLinearMap fun x y => by
    simp only [AddMonoidHom.coe_toRatLinearMap, AddMonoidHom.mk'_apply, smul_eq_mul]
    exact hmul x y

/-- The Mathlib derivation of an additive map with the product rule has the values of the map. -/
@[simp] theorem coe_derivationOfAdditive (A : ℝ → ℝ) (hadd : ∀ x y, A (x + y) = A x + A y)
    (hmul : ∀ x y, A (x * y) = x * A y + y * A x) : ⇑(derivationOfAdditive A hadd hmul) = A :=
  rfl

/-- Paper II (Algebra) at main c21fa109, Remark 7.21 (*Derivations*, ALG-123): an additive map
`A : ℝ → ℝ` with the product rule vanishes on `ℚ`. -/
theorem additive_ratCast_eq_zero {A : ℝ → ℝ} (hadd : ∀ x y, A (x + y) = A x + A y)
    (hmul : ∀ x y, A (x * y) = x * A y + y * A x) (q : ℚ) : A q = 0 := by
  have h := (derivationOfAdditive A hadd hmul).map_algebraMap q
  rw [coe_derivationOfAdditive, eq_ratCast] at h
  exact h

end Words
end Contraction
