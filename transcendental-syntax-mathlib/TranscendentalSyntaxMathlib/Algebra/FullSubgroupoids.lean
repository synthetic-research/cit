import TranscendentalSyntaxMathlib.Algebra.FibredSeries

/-!
# Full subgroupoids and their series

Paper II (Algebra) at main 556a49f3, Definition 4.7 (ALG-031) and Theorem 4.9 (ALG-033): the
interaction groupoid of an execution keeps the connected interactions that are solvable, and in a
contraction system these are the ones of nonzero value; its series is that of all the connected
interactions, since a class of value `0` adds nothing to it. This module gives the abstract form,
with no contraction system.

* `ValuedGroupoid.comap`: a valued groupoid read along a functor `G : Y ⥤ Y'`, each object with the
  weight, the degree and the value of its image, which `G` keeps (`ValuedGroupoid.keeps_comap`).
* `ValuedGroupoid.FiniteInEachDegree.of_fullyFaithful`: a fully faithful functor that keeps degrees
  reflects finiteness in each degree.
* `ValuedGroupoid.algebraSeries_eq_of_fullyFaithful_of_term`: a fully faithful functor that keeps
  weights, degrees and values, and whose image meets every class with a nonzero term, keeps the
  series with values in an algebra.
* `ValuedGroupoid.algebraSeries_eq_series_of_smul`: a valued groupoid with the values
  `c(y) • single v(y) 1` in the algebra `k[M]` has, as a series with values in that algebra, the
  series of the values `v(y)` with the weights `c(y) w(y)`; `ValuedGroupoid.algebraSeries_eq_series`
  is the case `c = 1`.
* `FullSubgroupoid Y P`: the full subgroupoid of `Y` on the objects with a property `P`, Mathlib's
  `InducedCategory`, with finite hom-sets when `Y` has them. `ValuedGroupoid.restrict`: a valued
  groupoid restricted to it, finite in each degree when the groupoid is
  (`ValuedGroupoid.FiniteInEachDegree.restrict`), and with the same series when `P` holds of every
  object of nonzero value (`ValuedGroupoid.algebraSeries_restrict`).

The package declarations used are `IsoClasses`, `isoClass`, `isoClass_eq_iff`, `isoClass_out`,
`ValuedGroupoid` with the fields `weight`, `degree`, `value`, `weight_eq_of_hom`,
`degree_eq_of_hom` and `value_eq_of_hom`, and `FiniteInEachDegree`, `term`, `series`,
`coeff_series`, `Keeps` with the constructor `mk` and the fields `weight`, `degree` and `value`,
`classMap`, `classMap_isoClass`, `classMap_injective`, `degree_classMap` and
`natCard_hom_self_map` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`), and
`ValuedGroupoid.algebraTerm`, `algebraTerm_out`, `algebraSeries` and `coeff_algebraSeries`
(`TranscendentalSyntaxMathlib/Algebra/FibredSeries.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v u' v'

/-! ## Valued groupoids along a functor -/

namespace ValuedGroupoid

variable {k M : Type*} {Y : Type u} [Groupoid.{v} Y] {Y' : Type u'} [Groupoid.{v'} Y']

/-- A valued groupoid read along a functor `G : Y ⥤ Y'`: each object of `Y` has the weight, the
degree and the value of its image. -/
def comap (X' : ValuedGroupoid k M Y') (G : Y ⥤ Y') : ValuedGroupoid k M Y where
  weight y := X'.weight (G.obj y)
  degree y := X'.degree (G.obj y)
  value y := X'.value (G.obj y)
  weight_eq_of_hom f := X'.weight_eq_of_hom (G.map f)
  degree_eq_of_hom f := X'.degree_eq_of_hom (G.map f)
  value_eq_of_hom f := X'.value_eq_of_hom (G.map f)

/-- A functor keeps the weights, degrees and values that it pulls back. -/
theorem keeps_comap (X' : ValuedGroupoid k M Y') (G : Y ⥤ Y') : Keeps (X'.comap G) X' G :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A fully faithful functor that keeps degrees reflects finiteness in each degree: it is injective
on the classes of each degree. -/
theorem FiniteInEachDegree.of_fullyFaithful {X : ValuedGroupoid k M Y}
    {X' : ValuedGroupoid k M Y'} {G : Y ⥤ Y'} (hn : ∀ y, X'.degree (G.obj y) = X.degree y)
    (hG : G.FullyFaithful) (hX' : X'.FiniteInEachDegree) : X.FiniteInEachDegree :=
  haveI := hG.full
  fun d => Set.Finite.of_finite_image ((hX' d).subset (by
    rintro _ ⟨κ, hκ, rfl⟩
    rw [Set.mem_ofPred_eq, degree_classMap hn]
    exact hκ)) (classMap_injective (G := G)).injOn

section AlgebraSeries

variable [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- A fully faithful functor that keeps weights and values keeps the terms. -/
theorem algebraTerm_map {X : ValuedGroupoid k A Y} {X' : ValuedGroupoid k A Y'} {G : Y ⥤ Y'}
    (h : Keeps X X' G) (hG : G.FullyFaithful) (y : Y) :
    X'.algebraTerm (G.obj y) = X.algebraTerm y := by
  rw [algebraTerm, algebraTerm, h.value, h.weight, natCard_hom_self_map hG]

/-- A fully faithful functor that keeps weights, degrees and values, and whose image meets every
class with a nonzero term, keeps the series with values in an algebra. Neither groupoid needs to be
finite in each degree: the classes with a nonzero term correspond, degree by degree. -/
theorem algebraSeries_eq_of_fullyFaithful_of_term {X : ValuedGroupoid k A Y}
    {X' : ValuedGroupoid k A Y'} {G : Y ⥤ Y'} (h : Keeps X X' G) (hG : G.FullyFaithful)
    (hI : ∀ y', X'.algebraTerm y' ≠ 0 → ∃ y, Nonempty (G.obj y ⟶ y')) :
    X'.algebraSeries = X.algebraSeries := by
  refine PowerSeries.ext fun d => ?_
  rw [coeff_algebraSeries, coeff_algebraSeries,
    ← finsum_mem_inter_support (fun κ : IsoClasses Y' => X'.algebraTerm κ.out),
    ← finsum_mem_inter_support (fun κ : IsoClasses Y => X.algebraTerm κ.out)]
  have hdeg := degree_classMap (X := X) (X' := X') (G := G) h.degree
  have hterm : ∀ κ : IsoClasses Y, X'.algebraTerm (classMap G κ).out = X.algebraTerm κ.out :=
    fun κ => by rw [classMap, X'.algebraTerm_out, algebraTerm_map h hG]
  have := hG.full
  refine (finsum_mem_eq_of_bijOn (classMap G) ⟨?_, (classMap_injective (G := G)).injOn, ?_⟩
    fun κ _ => (hterm κ).symm).symm
  · rintro κ ⟨hκ, hκ0⟩
    refine ⟨?_, ?_⟩
    · rw [Set.mem_ofPred_eq, hdeg]
      exact hκ
    · rw [Function.mem_support, hterm]
      exact hκ0
  · rintro κ' ⟨hκ', hκ'0⟩
    obtain ⟨y, ⟨f⟩⟩ := hI κ'.out hκ'0
    have hc : classMap G (isoClass y) = κ' := by
      rw [classMap_isoClass, ← isoClass_out κ']
      exact isoClass_eq_iff.2 ⟨f⟩
    refine ⟨isoClass y, ⟨?_, ?_⟩, hc⟩
    · rw [Set.mem_ofPred_eq, ← hdeg, hc]
      exact hκ'
    · rw [Function.mem_support, ← hterm, hc]
      exact hκ'0

/-- A valued groupoid with the values `c(y) • single v(y) 1` in `k[M]` has, as a series with values
in the algebra `k[M]`, the series of the values `v(y)` with the weights `c(y) w(y)`. -/
theorem algebraSeries_eq_series_of_smul [CommMonoid M] {X : ValuedGroupoid k M Y}
    {X' : ValuedGroupoid k (MonoidAlgebra k M) Y} (c : Y → k)
    (hw : ∀ y, X.weight y = c y * X'.weight y) (hn : ∀ y, X'.degree y = X.degree y)
    (hv : ∀ y, X'.value y = c y • MonoidAlgebra.single (X.value y) 1) :
    X'.algebraSeries = X.series := by
  refine PowerSeries.ext fun d => ?_
  rw [coeff_algebraSeries, coeff_series]
  have hs : {κ : IsoClasses Y | X'.degree κ.out = d} = {κ : IsoClasses Y | X.degree κ.out = d} :=
    Set.ext fun κ => by rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hn]
  rw [hs]
  exact finsum_mem_congr rfl fun κ _ => by
    rw [algebraTerm, term, hv, hw, smul_smul, MonoidAlgebra.smul_single', mul_one,
      div_mul_eq_mul_div, mul_comm (X'.weight _)]

/-- A valued groupoid with the values `single v(y) 1` in `k[M]` has, as a series with values in
the algebra `k[M]`, the series of the values `v(y)`. -/
theorem algebraSeries_eq_series [CommMonoid M] {X : ValuedGroupoid k M Y}
    {X' : ValuedGroupoid k (MonoidAlgebra k M) Y} (hw : ∀ y, X'.weight y = X.weight y)
    (hn : ∀ y, X'.degree y = X.degree y)
    (hv : ∀ y, X'.value y = MonoidAlgebra.single (X.value y) 1) :
    X'.algebraSeries = X.series :=
  algebraSeries_eq_series_of_smul (fun _ => 1) (fun y => ((one_mul _).trans (hw y)).symm) hn
    fun y => (hv y).trans (one_smul k _).symm

end AlgebraSeries

end ValuedGroupoid

/-! ## Full subgroupoids -/

section FullSubgroupoid

variable (Y : Type u) [Groupoid.{v} Y] (P : Y → Prop)

/-- **The full subgroupoid** of `Y` on the objects with the property `P`: Mathlib's
`InducedCategory` of the inclusion of `{y // P y}`, whose morphisms are those of `Y`. -/
abbrev FullSubgroupoid : Type u := InducedCategory Y (Subtype.val : {y : Y // P y} → Y)

/-- A full subgroupoid of a groupoid with finite hom-sets has finite hom-sets. -/
instance [∀ y y' : Y, Finite (y ⟶ y')] (a b : FullSubgroupoid Y P) : Finite (a ⟶ b) :=
  Finite.of_equiv _ InducedCategory.homEquiv.symm

/-- The inclusion of a full subgroupoid, Mathlib's `inducedFunctor`. -/
abbrev FullSubgroupoid.incl : FullSubgroupoid Y P ⥤ Y :=
  inducedFunctor (Subtype.val : {y : Y // P y} → Y)

/-- The inclusion of a full subgroupoid is fully faithful. -/
def FullSubgroupoid.fullyFaithfulIncl : (FullSubgroupoid.incl Y P).FullyFaithful :=
  fullyFaithfulInducedFunctor _

end FullSubgroupoid

namespace ValuedGroupoid

variable {k M : Type*} {Y : Type u} [Groupoid.{v} Y]

/-- A valued groupoid restricted to the full subgroupoid on the objects with a property. -/
abbrev restrict (X : ValuedGroupoid k M Y) (P : Y → Prop) :
    ValuedGroupoid k M (FullSubgroupoid Y P) :=
  X.comap (FullSubgroupoid.incl Y P)

/-- A restriction of a valued groupoid finite in each degree is finite in each degree. -/
theorem FiniteInEachDegree.restrict {X : ValuedGroupoid k M Y} (hX : X.FiniteInEachDegree)
    (P : Y → Prop) : (X.restrict P).FiniteInEachDegree :=
  FiniteInEachDegree.of_fullyFaithful (X' := X) (G := FullSubgroupoid.incl Y P) (fun _ => rfl)
    (FullSubgroupoid.fullyFaithfulIncl Y P) hX

/-- **The series of a full subgroupoid** that contains every object of nonzero value: it is the
series of the groupoid, since the other classes have the term `0`. -/
theorem algebraSeries_restrict [Field k] {A : Type*} [CommRing A] [Algebra k A]
    (X : ValuedGroupoid k A Y) {P : Y → Prop} (hP : ∀ y, X.value y ≠ 0 → P y) :
    (X.restrict P).algebraSeries = X.algebraSeries :=
  (algebraSeries_eq_of_fullyFaithful_of_term (keeps_comap X (FullSubgroupoid.incl Y P))
    (FullSubgroupoid.fullyFaithfulIncl Y P) fun y hy =>
      ⟨(⟨y, hP y fun h0 => hy (by rw [algebraTerm, h0, smul_zero])⟩ : {y : Y // P y}),
        ⟨𝟙 y⟩⟩).symm

end ValuedGroupoid

end Contraction
