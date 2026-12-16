import TranscendentalSyntaxMathlib.Types.Types
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The interval representation and the ends of an interval

Paper III (Logic) at 964c2c6a, Sections 4.2 and 4.3: Theorem 4.3 (interval representation,
LOG-030), items 1, 2 and 4, Proposition 4.5 (the arrow picture, LOG-032) and Theorem 4.8 (the
ends are adjoints, LOG-035), without the sentence on duals. Item 3 of Theorem 4.3 and the
sentence on duals of Theorem 4.8 are about the dual type of Definition 4.1(4); they are in
`TranscendentalSyntaxMathlib.Types.Duals`.

For a focus `q : Focus I K` in a category `C` (`TranscendentalSyntaxMathlib.Types.Polars`):
* `CompatibleType.ival q U U' h`: the interval `⟨U, U'⟩ := (R, U, pol(U'))`, for `U ≤ U'`.
* Theorem 4.3(1): `CompatibleType.isInterval_ival`, `CompatibleType.testPolar_tests_ival`,
  `CompatibleType.IsInterval.ival_eq` (only closed tests are needed:
  `CompatibleType.ival_eq_of_isTestClosed`), and the bijection itself, over all interfaces at
  once, `IntervalType.equivPairs`. In the lattice of formal concepts of `TranscendentalSyntaxMathlib.Types.Polars`
  the interval types on `R` are the intervals `c ≤ d` of that lattice
  (`IntervalType.equivConcepts`) and the tight types are its elements
  (`TightType.equivConcepts`).
* Theorem 4.3(2): `CompatibleType.isMap_ival_iff`, and `CompatibleType.isMap_iff_testPolar` for
  types with closed tests. Only the second interval needs closed allowed points.
* Theorem 4.3(4): `CompatibleType.isTight_ival_self`, `CompatibleType.IsTight.ival_eq`,
  `CompatibleType.IsTight.up_eq`, `CompatibleType.mapsTo_points_iff_mapsTo_tests`,
  `CompatibleType.isMap_iff_of_isTight`.
* The ends `IntervalType.low` (`low⟨U, U'⟩ = ⟨U, U⟩`) and `IntervalType.up`
  (`up⟨U, U'⟩ = ⟨U', U'⟩`, here `(R, pol(X), X)`, equal to it by `IntervalType.up_obj_eq_ival`)
  as functors `I ⥤ T`.
* Proposition 4.5: `IntervalType.toArrow : I ⥤ Arrow T`, sending `A` to the identity series as a
  map `low A ⟶ up A`, is fully faithful (`IntervalType.toArrowFullyFaithful`), injective on
  objects (`IntervalType.toArrow_obj_injective`), and its objects are exactly the arrows whose
  series is an identity (`IntervalType.isIdentitySeries_toArrow_obj`,
  `IntervalType.exists_toArrow_obj_eq`). So its corestriction `IntervalType.toIdentitySeries` to
  the full subcategory `E` of these arrows (`IntervalType.IsIdentitySeries`) is fully faithful
  (`IntervalType.toIdentitySeriesFullyFaithful`) and bijective on objects
  (`IntervalType.toIdentitySeries_obj_bijective`): an isomorphism of categories `I ≅ E`.
* Theorem 4.8: `IntervalType.upAdjunction : up ⊣ ι` and `IntervalType.lowAdjunction : ι ⊣ low`,
  with identities as units and counits. The proof is direct, from Theorem 4.3(2) and (4); it does
  not go through Proposition 4.5.

It uses `Contraction.Logic.Focus` with its polars and transfer (`TranscendentalSyntaxMathlib.Types.Polars`), the
types of `TranscendentalSyntaxMathlib.Types.Types`, and no declaration of the core.
-/

namespace Contraction.Logic

open CategoryTheory Set

universe v u

variable {C : Type u} [Category.{v} C] {I K : C}

namespace CompatibleType

variable {q : Focus I K}

/-! ## Theorem 4.3: the interval representation -/

variable (q) in
/-- The interval `⟨U, U'⟩ := (R, U, pol(U'))` (Paper III at 964c2c6a, Theorem 4.3(1), LOG-030),
with the guaranteed points `U` and the allowed points `U'`, for `U ≤ U'`. -/
def ival {R : C} (U U' : Set (I ⟶ R)) (h : U ⊆ U') : CompatibleType q :=
  ⟨R, U, q.polar U', h.trans (q.subset_closure U')⟩

section ival

variable {R : C} {U U' : Set (I ⟶ R)} (h : U ⊆ U')

@[simp] theorem ival_interface : (ival q U U' h).interface = R := rfl

@[simp] theorem ival_points : (ival q U U' h).points = U := rfl

@[simp] theorem ival_tests : (ival q U U' h).tests = q.polar U' := rfl

/-- **Theorem 4.3(1)**: `⟨U, U'⟩` is an interval type when `U` is closed. -/
theorem isInterval_ival (hU : q.IsClosed U) : IsInterval q (ival q U U' h) :=
  ⟨hU, q.isTestClosed_polar U'⟩

/-- **Theorem 4.3(1)**: the allowed points of `⟨U, U'⟩` are `U'` when `U'` is closed. -/
theorem testPolar_tests_ival (hU' : q.IsClosed U') : q.testPolar (ival q U U' h).tests = U' :=
  hU'

end ival

/-- Two intervals are equal when their guaranteed points are, and the polars of their allowed
points. -/
theorem ival_congr {R : C} {U U' V V' : Set (I ⟶ R)} {h : U ⊆ U'} {h' : V ⊆ V'} (hUV : U = V)
    (hpol : q.polar U' = q.polar V') : ival q U U' h = ival q V V' h' := by
  subst hUV
  change (⟨R, U, q.polar U', _⟩ : CompatibleType q) = ⟨R, U, q.polar V', _⟩
  congr 1

/-- A compatible type with closed tests `X` is the interval of its points `U` and its allowed
points `pol(X)`. -/
theorem ival_eq_of_isTestClosed {A : CompatibleType q} (hX : q.IsTestClosed A.tests) :
    ival q A.points (q.testPolar A.tests) A.compatible = A := by
  obtain ⟨R, U, X, hc⟩ := A
  change (⟨R, U, q.testClosure X, _⟩ : CompatibleType q) = ⟨R, U, X, hc⟩
  congr

/-- **Theorem 4.3(1)** (Paper III at 964c2c6a, LOG-030): an interval type is the interval of its
guaranteed points `U` and its allowed points `pol(X)`. -/
theorem IsInterval.ival_eq {A : CompatibleType q} (hA : IsInterval q A) :
    ival q A.points (q.testPolar A.tests) A.compatible = A :=
  ival_eq_of_isTestClosed hA.2

/-- **Theorem 4.3(2)** (Paper III at 964c2c6a, LOG-030): a morphism `f : R ⟶ S` is a map
`⟨U, U'⟩ ⟶ ⟨V, V'⟩` exactly when `f ∘ U ≤ V` and `f ∘ U' ≤ V'`. Of the four predicates, only `V'`
needs to be closed. -/
theorem isMap_ival_iff {R S : C} {U U' : Set (I ⟶ R)} {V V' : Set (I ⟶ S)} (h : U ⊆ U')
    (h' : V ⊆ V') (hV' : q.IsClosed V') (f : R ⟶ S) :
    IsMap (ival q U U' h) (ival q V V' h') f ↔ MapsTo (· ≫ f) U V ∧ MapsTo (· ≫ f) U' V' := by
  change _ ∧ MapsTo (f ≫ ·) (q.polar V') (q.polar U') ↔ _
  rw [← q.mapsTo_testPolar_iff f, ← Focus.closure_eq_testPolar, hV']
  exact Iff.rfl

/-- **Theorem 4.3(2)**, for types `A` and `B` by their sides: when the tests of `A` are closed, a
morphism is a map `A ⟶ B` exactly when it sends the guaranteed points `U` into `V` and the allowed
points `pol(X)` into `pol(Y)`. -/
theorem isMap_iff_testPolar {A B : CompatibleType q} (hX : q.IsTestClosed A.tests)
    (f : A.interface ⟶ B.interface) :
    IsMap A B f ↔ MapsTo (· ≫ f) A.points B.points ∧
      MapsTo (· ≫ f) (q.testPolar A.tests) (q.testPolar B.tests) := by
  unfold IsMap
  rw [q.mapsTo_testPolar_iff f, ← Focus.testClosure_eq_polar, hX]

/-- **Theorem 4.3(4)** (Paper III at 964c2c6a, LOG-030): `⟨U, U⟩` is tight when `U` is closed. -/
theorem isTight_ival_self {R : C} {U : Set (I ⟶ R)} (hU : q.IsClosed U) :
    IsTight q (ival q U U subset_rfl) :=
  ⟨hU.symm, rfl⟩

/-- **Theorem 4.3(4)**: the tight types are the intervals `⟨U, U⟩`. -/
theorem IsTight.ival_eq {A : CompatibleType q} (hA : IsTight q A) :
    ival q A.points A.points subset_rfl = A := by
  obtain ⟨R, U, X, hc⟩ := A
  change (⟨R, U, q.polar U, _⟩ : CompatibleType q) = ⟨R, U, X, hc⟩
  congr
  exact hA.2.symm

/-- A tight type is its upper end: `up A = ⟨pol(X), pol(X)⟩ = A`. -/
theorem IsTight.up_eq {A : CompatibleType q} (hA : IsTight q A) :
    ival q (q.testPolar A.tests) (q.testPolar A.tests) subset_rfl = A := by
  rw [← hA.1]
  exact hA.ival_eq

/-- **Theorem 4.3(4)**: between tight types, a morphism meets the point condition exactly when it
meets the test condition. Of `A`, only `X = pol(U)` is used, and of `B`, `Y = pol(V)` and `V`
closed. -/
theorem mapsTo_points_iff_mapsTo_tests {A B : CompatibleType q} (hA : IsTight q A)
    (hB : IsTight q B) (f : A.interface ⟶ B.interface) :
    MapsTo (· ≫ f) A.points B.points ↔ MapsTo (f ≫ ·) B.tests A.tests := by
  rw [hA.2, hB.2, ← q.mapsTo_testPolar_iff f, ← Focus.closure_eq_testPolar,
    (isTight_le_isInterval B hB).1]

/-- From a tight type `T` into any compatible type `A`, a morphism that meets the point condition
is a map (Theorem 4.8). -/
theorem isMap_of_isTight_of_mapsTo {T A : CompatibleType q} (hT : IsTight q T)
    (f : T.interface ⟶ A.interface) (hf : MapsTo (· ≫ f) T.points A.points) : IsMap T A f :=
  ⟨hf, by rw [hT.2]; exact (q.mapsTo_testPolar_iff f).1 (hf.mono_right A.compatible)⟩

/-- **Theorem 4.3(4)**: between tight types, the maps are the morphisms that meet the point
condition. -/
theorem isMap_iff_of_isTight {A B : CompatibleType q} (hA : IsTight q A) (hB : IsTight q B)
    (f : A.interface ⟶ B.interface) : IsMap A B f ↔ MapsTo (· ≫ f) A.points B.points :=
  ⟨And.left, fun h => ⟨h, (mapsTo_points_iff_mapsTo_tests hA hB f).1 h⟩⟩

end CompatibleType

open CompatibleType

namespace IntervalType

variable (q : Focus I K)

/-- **Theorem 4.3(1)** (Paper III at 964c2c6a, LOG-030): `(R, U, X) ↦ (U, pol(X))` is a bijection
from the interval types on `R` to the pairs `U ≤ U'` of closed predicates on the points of `R`,
with the inverse `⟨U, U'⟩`; stated for all interfaces at once. -/
def equivPairs : IntervalType q ≃
    Σ R : C, {p : Set (I ⟶ R) × Set (I ⟶ R) // q.IsClosed p.1 ∧ q.IsClosed p.2 ∧ p.1 ⊆ p.2} where
  toFun A := ⟨A.obj.interface, (A.obj.points, q.testPolar A.obj.tests),
    A.property.1, q.isClosed_testPolar _, A.obj.compatible⟩
  invFun p := ⟨ival q p.2.1.1 p.2.1.2 p.2.2.2.2, isInterval_ival _ p.2.2.1⟩
  left_inv A := ObjectProperty.FullSubcategory.ext A.property.ival_eq
  right_inv := by
    rintro ⟨R, ⟨U, U'⟩, hU, hU', h⟩
    have : q.testPolar (q.polar U') = U' := hU'
    simp only [ival_interface, ival_points, ival_tests, this]
    rfl

/-- **Theorem 4.3(1)**, in the lattice of formal concepts (`Focus.ClosedPredicates`): the interval
types on `R` are the intervals `c ≤ d` of the concept lattice of the orthogonality relation on
`R`, with the points the extent of `c` and the tests the intent of `d`. -/
def equivConcepts : IntervalType q ≃
    Σ R : C, {p : q.ClosedPredicates R × q.ClosedPredicates R // p.1 ≤ p.2} where
  toFun A := ⟨A.obj.interface,
    (Concept.ofIsExtent _ A.obj.points (q.isClosed_iff_isExtent.1 A.property.1),
      Concept.ofIsIntent _ A.obj.tests (q.isTestClosed_iff_isIntent.1 A.property.2)),
    Concept.extent_subset_extent_iff.1 A.obj.compatible⟩
  invFun p := ⟨⟨p.1, p.2.1.1.extent, p.2.1.2.intent, by
      change _ ⊆ lowerPolar q.Orthogonal _
      rw [Concept.lowerPolar_intent]
      exact Concept.extent_subset_extent_iff.2 p.2.2⟩,
    q.isClosed_iff_isExtent.2 p.2.1.1.isExtent_extent,
    q.isTestClosed_iff_isIntent.2 p.2.1.2.isIntent_intent⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨R, ⟨c, d⟩, h⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Subtype.mk.injEq, Prod.mk.injEq]
    exact ⟨Concept.ext rfl, Concept.ext' rfl⟩

end IntervalType

namespace TightType

variable (q : Focus I K)

/-- **Theorem 4.3(4)**, in the lattice of formal concepts: the tight types on `R` are the formal
concepts of the orthogonality relation on `R`, the points being the extent and the tests the
intent. -/
def equivConcepts : TightType q ≃ Σ R : C, q.ClosedPredicates R where
  toFun A := ⟨A.obj.interface, ⟨A.obj.points, A.obj.tests, A.property.2.symm, A.property.1.symm⟩⟩
  invFun p := ⟨⟨p.1, p.2.extent, p.2.intent, fun _ hu => by rwa [← p.2.lowerPolar_intent] at hu⟩,
    p.2.lowerPolar_intent.symm, p.2.upperPolar_extent.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

end TightType

/-! ## The ends of an interval -/

namespace IntervalType

variable (q : Focus I K)

/-- The lower end `low⟨U, U'⟩ := ⟨U, U⟩ = (R, U, pol(U))` (Section 4.3). -/
def lowObj (A : IntervalType q) : TightType q :=
  ⟨ival q A.obj.points A.obj.points subset_rfl, isTight_ival_self A.property.1⟩

/-- The upper end `up⟨U, U'⟩ := ⟨U', U'⟩`, here `(R, pol(X), X)`, which is equal to it
(`up_obj_eq_ival`) (Section 4.3). -/
def upObj (A : IntervalType q) : TightType q :=
  ⟨⟨A.obj.interface, q.testPolar A.obj.tests, A.obj.tests, subset_rfl⟩, rfl, A.property.2.symm⟩

@[simp] theorem lowObj_obj (A : IntervalType q) :
    (lowObj q A).obj = ival q A.obj.points A.obj.points subset_rfl := rfl

@[simp] theorem upObj_obj_interface (A : IntervalType q) :
    (upObj q A).obj.interface = A.obj.interface := rfl

@[simp] theorem upObj_obj_points (A : IntervalType q) :
    (upObj q A).obj.points = q.testPolar A.obj.tests := rfl

@[simp] theorem upObj_obj_tests (A : IntervalType q) :
    (upObj q A).obj.tests = A.obj.tests := rfl

/-- `up⟨U, U'⟩ = ⟨U', U'⟩`, with `U' = pol(X)`. -/
theorem up_obj_eq_ival (A : IntervalType q) :
    (upObj q A).obj = ival q (q.testPolar A.obj.tests) (q.testPolar A.obj.tests) subset_rfl :=
  ((upObj q A).property.ival_eq).symm

/-- A map of interval types is a map of their lower ends (Theorem 4.8). -/
theorem isMap_lowObj {A B : IntervalType q} (f : A ⟶ B) :
    IsMap (lowObj q A).obj (lowObj q B).obj f.hom.hom :=
  (isMap_iff_of_isTight (lowObj q A).property (lowObj q B).property _).2 f.hom.map_points

/-- A map of interval types is a map of their upper ends (Theorem 4.8). -/
theorem isMap_upObj {A B : IntervalType q} (f : A ⟶ B) :
    IsMap (upObj q A).obj (upObj q B).obj f.hom.hom :=
  ⟨((isMap_iff_testPolar A.property.2 _).1 f.hom.isMap).2, f.hom.map_tests⟩

/-- **Theorem 4.8** (Paper III at 964c2c6a, LOG-035): `low` is a functor `I ⥤ T`, acting on maps
as the identity on series. -/
@[simps obj]
def low : IntervalType q ⥤ TightType q where
  obj := lowObj q
  map f := ObjectProperty.homMk (Hom.mk' f.hom.hom (isMap_lowObj q f))

/-- **Theorem 4.8**: `up` is a functor `I ⥤ T`, acting on maps as the identity on series. -/
@[simps obj]
def up : IntervalType q ⥤ TightType q where
  obj := upObj q
  map f := ObjectProperty.homMk (Hom.mk' f.hom.hom (isMap_upObj q f))

@[simp] theorem low_map_hom_hom {A B : IntervalType q} (f : A ⟶ B) :
    ((low q).map f).hom.hom = f.hom.hom := rfl

@[simp] theorem up_map_hom_hom {A B : IntervalType q} (f : A ⟶ B) :
    ((up q).map f).hom.hom = f.hom.hom := rfl

/-! ### Theorem 4.8: the ends are adjoints -/

/-- **Theorem 4.8** (Paper III at 964c2c6a, LOG-035): `ι ⊣ low`, the bijection being the identity
on series: a map from a tight type `T` into `A` is a map into `low A`. -/
def lowAdjunction : TightType.toInterval q ⊣ low q :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun T A =>
        { toFun := fun f => ObjectProperty.homMk (Hom.mk' f.hom.hom
            ((isMap_iff_of_isTight T.property (lowObj q A).property _).2 f.hom.map_points))
          invFun := fun f => ObjectProperty.homMk (Hom.mk' f.hom.hom
            (isMap_of_isTight_of_mapsTo (A := A.obj) T.property f.hom.hom f.hom.map_points))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- **Theorem 4.8**: `up ⊣ ι`, the bijection being the identity on series: a map from `A` into a
tight type `T` is a map from `up A`. -/
def upAdjunction : up q ⊣ TightType.toInterval q :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A T =>
        { toFun := fun f => ObjectProperty.homMk (Hom.mk' f.hom.hom
            ⟨fun u hu => f.hom.map_points (A.obj.compatible hu), f.hom.map_tests⟩)
          invFun := fun f => ObjectProperty.homMk (Hom.mk' f.hom.hom
            ⟨by
              rw [T.property.1]
              exact ((isMap_iff_testPolar A.property.2 _).1 f.hom.isMap).2, f.hom.map_tests⟩)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- **Theorem 4.8**: the unit of `ι ⊣ low` is the identity on series. -/
@[simp] theorem lowAdjunction_unit_app (T : TightType q) :
    ((lowAdjunction q).unit.app T).hom.hom = 𝟙 T.obj.interface := rfl

/-- **Theorem 4.8**: the counit of `ι ⊣ low` is the identity on series. -/
@[simp] theorem lowAdjunction_counit_app (A : IntervalType q) :
    ((lowAdjunction q).counit.app A).hom.hom = 𝟙 A.obj.interface := rfl

/-- **Theorem 4.8**: the unit of `up ⊣ ι` is the identity on series. -/
@[simp] theorem upAdjunction_unit_app (A : IntervalType q) :
    ((upAdjunction q).unit.app A).hom.hom = 𝟙 A.obj.interface := rfl

/-- **Theorem 4.8**: the counit of `up ⊣ ι` is the identity on series. -/
@[simp] theorem upAdjunction_counit_app (T : TightType q) :
    ((upAdjunction q).counit.app T).hom.hom = 𝟙 T.obj.interface := rfl

/-! ## Proposition 4.5: the arrow picture -/

/-- The identity series as a map `low A ⟶ up A` (Proposition 4.5). -/
def lowToUp (A : IntervalType q) : lowObj q A ⟶ upObj q A :=
  ObjectProperty.homMk (Hom.mk' (𝟙 A.obj.interface)
    ⟨fun (u : I ⟶ A.obj.interface) hu => by
        show u ≫ 𝟙 A.obj.interface ∈ q.testPolar A.obj.tests
        rw [Category.comp_id]
        exact A.obj.compatible hu,
      fun (x : A.obj.interface ⟶ K) hx => by
        show 𝟙 A.obj.interface ≫ x ∈ q.polar A.obj.points
        rw [Category.id_comp]
        exact A.obj.tests_subset_polar hx⟩)

@[simp] theorem lowToUp_hom_hom (A : IntervalType q) :
    (lowToUp q A).hom.hom = 𝟙 A.obj.interface := rfl

/-- **Proposition 4.5** (Paper III at 964c2c6a, LOG-032): the functor `I ⥤ Arrow T` that sends
`⟨U, U'⟩` on `R` to the arrow `id_R : ⟨U, U⟩ ⟶ ⟨U', U'⟩` and a map `f` to `(f, f)`. -/
@[simps obj]
def toArrow : IntervalType q ⥤ Arrow (TightType q) where
  obj A := Arrow.mk (lowToUp q A)
  map f := Arrow.homMk ((low q).map f) ((up q).map f) (by
    ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

variable {q} in
/-- The full subcategory `E` of `Arrow T` (Proposition 4.5): the arrows whose series is the
identity of an interface. -/
def IsIdentitySeries : ObjectProperty (Arrow (TightType q)) :=
  fun g => ∃ h : g.left.obj.interface = g.right.obj.interface, g.hom.hom.hom = eqToHom h

/-- **Proposition 4.5**: the arrow of an interval type has the identity as its series. -/
theorem isIdentitySeries_toArrow_obj (A : IntervalType q) :
    IsIdentitySeries ((toArrow q).obj A) :=
  ⟨rfl, rfl⟩

/-- **Proposition 4.5**: every arrow of tight types whose series is an identity is the arrow of
an interval type. -/
theorem exists_toArrow_obj_eq (g : Arrow (TightType q)) (hg : IsIdentitySeries g) :
    ∃ A, (toArrow q).obj A = g := by
  obtain ⟨⟨⟨R, U, X, hc⟩, hT₀⟩, ⟨⟨S, V, Y, hd⟩, hT₁⟩, g⟩ := g
  obtain ⟨h, hg⟩ := hg
  change R = S at h
  subst h
  change g.hom.hom = 𝟙 R at hg
  obtain ⟨hU, hX⟩ := hT₀
  obtain ⟨hV, hY⟩ := hT₁
  change U = q.testPolar X at hU
  change X = q.polar U at hX
  change V = q.testPolar Y at hV
  change Y = q.polar V at hY
  subst hX hV
  have hUV : U ⊆ q.testPolar Y := fun u hu => by
    simpa [hg] using g.hom.map_points hu
  refine ⟨⟨⟨R, U, Y, hUV⟩, hU.symm, hY.symm⟩, ?_⟩
  change Arrow.mk (lowToUp q _) = Arrow.mk g
  congr 1
  ext
  exact hg.symm

/-- **Proposition 4.5**: distinct interval types have distinct arrows. -/
theorem toArrow_obj_injective : Function.Injective (toArrow q).obj := by
  rintro ⟨⟨R, U, X, hc⟩, hA⟩ ⟨⟨S, V, Y, hd⟩, hB⟩ h
  have h₀ := congrArg (fun g : Arrow (TightType q) => g.left.obj) h
  have h₁ := congrArg (fun g : Arrow (TightType q) => g.right.obj) h
  simp only [toArrow_obj, Arrow.mk_left, Arrow.mk_right, lowObj_obj] at h₀ h₁
  obtain ⟨hRS, hUV, -⟩ := CompatibleType.mk.inj h₀
  obtain ⟨-, -, hXY⟩ := CompatibleType.mk.inj h₁
  subst hRS
  cases eq_of_heq hUV
  cases eq_of_heq hXY
  rfl

/-- The series of the components of a morphism of arrows of interval types agree. -/
theorem toArrow_map_left_eq_right {A B : IntervalType q} (φ : (toArrow q).obj A ⟶ (toArrow q).obj B) :
    φ.left.hom.hom = φ.right.hom.hom := by
  have := congrArg (fun f => f.hom.hom) (Arrow.w φ)
  change φ.left.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ φ.right.hom.hom at this
  rwa [Category.comp_id, Category.id_comp] at this

/-- **Proposition 4.5**: `toArrow` is fully faithful: the morphisms of arrows `(f₀, f₁)` between
the arrows of interval types have `f₀ = f₁`, a map of the interval types. -/
def toArrowFullyFaithful : (toArrow q).FullyFaithful where
  preimage {A B} φ := ObjectProperty.homMk (Hom.mk' φ.left.hom.hom
    ⟨φ.left.hom.map_points, by
      rw [toArrow_map_left_eq_right q φ]
      exact φ.right.hom.map_tests⟩)
  map_preimage {A B} φ := by
    ext
    · rfl
    · exact toArrow_map_left_eq_right q φ
  preimage_map _ := rfl

instance : (toArrow q).Full := (toArrowFullyFaithful q).full

instance : (toArrow q).Faithful := (toArrowFullyFaithful q).faithful

/-- **Proposition 4.5**: `toArrow` as a functor into the full subcategory `E` of the arrows whose
series is an identity. -/
abbrev toIdentitySeries : IntervalType q ⥤ (IsIdentitySeries (q := q)).FullSubcategory :=
  ObjectProperty.lift _ (toArrow q) (isIdentitySeries_toArrow_obj q)

/-- **Proposition 4.5** (Paper III at 964c2c6a, LOG-032): `I ≅ E`, first half: the functor
`toIdentitySeries` is fully faithful. -/
def toIdentitySeriesFullyFaithful : (toIdentitySeries q).FullyFaithful where
  preimage φ := (toArrowFullyFaithful q).preimage φ.hom
  map_preimage φ := by
    ext1
    exact (toArrowFullyFaithful q).map_preimage φ.hom
  preimage_map f := (toArrowFullyFaithful q).preimage_map f

/-- **Proposition 4.5** (Paper III at 964c2c6a, LOG-032): `I ≅ E`, second half: the functor
`toIdentitySeries` is bijective on objects. With `toIdentitySeriesFullyFaithful`, it is an
isomorphism of categories. -/
theorem toIdentitySeries_obj_bijective : Function.Bijective (toIdentitySeries q).obj := by
  refine ⟨fun A B h => toArrow_obj_injective q (congrArg (fun g => g.obj) h), fun g => ?_⟩
  obtain ⟨A, hA⟩ := exists_toArrow_obj_eq q g.obj g.property
  exact ⟨A, ObjectProperty.FullSubcategory.ext hA⟩

end IntervalType

end Contraction.Logic
