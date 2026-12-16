import TranscendentalSyntaxMathlib.Logic.Scalars
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Compatible, interval and tight types

Paper III (Logic) at 964c2c6a, Section 4.1: Definition 4.1 (compatible, interval and tight types,
LOG-028), items 1–3, and Theorem 4.2 (adjoints, LOG-029).

In a category `C` with objects `I` and `K` and a focus `q : Focus I K` (`TranscendentalSyntaxMathlib.Logic.Polars`):
* `CompatibleType q`: a *compatible type* `(R, U, X)`, an object `R` with a predicate `U` on its
  points and a predicate `X` on its tests such that `U ≤ pol(X)` (Definition 4.1(1)); Hyland and
  Schalk's *slack* objects;
* `CompatibleType.Hom`: a *map* `A ⟶ B` is a morphism `f : R ⟶ S` with `f ∘ U ≤ V` (the point
  condition, `map_points`) and `Y ∘ f ≤ X` (the test condition, `map_tests`), Definition 4.1(3);
  `CompatibleType.IsMap A B` is the predicate `C(A, B)` on the morphisms `R ⟶ S`;
* the category `CompatibleType q` (Paper III's `C`), and the full subcategories
  `IntervalType q` (`I`, closed sides, `CompatibleType.IsInterval`) and `TightType q` (`T`,
  `U = pol(X)` and `X = pol(U)`, `CompatibleType.IsTight`), Definition 4.1(2), with
  `IsTight q ≤ IsInterval q` (`CompatibleType.isTight_le_isInterval`);
* the faithful forgetful functors `CompatibleType.forget`, `IntervalType.forget` and
  `TightType.forget` to `C` (Paper III's `U`).

Theorem 4.2:
* (1) `CompatibleType.allTests R` (Paper III's `L(R) = (R, false, true)`) and
  `CompatibleType.allPoints R` (`G(R) = (R, true, false)`) are compatible; they are interval types
  exactly when `false` is closed on the points, respectively the tests, of `R`
  (`allTests_isInterval_iff`, `allPoints_isInterval_iff`), and then tight. For a scalar `z` that
  absorbs on both sides (Paper III's `s_∞`) and an object with a point and a test (in `Prog`, the
  empty series), this is exactly when `q` rejects `z` (`allTests_isInterval_iff_of_absorbing`,
  `allPoints_isInterval_iff_of_absorbing`).
* (2) `isMap_allTests`, `isMap_allPoints`.
* (3) `allTestsAdjunction : allTestsFunctor q ⊣ forget q` and
  `allPointsAdjunction : forget q ⊣ allPointsFunctor q`, with identities as units and counits,
  for compatible types; for any full subcategory that contains the types `L(R)`, or `G(R)`
  (`allTestsAdjunctionOf`, `allPointsAdjunctionOf`), so for interval and tight types when `false`
  is closed on the points and the tests of every object (`IntervalType.allTestsAdjunction`, ...).
  The forgetful functors preserve every limit and colimit (`forget_preservesLimits`, ...).
* (4) `closedAllTests R` (`L'(R) = (R, cl(false), true)`) and `closedAllPoints R`
  (`G'(R) = (R, true, cl(false))`) are tight, and are left and right adjoint to the forgetful
  functor on interval and on tight types, at every focus (`IntervalType.closedAllTestsAdjunction`,
  ...); `closedAllTests_eq_allTests_iff`.

Paper III states (1) and (3) for `Prog`, where `false` is closed on the points and tests of every
interface exactly when `q` rejects `s_∞` (its Proposition 3.14(1)); here that condition is the
hypothesis.

It uses `Contraction.Logic.Focus` with its polars and transfer (`TranscendentalSyntaxMathlib.Logic.Polars`) and
the scalar lemmas of `TranscendentalSyntaxMathlib.Logic.Scalars`, and no declaration of the core.
-/

namespace Contraction.Logic

open CategoryTheory Set

universe v u

variable {C : Type u} [Category.{v} C] {I K : C}

/-- A *compatible type* (Paper III at 964c2c6a, Definition 4.1(1), LOG-028): an object `R`, its
*interface*, with a predicate `U` on its points and a predicate `X` on its tests such that every
point satisfying `U` passes every test satisfying `X`, `U ≤ pol(X)`. -/
structure CompatibleType (q : Focus I K) where
  /-- The interface `R`. -/
  interface : C
  /-- The predicate `U` on the points: the points of the type. -/
  points : Set (I ⟶ interface)
  /-- The predicate `X` on the tests: the tests of the type. -/
  tests : Set (interface ⟶ K)
  /-- `U ≤ pol(X)`. -/
  compatible : points ⊆ q.testPolar tests

namespace CompatibleType

variable {q : Focus I K}

/-- Compatibility, equivalently: `X ≤ pol(U)`. -/
theorem tests_subset_polar (A : CompatibleType q) : A.tests ⊆ q.polar A.points :=
  q.subset_testPolar_iff.1 A.compatible

/-- `C(A, B)` (Definition 4.1(3)): the predicate on the morphisms `f : R ⟶ S` that says that `f`
is a map `A ⟶ B`, with the point condition `f ∘ U ≤ V` and the test condition `Y ∘ f ≤ X`. -/
def IsMap (A B : CompatibleType q) (f : A.interface ⟶ B.interface) : Prop :=
  MapsTo (· ≫ f) A.points B.points ∧ MapsTo (f ≫ ·) B.tests A.tests

/-- A *map* of compatible types (Definition 4.1(3)). -/
@[ext]
structure Hom (A B : CompatibleType q) where
  /-- The underlying morphism `f : R ⟶ S`. -/
  hom : A.interface ⟶ B.interface
  /-- The point condition `f ∘ U ≤ V`. -/
  map_points : MapsTo (· ≫ hom) A.points B.points
  /-- The test condition `Y ∘ f ≤ X`. -/
  map_tests : MapsTo (hom ≫ ·) B.tests A.tests

/-- The map with the underlying morphism `f`. -/
def Hom.mk' {A B : CompatibleType q} (f : A.interface ⟶ B.interface) (hf : IsMap A B f) :
    Hom A B :=
  ⟨f, hf.1, hf.2⟩

theorem Hom.isMap {A B : CompatibleType q} (f : Hom A B) : IsMap A B f.hom :=
  ⟨f.map_points, f.map_tests⟩

theorem isMap_id (A : CompatibleType q) : IsMap A A (𝟙 A.interface) :=
  ⟨fun u hu => by simpa using hu, fun y hy => by simpa using hy⟩

theorem IsMap.comp {A B D : CompatibleType q} {f : A.interface ⟶ B.interface}
    {g : B.interface ⟶ D.interface} (hf : IsMap A B f) (hg : IsMap B D g) :
    IsMap A D (f ≫ g) :=
  ⟨fun u hu => by simpa using hg.1 (hf.1 hu), fun y hy => by simpa using hf.2 (hg.2 hy)⟩

/-- The category `C` of compatible types and their maps (Definition 4.1). -/
instance category : Category (CompatibleType q) where
  Hom := Hom
  id A := Hom.mk' _ (isMap_id A)
  comp f g := Hom.mk' _ (f.isMap.comp g.isMap)
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[ext]
theorem hom_ext {A B : CompatibleType q} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] theorem id_hom (A : CompatibleType q) : Hom.hom (𝟙 A) = 𝟙 A.interface := rfl

@[simp] theorem comp_hom {A B D : CompatibleType q} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[simp] theorem mk'_hom {A B : CompatibleType q} (f : A.interface ⟶ B.interface)
    (hf : IsMap A B f) : (Hom.mk' f hf).hom = f := rfl

variable (q) in
/-- The forgetful functor `U` (Section 4.1), which sends a type to its interface and a map to its
morphism. -/
@[simps]
def forget : CompatibleType q ⥤ C where
  obj A := A.interface
  map f := f.hom

/-- **Theorem 4.2(3)**: the forgetful functor is faithful: a map is determined by its morphism. -/
instance : (forget q).Faithful := ⟨fun h => hom_ext h⟩

variable (q) in
/-- *Interval types* (Definition 4.1(2)): both sides closed. -/
def IsInterval : ObjectProperty (CompatibleType q) :=
  fun A => q.IsClosed A.points ∧ q.IsTestClosed A.tests

variable (q) in
/-- *Tight types* (Definition 4.1(2)): `U = pol(X)` and `X = pol(U)`. -/
def IsTight : ObjectProperty (CompatibleType q) :=
  fun A => A.points = q.testPolar A.tests ∧ A.tests = q.polar A.points

/-- A tight type has closed sides, as polars are closed: `T ⊆ I` (Section 4.1). -/
theorem isTight_le_isInterval : IsTight q ≤ IsInterval q := fun A h =>
  ⟨by rw [h.1]; exact q.isClosed_testPolar _, by rw [h.2]; exact q.isTestClosed_polar _⟩

theorem isTight_iff {A : CompatibleType q} :
    IsTight q A ↔ q.IsClosed A.points ∧ A.tests = q.polar A.points := by
  refine ⟨fun h => ⟨(isTight_le_isInterval A h).1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  rw [h.2]
  exact h.1.symm

end CompatibleType

/-- The category `I` of interval types (Definition 4.1), a full subcategory of `C`. -/
abbrev IntervalType (q : Focus I K) := (CompatibleType.IsInterval q).FullSubcategory

/-- The category `T` of tight types (Definition 4.1), a full subcategory of `C`. -/
abbrev TightType (q : Focus I K) := (CompatibleType.IsTight q).FullSubcategory

namespace IntervalType

variable (q : Focus I K)

/-- The forgetful functor `U` on interval types. -/
abbrev forget : IntervalType q ⥤ C := (CompatibleType.IsInterval q).ι ⋙ CompatibleType.forget q

end IntervalType

namespace TightType

variable (q : Focus I K)

/-- The forgetful functor `U` on tight types. -/
abbrev forget : TightType q ⥤ C := (CompatibleType.IsTight q).ι ⋙ CompatibleType.forget q

/-- The inclusion `ι : T ⟶ I` of the tight types into the interval types. -/
abbrev toInterval : TightType q ⥤ IntervalType q :=
  ObjectProperty.ιOfLE CompatibleType.isTight_le_isInterval

end TightType

namespace CompatibleType

variable {q : Focus I K}

/-! ## Theorem 4.2: adjoints -/

variable (q) in
/-- `L(R) := (R, false, true)` (Section 4.1, "the extreme types"): no point and every test. -/
def allTests (R : C) : CompatibleType q := ⟨R, ∅, univ, empty_subset _⟩

variable (q) in
/-- `G(R) := (R, true, false)`: every point and no test. -/
def allPoints (R : C) : CompatibleType q := ⟨R, univ, ∅, fun _ _ _ hy => hy.elim⟩

/-- `false` is closed on the points of `R` exactly when no point of `R` passes every test. -/
theorem isClosed_empty_iff {R : C} :
    q.IsClosed (∅ : Set (I ⟶ R)) ↔ q.testPolar (univ : Set (R ⟶ K)) = ∅ := by
  rw [Focus.IsClosed, Focus.closure_eq_testPolar, Focus.polar_empty]

/-- `false` is closed on the tests of `R` exactly when no test of `R` passes every point. -/
theorem isTestClosed_empty_iff {R : C} :
    q.IsTestClosed (∅ : Set (R ⟶ K)) ↔ q.polar (univ : Set (I ⟶ R)) = ∅ := by
  rw [Focus.IsTestClosed, Focus.testClosure_eq_polar, Focus.testPolar_empty]

/-- **Theorem 4.2(1)** (Paper III at 964c2c6a, LOG-029): `L(R)` is an interval type exactly when
`false` is closed on the points of `R`. -/
theorem allTests_isInterval_iff {R : C} :
    IsInterval q (allTests q R) ↔ q.IsClosed (∅ : Set (I ⟶ R)) :=
  ⟨And.left, fun h => ⟨h, q.isTestClosed_univ⟩⟩

/-- **Theorem 4.2(1)**: `G(R)` is an interval type exactly when `false` is closed on the tests
of `R`. -/
theorem allPoints_isInterval_iff {R : C} :
    IsInterval q (allPoints q R) ↔ q.IsTestClosed (∅ : Set (R ⟶ K)) :=
  ⟨And.right, fun h => ⟨q.isClosed_univ, h⟩⟩

/-- **Theorem 4.2(1)**: when it is an interval type, `L(R)` is tight. -/
theorem isTight_allTests {R : C} (h : q.IsClosed (∅ : Set (I ⟶ R))) :
    IsTight q (allTests q R) :=
  ⟨(isClosed_empty_iff.1 h).symm, q.polar_empty.symm⟩

/-- **Theorem 4.2(1)**: when it is an interval type, `G(R)` is tight. -/
theorem isTight_allPoints {R : C} (h : q.IsTestClosed (∅ : Set (R ⟶ K))) :
    IsTight q (allPoints q R) :=
  ⟨q.testPolar_empty.symm, (isTestClosed_empty_iff.1 h).symm⟩

/-- If `q` rejects a scalar `z` with `z ≫ t = z` for every `t`, no test of `I` passes every point
of `I`. -/
theorem polar_univ_scalars_eq_empty {q : Focus I I} {z : I ⟶ I} (hz : ∀ t, z ≫ t = z)
    (hqz : ¬ q z) : q.polar (univ : Set (I ⟶ I)) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun t ht => hqz ?_
  have := ht (mem_univ z)
  rwa [Focus.Orthogonal, hz] at this

/-- **Theorem 4.2(1)**, with `s_∞`: for a scalar `z` that absorbs on both sides and an object `R`
with a point `u₀` and a test `x₀`, `L(R)` is an interval type exactly when `q` rejects `z`. -/
theorem allTests_isInterval_iff_of_absorbing {q : Focus I I} {z : I ⟶ I} (hz : ∀ s, z ≫ s = z)
    (hz' : ∀ s, s ≫ z = z) {R : C} (u₀ : I ⟶ R) (x₀ : R ⟶ I) :
    IsInterval q (allTests q R) ↔ ¬ q z := by
  rw [allTests_isInterval_iff, isClosed_empty_iff]
  refine ⟨fun h hqz => ?_, fun hqz => ?_⟩
  · have := q.comp_mem_testPolar_univ hz hqz u₀
    rw [h] at this
    exact this
  · have hU0 : q.SatisfiesU0 := ((q.tfae_of_absorbing hz hz').out 1 4).1 hqz
    exact q.testPolar_univ_eq_empty hU0 x₀

/-- **Theorem 4.2(1)**, with `s_∞`: for a scalar `z` that absorbs on both sides and an object `R`
with a point `u₀` and a test `x₀`, `G(R)` is an interval type exactly when `q` rejects `z`. -/
theorem allPoints_isInterval_iff_of_absorbing {q : Focus I I} {z : I ⟶ I} (hz : ∀ s, z ≫ s = z)
    (hz' : ∀ s, s ≫ z = z) {R : C} (u₀ : I ⟶ R) (x₀ : R ⟶ I) :
    IsInterval q (allPoints q R) ↔ ¬ q z := by
  rw [allPoints_isInterval_iff, isTestClosed_empty_iff]
  refine ⟨fun h hqz => ?_, fun hqz => q.polar_univ_eq_empty
    (polar_univ_scalars_eq_empty hz hqz) u₀⟩
  have := q.comp_mem_polar_univ hz' hqz x₀
  rw [h] at this
  exact this

/-- **Theorem 4.2(2)**: every morphism `R ⟶ S` is a map `L(R) ⟶ B`, for every type `B` on `S`. -/
theorem isMap_allTests {R : C} (B : CompatibleType q) (f : R ⟶ B.interface) :
    IsMap (allTests q R) B f :=
  ⟨fun _ hu => hu.elim, fun _ _ => mem_univ _⟩

/-- **Theorem 4.2(2)**: every morphism `S ⟶ R` is a map `B ⟶ G(R)`, for every type `B` on `S`. -/
theorem isMap_allPoints {R : C} (B : CompatibleType q) (f : B.interface ⟶ R) :
    IsMap B (allPoints q R) f :=
  ⟨fun _ _ => mem_univ _, fun _ hy => hy.elim⟩

variable (q) in
/-- `L` as a functor, acting on morphisms as the identity on series. -/
@[simps]
def allTestsFunctor : C ⥤ CompatibleType q where
  obj R := allTests q R
  map {_ S} f := Hom.mk' f (isMap_allTests (allTests q S) f)

variable (q) in
/-- `G` as a functor, acting on morphisms as the identity on series. -/
@[simps]
def allPointsFunctor : C ⥤ CompatibleType q where
  obj R := allPoints q R
  map {R _} f := Hom.mk' f (isMap_allPoints (allPoints q R) f)

variable (q) in
/-- **Theorem 4.2(3)**: `L ⊣ U` for compatible types, the bijection being the identity on
series. -/
def allTestsAdjunction : allTestsFunctor q ⊣ forget q :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ B =>
        { toFun := fun f => f.hom
          invFun := fun f => Hom.mk' f (isMap_allTests B f)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

variable (q) in
/-- **Theorem 4.2(3)**: `U ⊣ G` for compatible types, the bijection being the identity on
series. -/
def allPointsAdjunction : forget q ⊣ allPointsFunctor q :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A _ =>
        { toFun := fun f => Hom.mk' f (isMap_allPoints A f)
          invFun := fun f => f.hom
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- **Theorem 4.2(3)**: the unit of `L ⊣ U` is the identity. -/
@[simp] theorem allTestsAdjunction_unit_app (R : C) :
    (allTestsAdjunction q).unit.app R = 𝟙 R := rfl

/-- **Theorem 4.2(3)**: the counit of `L ⊣ U` is the identity on the interface. -/
@[simp] theorem allTestsAdjunction_counit_app_hom (B : CompatibleType q) :
    ((allTestsAdjunction q).counit.app B).hom = 𝟙 B.interface := rfl

/-- **Theorem 4.2(3)**: the unit of `U ⊣ G` is the identity on the interface. -/
@[simp] theorem allPointsAdjunction_unit_app_hom (A : CompatibleType q) :
    ((allPointsAdjunction q).unit.app A).hom = 𝟙 A.interface := rfl

/-- **Theorem 4.2(3)**: the counit of `U ⊣ G` is the identity. -/
@[simp] theorem allPointsAdjunction_counit_app (R : C) :
    (allPointsAdjunction q).counit.app R = 𝟙 R := rfl

/-- **Theorem 4.2(3)**: the forgetful functor preserves every limit that exists. -/
theorem forget_preservesLimits : Limits.PreservesLimitsOfSize (forget q) :=
  (allTestsAdjunction q).rightAdjoint_preservesLimits

/-- **Theorem 4.2(3)**: the forgetful functor preserves every colimit that exists. -/
theorem forget_preservesColimits : Limits.PreservesColimitsOfSize (forget q) :=
  (allPointsAdjunction q).leftAdjoint_preservesColimits

/-- **Theorem 4.2(3)** for a full subcategory `P` of compatible types that contains every
`L(R)`: `L ⊣ U`, with identities as units and counits. -/
def allTestsAdjunctionOf (P : ObjectProperty (CompatibleType q))
    (hP : ∀ R, P (allTests q R)) : P.lift (allTestsFunctor q) hP ⊣ P.ι ⋙ forget q :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ B =>
        { toFun := fun f => f.hom.hom
          invFun := fun f => ObjectProperty.homMk (Hom.mk' f (isMap_allTests B.obj f))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- **Theorem 4.2(3)** for a full subcategory `P` of compatible types that contains every
`G(R)`: `U ⊣ G`, with identities as units and counits. -/
def allPointsAdjunctionOf (P : ObjectProperty (CompatibleType q))
    (hP : ∀ R, P (allPoints q R)) : P.ι ⋙ forget q ⊣ P.lift (allPointsFunctor q) hP :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A _ =>
        { toFun := fun f => ObjectProperty.homMk (Hom.mk' f (isMap_allPoints A.obj f))
          invFun := fun f => f.hom.hom
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

@[simp] theorem allTestsAdjunctionOf_unit_app (P : ObjectProperty (CompatibleType q))
    (hP : ∀ R, P (allTests q R)) (R : C) : (allTestsAdjunctionOf P hP).unit.app R = 𝟙 R := rfl

@[simp] theorem allTestsAdjunctionOf_counit_app_hom (P : ObjectProperty (CompatibleType q))
    (hP : ∀ R, P (allTests q R)) (B : P.FullSubcategory) :
    ((allTestsAdjunctionOf P hP).counit.app B).hom.hom = 𝟙 B.obj.interface := rfl

@[simp] theorem allPointsAdjunctionOf_unit_app_hom (P : ObjectProperty (CompatibleType q))
    (hP : ∀ R, P (allPoints q R)) (A : P.FullSubcategory) :
    ((allPointsAdjunctionOf P hP).unit.app A).hom.hom = 𝟙 A.obj.interface := rfl

@[simp] theorem allPointsAdjunctionOf_counit_app (P : ObjectProperty (CompatibleType q))
    (hP : ∀ R, P (allPoints q R)) (R : C) : (allPointsAdjunctionOf P hP).counit.app R = 𝟙 R :=
  rfl

/-! ### Theorem 4.2(4): adjoints at every focus -/

variable (q) in
/-- `L'(R) := ⟨cl(false), cl(false)⟩ = (R, cl(false), true)` (Theorem 4.2(4)). -/
def closedAllTests (R : C) : CompatibleType q :=
  ⟨R, q.closure ∅, univ, fun u hu => by rwa [Focus.closure_eq_testPolar, Focus.polar_empty] at hu⟩

variable (q) in
/-- `G'(R) := ⟨true, true⟩ = (R, true, cl(false))` (Theorem 4.2(4)). -/
def closedAllPoints (R : C) : CompatibleType q :=
  ⟨R, univ, q.testClosure ∅, fun _ _ => by
    rw [Focus.testPolar_testClosure, Focus.testPolar_empty]
    exact mem_univ _⟩

/-- **Theorem 4.2(4)**: `L'(R)` is tight. -/
theorem isTight_closedAllTests (R : C) : IsTight q (closedAllTests q R) :=
  ⟨show q.closure ∅ = q.testPolar univ by rw [Focus.closure_eq_testPolar, Focus.polar_empty],
    show univ = q.polar (q.closure ∅) by rw [Focus.polar_closure, Focus.polar_empty]⟩

/-- **Theorem 4.2(4)**: `G'(R)` is tight. -/
theorem isTight_closedAllPoints (R : C) : IsTight q (closedAllPoints q R) :=
  ⟨show univ = q.testPolar (q.testClosure ∅) by
      rw [Focus.testPolar_testClosure, Focus.testPolar_empty],
    show q.testClosure ∅ = q.polar univ by rw [Focus.testClosure_eq_polar, Focus.testPolar_empty]⟩

/-- **Theorem 4.2(4)**: for every interval type `B` on `S`, every morphism `R ⟶ S` is a map
`L'(R) ⟶ B`. -/
theorem isMap_closedAllTests {R : C} {B : CompatibleType q} (hB : IsInterval q B)
    (f : R ⟶ B.interface) : IsMap (closedAllTests q R) B f :=
  ⟨q.mapsTo_closure f hB.1 (mapsTo_empty _ _), fun _ _ => mem_univ _⟩

/-- **Theorem 4.2(4)**: for every interval type `B` on `S`, every morphism `S ⟶ R` is a map
`B ⟶ G'(R)`. -/
theorem isMap_closedAllPoints {R : C} {B : CompatibleType q} (hB : IsInterval q B)
    (f : B.interface ⟶ R) : IsMap B (closedAllPoints q R) f :=
  ⟨fun _ _ => mem_univ _, q.mapsTo_testClosure f hB.2 (mapsTo_empty _ _)⟩

variable (q) in
/-- `L'` as a functor. -/
@[simps]
def closedAllTestsFunctor : C ⥤ CompatibleType q where
  obj R := closedAllTests q R
  map f := Hom.mk' f (isMap_closedAllTests
    (isTight_le_isInterval _ (isTight_closedAllTests _)) f)

variable (q) in
/-- `G'` as a functor. -/
@[simps]
def closedAllPointsFunctor : C ⥤ CompatibleType q where
  obj R := closedAllPoints q R
  map f := Hom.mk' f (isMap_closedAllPoints
    (isTight_le_isInterval _ (isTight_closedAllPoints _)) f)

/-- **Theorem 4.2(4)** for a full subcategory `P` of interval types that contains every `L'(R)`:
`L' ⊣ U`, with identities as units and counits. -/
def closedAllTestsAdjunctionOf (P : ObjectProperty (CompatibleType q)) (hPI : P ≤ IsInterval q)
    (hP : ∀ R, P (closedAllTests q R)) :
    P.lift (closedAllTestsFunctor q) hP ⊣ P.ι ⋙ forget q :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ B =>
        { toFun := fun f => f.hom.hom
          invFun := fun f =>
            ObjectProperty.homMk (Hom.mk' f (isMap_closedAllTests (hPI _ B.property) f))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- **Theorem 4.2(4)** for a full subcategory `P` of interval types that contains every `G'(R)`:
`U ⊣ G'`, with identities as units and counits. -/
def closedAllPointsAdjunctionOf (P : ObjectProperty (CompatibleType q)) (hPI : P ≤ IsInterval q)
    (hP : ∀ R, P (closedAllPoints q R)) :
    P.ι ⋙ forget q ⊣ P.lift (closedAllPointsFunctor q) hP :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A _ =>
        { toFun := fun f =>
            ObjectProperty.homMk (Hom.mk' f (isMap_closedAllPoints (hPI _ A.property) f))
          invFun := fun f => f.hom.hom
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

@[simp] theorem closedAllTestsAdjunctionOf_unit_app (P : ObjectProperty (CompatibleType q))
    (hPI : P ≤ IsInterval q) (hP : ∀ R, P (closedAllTests q R)) (R : C) :
    (closedAllTestsAdjunctionOf P hPI hP).unit.app R = 𝟙 R := rfl

@[simp] theorem closedAllTestsAdjunctionOf_counit_app_hom (P : ObjectProperty (CompatibleType q))
    (hPI : P ≤ IsInterval q) (hP : ∀ R, P (closedAllTests q R)) (B : P.FullSubcategory) :
    ((closedAllTestsAdjunctionOf P hPI hP).counit.app B).hom.hom = 𝟙 B.obj.interface := rfl

@[simp] theorem closedAllPointsAdjunctionOf_unit_app_hom
    (P : ObjectProperty (CompatibleType q)) (hPI : P ≤ IsInterval q)
    (hP : ∀ R, P (closedAllPoints q R)) (A : P.FullSubcategory) :
    ((closedAllPointsAdjunctionOf P hPI hP).unit.app A).hom.hom = 𝟙 A.obj.interface := rfl

@[simp] theorem closedAllPointsAdjunctionOf_counit_app (P : ObjectProperty (CompatibleType q))
    (hPI : P ≤ IsInterval q) (hP : ∀ R, P (closedAllPoints q R)) (R : C) :
    (closedAllPointsAdjunctionOf P hPI hP).counit.app R = 𝟙 R := rfl

/-- **Theorem 4.2(4)**: `L'(R) = L(R)` exactly when `false` is closed on the points of `R`. -/
theorem closedAllTests_eq_allTests_iff {R : C} :
    closedAllTests q R = allTests q R ↔ q.IsClosed (∅ : Set (I ⟶ R)) := by
  refine ⟨fun h => eq_of_heq (CompatibleType.mk.inj h).2.1, fun h => ?_⟩
  unfold closedAllTests allTests
  congr 1

/-- **Theorem 4.2(4)**: `G'(R) = G(R)` exactly when `false` is closed on the tests of `R`. -/
theorem closedAllPoints_eq_allPoints_iff {R : C} :
    closedAllPoints q R = allPoints q R ↔ q.IsTestClosed (∅ : Set (R ⟶ K)) := by
  refine ⟨fun h => eq_of_heq (CompatibleType.mk.inj h).2.2, fun h => ?_⟩
  unfold closedAllPoints allPoints
  congr 1

end CompatibleType

namespace IntervalType

open CompatibleType

variable (q : Focus I K)

/-- **Theorem 4.2(3)** for interval types: if `false` is closed on the points of every object
(in `Prog`, when `q` rejects `s_∞`), then `L ⊣ U`. -/
def allTestsAdjunction (h : ∀ R : C, q.IsClosed (∅ : Set (I ⟶ R))) :=
  allTestsAdjunctionOf (IsInterval q) fun R => allTests_isInterval_iff.2 (h R)

/-- **Theorem 4.2(3)** for interval types: if `false` is closed on the tests of every object,
then `U ⊣ G`. -/
def allPointsAdjunction (h : ∀ R : C, q.IsTestClosed (∅ : Set (R ⟶ K))) :=
  allPointsAdjunctionOf (IsInterval q) fun R => allPoints_isInterval_iff.2 (h R)

/-- **Theorem 4.2(4)** for interval types: `L' ⊣ U` at every focus. -/
def closedAllTestsAdjunction :=
  closedAllTestsAdjunctionOf (IsInterval q) le_rfl fun R =>
    isTight_le_isInterval _ (isTight_closedAllTests (q := q) R)

/-- **Theorem 4.2(4)** for interval types: `U ⊣ G'` at every focus. -/
def closedAllPointsAdjunction :=
  closedAllPointsAdjunctionOf (IsInterval q) le_rfl fun R =>
    isTight_le_isInterval _ (isTight_closedAllPoints (q := q) R)

/-- **Theorem 4.2(3)**: the forgetful functor on interval types is faithful. -/
instance : (forget q).Faithful := inferInstance

/-- **Theorem 4.2(3)**: the forgetful functor on interval types preserves every limit that exists,
at every focus (it has the left adjoint `L'`). -/
theorem forget_preservesLimits : Limits.PreservesLimitsOfSize (forget q) :=
  (closedAllTestsAdjunction q).rightAdjoint_preservesLimits

/-- **Theorem 4.2(3)**: the forgetful functor on interval types preserves every colimit that
exists, at every focus (it has the right adjoint `G'`). -/
theorem forget_preservesColimits : Limits.PreservesColimitsOfSize (forget q) :=
  (closedAllPointsAdjunction q).leftAdjoint_preservesColimits

end IntervalType

namespace TightType

open CompatibleType

variable (q : Focus I K)

/-- **Theorem 4.2(3)** for tight types: if `false` is closed on the points of every object, then
`L ⊣ U`. -/
def allTestsAdjunction (h : ∀ R : C, q.IsClosed (∅ : Set (I ⟶ R))) :=
  allTestsAdjunctionOf (IsTight q) fun R => isTight_allTests (h R)

/-- **Theorem 4.2(3)** for tight types: if `false` is closed on the tests of every object, then
`U ⊣ G`. -/
def allPointsAdjunction (h : ∀ R : C, q.IsTestClosed (∅ : Set (R ⟶ K))) :=
  allPointsAdjunctionOf (IsTight q) fun R => isTight_allPoints (h R)

/-- **Theorem 4.2(4)** for tight types: `L' ⊣ U` at every focus. -/
def closedAllTestsAdjunction :=
  closedAllTestsAdjunctionOf (IsTight q) isTight_le_isInterval isTight_closedAllTests

/-- **Theorem 4.2(4)** for tight types: `U ⊣ G'` at every focus. -/
def closedAllPointsAdjunction :=
  closedAllPointsAdjunctionOf (IsTight q) isTight_le_isInterval isTight_closedAllPoints

/-- **Theorem 4.2(3)**: the forgetful functor on tight types is faithful. -/
instance : (forget q).Faithful := inferInstance

/-- **Theorem 4.2(3)**: the forgetful functor on tight types preserves every limit that exists. -/
theorem forget_preservesLimits : Limits.PreservesLimitsOfSize (forget q) :=
  (closedAllTestsAdjunction q).rightAdjoint_preservesLimits

/-- **Theorem 4.2(3)**: the forgetful functor on tight types preserves every colimit that
exists. -/
theorem forget_preservesColimits : Limits.PreservesColimitsOfSize (forget q) :=
  (closedAllPointsAdjunction q).leftAdjoint_preservesColimits

end TightType

end Contraction.Logic
