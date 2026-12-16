import TranscendentalSyntaxMathlib.Types.Types

/-!
# Closing one side of a type

Paper III (Logic) at 964c2c6a, Section 4.3: Proposition 4.6 (closing one side, LOG-033).

For a focus `q : Focus I K` in a category `C` (`TranscendentalSyntaxMathlib.Types.Polars`), with the compatible
types of `TranscendentalSyntaxMathlib.Types.Types`:
* `CompatibleType.HasClosedPoints q` and `CompatibleType.HasClosedTests q`: the full
  subcategories `C⁺` and `C⁻` of the compatible types with closed points and with closed tests;
  an interval type is one in both (`CompatibleType.isInterval_iff`).
* `CompatibleType.closePointsObj q A := (R, cl(U), X)` and
  `CompatibleType.closeTestsObj q A := (R, U, cl(X))`, acting on maps as the identity on series.
* (1) `CompatibleType.closePoints : C ⥤ C⁺` and `CompatibleType.closePointsAdjunction`:
  `clp ⊣` the inclusion, with `C(clp A, B) = C(A, B)` for `B` with closed points
  (`CompatibleType.isMap_closePointsObj_iff`) and the identity as unit.
* (2) `CompatibleType.closeTests : C ⥤ C⁻` and `CompatibleType.closeTestsAdjunction`: the
  inclusion `⊣ clt`, with `C(A, clt B) = C(A, B)` for `A` with closed tests
  (`CompatibleType.isMap_closeTestsObj_iff`) and the identity as counit. It is proved directly,
  not through the dual type.
* (3) `CompatibleType.closePointsInterval` with `CompatibleType.closePointsIntervalAdjunction`, a
  reflection of `C⁻` onto `I`, and `CompatibleType.closeTestsInterval` with
  `CompatibleType.closeTestsIntervalAdjunction`, a coreflection of `C⁺` onto `I`; the identity is
  a map `A ⟶ clp clt A` exactly when the tests of `A` are closed
  (`CompatibleType.isMap_id_closePointsObj_closeTestsObj_iff`), and a map `clp clt A ⟶ A`
  exactly when its points are (`CompatibleType.isMap_closePointsObj_closeTestsObj_id_iff`).

It uses `Contraction.Logic.Focus` with its polars, closures and transfer
(`TranscendentalSyntaxMathlib.Types.Polars`), the types of `TranscendentalSyntaxMathlib.Types.Types`, and no declaration of the
core.
-/

namespace Contraction.Logic

open CategoryTheory Set

universe v u

variable {C : Type u} [Category.{v} C] {I K : C}

namespace CompatibleType

variable {q : Focus I K}

variable (q) in
/-- `C⁺`: the compatible types with closed points (Section 4.3). -/
def HasClosedPoints : ObjectProperty (CompatibleType q) := fun A => q.IsClosed A.points

variable (q) in
/-- `C⁻`: the compatible types with closed tests (Section 4.3). -/
def HasClosedTests : ObjectProperty (CompatibleType q) := fun A => q.IsTestClosed A.tests

theorem isInterval_iff {A : CompatibleType q} :
    IsInterval q A ↔ HasClosedPoints q A ∧ HasClosedTests q A :=
  Iff.rfl

theorem isInterval_le_hasClosedPoints : IsInterval q ≤ HasClosedPoints q := fun _ h => h.1

theorem isInterval_le_hasClosedTests : IsInterval q ≤ HasClosedTests q := fun _ h => h.2

variable (q) in
/-- `clp(R, U, X) := (R, cl(U), X)` (Section 4.3). -/
def closePointsObj (A : CompatibleType q) : CompatibleType q :=
  ⟨A.interface, q.closure A.points, A.tests,
    (q.closure_subset_iff (q.isClosed_testPolar _)).2 A.compatible⟩

variable (q) in
/-- `clt(R, U, X) := (R, U, cl(X))` (Section 4.3). -/
def closeTestsObj (A : CompatibleType q) : CompatibleType q :=
  ⟨A.interface, A.points, q.testClosure A.tests, by
    rw [Focus.testPolar_testClosure]
    exact A.compatible⟩

/-- A map `A ⟶ B` is a map `clp A ⟶ clp B` (Proposition 4.6(1)). -/
theorem IsMap.closePointsObj {A B : CompatibleType q} {f : A.interface ⟶ B.interface}
    (hf : IsMap A B f) : IsMap (closePointsObj q A) (closePointsObj q B) f :=
  ⟨q.mapsTo_closure_closure f hf.1, hf.2⟩

/-- A map `A ⟶ B` is a map `clt A ⟶ clt B` (Proposition 4.6(2)). -/
theorem IsMap.closeTestsObj {A B : CompatibleType q} {f : A.interface ⟶ B.interface}
    (hf : IsMap A B f) : IsMap (closeTestsObj q A) (closeTestsObj q B) f :=
  ⟨hf.1, q.mapsTo_testClosure_testClosure f hf.2⟩

/-- **Proposition 4.6(1)** (Paper III at 964c2c6a, LOG-033): `C(clp A, B) = C(A, B)` for every
`B` with closed points. -/
theorem isMap_closePointsObj_iff {A B : CompatibleType q} (hB : q.IsClosed B.points)
    (f : A.interface ⟶ B.interface) : IsMap (closePointsObj q A) B f ↔ IsMap A B f :=
  ⟨fun h => ⟨h.1.mono_left (q.subset_closure _), h.2⟩,
    fun h => ⟨q.mapsTo_closure f hB h.1, h.2⟩⟩

/-- **Proposition 4.6(2)** (Paper III at 964c2c6a, LOG-033): `C(A, clt B) = C(A, B)` for every
`A` with closed tests. -/
theorem isMap_closeTestsObj_iff {A B : CompatibleType q} (hA : q.IsTestClosed A.tests)
    (f : A.interface ⟶ B.interface) : IsMap A (closeTestsObj q B) f ↔ IsMap A B f :=
  ⟨fun h => ⟨h.1, h.2.mono_left (q.subset_testClosure _)⟩,
    fun h => ⟨h.1, q.mapsTo_testClosure f hA h.2⟩⟩

variable (q) in
/-- **Proposition 4.6(1)**: `clp` is a functor `C ⥤ C⁺`, acting on maps as the identity on
series. -/
@[simps obj]
def closePoints : CompatibleType q ⥤ (HasClosedPoints q).FullSubcategory where
  obj A := ⟨closePointsObj q A, q.isClosed_closure _⟩
  map f := ObjectProperty.homMk (Hom.mk' f.hom f.isMap.closePointsObj)

variable (q) in
/-- **Proposition 4.6(2)**: `clt` is a functor `C ⥤ C⁻`, acting on maps as the identity on
series. -/
@[simps obj]
def closeTests : CompatibleType q ⥤ (HasClosedTests q).FullSubcategory where
  obj A := ⟨closeTestsObj q A, q.isTestClosed_testClosure _⟩
  map f := ObjectProperty.homMk (Hom.mk' f.hom f.isMap.closeTestsObj)

variable (q) in
/-- **Proposition 4.6(1)** (Paper III at 964c2c6a, LOG-033): `clp` is left adjoint to the
inclusion `C⁺ ⥤ C`, the bijection being the identity on series. -/
def closePointsAdjunction : closePoints q ⊣ (HasClosedPoints q).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ B =>
        { toFun := fun f => Hom.mk' f.hom.hom ((isMap_closePointsObj_iff B.property _).1 f.hom.isMap)
          invFun := fun f =>
            ObjectProperty.homMk (Hom.mk' f.hom ((isMap_closePointsObj_iff B.property _).2 f.isMap))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

variable (q) in
/-- **Proposition 4.6(2)** (Paper III at 964c2c6a, LOG-033): `clt` is right adjoint to the
inclusion `C⁻ ⥤ C`, the bijection being the identity on series. -/
def closeTestsAdjunction : (HasClosedTests q).ι ⊣ closeTests q :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A _ =>
        { toFun := fun f =>
            ObjectProperty.homMk (Hom.mk' f.hom ((isMap_closeTestsObj_iff A.property _).2 f.isMap))
          invFun := fun f => Hom.mk' f.hom.hom ((isMap_closeTestsObj_iff A.property _).1 f.hom.isMap)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- **Proposition 4.6(1)**: the unit of `clp ⊣ ι` is `id_R : A ⟶ clp A`. -/
@[simp] theorem closePointsAdjunction_unit_app (A : CompatibleType q) :
    ((closePointsAdjunction q).unit.app A).hom = 𝟙 A.interface := rfl

/-- **Proposition 4.6(2)**: the counit of `ι ⊣ clt` is `id_S : clt B ⟶ B`. -/
@[simp] theorem closeTestsAdjunction_counit_app (B : CompatibleType q) :
    ((closeTestsAdjunction q).counit.app B).hom = 𝟙 B.interface := rfl

/-! ### Proposition 4.6(3): restrictions to interval types -/

variable (q) in
/-- **Proposition 4.6(3)**: `clp` restricted to `C⁻ ⥤ I`. -/
@[simps obj]
def closePointsInterval : (HasClosedTests q).FullSubcategory ⥤ IntervalType q where
  obj A := ⟨closePointsObj q A.obj, q.isClosed_closure _, A.property⟩
  map f := ObjectProperty.homMk (Hom.mk' f.hom.hom f.hom.isMap.closePointsObj)

variable (q) in
/-- **Proposition 4.6(3)**: `clt` restricted to `C⁺ ⥤ I`. -/
@[simps obj]
def closeTestsInterval : (HasClosedPoints q).FullSubcategory ⥤ IntervalType q where
  obj A := ⟨closeTestsObj q A.obj, A.property, q.isTestClosed_testClosure _⟩
  map f := ObjectProperty.homMk (Hom.mk' f.hom.hom f.hom.isMap.closeTestsObj)

variable (q) in
/-- **Proposition 4.6(3)** (Paper III at 964c2c6a, LOG-033): `clp` restricts to a reflection of
`C⁻` onto `I`: it is left adjoint to the inclusion `I ⥤ C⁻`. -/
def closePointsIntervalAdjunction :
    closePointsInterval q ⊣ ObjectProperty.ιOfLE isInterval_le_hasClosedTests :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ B =>
        { toFun := fun f => ObjectProperty.homMk
            (Hom.mk' f.hom.hom ((isMap_closePointsObj_iff B.property.1 _).1 f.hom.isMap))
          invFun := fun f => ObjectProperty.homMk
            (Hom.mk' f.hom.hom ((isMap_closePointsObj_iff B.property.1 _).2 f.hom.isMap))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

variable (q) in
/-- **Proposition 4.6(3)** (Paper III at 964c2c6a, LOG-033): `clt` restricts to a coreflection of
`C⁺` onto `I`: it is right adjoint to the inclusion `I ⥤ C⁺`. -/
def closeTestsIntervalAdjunction :
    ObjectProperty.ιOfLE isInterval_le_hasClosedPoints ⊣ closeTestsInterval q :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A _ =>
        { toFun := fun f => ObjectProperty.homMk
            (Hom.mk' f.hom.hom ((isMap_closeTestsObj_iff A.property.2 _).2 f.hom.isMap))
          invFun := fun f => ObjectProperty.homMk
            (Hom.mk' f.hom.hom ((isMap_closeTestsObj_iff A.property.2 _).1 f.hom.isMap))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- **Proposition 4.6(3)**: the unit of the reflection is the identity on series. -/
@[simp] theorem closePointsIntervalAdjunction_unit_app (A : (HasClosedTests q).FullSubcategory) :
    ((closePointsIntervalAdjunction q).unit.app A).hom.hom = 𝟙 A.obj.interface := rfl

/-- **Proposition 4.6(3)**: the counit of the coreflection is the identity on series. -/
@[simp] theorem closeTestsIntervalAdjunction_counit_app
    (B : (HasClosedPoints q).FullSubcategory) :
    ((closeTestsIntervalAdjunction q).counit.app B).hom.hom = 𝟙 B.obj.interface := rfl

/-- **Proposition 4.6(3)** (Paper III at 964c2c6a, LOG-033): the identity is a map
`A ⟶ clp clt A` exactly when the tests of `A` are closed. -/
theorem isMap_id_closePointsObj_closeTestsObj_iff (A : CompatibleType q) :
    IsMap A (closePointsObj q (closeTestsObj q A)) (𝟙 A.interface) ↔ q.IsTestClosed A.tests := by
  refine ⟨fun h => ?_, fun h => ⟨fun (u : I ⟶ A.interface) hu => ?_,
    fun (x : A.interface ⟶ K) hx => ?_⟩⟩
  · refine subset_antisymm (fun (x : A.interface ⟶ K) hx => ?_) (q.subset_testClosure _)
    have : 𝟙 A.interface ≫ x ∈ A.tests := h.2 hx
    rwa [Category.id_comp] at this
  · show u ≫ 𝟙 A.interface ∈ q.closure A.points
    rw [Category.comp_id]
    exact q.subset_closure _ hu
  · show 𝟙 A.interface ≫ x ∈ A.tests
    rw [Category.id_comp, ← h]
    exact hx

/-- **Proposition 4.6(3)**: the identity is a map `clp clt A ⟶ A` exactly when the points of `A`
are closed. -/
theorem isMap_closePointsObj_closeTestsObj_id_iff (A : CompatibleType q) :
    IsMap (closePointsObj q (closeTestsObj q A)) A (𝟙 A.interface) ↔ q.IsClosed A.points := by
  refine ⟨fun h => ?_, fun h => ⟨fun (u : I ⟶ A.interface) hu => ?_,
    fun (x : A.interface ⟶ K) hx => ?_⟩⟩
  · refine subset_antisymm (fun (u : I ⟶ A.interface) hu => ?_) (q.subset_closure _)
    have : u ≫ 𝟙 A.interface ∈ A.points := h.1 hu
    rwa [Category.comp_id] at this
  · show u ≫ 𝟙 A.interface ∈ A.points
    rw [Category.comp_id, ← h]
    exact hu
  · show 𝟙 A.interface ≫ x ∈ q.testClosure A.tests
    rw [Category.id_comp]
    exact q.subset_testClosure _ hx

end CompatibleType

end Contraction.Logic
