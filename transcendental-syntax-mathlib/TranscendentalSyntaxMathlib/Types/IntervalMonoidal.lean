import TranscendentalSyntaxMathlib.Types.Monoidal

/-!
# Interval and tight types form star-autonomous categories

Paper III (Logic) at main 0e8f3800, Theorem 4.11(3) (LOG-038): over a symmetric monoidal closed
category with a focus on the scalars, the interval types and the tight types form
star-autonomous categories, with the interval tensor `A ⊗ B := clp(A ⊗s B)`, its unit
`1 := (I, pol(q), q)`, the internal hom `clt(A ⊸ B)`, Paper III's `A* ⅋ B`, and the dualising
object `⊥ := (I, q, pol(q))`, Paper III's `1⁻ = (1⁺)*`, defined here without duals, when the
unit of the category is dualising; the inclusion `ι` of the tight types into the interval types
and the forgetful functors preserve the structure. Star-autonomy is Barr's formulation
(`Types/StarAutonomous.lean`).

The two categories are treated at once, as the full subcategories of slack types for a property
`P` that holds only of interval types and is closed under the interval tensor, its unit and the
internal hom (`IsIntervalMonoidal`, `IsIntervalClosed`); `IsInterval` and `IsTight` are such
properties.

* Closing the points of a factor changes neither the points nor the tests of the interval tensor
  (`tensorTests_closePointsObj_left`, `tensorTests_closePointsObj_right`): `(A ⊗ B) ⊗ D` and
  `A ⊗ (B ⊗ D)` are the point closures of the slack tensors, and so are `1 ⊗ A` and `A ⊗ 1`.
  Hence the structure maps of `C` are maps of interval types (`isMap_intervalAssociator_hom`,
  ..., `isMap_intervalRightUnitor_inv`), as Paper III's proof says.
* `IntervalMonoidal.monoidalCategory`, `IntervalMonoidal.braidedCategory`,
  `IntervalMonoidal.symmetricCategory` and `IntervalMonoidal.monoidalClosed`, by
  `Monoidal.induced` along the forgetful functor, which is strict monoidal and braided; the
  internal hom is `intervalHom`, by currying (`isMap_curry_iff_intervalTensor`). Tight types are
  closed under it (`isTight_intervalHom`). Currying, evaluation and Lean's dual of a map are those
  of `C` (`IntervalMonoidal.curry_hom_hom`, `IntervalMonoidal.uncurry_hom_hom`,
  `IntervalMonoidal.ihom_ev_app_hom_hom`, `IntervalMonoidal.pre_app_hom_hom`).
* The maps to `⊥` are the tests (`isMap_parUnit_iff`); the internal hom from `A` to `⊥` is
  `(R ⊸ I, X, U)`, Paper III's `A* = (R*, X, U)` with `R*` read as `R ⊸ I`
  (`intervalHom_parUnit_points`, `intervalHom_parUnit_tests`); `⊥` is dualising when the unit
  of `C` is (`IntervalMonoidal.isDualising_parUnit`), and `IntervalMonoidal.starAutonomous`.
* The inclusion `ι` is strict monoidal and braided (`IntervalMonoidal.inclusionMonoidal`,
  `IntervalMonoidal.inclusionBraided`).
* **Theorem 4.11(3)**: `intervalStarAutonomy`.

It uses the interval tensor and unit of `TranscendentalSyntaxMathlib.Types.Tensor`, the closing
of `TranscendentalSyntaxMathlib.Types.Closing`, the internal hom of
`TranscendentalSyntaxMathlib.Types.Currying` and the slack structure of
`TranscendentalSyntaxMathlib.Types.Monoidal`, and no declaration of the core.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory MonoidalClosed Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace SlackType

variable {K : C} {q : Focus (𝟙_ C) K}

/-! ## Closing the points of a factor of the tensor -/

/-- `q` is closed on the tests of `I`, as `q = pol{ζ}`. -/
theorem isTestClosed_accepted_unit : q.IsTestClosed q.accepted := by
  rw [← q.polar_singleton_unit]
  exact q.isTestClosed_polar _

/-- `pol(q) = cl{ζ}` on the points of `I`. -/
theorem testPolar_accepted_eq_closure : q.testPolar q.accepted = q.closure {𝟙 (𝟙_ C)} := by
  rw [Focus.closure_eq_testPolar, q.polar_singleton_unit]

/-- Closing the points of the left factor does not change the tests of the slack tensor. -/
theorem tensorTests_closePointsObj_left {A B : SlackType q} (hX : q.IsTestClosed A.tests)
    (hY : q.IsTestClosed B.tests) : tensorTests (closePointsObj q A) B = tensorTests A B := by
  rw [tensorTests_eq (A := closePointsObj q A) hX hY, tensorTests_eq hX hY]
  show q.polar (pointSums (q.closure A.points) (q.testPolar B.tests)) ∩
      q.polar (pointSums (q.testPolar A.tests) B.points) = _
  rw [q.polar_pointSums_closure_left]

/-- Closing the points of the right factor does not change the tests of the slack tensor. -/
theorem tensorTests_closePointsObj_right {A B : SlackType q} (hX : q.IsTestClosed A.tests)
    (hY : q.IsTestClosed B.tests) : tensorTests A (closePointsObj q B) = tensorTests A B := by
  rw [tensorTests_eq (B := closePointsObj q B) hX hY, tensorTests_eq hX hY]
  show q.polar (pointSums A.points (q.testPolar B.tests)) ∩
      q.polar (pointSums (q.testPolar A.tests) (q.closure B.points)) = _
  rw [q.polar_pointSums_closure_right]

theorem intervalTensor_intervalTensor_left_points (A B D : SlackType q) :
    (intervalTensor (intervalTensor A B) D).points =
      q.closure (pointSums (pointSums A.points B.points) D.points) :=
  q.closure_pointSums_closure_left (pointSums A.points B.points) D.points

theorem intervalTensor_intervalTensor_left_tests {A B D : SlackType q}
    (hX : q.IsTestClosed A.tests) (hY : q.IsTestClosed B.tests) (hZ : q.IsTestClosed D.tests) :
    (intervalTensor (intervalTensor A B) D).tests = tensorTests (tensor A B) D :=
  tensorTests_closePointsObj_left (A := tensor A B) (isTestClosed_tensorTests hX hY) hZ

theorem intervalTensor_intervalTensor_right_points (A B D : SlackType q) :
    (intervalTensor A (intervalTensor B D)).points =
      q.closure (pointSums A.points (pointSums B.points D.points)) :=
  q.closure_pointSums_closure_right A.points (pointSums B.points D.points)

theorem intervalTensor_intervalTensor_right_tests {A B D : SlackType q}
    (hX : q.IsTestClosed A.tests) (hY : q.IsTestClosed B.tests) (hZ : q.IsTestClosed D.tests) :
    (intervalTensor A (intervalTensor B D)).tests = tensorTests A (tensor B D) :=
  tensorTests_closePointsObj_right (B := tensor B D) hX (isTestClosed_tensorTests hY hZ)

theorem intervalTensor_intervalUnit_left_points (A : SlackType q) :
    (intervalTensor (intervalUnit q) A).points = q.closure (pointSums {𝟙 (𝟙_ C)} A.points) := by
  show q.closure (pointSums (q.testPolar q.accepted) A.points) = _
  rw [testPolar_accepted_eq_closure, q.closure_pointSums_closure_left]

theorem intervalTensor_intervalUnit_left_tests {A : SlackType q} (hX : q.IsTestClosed A.tests) :
    (intervalTensor (intervalUnit q) A).tests = tensorTests (tensorUnit q) A := by
  show tensorTests (intervalUnit q) A = _
  rw [tensorTests_eq (A := intervalUnit q) isTestClosed_accepted_unit hX,
    tensorTests_eq (A := tensorUnit q) isTestClosed_accepted_unit hX]
  show q.polar (pointSums (q.testPolar q.accepted) (q.testPolar A.tests)) ∩
      q.polar (pointSums (q.testPolar q.accepted) A.points) =
    q.polar (pointSums {𝟙 (𝟙_ C)} (q.testPolar A.tests)) ∩
      q.polar (pointSums (q.testPolar q.accepted) A.points)
  congr 1
  rw [testPolar_accepted_eq_closure, q.polar_pointSums_closure_left]

theorem intervalTensor_intervalUnit_right_points (A : SlackType q) :
    (intervalTensor A (intervalUnit q)).points = q.closure (pointSums A.points {𝟙 (𝟙_ C)}) := by
  show q.closure (pointSums A.points (q.testPolar q.accepted)) = _
  rw [testPolar_accepted_eq_closure, q.closure_pointSums_closure_right]

theorem intervalTensor_intervalUnit_right_tests {A : SlackType q} (hX : q.IsTestClosed A.tests) :
    (intervalTensor A (intervalUnit q)).tests = tensorTests A (tensorUnit q) := by
  show tensorTests A (intervalUnit q) = _
  rw [tensorTests_eq (B := intervalUnit q) hX isTestClosed_accepted_unit,
    tensorTests_eq (B := tensorUnit q) hX isTestClosed_accepted_unit]
  show q.polar (pointSums A.points (q.testPolar q.accepted)) ∩
      q.polar (pointSums (q.testPolar A.tests) (q.testPolar q.accepted)) =
    q.polar (pointSums A.points (q.testPolar q.accepted)) ∩
      q.polar (pointSums (q.testPolar A.tests) {𝟙 (𝟙_ C)})
  congr 1
  rw [testPolar_accepted_eq_closure, q.polar_pointSums_closure_right]

/-! ## The structure maps are maps of interval types -/

/-- The associator is a map `(A ⊗ B) ⊗ D ⟶ A ⊗ (B ⊗ D)` of interval tensors. -/
theorem isMap_intervalAssociator_hom {A B D : SlackType q} (hX : q.IsTestClosed A.tests)
    (hY : q.IsTestClosed B.tests) (hZ : q.IsTestClosed D.tests) :
    IsMap (intervalTensor (intervalTensor A B) D) (intervalTensor A (intervalTensor B D))
      (α_ A.interface B.interface D.interface).hom := by
  have h := (isMap_associator_hom A B D).closePointsObj
  refine ⟨?_, ?_⟩
  · rw [intervalTensor_intervalTensor_left_points, intervalTensor_intervalTensor_right_points]
    exact h.1
  · rw [intervalTensor_intervalTensor_left_tests hX hY hZ,
      intervalTensor_intervalTensor_right_tests hX hY hZ]
    exact h.2

/-- The inverse associator is a map `A ⊗ (B ⊗ D) ⟶ (A ⊗ B) ⊗ D` of interval tensors. -/
theorem isMap_intervalAssociator_inv {A B D : SlackType q} (hX : q.IsTestClosed A.tests)
    (hY : q.IsTestClosed B.tests) (hZ : q.IsTestClosed D.tests) :
    IsMap (intervalTensor A (intervalTensor B D)) (intervalTensor (intervalTensor A B) D)
      (α_ A.interface B.interface D.interface).inv := by
  have h := (isMap_associator_inv A B D).closePointsObj
  refine ⟨?_, ?_⟩
  · rw [intervalTensor_intervalTensor_left_points, intervalTensor_intervalTensor_right_points]
    exact h.1
  · rw [intervalTensor_intervalTensor_left_tests hX hY hZ,
      intervalTensor_intervalTensor_right_tests hX hY hZ]
    exact h.2

/-- The left unitor is a map `1 ⊗ A ⟶ A` for an interval type `A`. -/
theorem isMap_intervalLeftUnitor_hom {A : SlackType q} (hA : IsInterval q A) :
    IsMap (intervalTensor (intervalUnit q) A) A (λ_ A.interface).hom := by
  have h := (isMap_closePointsObj_iff (A := tensor (tensorUnit q) A) hA.1 _).2
    (isMap_leftUnitor_hom A)
  refine ⟨?_, ?_⟩
  · rw [intervalTensor_intervalUnit_left_points]
    exact h.1
  · rw [intervalTensor_intervalUnit_left_tests hA.2]
    exact h.2

/-- The inverse left unitor is a map `A ⟶ 1 ⊗ A` for an interval type `A`. -/
theorem isMap_intervalLeftUnitor_inv {A : SlackType q} (hA : IsInterval q A) :
    IsMap A (intervalTensor (intervalUnit q) A) (λ_ A.interface).inv := by
  have h := (isMap_leftUnitor_inv A).closePointsObj
  refine ⟨?_, ?_⟩
  · rw [intervalTensor_intervalUnit_left_points]
    exact h.1.mono_left (q.subset_closure _)
  · rw [intervalTensor_intervalUnit_left_tests hA.2]
    exact h.2

/-- The right unitor is a map `A ⊗ 1 ⟶ A` for an interval type `A`. -/
theorem isMap_intervalRightUnitor_hom {A : SlackType q} (hA : IsInterval q A) :
    IsMap (intervalTensor A (intervalUnit q)) A (ρ_ A.interface).hom := by
  have h := (isMap_closePointsObj_iff (A := tensor A (tensorUnit q)) hA.1 _).2
    (tensorUnitIso A).hom.isMap
  refine ⟨?_, ?_⟩
  · rw [intervalTensor_intervalUnit_right_points]
    exact h.1
  · rw [intervalTensor_intervalUnit_right_tests hA.2]
    exact h.2

/-- The inverse right unitor is a map `A ⟶ A ⊗ 1` for an interval type `A`. -/
theorem isMap_intervalRightUnitor_inv {A : SlackType q} (hA : IsInterval q A) :
    IsMap A (intervalTensor A (intervalUnit q)) (ρ_ A.interface).inv := by
  have h := (tensorUnitIso A).inv.isMap.closePointsObj
  refine ⟨?_, ?_⟩
  · rw [intervalTensor_intervalUnit_right_points]
    exact h.1.mono_left (q.subset_closure _)
  · rw [intervalTensor_intervalUnit_right_tests hA.2]
    exact h.2

/-! ## Tight types are closed under the internal hom -/

section Hom

variable [MonoidalClosed C]

theorem isMap_uncurry_iff_intervalTensor {A B D : SlackType q} (hY : q.IsTestClosed B.tests)
    (hW : q.IsClosed D.points) (g : B.interface ⟶ (ihom A.interface).obj D.interface) :
    IsMap (intervalTensor A B) D (uncurry g) ↔ IsMap B (intervalHom A D) g := by
  rw [← isMap_curry_iff_intervalTensor hY hW, curry_uncurry]

/-- For tight types, the maps `A ⟶ B` are the points of `R ⊸ S` that pass the tests `u + y`. -/
theorem linearHom_points_eq_of_isTight {A B : SlackType q} (hA : IsTight q A)
    (hB : IsTight q B) :
    (linearHom A B).points = q.testPolar (image2 evalTest A.points B.tests) := by
  rw [linearHom_points_eq (isTight_le_isInterval A hA).2 (isTight_le_isInterval B hB).1,
    ← hB.2, ← hA.1, union_self]

/-- **Theorem 4.11(3)**: the internal hom `clt(A ⊸ B)` of two tight types is tight. -/
theorem isTight_intervalHom {A B : SlackType q} (hA : IsTight q A) (hB : IsTight q B) :
    IsTight q (intervalHom A B) := by
  have h := linearHom_points_eq_of_isTight hA hB
  refine ⟨?_, ?_⟩
  · show (linearHom A B).points = q.testPolar (q.testClosure (image2 evalTest A.points B.tests))
    rw [h, Focus.testPolar_testClosure]
  · show q.testClosure (image2 evalTest A.points B.tests) = q.polar (linearHom A B).points
    rw [h]
    rfl

end Hom

/-! ## Properties closed under the interval structure -/

/-- A property of slack types that holds only of interval types, is closed under the interval
tensor and holds of its unit: the interval types and the tight types. -/
class IsIntervalMonoidal (P : ObjectProperty (SlackType q)) : Prop where
  le_isInterval : P ≤ IsInterval q
  intervalTensor_mem {A B : SlackType q} : P A → P B → P (intervalTensor A B)
  intervalUnit_mem : P (intervalUnit q)

/-- A property of slack types closed under the internal hom `clt(A ⊸ B)`. -/
class IsIntervalClosed [MonoidalClosed C] (P : ObjectProperty (SlackType q)) : Prop where
  intervalHom_mem {A B : SlackType q} : P A → P B → P (intervalHom A B)

instance isIntervalMonoidal_isInterval : IsIntervalMonoidal (IsInterval q) where
  le_isInterval := le_rfl
  intervalTensor_mem hA hB := isInterval_intervalTensor hA.2 hB.2
  intervalUnit_mem := isTight_le_isInterval _ isTight_intervalUnit

instance isIntervalMonoidal_isTight : IsIntervalMonoidal (IsTight q) where
  le_isInterval := isTight_le_isInterval
  intervalTensor_mem hA hB := isTight_intervalTensor hA hB
  intervalUnit_mem := isTight_intervalUnit

instance isIntervalClosed_isInterval [MonoidalClosed C] : IsIntervalClosed (IsInterval q) where
  intervalHom_mem hA hB := isInterval_intervalHom hA.2 hB.1

instance isIntervalClosed_isTight [MonoidalClosed C] : IsIntervalClosed (IsTight q) where
  intervalHom_mem hA hB := isTight_intervalHom hA hB

namespace IntervalMonoidal

variable (P : ObjectProperty (SlackType q)) [IsIntervalMonoidal P]

variable {P} in
theorem isInterval_obj (A : P.FullSubcategory) : IsInterval q A.obj :=
  IsIntervalMonoidal.le_isInterval _ A.property

/-! ## The symmetric monoidal structure -/

/-- The monoidal data: the interval tensor, acting on maps as `f ⊗ g`, its unit, and the
structure maps of `C`. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct P.FullSubcategory where
  tensorObj A B :=
    ⟨intervalTensor A.obj B.obj, IsIntervalMonoidal.intervalTensor_mem A.property B.property⟩
  whiskerLeft A _ _ g := ObjectProperty.homMk (Hom.mk' (A.obj.interface ◁ g.hom.hom) (by
    rw [← id_tensorHom]
    exact (isMap_id A.obj).intervalTensor g.hom.isMap))
  whiskerRight f B := ObjectProperty.homMk (Hom.mk' (f.hom.hom ▷ B.obj.interface) (by
    rw [← tensorHom_id]
    exact f.hom.isMap.intervalTensor (isMap_id B.obj)))
  tensorHom f g := ObjectProperty.homMk
    (Hom.mk' (f.hom.hom ⊗ₘ g.hom.hom) (f.hom.isMap.intervalTensor g.hom.isMap))
  tensorUnit := ⟨intervalUnit q, IsIntervalMonoidal.intervalUnit_mem⟩
  associator A B D := P.isoMk
    { hom := Hom.mk' _ (isMap_intervalAssociator_hom (isInterval_obj A).2 (isInterval_obj B).2
        (isInterval_obj D).2)
      inv := Hom.mk' _ (isMap_intervalAssociator_inv (isInterval_obj A).2 (isInterval_obj B).2
        (isInterval_obj D).2)
      hom_inv_id := by ext; exact Iso.hom_inv_id _
      inv_hom_id := by ext; exact Iso.inv_hom_id _ }
  leftUnitor A := P.isoMk
    { hom := Hom.mk' _ (isMap_intervalLeftUnitor_hom (isInterval_obj A))
      inv := Hom.mk' _ (isMap_intervalLeftUnitor_inv (isInterval_obj A))
      hom_inv_id := by ext; exact Iso.hom_inv_id _
      inv_hom_id := by ext; exact Iso.inv_hom_id _ }
  rightUnitor A := P.isoMk
    { hom := Hom.mk' _ (isMap_intervalRightUnitor_hom (isInterval_obj A))
      inv := Hom.mk' _ (isMap_intervalRightUnitor_inv (isInterval_obj A))
      hom_inv_id := by ext; exact Iso.hom_inv_id _
      inv_hom_id := by ext; exact Iso.inv_hom_id _ }

@[simp] theorem tensorObj_obj (A B : P.FullSubcategory) :
    (A ⊗ B).obj = intervalTensor A.obj B.obj := rfl

@[simp] theorem tensorUnit_obj : (𝟙_ P.FullSubcategory).obj = intervalUnit q := rfl

@[simp] theorem tensorHom_hom_hom {A A' B B' : P.FullSubcategory} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g).hom.hom = f.hom.hom ⊗ₘ g.hom.hom := rfl

/-- The forgetful functor carries the monoidal data, with identities. -/
def inducingFunctorData : Monoidal.InducingFunctorData (P.ι ⋙ SlackType.forget q) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq X _ _ f := Strict.map_eq (X.obj.interface ◁ f.hom.hom)
  whiskerRight_eq f Y := Strict.map_eq (f.hom.hom ▷ Y.obj.interface)
  tensorHom_eq f g := Strict.map_eq (f.hom.hom ⊗ₘ g.hom.hom)
  εIso := Iso.refl _
  associator_eq X Y Z :=
    Strict.associator_eq (α_ X.obj.interface Y.obj.interface Z.obj.interface).hom
  leftUnitor_eq X := Strict.leftUnitor_eq (λ_ X.obj.interface).hom
  rightUnitor_eq X := Strict.rightUnitor_eq (ρ_ X.obj.interface).hom

/-- **Interval and tight types form monoidal categories** (Theorem 4.11(3)), with the interval
tensor and unit and the structure maps of `C`. -/
instance monoidalCategory : MonoidalCategory P.FullSubcategory :=
  Monoidal.induced (P.ι ⋙ SlackType.forget q) (inducingFunctorData P)

/-- The forgetful functor is monoidal, strictly: `forget_μ`, `forget_ε`. -/
instance forgetMonoidal : (P.ι ⋙ SlackType.forget q).Monoidal :=
  Monoidal.fromInducedMonoidal _ (inducingFunctorData P)

@[simp] theorem forget_μ (A B : P.FullSubcategory) :
    Functor.LaxMonoidal.μ (P.ι ⋙ SlackType.forget q) A B =
      𝟙 (A.obj.interface ⊗ B.obj.interface) := rfl

@[simp] theorem forget_ε : Functor.LaxMonoidal.ε (P.ι ⋙ SlackType.forget q) = 𝟙 (𝟙_ C) := rfl

section Braided

variable [BraidedCategory C]

/-- The braiding of `C`, as an isomorphism `A ⊗ B ≅ B ⊗ A`. -/
def braidingIso (A B : P.FullSubcategory) : A ⊗ B ≅ B ⊗ A :=
  P.isoMk
    { hom := Hom.mk' _ (isMap_braiding_hom A.obj B.obj).closePointsObj
      inv := Hom.mk' _ (isMap_braiding_inv A.obj B.obj).closePointsObj
      hom_inv_id := by ext; exact Iso.hom_inv_id _
      inv_hom_id := by ext; exact Iso.inv_hom_id _ }

/-- **Interval and tight types form braided monoidal categories**, with the braiding of `C`. -/
instance braidedCategory : BraidedCategory P.FullSubcategory :=
  BraidedCategory.ofFaithful (P.ι ⋙ SlackType.forget q) (braidingIso P)
    (fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)

@[simp] theorem braiding_hom_hom_hom (A B : P.FullSubcategory) :
    (β_ A B).hom.hom.hom = (β_ A.obj.interface B.obj.interface).hom := rfl

/-- The forgetful functor is braided. -/
instance forgetBraided : (P.ι ⋙ SlackType.forget q).Braided :=
  { (inferInstance : (P.ι ⋙ SlackType.forget q).Monoidal) with
    braided := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }

end Braided

/-- **Interval and tight types form symmetric monoidal categories** (Theorem 4.11(3)), with the
symmetry of `C`. -/
instance symmetricCategory [SymmetricCategory C] : SymmetricCategory P.FullSubcategory :=
  SymmetricCategory.ofFaithful (P.ι ⋙ SlackType.forget q)

/-! ## The closed structure -/

section Closed

variable [MonoidalClosed C] [IsIntervalClosed P]

/-- The internal hom `clt(A ⊸ -)`, a functor. -/
def homFunctor (A : P.FullSubcategory) : P.FullSubcategory ⥤ P.FullSubcategory where
  obj B := ⟨intervalHom A.obj B.obj, IsIntervalClosed.intervalHom_mem A.property B.property⟩
  map g := ObjectProperty.homMk
    (Hom.mk' _ (g.hom.isMap.linearHom_map (A := A.obj)).closeTestsObj)
  map_id _ := by ext; exact (ihom _).map_id _
  map_comp _ _ := by ext; exact (ihom _).map_comp _ _

/-- Currying (Theorem 4.11(3)) makes `clt(A ⊸ -)` right adjoint to `A ⊗ -`. -/
def homAdjunction (A : P.FullSubcategory) : tensorLeft A ⊣ homFunctor P A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun B D =>
        { toFun := fun f => ObjectProperty.homMk (Hom.mk' (curry f.hom.hom)
            ((isMap_curry_iff_intervalTensor (A := A.obj) (isInterval_obj B).2
              (isInterval_obj D).1 f.hom.hom).2 f.hom.isMap))
          invFun := fun g => ObjectProperty.homMk (Hom.mk' (uncurry g.hom.hom)
            ((isMap_uncurry_iff_intervalTensor (A := A.obj) (isInterval_obj B).2
              (isInterval_obj D).1 g.hom.hom).2 g.hom.isMap))
          left_inv := fun f => by ext; exact uncurry_curry _
          right_inv := fun g => by ext; exact curry_uncurry _ }
      homEquiv_naturality_left_symm := fun _ _ => by ext; exact uncurry_natural_left _ _
      homEquiv_naturality_right := fun _ _ => by ext; exact curry_natural_right _ _ }

/-- **Interval and tight types form monoidal closed categories** (Theorem 4.11(3)): the internal
hom `A ⊸ B` is `clt(A ⊸ B)`, Paper III's `A* ⅋ B`, and currying is that of `C`. -/
instance monoidalClosed : MonoidalClosed P.FullSubcategory where
  closed A := { rightAdj := homFunctor P A, adj := homAdjunction P A }

@[simp] theorem ihom_obj_obj (A B : P.FullSubcategory) :
    ((ihom A).obj B).obj = intervalHom A.obj B.obj := rfl

@[simp] theorem curry_hom_hom {A B D : P.FullSubcategory} (f : A ⊗ B ⟶ D) :
    (curry f).hom.hom = curry f.hom.hom := by
  change (((homAdjunction P A).homEquiv B D) f).hom.hom = _
  rw [homAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

@[simp] theorem uncurry_hom_hom {A B D : P.FullSubcategory} (g : B ⟶ (ihom A).obj D) :
    (uncurry g).hom.hom = uncurry g.hom.hom := by
  change ((((homAdjunction P A).homEquiv B D).symm) g).hom.hom = _
  rw [homAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

@[simp] theorem ihom_ev_app_hom_hom (A B : P.FullSubcategory) :
    ((ihom.ev A).app B).hom.hom = (ihom.ev A.obj.interface).app B.obj.interface := by
  change uncurry (𝟙 ((ihom A.obj.interface).obj B.obj.interface)) = _
  exact uncurry_id_eq_ev _ _

/-- Lean's dual of a map of interval or tight types, `clt(B ⊸ D) ⟶ clt(A ⊸ D)`, is that of
`C`. -/
@[simp] theorem pre_app_hom_hom {A B : P.FullSubcategory} (f : A ⟶ B) (D : P.FullSubcategory) :
    ((pre f).app D).hom.hom = (pre f.hom.hom).app D.obj.interface := by
  apply uncurry_injective
  refine ((uncurry_hom_hom P ((pre f).app D)).symm.trans ?_).trans
    (uncurry_pre f.hom.hom D.obj.interface).symm
  rw [uncurry_pre]
  exact congrArg (fun e => f.hom.hom ▷ ((ihom B).obj D).obj.interface ≫ e)
    (ihom_ev_app_hom_hom P B D)

end Closed

end IntervalMonoidal

/-! ## Star-autonomy -/

section Bottom

variable {q : Focus (𝟙_ C) (𝟙_ C)}

/-- The maps `A ⟶ ⊥` from a type with closed tests are its tests. -/
theorem isMap_parUnit_iff {A : SlackType q} (hX : q.IsTestClosed A.tests)
    (x : A.interface ⟶ 𝟙_ C) : IsMap A (parUnit q) x ↔ x ∈ A.tests := by
  refine ⟨fun h => ?_, fun h => ⟨fun u hu => A.compatible hu h,
    fun (s : 𝟙_ C ⟶ 𝟙_ C) (hs : s ∈ q.absorbed) => ?_⟩⟩
  · have : x ≫ 𝟙 (𝟙_ C) ∈ A.tests := h.2 q.id_mem_absorbed
    rwa [Category.comp_id] at this
  · change x ≫ s ∈ A.tests
    rw [← hX.testClosure_eq]
    intro u hu
    have : q ((u ≫ x) ≫ s) := hs _ (hu h)
    rwa [Category.assoc] at this

variable [MonoidalClosed C]

/-- **Theorem 4.11(3)**: the internal hom from `A` to `⊥` is `A* = (R*, X, U)`, with `R*` read as
`R ⊸ I`: its points name the tests of `A`. -/
theorem intervalHom_parUnit_points {A : SlackType q} (hX : q.IsTestClosed A.tests) :
    (intervalHom A (parUnit q)).points =
      {g : 𝟙_ C ⟶ (ihom A.interface).obj (𝟙_ C) | pointHom g ∈ A.tests} :=
  Set.ext fun g => isMap_parUnit_iff hX (pointHom g)

/-- The point of `R ⊸ I` that names a test `x` of `A` passes the tests `u + c` of `A ⊸ ⊥`, when
`x` passes the points of `A`. -/
theorem homPoint_mem_testPolar {A : SlackType q} {x : A.interface ⟶ 𝟙_ C}
    (hx : x ∈ q.polar A.points) :
    homPoint x ∈ q.testPolar (image2 evalTest A.points q.absorbed) := by
  rintro _ ⟨u, hu, s, hs, rfl⟩
  change q (homPoint x ≫ evalTest u s)
  rw [point_comp_evalTest, pointHom_homPoint, ← Category.assoc]
  exact hs _ (hx hu)

/-- **Theorem 4.11(3)**: the tests of the internal hom from `A` to `⊥` are the evaluations
`u + ζ` at the points `u` of `A`, when `A` has closed points and the canonical map of `R` is an
isomorphism. -/
theorem intervalHom_parUnit_tests [BraidedCategory C] {A : SlackType q}
    (hU : q.IsClosed A.points) [IsIso (toDoubleDual (𝟙_ C) A.interface)] :
    (intervalHom A (parUnit q)).tests = (fun u => evalTest u (𝟙 (𝟙_ C))) '' A.points := by
  refine Set.Subset.antisymm (fun (t : (ihom A.interface).obj (𝟙_ C) ⟶ 𝟙_ C) ht => ?_) ?_
  · have ht' : evalTest (homPoint t ≫ inv (toDoubleDual (𝟙_ C) A.interface)) (𝟙 (𝟙_ C)) =
        t := by
      rw [← pointHom_homPoint (evalTest _ _), homPoint_evalTest, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id, pointHom_homPoint]
    refine ⟨homPoint t ≫ inv (toDoubleDual (𝟙_ C) A.interface), ?_, ht'⟩
    rw [← hU.closure_eq]
    intro x hx
    have key : q (homPoint x ≫ t) := ht (homPoint_mem_testPolar hx)
    rw [← ht', point_comp_evalTest, pointHom_homPoint, Category.comp_id] at key
    exact key
  · rintro _ ⟨u, hu, rfl⟩
    exact q.subset_testClosure _ ⟨u, hu, 𝟙 _, q.id_mem_absorbed, rfl⟩

/-- The inverse of the canonical map `R ⟶ (R ⊸ I) ⊸ I` of `C`, when it is an isomorphism, is a
map `(A ⊸ ⊥) ⊸ ⊥ ⟶ A` for an interval type `A`. -/
theorem isMap_inv_toDoubleDual_parUnit [BraidedCategory C] {A : SlackType q}
    (hA : IsInterval q A) [IsIso (toDoubleDual (𝟙_ C) A.interface)] :
    IsMap (intervalHom (intervalHom A (parUnit q)) (parUnit q)) A
      (inv (toDoubleDual (𝟙_ C) A.interface) :
        (ihom ((ihom A.interface).obj (𝟙_ C))).obj (𝟙_ C) ⟶ A.interface) := by
  refine ⟨fun (h : 𝟙_ C ⟶ (ihom ((ihom A.interface).obj (𝟙_ C))).obj (𝟙_ C)) hh => ?_,
    fun (x : A.interface ⟶ 𝟙_ C) hx => ?_⟩
  · have hh' : pointHom h ∈ (intervalHom A (parUnit q)).tests :=
      (isMap_parUnit_iff (q.isTestClosed_testClosure _) _).1 hh
    rw [intervalHom_parUnit_tests hA.1] at hh'
    obtain ⟨u, hu, hu'⟩ := hh'
    have hu'' : evalTest u (𝟙 (𝟙_ C)) =
        pointHom (R := (ihom A.interface).obj (𝟙_ C)) (S := 𝟙_ C) h := hu'
    have hh2 : h = u ≫ toDoubleDual (𝟙_ C) A.interface := by
      rw [← homPoint_evalTest, hu'', homPoint_pointHom]
    change h ≫ inv _ ∈ A.points
    rwa [hh2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · refine q.subset_testClosure _ ⟨homPoint x, ?_, 𝟙 _, q.id_mem_absorbed, ?_⟩
    · exact (isMap_parUnit_iff hA.2 (pointHom (homPoint x))).2
        (by rw [pointHom_homPoint]; exact hx)
    · change evalTest (homPoint x) (𝟙 (𝟙_ C)) = inv (toDoubleDual (𝟙_ C) A.interface) ≫ x
      rw [IsIso.eq_inv_comp]
      exact toDoubleDual_comp_evalTest x

end Bottom

namespace IntervalMonoidal

variable {q : Focus (𝟙_ C) (𝟙_ C)} (P : ObjectProperty (SlackType q)) [IsIntervalMonoidal P]

/-- The canonical map of interval or tight types is that of `C`. -/
theorem toDoubleDual_hom_hom [BraidedCategory C] [MonoidalClosed C] [IsIntervalClosed P]
    (D A : P.FullSubcategory) :
    (toDoubleDual D A).hom.hom = toDoubleDual D.obj.interface A.obj.interface := by
  rw [toDoubleDual, curry_hom_hom, ObjectProperty.FullSubcategory.comp_hom, comp_hom,
    ihom_ev_app_hom_hom]
  rfl

theorem toDoubleDual_parUnit_hom_hom [BraidedCategory C] [MonoidalClosed C] [IsIntervalClosed P]
    (hP : P (parUnit q)) (A : P.FullSubcategory) :
    (toDoubleDual (⟨parUnit q, hP⟩ : P.FullSubcategory) A).hom.hom =
      toDoubleDual (𝟙_ C) A.obj.interface :=
  toDoubleDual_hom_hom P _ A

/-- **`⊥` is dualising** when the unit of `C` is (Theorem 4.11(3)): every canonical map
`A ⟶ (A ⊸ ⊥) ⊸ ⊥` is an isomorphism, with the inverse of that of `C`. -/
theorem isDualising_parUnit [BraidedCategory C] [MonoidalClosed C] [IsIntervalClosed P]
    (hP : P (parUnit q)) (hC : IsDualising (𝟙_ C)) :
    IsDualising (⟨parUnit q, hP⟩ : P.FullSubcategory) := by
  intro A
  have := hC A.obj.interface
  have e := toDoubleDual_parUnit_hom_hom P hP A
  refine ⟨⟨ObjectProperty.homMk (Hom.mk' _ (isMap_inv_toDoubleDual_parUnit (isInterval_obj A))),
    ?_, ?_⟩⟩
  · ext
    exact (congrArg (· ≫ inv (toDoubleDual (𝟙_ C) A.obj.interface)) e).trans
      (IsIso.hom_inv_id _)
  · ext
    exact (congrArg (inv (toDoubleDual (𝟙_ C) A.obj.interface) ≫ ·) e).trans
      (IsIso.inv_hom_id _)

/-- **Interval and tight types form star-autonomous categories** (Theorem 4.11(3)), with the
dualising object `⊥`, when `C` is symmetric monoidal closed with a dualising unit. -/
@[instance_reducible]
def starAutonomous [SymmetricCategory C] [MonoidalClosed C] [IsIntervalClosed P]
    (hP : P (parUnit q)) (hC : IsDualising (𝟙_ C)) : StarAutonomous P.FullSubcategory where
  dualising := ⟨parUnit q, hP⟩
  isDualising := isDualising_parUnit P hP hC

end IntervalMonoidal

/-! ## The inclusion of tight types into interval types -/

namespace IntervalMonoidal

variable {P P' : ObjectProperty (SlackType q)} [IsIntervalMonoidal P] [IsIntervalMonoidal P']
  (h : P ≤ P')

/-- The inclusion carries the monoidal structure with identities. -/
def inclusionCoreMonoidal : (ObjectProperty.ιOfLE h).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := Strict.natural _
  μIso_hom_natural_right _ _ := Strict.natural _
  associativity _ _ _ := Strict.associativity _
  left_unitality _ := Strict.left_unitality _
  right_unitality _ := Strict.right_unitality _

/-- **The inclusion is strict monoidal** (Theorem 4.11(3)), such as `ι` from tight types to
interval types. -/
instance inclusionMonoidal : (ObjectProperty.ιOfLE h).Monoidal :=
  (inclusionCoreMonoidal h).toMonoidal

@[simp] theorem inclusion_μ (A B : P.FullSubcategory) :
    Functor.LaxMonoidal.μ (ObjectProperty.ιOfLE h) A B = 𝟙 _ := rfl

@[simp] theorem inclusion_ε : Functor.LaxMonoidal.ε (ObjectProperty.ιOfLE h) = 𝟙 _ := rfl

/-- The inclusion is braided. -/
instance inclusionBraided [BraidedCategory C] : (ObjectProperty.ιOfLE h).Braided :=
  { (inferInstance : (ObjectProperty.ιOfLE h).Monoidal) with
    braided := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }

end IntervalMonoidal

/-! ## Theorem 4.11(3) -/

section StarAutonomy

variable [SymmetricCategory C] [MonoidalClosed C] {q : Focus (𝟙_ C) (𝟙_ C)}

/-- **Theorem 4.11(3)** (Paper III at main 0e8f3800, LOG-038), for a symmetric monoidal closed
category `C` whose unit is dualising, such as a symmetric compact closed category: interval types
and tight types form star-autonomous categories (`IntervalMonoidal.starAutonomous`), with the
interval tensor `clp(A ⊗s B)` and its unit `1`, the internal hom `clt(A ⊸ B)`, Paper III's
`A* ⅋ B`, and the dualising object `⊥`, Paper III's `1⁻`; the forgetful functors are strict
monoidal and braided; the inclusion `ι` of tight types into interval types is strict monoidal
and braided and preserves the internal hom; the internal hom from `A` to `⊥` is
`A* = (R*, X, U)`, on `R ⊸ I`; and the maps `1 ⟶ A` are the points satisfying `U`. -/
theorem intervalStarAutonomy (hC : IsDualising (𝟙_ C)) :
    IsDualising (⟨parUnit q, isTight_le_isInterval _ isTight_parUnit⟩ : IntervalType q) ∧
      IsDualising (⟨parUnit q, isTight_parUnit⟩ : TightType q) ∧
      (∀ A B : IntervalType q, (A ⊗ B).obj = intervalTensor A.obj B.obj) ∧
      (𝟙_ (IntervalType q)).obj = intervalUnit q ∧
      (∀ A B : IntervalType q, ((ihom A).obj B).obj = intervalHom A.obj B.obj) ∧
      (∀ A B : TightType q, (A ⊗ B).obj = intervalTensor A.obj B.obj) ∧
      (𝟙_ (TightType q)).obj = intervalUnit q ∧
      (∀ A B : TightType q, ((ihom A).obj B).obj = intervalHom A.obj B.obj) ∧
      (∀ A B : IntervalType q, Functor.LaxMonoidal.μ (IntervalType.forget q) A B = 𝟙 _) ∧
      Functor.LaxMonoidal.ε (IntervalType.forget q) = 𝟙 _ ∧
      (∀ A B : IntervalType q,
        (IntervalType.forget q).map (β_ A B).hom = (β_ A.obj.interface B.obj.interface).hom) ∧
      (∀ A B : TightType q, Functor.LaxMonoidal.μ (TightType.forget q) A B = 𝟙 _) ∧
      Functor.LaxMonoidal.ε (TightType.forget q) = 𝟙 _ ∧
      (∀ A B : TightType q,
        (TightType.forget q).map (β_ A B).hom = (β_ A.obj.interface B.obj.interface).hom) ∧
      (∀ A B : TightType q, Functor.LaxMonoidal.μ (TightType.toInterval q) A B = 𝟙 _) ∧
      Functor.LaxMonoidal.ε (TightType.toInterval q) = 𝟙 _ ∧
      (∀ A B : TightType q, (TightType.toInterval q).map (β_ A B).hom =
        (β_ ((TightType.toInterval q).obj A) ((TightType.toInterval q).obj B)).hom) ∧
      (∀ A B : TightType q, (TightType.toInterval q).obj ((ihom A).obj B) =
        (ihom ((TightType.toInterval q).obj A)).obj ((TightType.toInterval q).obj B)) ∧
      (∀ A : IntervalType q,
        (intervalHom A.obj (parUnit q)).points =
          {g : 𝟙_ C ⟶ (ihom A.obj.interface).obj (𝟙_ C) | pointHom g ∈ A.obj.tests} ∧
        (intervalHom A.obj (parUnit q)).tests =
          (fun u => evalTest u (𝟙 (𝟙_ C))) '' A.obj.points) ∧
      (∀ (A : IntervalType q) (f : 𝟙_ C ⟶ A.obj.interface),
        IsMap (intervalUnit q) A.obj f ↔ f ∈ A.obj.points) :=
  ⟨IntervalMonoidal.isDualising_parUnit _ _ hC, IntervalMonoidal.isDualising_parUnit _ _ hC,
    fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl,
    fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl,
    fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun A => ⟨intervalHom_parUnit_points A.property.2, by
      have := hC A.obj.interface
      exact intervalHom_parUnit_tests A.property.1⟩,
    fun A f => isMap_intervalUnit_iff A.property f⟩

end StarAutonomy

end SlackType

end Contraction.Logic
