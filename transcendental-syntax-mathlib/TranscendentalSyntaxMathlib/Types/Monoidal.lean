import TranscendentalSyntaxMathlib.Types.Currying
import TranscendentalSyntaxMathlib.Types.StarAutonomous
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Slack types form a star-autonomous category

Paper III (Logic) at main 0e8f3800, Proposition 4.10(4) (LOG-037): the slack types over a
symmetric monoidal closed category with a focus on the scalars form a star-autonomous category,
with the slack tensor `⊗s`, the unit `1s` and the dualising object `⊥s := (I, q, {ζ})`, Paper
III's `(1s)*`, defined here without duals, and the forgetful functor preserves the structure.
Star-autonomy is Barr's formulation (`Types/StarAutonomous.lean`); the dual of `A` is the
internal hom `A ⊸ ⊥s`, which is Paper III's `A* = (R*, X, U)` with `R*` read as the internal hom
`R ⊸ I` (`linearHom_slackParUnit_points`, `linearHom_slackParUnit_tests`).

* Staging with the structure maps: `evalLeft_associator_sumOfPoints`,
  `evalLeft_evalRight_associator`, `evalRight_evalRight_associator`, `sumOfPoints_leftUnitor`,
  `evalLeft_leftUnitor`, `evalRight_leftUnitor`, `evalLeft_braiding`, `evalRight_braiding`.
* The structure maps of `C` and their inverses are maps (`isMap_associator_hom`, ...,
  `isMap_braiding_inv`), as Paper III's proof says: the types that they relate have the same
  points and tests up to the relabelling.
* `SlackType.monoidalCategory`, by `Monoidal.induced` along the faithful forgetful functor, with
  the slack tensor and unit and the structure maps of `C`; the forgetful functor is strict
  monoidal (`forget_μ`, `forget_ε`); `SlackType.braidedCategory` and
  `SlackType.symmetricCategory`, with the braiding of `C`, and the forgetful functor is braided.
* `SlackType.monoidalClosed`: the internal hom `A ⊸ B` is `linearHom A B`, Paper III's
  `A* ⅋s B`, by currying (`isMap_curry_iff`); `curry_hom`, `ihom_ev_app_hom`, and `pre_app_hom`:
  Lean's dual of a map is that of `C`.
* The maps from and into the units: the maps `A ⟶ ⊥s` are the tests of `A`
  (`isMap_slackParUnit_iff`), the maps `1s ⟶ A` its points (`isMap_tensorUnit_iff`), and a scalar
  is a map `1s ⟶ ⊥s` exactly when the focus accepts it (`isMap_tensorUnit_slackParUnit_iff`):
  Paper III's Proposition 8.15(2) and (4) (LOG-455), over every monoidal category.
* `SlackType.slackParUnit q`, the unit `⊥s` of the slack par; `isDualising_slackParUnit`: when
  the unit of `C` is dualising, `⊥s` is dualising, as the inverse of the canonical map of `C` is
  a map (`homPoint_evalTest`, `toDoubleDual_comp_evalTest`); `SlackType.starAutonomous`.
* **Proposition 4.10(4)**: `SlackType.starAutonomy`.

It uses the sums of points, the partial evaluations and the slack tensor and unit of
`TranscendentalSyntaxMathlib.Types.Tensor`, the internal hom and currying of
`TranscendentalSyntaxMathlib.Types.Currying`, and the star-autonomous categories of
`TranscendentalSyntaxMathlib.Types.StarAutonomous`, and no declaration of the core.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory MonoidalClosed Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ## Staging with the structure maps -/

section Staging

variable {R S Q K : C}

/-- `ζ + u = u`, up to the left unitor. -/
theorem sumOfPoints_leftUnitor (u : 𝟙_ C ⟶ R) :
    sumOfPoints (𝟙 (𝟙_ C)) u ≫ (λ_ R).hom = u := by
  unfold sumOfPoints
  monoidal

theorem evalLeft_leftUnitor (x : R ⟶ K) : evalLeft ((λ_ R).hom ≫ x) (𝟙 (𝟙_ C)) = x := by
  simp [evalLeft]

theorem evalRight_leftUnitor (x : R ⟶ K) (u : 𝟙_ C ⟶ R) :
    evalRight ((λ_ R).hom ≫ x) u = u ≫ x := by
  unfold evalRight
  rw [leftUnitor_naturality_assoc, unitors_equal, Iso.inv_hom_id_assoc]

theorem evalLeft_id (z : 𝟙_ C ⊗ R ⟶ K) : evalLeft z (𝟙 (𝟙_ C)) = (λ_ R).inv ≫ z := by
  simp [evalLeft]

/-- Staging through the associator: `(z ∘ α) ∘ (u + v) = (z ∘ u) ∘ v`. -/
theorem evalLeft_associator_sumOfPoints (z : R ⊗ (S ⊗ Q) ⟶ K) (u : 𝟙_ C ⟶ R)
    (v : 𝟙_ C ⟶ S) :
    evalLeft ((α_ R S Q).hom ≫ z) (sumOfPoints u v) = evalLeft (evalLeft z u) v := by
  simp only [evalLeft, sumOfPoints, tensorHom_def']
  monoidal

/-- Staging through the associator: `(w ∘ (z ∘ α)) ∘ u = w ∘ (z ∘ u)`. -/
theorem evalLeft_evalRight_associator (z : R ⊗ (S ⊗ Q) ⟶ K) (u : 𝟙_ C ⟶ R)
    (w : 𝟙_ C ⟶ Q) :
    evalLeft (evalRight ((α_ R S Q).hom ≫ z) w) u = evalRight (evalLeft z u) w := by
  simp only [evalLeft, evalRight]
  conv_rhs => rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  monoidal

/-- Staging through the associator: `v ∘ (w ∘ (z ∘ α)) = (v + w) ∘ z`. -/
theorem evalRight_evalRight_associator (z : R ⊗ (S ⊗ Q) ⟶ K) (v : 𝟙_ C ⟶ S)
    (w : 𝟙_ C ⟶ Q) :
    evalRight (evalRight ((α_ R S Q).hom ≫ z) w) v = evalRight z (sumOfPoints v w) := by
  simp only [evalRight, sumOfPoints, tensorHom_def]
  monoidal

/-- Staging through the braiding: `(z ∘ β) ∘ u = u ∘ z`. -/
theorem evalLeft_braiding [BraidedCategory C] (z : S ⊗ R ⟶ K) (u : 𝟙_ C ⟶ R) :
    evalLeft ((β_ R S).hom ≫ z) u = evalRight z u := by
  unfold evalLeft evalRight
  rw [BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]
  simp

/-- Staging through the braiding: `v ∘ (z ∘ β) = z ∘ v`. -/
theorem evalRight_braiding [BraidedCategory C] (z : S ⊗ R ⟶ K) (v : 𝟙_ C ⟶ S) :
    evalRight ((β_ R S).hom ≫ z) v = evalLeft z v := by
  unfold evalLeft evalRight
  rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
  simp

end Staging

/-! ## Identities as comparison maps

The equations that a functor satisfies when it carries a monoidal structure with identities as
comparison maps: those of `Monoidal.InducingFunctorData` and of `Functor.CoreMonoidal`. Each holds
in every monoidal category, and is used where the two sides agree up to unfolding. -/

namespace Strict

variable {D : Type*} [Category D]

theorem map_eq {X Y : D} (f : X ⟶ Y) : f = 𝟙 X ≫ f ≫ 𝟙 Y := by simp

theorem natural {X Y : D} (f : X ⟶ Y) : f ≫ 𝟙 Y = 𝟙 X ≫ f := by simp

variable [MonoidalCategory D]

theorem associator_eq {X₁ X₂ X₃ : D} (a : (X₁ ⊗ X₂) ⊗ X₃ ⟶ X₁ ⊗ (X₂ ⊗ X₃)) :
    a = (𝟙 _ ≫ (𝟙 (X₁ ⊗ X₂) ⊗ₘ 𝟙 X₃)) ≫ a ≫ ((𝟙 X₁ ⊗ₘ 𝟙 (X₂ ⊗ X₃)) ≫ 𝟙 _) := by
  simp

theorem leftUnitor_eq {X₁ : D} (a : 𝟙_ D ⊗ X₁ ⟶ X₁) : a = (𝟙 _ ≫ (𝟙 (𝟙_ D) ⊗ₘ 𝟙 X₁)) ≫ a := by
  simp

theorem rightUnitor_eq {X₁ : D} (a : X₁ ⊗ 𝟙_ D ⟶ X₁) : a = (𝟙 _ ≫ (𝟙 X₁ ⊗ₘ 𝟙 (𝟙_ D))) ≫ a := by
  simp

theorem associativity {X₁ X₂ X₃ : D} (a : (X₁ ⊗ X₂) ⊗ X₃ ⟶ X₁ ⊗ (X₂ ⊗ X₃)) :
    𝟙 (X₁ ⊗ X₂) ▷ X₃ ≫ 𝟙 _ ≫ a = a ≫ X₁ ◁ 𝟙 (X₂ ⊗ X₃) ≫ 𝟙 _ := by
  simp

theorem left_unitality {X₁ : D} (a : 𝟙_ D ⊗ X₁ ⟶ X₁) : a = 𝟙 (𝟙_ D) ▷ X₁ ≫ 𝟙 _ ≫ a := by
  simp

theorem right_unitality {X₁ : D} (a : X₁ ⊗ 𝟙_ D ⟶ X₁) : a = X₁ ◁ 𝟙 (𝟙_ D) ≫ 𝟙 _ ≫ a := by
  simp

end Strict

namespace SlackType

variable {K : C} {q : Focus (𝟙_ C) K}

/-! ## The structure maps are maps -/

/-- The associator `(R ⊗ S) ⊗ Q ⟶ R ⊗ (S ⊗ Q)` is a map `(A ⊗s B) ⊗s D ⟶ A ⊗s (B ⊗s D)`. -/
theorem isMap_associator_hom (A B D : SlackType q) :
    IsMap (tensor (tensor A B) D) (tensor A (tensor B D))
      (α_ A.interface B.interface D.interface).hom := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
    change sumOfPoints (sumOfPoints u v) w ≫ (α_ _ _ _).hom ∈
      pointSums A.points (pointSums B.points D.points)
    rw [sumOfPoints_assoc]
    exact sumOfPoints_mem_pointSums hu (sumOfPoints_mem_pointSums hv hw)
  · intro (z : A.interface ⊗ (B.interface ⊗ D.interface) ⟶ K) hz
    refine ⟨?_, fun w hw => ⟨fun u hu => ?_, fun v hv => ?_⟩⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      change evalLeft ((α_ _ _ _).hom ≫ z) (sumOfPoints u v) ∈ D.tests
      rw [evalLeft_associator_sumOfPoints]
      exact (hz.1 u hu).1 v hv
    · change evalLeft (evalRight ((α_ _ _ _).hom ≫ z) w) u ∈ B.tests
      rw [evalLeft_evalRight_associator]
      exact (hz.1 u hu).2 w hw
    · change evalRight (evalRight ((α_ _ _ _).hom ≫ z) w) v ∈ A.tests
      rw [evalRight_evalRight_associator]
      exact hz.2 _ (sumOfPoints_mem_pointSums hv hw)

/-- The inverse associator is a map `A ⊗s (B ⊗s D) ⟶ (A ⊗s B) ⊗s D`. -/
theorem isMap_associator_inv (A B D : SlackType q) :
    IsMap (tensor A (tensor B D)) (tensor (tensor A B) D)
      (α_ A.interface B.interface D.interface).inv := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, _, ⟨v, hv, w, hw, rfl⟩, rfl⟩
    change sumOfPoints u (sumOfPoints v w) ≫ (α_ _ _ _).inv ∈
      pointSums (pointSums A.points B.points) D.points
    rw [← sumOfPoints_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact sumOfPoints_mem_pointSums (sumOfPoints_mem_pointSums hu hv) hw
  · intro (z : (A.interface ⊗ B.interface) ⊗ D.interface ⟶ K) hz
    refine ⟨fun u hu => ⟨fun v hv => ?_, fun w hw => ?_⟩, ?_⟩
    · change evalLeft (evalLeft ((α_ _ _ _).inv ≫ z) u) v ∈ D.tests
      rw [← evalLeft_associator_sumOfPoints, Iso.hom_inv_id_assoc]
      exact hz.1 _ (sumOfPoints_mem_pointSums hu hv)
    · change evalRight (evalLeft ((α_ _ _ _).inv ≫ z) u) w ∈ B.tests
      rw [← evalLeft_evalRight_associator, Iso.hom_inv_id_assoc]
      exact (hz.2 w hw).1 u hu
    · rintro _ ⟨v, hv, w, hw, rfl⟩
      change evalRight ((α_ _ _ _).inv ≫ z) (sumOfPoints v w) ∈ A.tests
      rw [← evalRight_evalRight_associator, Iso.hom_inv_id_assoc]
      exact (hz.2 w hw).2 v hv

/-- The left unitor is a map `1s ⊗s A ⟶ A`. -/
theorem isMap_leftUnitor_hom (A : SlackType q) :
    IsMap (tensor (tensorUnit q) A) A (λ_ A.interface).hom := by
  refine ⟨?_, fun (x : A.interface ⟶ K) hx => ⟨?_, fun u hu => ?_⟩⟩
  · rintro _ ⟨_, rfl, u, hu, rfl⟩
    change sumOfPoints (𝟙 _) u ≫ (λ_ _).hom ∈ A.points
    rwa [sumOfPoints_leftUnitor]
  · rintro _ rfl
    change evalLeft ((λ_ _).hom ≫ x) (𝟙 _) ∈ A.tests
    rwa [evalLeft_leftUnitor]
  · change q (evalRight ((λ_ _).hom ≫ x) u)
    rw [evalRight_leftUnitor]
    exact A.compatible hu hx

/-- The inverse left unitor is a map `A ⟶ 1s ⊗s A`. -/
theorem isMap_leftUnitor_inv (A : SlackType q) :
    IsMap A (tensor (tensorUnit q) A) (λ_ A.interface).inv := by
  refine ⟨fun (u : 𝟙_ C ⟶ A.interface) hu => ⟨𝟙 _, rfl, u, hu, ?_⟩,
    fun (z : 𝟙_ C ⊗ A.interface ⟶ K) hz => ?_⟩
  · change sumOfPoints (𝟙 (𝟙_ C)) u = u ≫ (λ_ A.interface).inv
    exact (Iso.eq_comp_inv _).2 (sumOfPoints_leftUnitor u)
  · have : evalLeft z (𝟙 (𝟙_ C)) ∈ A.tests := hz.1 (𝟙 _) rfl
    rwa [evalLeft_id] at this

/-- The braiding is a map `A ⊗s B ⟶ B ⊗s A`. -/
theorem isMap_braiding_hom [BraidedCategory C] (A B : SlackType q) :
    IsMap (tensor A B) (tensor B A) (β_ A.interface B.interface).hom := by
  refine ⟨?_, fun (z : B.interface ⊗ A.interface ⟶ K) hz =>
    ⟨fun u hu => ?_, fun v hv => ?_⟩⟩
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    change sumOfPoints u v ≫ (β_ _ _).hom ∈ pointSums B.points A.points
    rw [sumOfPoints_braiding]
    exact sumOfPoints_mem_pointSums hv hu
  · change evalLeft ((β_ _ _).hom ≫ z) u ∈ B.tests
    rw [evalLeft_braiding]
    exact hz.2 u hu
  · change evalRight ((β_ _ _).hom ≫ z) v ∈ A.tests
    rw [evalRight_braiding]
    exact hz.1 v hv

/-- The inverse braiding is a map `B ⊗s A ⟶ A ⊗s B`. -/
theorem isMap_braiding_inv [BraidedCategory C] (A B : SlackType q) :
    IsMap (tensor B A) (tensor A B) (β_ A.interface B.interface).inv := by
  refine ⟨?_, fun (z : A.interface ⊗ B.interface ⟶ K) hz =>
    ⟨fun v hv => ?_, fun u hu => ?_⟩⟩
  · rintro _ ⟨v, hv, u, hu, rfl⟩
    change sumOfPoints v u ≫ (β_ _ _).inv ∈ pointSums A.points B.points
    rw [← sumOfPoints_braiding u v, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact sumOfPoints_mem_pointSums hu hv
  · change evalLeft ((β_ _ _).inv ≫ z) v ∈ A.tests
    rw [← evalRight_braiding, Iso.hom_inv_id_assoc]
    exact hz.2 v hv
  · change evalRight ((β_ _ _).inv ≫ z) u ∈ B.tests
    rw [← evalLeft_braiding, Iso.hom_inv_id_assoc]
    exact hz.1 u hu

/-! ## The symmetric monoidal structure -/

/-- The monoidal data on slack types: the slack tensor `⊗s`, acting on maps as `f ⊗ g`, the unit
`1s`, and the structure maps of `C`. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (SlackType q) where
  tensorObj := tensor
  whiskerLeft A _ _ g := Hom.mk' (A.interface ◁ g.hom) (by
    rw [← id_tensorHom]
    exact (isMap_id A).tensor g.isMap)
  whiskerRight f B := Hom.mk' (f.hom ▷ B.interface) (by
    rw [← tensorHom_id]
    exact f.isMap.tensor (isMap_id B))
  tensorHom f g := Hom.mk' (f.hom ⊗ₘ g.hom) (f.isMap.tensor g.isMap)
  tensorUnit := tensorUnit q
  associator A B D :=
    { hom := Hom.mk' _ (isMap_associator_hom A B D)
      inv := Hom.mk' _ (isMap_associator_inv A B D)
      hom_inv_id := by ext; exact Iso.hom_inv_id _
      inv_hom_id := by ext; exact Iso.inv_hom_id _ }
  leftUnitor A :=
    { hom := Hom.mk' _ (isMap_leftUnitor_hom A)
      inv := Hom.mk' _ (isMap_leftUnitor_inv A)
      hom_inv_id := by ext; exact Iso.hom_inv_id _
      inv_hom_id := by ext; exact Iso.inv_hom_id _ }
  rightUnitor A := tensorUnitIso A

@[simp] theorem tensorObj_eq (A B : SlackType q) : A ⊗ B = tensor A B := rfl

@[simp] theorem tensorUnit_eq : 𝟙_ (SlackType q) = tensorUnit q := rfl

@[simp] theorem tensorHom_hom {A A' B B' : SlackType q} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

@[simp] theorem whiskerLeft_hom (A : SlackType q) {B B' : SlackType q} (g : B ⟶ B') :
    (A ◁ g).hom = A.interface ◁ g.hom := rfl

@[simp] theorem whiskerRight_hom {A A' : SlackType q} (f : A ⟶ A') (B : SlackType q) :
    (f ▷ B).hom = f.hom ▷ B.interface := rfl

@[simp] theorem associator_hom_hom (A B D : SlackType q) :
    (α_ A B D).hom.hom = (α_ A.interface B.interface D.interface).hom := rfl

@[simp] theorem associator_inv_hom (A B D : SlackType q) :
    (α_ A B D).inv.hom = (α_ A.interface B.interface D.interface).inv := rfl

@[simp] theorem leftUnitor_hom_hom (A : SlackType q) :
    (λ_ A).hom.hom = (λ_ A.interface).hom := rfl

@[simp] theorem leftUnitor_inv_hom (A : SlackType q) :
    (λ_ A).inv.hom = (λ_ A.interface).inv := rfl

@[simp] theorem rightUnitor_hom_hom (A : SlackType q) :
    (ρ_ A).hom.hom = (ρ_ A.interface).hom := rfl

@[simp] theorem rightUnitor_inv_hom (A : SlackType q) :
    (ρ_ A).inv.hom = (ρ_ A.interface).inv := rfl

/-- The forgetful functor carries the monoidal data, with identities. -/
def inducingFunctorData : Monoidal.InducingFunctorData (forget q) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq X _ _ f := Strict.map_eq (X.interface ◁ f.hom)
  whiskerRight_eq f Y := Strict.map_eq (f.hom ▷ Y.interface)
  tensorHom_eq f g := Strict.map_eq (f.hom ⊗ₘ g.hom)
  εIso := Iso.refl _
  associator_eq X Y Z := Strict.associator_eq (α_ X.interface Y.interface Z.interface).hom
  leftUnitor_eq X := Strict.leftUnitor_eq (λ_ X.interface).hom
  rightUnitor_eq X := Strict.rightUnitor_eq (ρ_ X.interface).hom

/-- **Slack types form a monoidal category** (Proposition 4.10(4)), with the slack tensor and unit
and the structure maps of `C`. -/
instance monoidalCategory : MonoidalCategory (SlackType q) :=
  Monoidal.induced (forget q) inducingFunctorData

/-- The forgetful functor is monoidal, strictly: `forget_μ`, `forget_ε`. -/
instance forgetMonoidal : (forget q).Monoidal :=
  Monoidal.fromInducedMonoidal (forget q) inducingFunctorData

@[simp] theorem forget_μ (A B : SlackType q) :
    Functor.LaxMonoidal.μ (forget q) A B = 𝟙 (A.interface ⊗ B.interface) := rfl

@[simp] theorem forget_ε : Functor.LaxMonoidal.ε (forget q) = 𝟙 (𝟙_ C) := rfl

@[simp] theorem forget_δ (A B : SlackType q) :
    Functor.OplaxMonoidal.δ (forget q) A B = 𝟙 (A.interface ⊗ B.interface) := rfl

@[simp] theorem forget_η : Functor.OplaxMonoidal.η (forget q) = 𝟙 (𝟙_ C) := rfl

section Braided

variable [BraidedCategory C]

/-- The braiding of `C`, as an isomorphism `A ⊗s B ≅ B ⊗s A` of slack types. -/
def braidingIso (A B : SlackType q) : A ⊗ B ≅ B ⊗ A where
  hom := Hom.mk' _ (isMap_braiding_hom A B)
  inv := Hom.mk' _ (isMap_braiding_inv A B)
  hom_inv_id := by ext; exact Iso.hom_inv_id _
  inv_hom_id := by ext; exact Iso.inv_hom_id _

/-- **Slack types form a braided monoidal category**, with the braiding of `C`. -/
instance braidedCategory : BraidedCategory (SlackType q) :=
  BraidedCategory.ofFaithful (forget q) braidingIso
    (fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)

@[simp] theorem braiding_hom_hom (A B : SlackType q) :
    (β_ A B).hom.hom = (β_ A.interface B.interface).hom := rfl

@[simp] theorem braiding_inv_hom (A B : SlackType q) :
    (β_ A B).inv.hom = (β_ A.interface B.interface).inv := rfl

/-- The forgetful functor is braided. -/
instance forgetBraided : (forget q).Braided :=
  { (inferInstance : (forget q).Monoidal) with
    braided := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }

end Braided

/-- **Slack types form a symmetric monoidal category** (Proposition 4.10(4)), with the symmetry of
`C`. -/
instance symmetricCategory [SymmetricCategory C] : SymmetricCategory (SlackType q) :=
  SymmetricCategory.ofFaithful (forget q)

/-! ## The closed structure -/

section Closed

variable [MonoidalClosed C]

theorem pointHom_comp_ihom_map {R S S' : C} (h : 𝟙_ C ⟶ (ihom R).obj S) (g : S ⟶ S') :
    pointHom (h ≫ (ihom R).map g) = pointHom h ≫ g := by
  simp [pointHom, uncurry_natural_right]

theorem ihom_map_comp_evalTest {R S S' : C} (g : S ⟶ S') (u : 𝟙_ C ⟶ R) (y : S' ⟶ K) :
    (ihom R).map g ≫ evalTest u y = evalTest u (g ≫ y) := by
  simp only [evalTest]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ihom.ev_naturality_assoc]

/-- The internal hom acts on maps: for a map `g : B ⟶ B'`, the morphism `R ⊸ g` is a map
`A ⊸ B ⟶ A ⊸ B'`. -/
theorem IsMap.linearHom_map {A B B' : SlackType q} {g : B.interface ⟶ B'.interface}
    (hg : IsMap B B' g) : IsMap (linearHom A B) (linearHom A B') ((ihom A.interface).map g) := by
  refine ⟨fun (h : 𝟙_ C ⟶ (ihom A.interface).obj B.interface) hh => ?_, ?_⟩
  · change IsMap A B' (pointHom (h ≫ (ihom A.interface).map g))
    rw [pointHom_comp_ihom_map]
    exact IsMap.comp hh hg
  · rintro _ ⟨u, hu, y, hy, rfl⟩
    change (ihom A.interface).map g ≫ evalTest u y ∈ image2 evalTest A.points B.tests
    rw [ihom_map_comp_evalTest]
    exact mem_image2_of_mem hu (hg.2 hy)

theorem isMap_uncurry_iff {A B D : SlackType q}
    (g : B.interface ⟶ (ihom A.interface).obj D.interface) :
    IsMap (tensor A B) D (uncurry g) ↔ IsMap B (linearHom A D) g := by
  rw [← isMap_curry_iff, curry_uncurry]

/-- The internal hom `A ⊸ -` of slack types, a functor. -/
def linearHomFunctor (A : SlackType q) : SlackType q ⥤ SlackType q where
  obj B := linearHom A B
  map g := Hom.mk' _ (g.isMap.linearHom_map (A := A))
  map_id _ := by ext; exact (ihom _).map_id _
  map_comp _ _ := by ext; exact (ihom _).map_comp _ _

/-- Currying (Proposition 4.10(2)) makes `A ⊸ -` right adjoint to `A ⊗s -`. -/
def linearHomAdjunction (A : SlackType q) : tensorLeft A ⊣ linearHomFunctor A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun B D =>
        { toFun := fun f => Hom.mk' (curry f.hom) ((isMap_curry_iff f.hom).2 f.isMap)
          invFun := fun g => Hom.mk' (uncurry g.hom) ((isMap_uncurry_iff g.hom).2 g.isMap)
          left_inv := fun f => by ext; exact uncurry_curry _
          right_inv := fun g => by ext; exact curry_uncurry _ }
      homEquiv_naturality_left_symm := fun _ _ => by ext; exact uncurry_natural_left _ _
      homEquiv_naturality_right := fun _ _ => by ext; exact curry_natural_right _ _ }

/-- **Slack types form a monoidal closed category** (Proposition 4.10(2) and (4)): the internal
hom `A ⊸ B` is `linearHom A B`, Paper III's `A* ⅋s B`, and currying is that of `C`. -/
instance monoidalClosed : MonoidalClosed (SlackType q) where
  closed A := { rightAdj := linearHomFunctor A, adj := linearHomAdjunction A }

@[simp] theorem ihom_obj (A B : SlackType q) : (ihom A).obj B = linearHom A B := rfl

@[simp] theorem ihom_map_hom (A : SlackType q) {B B' : SlackType q} (g : B ⟶ B') :
    ((ihom A).map g).hom = (ihom A.interface).map g.hom := rfl

@[simp] theorem curry_hom {A B D : SlackType q} (f : A ⊗ B ⟶ D) :
    (curry f).hom = curry f.hom := by
  change (((linearHomAdjunction A).homEquiv B D) f).hom = _
  rw [linearHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

@[simp] theorem uncurry_hom {A B D : SlackType q} (g : B ⟶ (ihom A).obj D) :
    (uncurry g).hom = uncurry g.hom := by
  change ((((linearHomAdjunction A).homEquiv B D).symm) g).hom = _
  rw [linearHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

@[simp] theorem ihom_ev_app_hom (A B : SlackType q) :
    ((ihom.ev A).app B).hom = (ihom.ev A.interface).app B.interface := by
  change uncurry (𝟙 ((ihom A.interface).obj B.interface)) = _
  exact uncurry_id_eq_ev _ _

/-- Lean's dual of a map of slack types, `B ⊸ D ⟶ A ⊸ D`, is that of `C`. -/
@[simp] theorem pre_app_hom {A B : SlackType q} (f : A ⟶ B) (D : SlackType q) :
    ((pre f).app D).hom = (pre f.hom).app D.interface := by
  apply uncurry_injective
  refine ((uncurry_hom ((pre f).app D)).symm.trans ?_).trans
    (uncurry_pre f.hom D.interface).symm
  rw [uncurry_pre]
  exact congrArg (fun e => f.hom ▷ ((ihom B).obj D).interface ≫ e) (ihom_ev_app_hom B D)

end Closed

/-! ## Star-autonomy -/

section Bottom

variable {q : Focus (𝟙_ C) (𝟙_ C)}

variable (q) in
/-- The unit `⊥s := (I, q, {ζ})` of the slack par (Paper III at main 0e8f3800, Definition 4.9,
where it is the dual `(1s)*` of the unit of the slack tensor; Lean defines it without duals): its
points are the accepted scalars and its one test is the identity `ζ`. -/
@[simps]
def slackParUnit : SlackType q :=
  ⟨𝟙_ C, q.accepted, {𝟙 (𝟙_ C)}, by
    rintro s hs _ rfl
    change q (s ≫ 𝟙 _)
    rwa [Category.comp_id]⟩

/-- The maps `A ⟶ ⊥s` are the tests of `A`. -/
theorem isMap_slackParUnit_iff {A : SlackType q} (x : A.interface ⟶ 𝟙_ C) :
    IsMap A (slackParUnit q) x ↔ x ∈ A.tests := by
  refine ⟨fun h => ?_, fun h => ⟨fun u hu => A.compatible hu h, ?_⟩⟩
  · have : x ≫ 𝟙 (𝟙_ C) ∈ A.tests := h.2 (show 𝟙 (𝟙_ C) ∈ (slackParUnit q).tests from rfl)
    rwa [Category.comp_id] at this
  · rintro _ rfl
    change x ≫ 𝟙 (𝟙_ C) ∈ A.tests
    rwa [Category.comp_id]

/-- **The maps `1s ⟶ A` are the points of `A`** (Paper III at main 556a49f3, the first sentence of
Proposition 8.15(4), LOG-455; for the interval unit, `isMap_intervalUnit_iff`): the point
condition at the point `ζ` of `1s`, and the test condition by compatibility. -/
theorem isMap_tensorUnit_iff {A : SlackType q} (u : 𝟙_ C ⟶ A.interface) :
    IsMap (tensorUnit q) A u ↔ u ∈ A.points := by
  refine ⟨fun h => ?_, fun h => ⟨?_, fun x hx => A.compatible h hx⟩⟩
  · have : 𝟙 (𝟙_ C) ≫ u ∈ A.points :=
      h.1 (show 𝟙 (𝟙_ C) ∈ (tensorUnit q).points from rfl)
    rwa [Category.id_comp] at this
  · rintro _ rfl
    change 𝟙 (𝟙_ C) ≫ u ∈ A.points
    rwa [Category.id_comp]

/-- **A scalar is a map `1s ⟶ ⊥s` exactly when the focus accepts it** (Paper III at main
556a49f3, Proposition 8.15(2), LOG-455): the maps into `⊥s` are the tests of `1s`. -/
theorem isMap_tensorUnit_slackParUnit_iff (c : 𝟙_ C ⟶ 𝟙_ C) :
    IsMap (tensorUnit q) (slackParUnit q) c ↔ q c :=
  isMap_slackParUnit_iff (A := tensorUnit q) c

variable [MonoidalClosed C]

/-- **Proposition 4.10(4)**, last sentence: the internal hom from `A` to `⊥s` is
`A* = (R*, X, U)`, with `R*` read as `R ⊸ I`: its points name the tests of `A`. -/
theorem linearHom_slackParUnit_points (A : SlackType q) :
    (linearHom A (slackParUnit q)).points =
      {g : 𝟙_ C ⟶ (ihom A.interface).obj (𝟙_ C) | pointHom g ∈ A.tests} :=
  Set.ext fun g => isMap_slackParUnit_iff (pointHom g)

/-- **Proposition 4.10(4)**, last sentence: the tests of the internal hom from `A` to `⊥s` are
the evaluations `u + ζ` at the points `u` of `A`. -/
theorem linearHom_slackParUnit_tests (A : SlackType q) :
    (linearHom A (slackParUnit q)).tests = (fun u => evalTest u (𝟙 (𝟙_ C))) '' A.points := by
  change image2 evalTest A.points {𝟙 (𝟙_ C)} = _
  exact image2_singleton_right

end Bottom

section DoubleDual

variable [BraidedCategory C] [MonoidalClosed C] {R : C}

/-- The point of `(R ⊸ I) ⊸ I` that names the evaluation `u + ζ` at a point `u` of `R` is the
image of `u` by the canonical map. -/
theorem homPoint_evalTest (u : 𝟙_ C ⟶ R) :
    homPoint (evalTest u (𝟙 (𝟙_ C))) = u ≫ toDoubleDual (𝟙_ C) R := by
  rw [toDoubleDual, ← curry_natural_left, homPoint]
  congr 1
  rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
  simp [evalTest]

/-- A test `x` of `R`, named as a point of `R ⊸ I`, gives the test `x + ζ` of `(R ⊸ I) ⊸ I`,
which is `x` through the canonical map. -/
theorem toDoubleDual_comp_evalTest (x : R ⟶ 𝟙_ C) :
    toDoubleDual (𝟙_ C) R ≫ evalTest (homPoint x) (𝟙 (𝟙_ C)) = x := by
  rw [comp_evalTest, toDoubleDual, uncurry_curry, Category.comp_id]
  unfold evalLeft
  rw [BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← uncurry_eq]
  exact pointHom_homPoint x

variable {q : Focus (𝟙_ C) (𝟙_ C)}

/-- The inverse of the canonical map `R ⟶ (R ⊸ I) ⊸ I` of `C`, when it is an isomorphism, is a
map `(A ⊸ ⊥s) ⊸ ⊥s ⟶ A`. -/
theorem isMap_inv_toDoubleDual (A : SlackType q) [IsIso (toDoubleDual (𝟙_ C) A.interface)] :
    IsMap (linearHom (linearHom A (slackParUnit q)) (slackParUnit q)) A
      (inv (toDoubleDual (𝟙_ C) A.interface) :
        (ihom ((ihom A.interface).obj (𝟙_ C))).obj (𝟙_ C) ⟶ A.interface) := by
  refine ⟨fun (h : 𝟙_ C ⟶ (ihom ((ihom A.interface).obj (𝟙_ C))).obj (𝟙_ C)) hh => ?_,
    fun (x : A.interface ⟶ 𝟙_ C) hx => ?_⟩
  · obtain ⟨u, hu, _, rfl, hux⟩ :=
      hh.2 (show 𝟙 (𝟙_ C) ∈ (slackParUnit q).tests from rfl)
    have hux' : evalTest u (𝟙 (𝟙_ C)) = pointHom h ≫ 𝟙 (𝟙_ C) := hux
    have hh' : h = u ≫ toDoubleDual (𝟙_ C) A.interface := by
      rw [← homPoint_evalTest, hux', Category.comp_id, homPoint_pointHom]
    change h ≫ inv _ ∈ A.points
    rwa [hh', Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · refine ⟨homPoint x, homPoint_mem_linearHom_points.2 ((isMap_slackParUnit_iff x).2 hx), 𝟙 _,
      rfl, ?_⟩
    change evalTest (homPoint x) (𝟙 (𝟙_ C)) = inv (toDoubleDual (𝟙_ C) A.interface) ≫ x
    rw [IsIso.eq_inv_comp]
    exact toDoubleDual_comp_evalTest x

/-- The canonical map of slack types is that of `C`. -/
theorem toDoubleDual_hom (D A : SlackType q) :
    (toDoubleDual D A).hom = toDoubleDual D.interface A.interface := by
  rw [toDoubleDual, curry_hom, comp_hom, ihom_ev_app_hom]
  rfl

theorem toDoubleDual_slackParUnit_hom (A : SlackType q) :
    (toDoubleDual (slackParUnit q) A).hom = toDoubleDual (𝟙_ C) A.interface :=
  toDoubleDual_hom _ _

/-- **`⊥s` is dualising** when the unit of `C` is (Proposition 4.10(4)): every canonical map
`A ⟶ (A ⊸ ⊥s) ⊸ ⊥s` is an isomorphism of slack types, with the inverse of that of `C`. -/
theorem isDualising_slackParUnit (hC : IsDualising (𝟙_ C)) : IsDualising (slackParUnit q) := by
  intro A
  have := hC A.interface
  refine ⟨⟨Hom.mk' _ (isMap_inv_toDoubleDual A), ?_, ?_⟩⟩
  · ext
    exact (congrArg (· ≫ inv (toDoubleDual (𝟙_ C) A.interface))
      (toDoubleDual_slackParUnit_hom A)).trans (IsIso.hom_inv_id _)
  · ext
    exact (congrArg (inv (toDoubleDual (𝟙_ C) A.interface) ≫ ·)
      (toDoubleDual_slackParUnit_hom A)).trans (IsIso.inv_hom_id _)

end DoubleDual

section StarAutonomy

variable [SymmetricCategory C] [MonoidalClosed C] {q : Focus (𝟙_ C) (𝟙_ C)}

/-- **Slack types form a star-autonomous category** (Proposition 4.10(4)), with the dualising
object `⊥s`, when `C` is symmetric monoidal closed with a dualising unit. -/
@[instance_reducible]
def starAutonomous (hC : IsDualising (𝟙_ C)) : StarAutonomous (SlackType q) where
  dualising := slackParUnit q
  isDualising := isDualising_slackParUnit hC

/-- **Proposition 4.10(4)** (Paper III at main 0e8f3800, LOG-037), for a symmetric monoidal
closed category `C` whose unit is dualising, such as a symmetric compact closed category: slack
types form a star-autonomous category (`SlackType.starAutonomous`), with the slack tensor and unit
(`tensorObj_eq`, `tensorUnit_eq`), the tensor acting on maps as `f ⊗ g` (`tensorHom_hom`), and
the dualising object `⊥s`; the forgetful functor preserves the structure: it is strict monoidal
and braided, and carries the internal hom and the evaluation of slack types to those of `C`; and
the internal hom from `A` to `⊥s` is `A* = (R*, X, U)`, on `R ⊸ I`: its points name the tests of
`A`, and its tests are the evaluations at the points of `A`. -/
theorem starAutonomy (hC : IsDualising (𝟙_ C)) :
    IsDualising (slackParUnit q) ∧
      (∀ A B : SlackType q, Functor.LaxMonoidal.μ (forget q) A B = 𝟙 _) ∧
      Functor.LaxMonoidal.ε (forget q) = 𝟙 _ ∧
      (∀ {A A' B B' : SlackType q} (f : A ⟶ A') (g : B ⟶ B'),
        (forget q).map (f ⊗ₘ g) = (forget q).map f ⊗ₘ (forget q).map g) ∧
      (∀ A B : SlackType q, (forget q).map (β_ A B).hom = (β_ A.interface B.interface).hom) ∧
      (∀ A B : SlackType q, (forget q).obj ((ihom A).obj B) =
        (ihom A.interface).obj B.interface) ∧
      (∀ A B : SlackType q,
        (forget q).map ((ihom.ev A).app B) = (ihom.ev A.interface).app B.interface) ∧
      (∀ A : SlackType q,
        (linearHom A (slackParUnit q)).points =
          {g : 𝟙_ C ⟶ (ihom A.interface).obj (𝟙_ C) | pointHom g ∈ A.tests} ∧
        (linearHom A (slackParUnit q)).tests =
          (fun u => evalTest u (𝟙 (𝟙_ C))) '' A.points) :=
  ⟨isDualising_slackParUnit hC, forget_μ, forget_ε, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, ihom_ev_app_hom,
    fun A => ⟨linearHom_slackParUnit_points A, linearHom_slackParUnit_tests A⟩⟩

end StarAutonomy

end SlackType

end Contraction.Logic
