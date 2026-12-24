import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Star-autonomous categories

Paper III (Logic) at main 0e8f3800, the paragraph before Definition 4.9: a *star-autonomous*
category models multiplicative linear logic. Mathlib has no class for it; this module gives a
minimal one, used for Proposition 4.10(4) and Theorem 4.11(3) (LOG-037, LOG-038).

Paper III states star-autonomy with an involution `A ↦ A*` and natural bijections between the
maps `A ⊗ B ⟶ C*` and the maps `A ⟶ (B ⊗ C)*`. This module uses Barr's original formulation, an
equivalent one: a symmetric monoidal closed category with a *dualising object* `⊥`, an object for
which every canonical map `A ⟶ (A ⊸ ⊥) ⊸ ⊥` is an isomorphism. It is chosen because Mathlib has
symmetric monoidal categories and monoidal closed categories, so that only the dualising condition
is new. The dual is then `A* := A ⊸ ⊥`, the involution is the canonical isomorphism, and the
natural bijections are currying and the symmetry:
`C(A ⊗ B, C ⊸ ⊥) = C(C ⊗ (A ⊗ B), ⊥) = C((B ⊗ C) ⊗ A, ⊥) = C(A, (B ⊗ C) ⊸ ⊥)`.

* `toDoubleDual D A`: the canonical map `A ⟶ (A ⊸ D) ⊸ D`, the transpose of the evaluation
  `(A ⊸ D) ⊗ A ⟶ D` read through the braiding; `IsDualising D`: every such map is an
  isomorphism.
* `StarAutonomous C`: a dualising object of a symmetric monoidal closed category.
* `isDualising_unit_of_leftRigid`: in a braided category with left duals, made closed by them
  (Mathlib's `monoidalClosedOfLeftRigidCategory`, with `R ⊸ S = ᘁR ⊗ S`), the unit is
  dualising. So a symmetric compact closed category, such as Paper III's `Prog`, is
  star-autonomous with `⊥ = I`.
* `InvolutiveDuality C`: Paper III's formulation, a contravariant functor `A ↦ A*` with an
  involution `A ≅ A**` natural in `A` and bijections between the maps `A ⊗ B ⟶ C*` and the maps
  `A ⟶ (B ⊗ C)*`, natural in `A`, `B` and `C`. `involutiveDuality`: Barr's formulation gives it,
  with the dual `A ↦ A ⊸ D` (`dualFunctor`), the involution of the canonical maps, natural by
  `toDoubleDual_naturality` (`doubleDualIso`), and the bijections `dualHomEquiv`, currying and
  the symmetry. `InvolutiveDuality.ofIso`: it moves to any contravariant functor isomorphic to the
  dual, such as the dual of a type on `R*` in Paper III's `Prog`. The converse, Barr's
  formulation from Paper III's, is not formalised: it needs the closed structure
  `A ⊸ B := (A ⊗ B*)*` built from the bijections.

It uses Mathlib only.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Dualising

variable [BraidedCategory C] [MonoidalClosed C]

/-- The canonical map `A ⟶ (A ⊸ D) ⊸ D`: the transpose of the evaluation `A ⊗ (A ⊸ D) ⟶ D`,
read through the braiding as a morphism `(A ⊸ D) ⊗ A ⟶ D`. -/
def toDoubleDual (D A : C) : A ⟶ (ihom ((ihom A).obj D)).obj D :=
  curry ((β_ ((ihom A).obj D) A).hom ≫ (ihom.ev A).app D)

/-- An object `D` is *dualising* when every canonical map `A ⟶ (A ⊸ D) ⊸ D` is an
isomorphism (Barr). -/
def IsDualising (D : C) : Prop :=
  ∀ A : C, IsIso (toDoubleDual D A)

end Dualising

/-- A *star-autonomous category*, in Barr's formulation: a symmetric monoidal closed category with
a *dualising object* `⊥`, one for which every canonical map `A ⟶ (A ⊸ ⊥) ⊸ ⊥` is an isomorphism.
The dual of `A` is `A ⊸ ⊥`. Paper III's formulation, with an involution `A ↦ A*` and natural
bijections between the maps `A ⊗ B ⟶ C*` and the maps `A ⟶ (B ⊗ C)*`, follows with
`A* := A ⊸ ⊥` (`StarAutonomous.involutiveDuality`): the bijections are currying and the
symmetry, and the involution is the canonical isomorphism. Mathlib has no such class. -/
class StarAutonomous (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalClosed C] where
  /-- The dualising object `⊥`. -/
  dualising : C
  /-- Every canonical map `A ⟶ (A ⊸ ⊥) ⊸ ⊥` is an isomorphism. -/
  isDualising : IsDualising dualising

section Rigid

variable [BraidedCategory C] [LeftRigidCategory C]

attribute [local instance] monoidalClosedOfLeftRigidCategory

omit [BraidedCategory C] in
/-- The evaluation of the closed structure given by the left duals, at the unit, after `f ▷ -`:
the bijection `tensorRightHomEquiv` of the exact pairing of `ᘁR` and `R`, up to unitors. -/
theorem whiskerRight_ev_of_leftRigid {T R : C} (f : T ⟶ R) :
    f ▷ (ihom R).obj (𝟙_ C) ≫ (ihom.ev R).app (𝟙_ C) =
      T ◁ (ρ_ (ᘁR)).hom ≫ (tensorRightHomEquiv T (ᘁR) R (𝟙_ C)).symm (f ≫ (λ_ R).inv) := by
  change f ▷ ((ᘁR) ⊗ 𝟙_ C) ≫
    (tensorLeftHomEquiv ((ᘁR) ⊗ 𝟙_ C) (ᘁR) R (𝟙_ C)).symm (𝟙 _) = _
  simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

/-- **The unit of a category closed by its left duals is dualising**: in a braided category with
left duals, with the internal hom `R ⊸ S := ᘁR ⊗ S` of `monoidalClosedOfLeftRigidCategory`, every
canonical map `R ⟶ (R ⊸ I) ⊸ I` is an isomorphism. By Yoneda: composing with it is, up to
currying and the braiding, the bijection `tensorRightHomEquiv` of the exact pairing of `ᘁR` and
`R`. -/
theorem isDualising_unit_of_leftRigid : IsDualising (𝟙_ C) := by
  intro R
  refine isIso_of_yoneda_map_bijective _ fun T => ?_
  let e : (T ⟶ R) ≃ (T ⊗ (ᘁR) ⟶ 𝟙_ C) :=
    ((Iso.refl T).homCongr (λ_ R).symm).trans (tensorRightHomEquiv T (ᘁR) R (𝟙_ C)).symm
  let X := (ihom R).obj (𝟙_ C)
  let e' : (T ⊗ (ᘁR) ⟶ 𝟙_ C) ≃ (X ⊗ T ⟶ 𝟙_ C) :=
    Iso.homCongr (β_ X T ≪≫ whiskerLeftIso T (ρ_ (ᘁR))).symm (Iso.refl _)
  have h : (fun f : T ⟶ R => f ≫ toDoubleDual (𝟙_ C) R) =
      (e.trans e').trans ((ihom.adjunction X).homEquiv T (𝟙_ C)) := by
    funext f
    rw [Equiv.trans_apply, homEquiv_apply_eq, toDoubleDual, ← curry_natural_left]
    congr 1
    rw [braiding_naturality_right_assoc, whiskerRight_ev_of_leftRigid]
    simp only [e, e', Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.trans_hom,
      Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc]
    rfl
  rw [h]
  exact Equiv.bijective _

end Rigid

/-! ## Paper III's formulation -/

section Involution

open Opposite

/-- **Paper III's formulation of star-autonomy** (Paper III at main 0e8f3800, the paragraph before
Definition 4.9): a contravariant functor `A ↦ A*`, an involution `A ≅ A**` natural in `A`, and
bijections between the maps `A ⊗ B ⟶ C*` and the maps `A ⟶ (B ⊗ C)*`, natural in `A`, `B` and
`C`. -/
structure InvolutiveDuality (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The dual `A ↦ A*`, a contravariant functor. -/
  dual : Cᵒᵖ ⥤ C
  /-- The involution `A ≅ A**`, natural in `A`. -/
  involution : 𝟭 C ≅ dual.rightOp ⋙ dual
  /-- The bijections between the maps `A ⊗ B ⟶ C*` and the maps `A ⟶ (B ⊗ C)*`. -/
  homEquiv (A B E : C) : (A ⊗ B ⟶ dual.obj (op E)) ≃ (A ⟶ dual.obj (op (B ⊗ E)))
  /-- Naturality in `A`. -/
  homEquiv_naturality_left {A A' : C} (B E : C) (a : A' ⟶ A) (f : A ⊗ B ⟶ dual.obj (op E)) :
    homEquiv A' B E (a ▷ B ≫ f) = a ≫ homEquiv A B E f
  /-- Naturality in `B`. -/
  homEquiv_naturality_middle (A : C) {B B' : C} (E : C) (b : B' ⟶ B)
    (f : A ⊗ B ⟶ dual.obj (op E)) :
    homEquiv A B' E (A ◁ b ≫ f) = homEquiv A B E f ≫ dual.map (b ▷ E).op
  /-- Naturality in `C`. -/
  homEquiv_naturality_right (A B : C) {E E' : C} (c : E' ⟶ E) (f : A ⊗ B ⟶ dual.obj (op E)) :
    homEquiv A B E' (f ≫ dual.map c.op) = homEquiv A B E f ≫ dual.map (B ◁ c).op

namespace InvolutiveDuality

/-- An isomorphism of contravariant functors `F ≅ G`, read on the opposite side. -/
def rightOpIso {F G : Cᵒᵖ ⥤ C} (e : F ≅ G) : G.rightOp ≅ F.rightOp :=
  NatIso.ofComponents (fun X => (e.app (op X)).op) fun f =>
    Quiver.Hom.unop_inj (e.hom.naturality f.op).symm

/-- **Paper III's formulation moves along an isomorphism of duals**: a contravariant functor
isomorphic to the dual of an involutive duality is the dual of one. -/
def ofIso (S : InvolutiveDuality C) {F : Cᵒᵖ ⥤ C} (e : F ≅ S.dual) : InvolutiveDuality C where
  dual := F
  involution := S.involution ≪≫ Functor.isoWhiskerRight (rightOpIso e) S.dual ≪≫
    Functor.isoWhiskerLeft F.rightOp e.symm
  homEquiv A B E :=
    { toFun f := S.homEquiv A B E (f ≫ e.hom.app (op E)) ≫ e.inv.app (op (B ⊗ E))
      invFun g := (S.homEquiv A B E).symm (g ≫ e.hom.app (op (B ⊗ E))) ≫ e.inv.app (op E)
      left_inv f := by simp
      right_inv g := by simp }
  homEquiv_naturality_left _ _ _ _ := by
    simp only [Equiv.coe_fn_mk, Category.assoc]
    rw [S.homEquiv_naturality_left, Category.assoc]
  homEquiv_naturality_middle _ _ _ _ _ _ := by
    simp only [Equiv.coe_fn_mk, Category.assoc]
    rw [S.homEquiv_naturality_middle, Category.assoc, e.inv.naturality]
  homEquiv_naturality_right _ _ _ _ _ f := by
    simp only [Equiv.coe_fn_mk, Category.assoc]
    rw [e.hom.naturality, ← Category.assoc f, S.homEquiv_naturality_right, Category.assoc,
      e.inv.naturality]

@[simp] theorem ofIso_dual (S : InvolutiveDuality C) {F : Cᵒᵖ ⥤ C} (e : F ≅ S.dual) :
    (S.ofIso e).dual = F := rfl

end InvolutiveDuality

variable [SymmetricCategory C] [MonoidalClosed C]

/-- The dual `A ↦ A ⊸ D`, contravariant in `A`: Mathlib's internal hom into `D`. -/
abbrev dualFunctor (D : C) : Cᵒᵖ ⥤ C :=
  MonoidalClosed.internalHom.flip.obj D

/-- The canonical map `A ⟶ (A ⊸ D) ⊸ D` is natural in `A`. -/
theorem toDoubleDual_naturality (D : C) {A B : C} (f : A ⟶ B) :
    f ≫ toDoubleDual D B = toDoubleDual D A ≫ (pre ((pre f).app D)).app D := by
  rw [toDoubleDual, toDoubleDual, ← curry_natural_left, curry_pre_app,
    braiding_naturality_right_assoc, braiding_naturality_left_assoc, id_tensor_pre_app_comp_ev]

/-- **The involution** `A ≅ A**` of a dualising object, natural in `A`: the canonical maps. -/
noncomputable def doubleDualIso {D : C} (hD : IsDualising D) :
    𝟭 C ≅ (dualFunctor D).rightOp ⋙ dualFunctor D :=
  NatIso.ofComponents (fun A => @asIso _ _ _ _ (toDoubleDual D A) (hD A))
    fun f => toDoubleDual_naturality D f

@[simp] theorem doubleDualIso_hom_app {D : C} (hD : IsDualising D) (A : C) :
    (doubleDualIso hD).hom.app A = toDoubleDual D A := rfl

/-- `(B ⊗ C) ⊗ A ≅ C ⊗ (A ⊗ B)`, by the symmetry and the associator. -/
def dualHomIso (A B E : C) : (B ⊗ E) ⊗ A ≅ E ⊗ (A ⊗ B) :=
  β_ (B ⊗ E) A ≪≫ (α_ A B E).symm ≪≫ β_ (A ⊗ B) E

/-- **The bijections** between the maps `A ⊗ B ⟶ C ⊸ D` and the maps `A ⟶ (B ⊗ C) ⊸ D`:
`C(A ⊗ B, C ⊸ D) = C(C ⊗ (A ⊗ B), D) = C((B ⊗ C) ⊗ A, D) = C(A, (B ⊗ C) ⊸ D)`, by currying and
the symmetry. -/
noncomputable def dualHomEquiv (D A B E : C) :
    (A ⊗ B ⟶ (ihom E).obj D) ≃ (A ⟶ (ihom (B ⊗ E)).obj D) where
  toFun f := curry ((dualHomIso A B E).hom ≫ uncurry f)
  invFun g := curry ((dualHomIso A B E).inv ≫ uncurry g)
  left_inv f := by simp
  right_inv g := by simp

theorem dualHomEquiv_naturality_left (D : C) {A A' : C} (B E : C) (a : A' ⟶ A)
    (f : A ⊗ B ⟶ (ihom E).obj D) :
    dualHomEquiv D A' B E (a ▷ B ≫ f) = a ≫ dualHomEquiv D A B E f := by
  simp only [dualHomEquiv, Equiv.coe_fn_mk]
  rw [← curry_natural_left, uncurry_natural_left]
  congr 1
  simp only [dualHomIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [braiding_naturality_right_assoc, associator_inv_naturality_left_assoc,
    braiding_naturality_left_assoc]

theorem dualHomEquiv_naturality_middle (D A : C) {B B' : C} (E : C) (b : B' ⟶ B)
    (f : A ⊗ B ⟶ (ihom E).obj D) :
    dualHomEquiv D A B' E (A ◁ b ≫ f) = dualHomEquiv D A B E f ≫ (pre (b ▷ E)).app D := by
  simp only [dualHomEquiv, Equiv.coe_fn_mk]
  rw [curry_pre_app, uncurry_natural_left]
  congr 1
  simp only [dualHomIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [braiding_naturality_left_assoc, associator_inv_naturality_middle_assoc,
    braiding_naturality_left_assoc]

theorem dualHomEquiv_naturality_right (D A B : C) {E E' : C} (c : E' ⟶ E)
    (f : A ⊗ B ⟶ (ihom E).obj D) :
    dualHomEquiv D A B E' (f ≫ (pre c).app D) = dualHomEquiv D A B E f ≫ (pre (B ◁ c)).app D := by
  simp only [dualHomEquiv, Equiv.coe_fn_mk]
  rw [curry_pre_app, uncurry_pre_app]
  congr 1
  simp only [dualHomIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [braiding_naturality_left_assoc, associator_inv_naturality_right_assoc,
    braiding_naturality_right_assoc]

/-- **Barr's formulation gives Paper III's** (Paper III at main 0e8f3800, Proposition 4.10(4) and
Theorem 4.11(3), LOG-037 and LOG-038, the formulation before Definition 4.9): in a symmetric
monoidal closed category, a dualising object `D` gives the involutive duality with the dual
`A* := A ⊸ D` (`dualFunctor`), the involution of the canonical maps `A ≅ A**`
(`doubleDualIso`), and the bijections `dualHomEquiv`, natural in `A`, `B` and `C`. -/
noncomputable def involutiveDuality {D : C} (hD : IsDualising D) : InvolutiveDuality C where
  dual := dualFunctor D
  involution := doubleDualIso hD
  homEquiv := dualHomEquiv D
  homEquiv_naturality_left := dualHomEquiv_naturality_left D
  homEquiv_naturality_middle := dualHomEquiv_naturality_middle D
  homEquiv_naturality_right := dualHomEquiv_naturality_right D

/-- The involutive duality of a star-autonomous category in Barr's formulation, with the dual
`A* := A ⊸ ⊥`. -/
noncomputable def StarAutonomous.involutiveDuality [StarAutonomous C] : InvolutiveDuality C :=
  Contraction.Logic.involutiveDuality (StarAutonomous.isDualising (C := C))

end Involution

end Contraction.Logic
