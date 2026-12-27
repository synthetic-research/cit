import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The Karoubi envelope of a monoidal category

Paper III (Logic) at main 53df42cb, Lemma 7.3 (1) (LOG-089), for every monoidal category `C`:
the Karoubi envelope `Kar(C)`, whose objects are the pairs `(R, φ)` of an object `R` and an
idempotent `φ` of `R`, and whose morphisms `(R, φ) → (S, ψ)` are the morphisms `f` of `C` with
`ψ ∘ f = f = f ∘ φ`, composed as in `C`, with `id_(R, φ) := φ` (Mathlib's `Karoubi`), is
monoidal, and braided or symmetric when `C` is. The paper builds `Kar(Prog)` this way in
Section 7.1 and `Kar(Cfg)` in Section 8.2; its proof of Lemma 7.3 (1) argues for every compact
closed category, its part on the tensor product, the structure isomorphisms and the scalars for
every monoidal category, and so does this module, which has no model; the duals are in
`Algebra/KaroubiRigid.lean`.

* **Morphisms from morphisms of `C`** (`KaroubiMonoidal.homMk`): a morphism `g : R → S` of `C`
  with `φ ≫ g = g ≫ ψ`, composed with `φ`, is a morphism `(R, φ) → (S, ψ)`. These compose as in
  `C` (`KaroubiMonoidal.homMk_comp`), the identity of `(R, φ)` is one
  (`KaroubiMonoidal.id_eq_homMk`), and so is every morphism (`KaroubiMonoidal.eq_homMk`).
* **The tensor product** (`KaroubiMonoidal.tensorObj`, `KaroubiMonoidal.tensorHom`):
  `(R, φ) ⊗ (S, ψ) := (R ⊗ S, φ ⊗ ψ)`, and on morphisms the tensor product of `C`, "since
  `(φ₂ ⊗ ψ₂) ∘ (f ⊗ f') ∘ (φ₁ ⊗ ψ₁) = (φ₂ ∘ f ∘ φ₁) ⊗ (ψ₂ ∘ f' ∘ ψ₁)`"; the unit `(I, id_I)`
  (`KaroubiMonoidal.tensorUnit`).
* **The structure isomorphisms** (`KaroubiMonoidal.associator`, `KaroubiMonoidal.leftUnitor`,
  `KaroubiMonoidal.rightUnitor`): those of `C`, composed with tensor products of idempotents,
  "are natural isomorphisms of `Kar(C)` and satisfy the coherence conditions, because those of
  `C` are natural and do" (`KaroubiMonoidal.monoidalCategory`).
* **The braiding** (`KaroubiMonoidal.braiding`): that of `C`, composed with tensor products of
  idempotents; it makes `Kar(C)` braided when `C` is (`KaroubiMonoidal.braidedCategory`) and
  symmetric when `C` is (`KaroubiMonoidal.symmetricCategory`).
* **The full subcategory `C`**, each object `R` read as `(R, id_R)` (Mathlib's `toKaroubi`): its
  tensor products are those of `C` (`KaroubiMonoidal.toKaroubi_obj_tensor`), the inclusion is a
  monoidal functor whose structure maps are identities of `C`
  (`KaroubiMonoidal.toKaroubiCoreMonoidal`) and braided when `C` is
  (`KaroubiMonoidal.toKaroubiBraided`), and the structure isomorphisms of `Kar(C)` there are
  those of `C` (`KaroubiMonoidal.associator_hom_f`, `KaroubiMonoidal.leftUnitor_hom_f`,
  `KaroubiMonoidal.rightUnitor_hom_f`, `KaroubiMonoidal.braiding_hom_f`, which hold on all
  objects). **The scalars** of `Kar(C)` are those of `C`, with the same composition
  (`KaroubiMonoidal.scalarEquiv`, `KaroubiMonoidal.scalarEquiv_comp`).
* **Points and tests**: a point of `(R, φ)`, a morphism `(I, id_I) → (R, φ)`, is a point `u` of
  `R` with `φ ∘ u = u`, and a test is a test `x` of `R` with `x ∘ φ = x`
  (`KaroubiMonoidal.pointEquiv`, `KaroubiMonoidal.testEquiv`).

No package declaration is used.
-/

namespace Contraction

open CategoryTheory MonoidalCategory Idempotents

namespace KaroubiMonoidal

universe v u

variable {C : Type u} [Category.{v} C]

/-- **A morphism of the envelope from a morphism of `C`**: a morphism `g : R → S` that commutes
with the idempotents of `(R, φ)` and `(S, ψ)`, `φ ≫ g = g ≫ ψ`, composed with `φ`. -/
@[simps]
def homMk (P Q : Karoubi C) (g : P.X ⟶ Q.X) (h : P.p ≫ g = g ≫ Q.p) : P ⟶ Q where
  f := P.p ≫ g
  comm := by simp only [Category.assoc, ← h, Karoubi.idem_assoc]

/-- The morphisms of `homMk` compose as their morphisms of `C` do. -/
theorem homMk_comp {P Q R : Karoubi C} (g : P.X ⟶ Q.X) (h : P.p ≫ g = g ≫ Q.p)
    (g' : Q.X ⟶ R.X) (h' : Q.p ≫ g' = g' ≫ R.p) :
    homMk P Q g h ≫ homMk Q R g' h' =
      homMk P R (g ≫ g') (by rw [reassoc_of% h, h', Category.assoc]) := by
  ext
  simp only [Karoubi.comp_f, homMk_f, Category.assoc]
  rw [reassoc_of% h.symm, Karoubi.idem_assoc]

/-- The identity of `(R, φ)` is `φ`, the morphism of `homMk` of the identity of `R`. -/
theorem id_eq_homMk (P : Karoubi C) : 𝟙 P = homMk P P (𝟙 P.X) (by simp) := by
  ext
  simp

/-- Every morphism `f` of the envelope is the morphism of `homMk` of the morphism `f` of `C`. -/
theorem eq_homMk {P Q : Karoubi C} (f : P ⟶ Q) : f = homMk P Q f.f (Karoubi.p_comm f) := by
  ext
  simp

/-- Two morphisms of `homMk` with equal morphisms of `C` are equal. -/
theorem homMk_congr {P Q : Karoubi C} {g g' : P.X ⟶ Q.X} (h : P.p ≫ g = g ≫ Q.p)
    (h' : P.p ≫ g' = g' ≫ Q.p) (e : g = g') : homMk P Q g h = homMk P Q g' h' := by
  subst e
  rfl

section Monoidal

variable [MonoidalCategory C]

/-- **The tensor product of two objects of the envelope** (Lemma 7.3 (1)):
`(R, φ) ⊗ (S, ψ) := (R ⊗ S, φ ⊗ ψ)`. -/
@[simps]
abbrev tensorObj (P Q : Karoubi C) : Karoubi C where
  X := P.X ⊗ Q.X
  p := P.p ⊗ₘ Q.p
  idem := by rw [tensorHom_comp_tensorHom, P.idem, Q.idem]

/-- **The tensor product of two morphisms of the envelope**: their tensor product in `C`. -/
@[simps]
def tensorHom {P P' Q Q' : Karoubi C} (f : P ⟶ P') (g : Q ⟶ Q') :
    tensorObj P Q ⟶ tensorObj P' Q' where
  f := f.f ⊗ₘ g.f
  comm := by
    simp only [tensorHom_comp_tensorHom, Karoubi.p_comp, Karoubi.comp_p]

/-- **The unit of the envelope**, `(I, id_I)`. -/
@[simps]
abbrev tensorUnit : Karoubi C where
  X := 𝟙_ C
  p := 𝟙 (𝟙_ C)
  idem := Category.id_comp _

/-- The tensor product of two morphisms of `homMk` is the morphism of `homMk` of their tensor
product in `C`. -/
theorem tensorHom_homMk {P P' Q Q' : Karoubi C} (g : P.X ⟶ P'.X) (h : P.p ≫ g = g ≫ P'.p)
    (g' : Q.X ⟶ Q'.X) (h' : Q.p ≫ g' = g' ≫ Q'.p) :
    tensorHom (homMk P P' g h) (homMk Q Q' g' h') =
      homMk (tensorObj P Q) (tensorObj P' Q') (g ⊗ₘ g')
        (by simp only [tensorHom_comp_tensorHom, h, h']) := by
  ext
  simp only [tensorHom_f, homMk_f, tensorHom_comp_tensorHom]

/-- **The associator of the envelope**: that of `C`, composed with the idempotents. -/
def associator (P Q R : Karoubi C) :
    tensorObj (tensorObj P Q) R ≅ tensorObj P (tensorObj Q R) where
  hom := homMk _ _ (α_ P.X Q.X R.X).hom (associator_naturality P.p Q.p R.p)
  inv := homMk _ _ (α_ P.X Q.X R.X).inv (associator_inv_naturality P.p Q.p R.p)
  hom_inv_id := by
    rw [homMk_comp, id_eq_homMk]
    exact homMk_congr _ _ (Iso.hom_inv_id _)
  inv_hom_id := by
    rw [homMk_comp, id_eq_homMk]
    exact homMk_congr _ _ (Iso.inv_hom_id _)

/-- **The left unitor of the envelope**: that of `C`, composed with the idempotent. -/
def leftUnitor (P : Karoubi C) : tensorObj tensorUnit P ≅ P where
  hom := homMk _ _ (λ_ P.X).hom (by
    simp only [tensorUnit_X, id_tensorHom]
    exact leftUnitor_naturality P.p)
  inv := homMk _ _ (λ_ P.X).inv (by
    simp only [tensorUnit_X, id_tensorHom]
    exact leftUnitor_inv_naturality P.p)
  hom_inv_id := by
    rw [homMk_comp, id_eq_homMk]
    exact homMk_congr _ _ (Iso.hom_inv_id _)
  inv_hom_id := by
    rw [homMk_comp, id_eq_homMk]
    exact homMk_congr _ _ (Iso.inv_hom_id _)

/-- **The right unitor of the envelope**: that of `C`, composed with the idempotent. -/
def rightUnitor (P : Karoubi C) : tensorObj P tensorUnit ≅ P where
  hom := homMk _ _ (ρ_ P.X).hom (by
    simp only [tensorUnit_X, tensorHom_id]
    exact rightUnitor_naturality P.p)
  inv := homMk _ _ (ρ_ P.X).inv (by
    simp only [tensorUnit_X, tensorHom_id]
    exact rightUnitor_inv_naturality P.p)
  hom_inv_id := by
    rw [homMk_comp, id_eq_homMk]
    exact homMk_congr _ _ (Iso.hom_inv_id _)
  inv_hom_id := by
    rw [homMk_comp, id_eq_homMk]
    exact homMk_congr _ _ (Iso.inv_hom_id _)

/-- The associator of the envelope, as a morphism of `homMk`. -/
theorem associator_hom (P Q R : Karoubi C) :
    (associator P Q R).hom =
      homMk _ _ (α_ P.X Q.X R.X).hom (associator_naturality P.p Q.p R.p) :=
  rfl

/-- The inverse associator of the envelope, as a morphism of `homMk`. -/
theorem associator_inv (P Q R : Karoubi C) :
    (associator P Q R).inv =
      homMk _ _ (α_ P.X Q.X R.X).inv (associator_inv_naturality P.p Q.p R.p) :=
  rfl

/-- The left unitor of the envelope, as a morphism of `homMk`. -/
theorem leftUnitor_hom (P : Karoubi C) :
    (leftUnitor P).hom = homMk _ _ (λ_ P.X).hom (by
      simp only [tensorUnit_X, id_tensorHom]
      exact leftUnitor_naturality P.p) :=
  rfl

/-- The right unitor of the envelope, as a morphism of `homMk`. -/
theorem rightUnitor_hom (P : Karoubi C) :
    (rightUnitor P).hom = homMk _ _ (ρ_ P.X).hom (by
      simp only [tensorUnit_X, tensorHom_id]
      exact rightUnitor_naturality P.p) :=
  rfl

/-- The data of the monoidal structure of the envelope; the whiskerings are tensor products with
identities. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (Karoubi C) where
  tensorObj := tensorObj
  whiskerLeft P _ _ g := tensorHom (𝟙 P) g
  whiskerRight f Q := tensorHom f (𝟙 Q)
  tensorHom := tensorHom
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-- The tensor product of identities is the identity. -/
theorem tensorHom_id_id (P Q : Karoubi C) : tensorHom (𝟙 P) (𝟙 Q) = 𝟙 (tensorObj P Q) := by
  ext
  rfl

/-- The tensor product of morphisms of the envelope keeps composition. -/
theorem tensorHom_comp {P₁ Q₁ R₁ P₂ Q₂ R₂ : Karoubi C} (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂)
    (g₁ : Q₁ ⟶ R₁) (g₂ : Q₂ ⟶ R₂) :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  ext
  exact tensorHom_comp_tensorHom _ _ _ _

/-- The associator of the envelope is natural. -/
theorem associator_naturality' {P₁ P₂ P₃ Q₁ Q₂ Q₃ : Karoubi C} (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂)
    (f₃ : P₃ ⟶ Q₃) :
    tensorHom (tensorHom f₁ f₂) f₃ ≫ (associator Q₁ Q₂ Q₃).hom =
      (associator P₁ P₂ P₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  rw [eq_homMk f₁, eq_homMk f₂, eq_homMk f₃]
  simp only [tensorHom_homMk, associator_hom, homMk_comp]
  exact homMk_congr _ _ (associator_naturality _ _ _)

/-- The left unitor of the envelope is natural. -/
theorem leftUnitor_naturality' {P Q : Karoubi C} (f : P ⟶ Q) :
    tensorHom (𝟙 tensorUnit) f ≫ (leftUnitor Q).hom = (leftUnitor P).hom ≫ f := by
  rw [eq_homMk f, id_eq_homMk]
  simp only [tensorHom_homMk, leftUnitor_hom, homMk_comp]
  apply homMk_congr
  simp only [tensorUnit_X, id_tensorHom, leftUnitor_naturality]

/-- The right unitor of the envelope is natural. -/
theorem rightUnitor_naturality' {P Q : Karoubi C} (f : P ⟶ Q) :
    tensorHom f (𝟙 tensorUnit) ≫ (rightUnitor Q).hom = (rightUnitor P).hom ≫ f := by
  rw [eq_homMk f, id_eq_homMk]
  simp only [tensorHom_homMk, rightUnitor_hom, homMk_comp]
  apply homMk_congr
  simp only [tensorUnit_X, tensorHom_id, rightUnitor_naturality]

/-- The pentagon identity of the envelope, from that of `C`. -/
theorem pentagon' (W X Y Z : Karoubi C) :
    tensorHom (associator W X Y).hom (𝟙 Z) ≫ (associator W (tensorObj X Y) Z).hom ≫
        tensorHom (𝟙 W) (associator X Y Z).hom =
      (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom := by
  rw [id_eq_homMk Z, id_eq_homMk W]
  simp only [associator_hom, tensorHom_homMk, homMk_comp]
  apply homMk_congr
  simp only [tensorObj_X, tensorHom_id, id_tensorHom, pentagon]

/-- The triangle identity of the envelope, from that of `C`. -/
theorem triangle' (X Y : Karoubi C) :
    (associator X tensorUnit Y).hom ≫ tensorHom (𝟙 X) (leftUnitor Y).hom =
      tensorHom (rightUnitor X).hom (𝟙 Y) := by
  rw [id_eq_homMk X, id_eq_homMk Y]
  simp only [associator_hom, leftUnitor_hom, rightUnitor_hom, tensorHom_homMk, homMk_comp]
  apply homMk_congr
  simp only [tensorUnit_X, tensorHom_id, id_tensorHom, triangle]

/-- **The envelope of a monoidal category is monoidal** (Lemma 7.3 (1)), with the tensor product
`(R, φ) ⊗ (S, ψ) = (R ⊗ S, φ ⊗ ψ)`, the unit `(I, id_I)`, and the structure isomorphisms of `C`
composed with tensor products of idempotents. -/
instance monoidalCategory : MonoidalCategory (Karoubi C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp)
    (associator_naturality := associator_naturality')
    (leftUnitor_naturality := leftUnitor_naturality')
    (rightUnitor_naturality := rightUnitor_naturality')
    (pentagon := pentagon')
    (triangle := triangle')

/-- The object of `C` of the tensor product of `(R, φ)` and `(S, ψ)` is `R ⊗ S`. -/
@[simp]
theorem tensor_X (P Q : Karoubi C) : (P ⊗ Q).X = P.X ⊗ Q.X :=
  rfl

/-- The idempotent of the tensor product of two objects is the tensor product of theirs. -/
@[simp]
theorem tensor_p (P Q : Karoubi C) : (P ⊗ Q).p = P.p ⊗ₘ Q.p :=
  rfl

/-- The tensor product of two morphisms of the envelope is their tensor product in `C`. -/
@[simp]
theorem tensorHom_f' {P P' Q Q' : Karoubi C} (f : P ⟶ P') (g : Q ⟶ Q') :
    (f ⊗ₘ g).f = f.f ⊗ₘ g.f :=
  rfl

/-- A morphism whiskered on the left by an object `(R, φ)` is its tensor product with `φ`. -/
@[simp]
theorem whiskerLeft_f (P : Karoubi C) {Q Q' : Karoubi C} (g : Q ⟶ Q') :
    (P ◁ g).f = P.p ⊗ₘ g.f :=
  rfl

/-- A morphism whiskered on the right by an object `(S, ψ)` is its tensor product with `ψ`. -/
@[simp]
theorem whiskerRight_f {P P' : Karoubi C} (f : P ⟶ P') (Q : Karoubi C) :
    (f ▷ Q).f = f.f ⊗ₘ Q.p :=
  rfl

/-- The object of `C` of the unit of the envelope is `I`. -/
@[simp]
theorem tensorUnit_X' : (𝟙_ (Karoubi C)).X = 𝟙_ C :=
  rfl

/-- The idempotent of the unit of the envelope is the identity of `I`. -/
@[simp]
theorem tensorUnit_p' : (𝟙_ (Karoubi C)).p = 𝟙 (𝟙_ C) :=
  rfl

/-- The associator of the envelope is that of `C`, composed with the idempotents. -/
@[simp]
theorem associator_hom_f (P Q R : Karoubi C) :
    (α_ P Q R).hom.f = ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom :=
  rfl

/-- The inverse associator of the envelope is that of `C`, composed with the idempotents. -/
@[simp]
theorem associator_inv_f (P Q R : Karoubi C) :
    (α_ P Q R).inv.f = (P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (α_ P.X Q.X R.X).inv :=
  rfl

/-- The left unitor of the envelope is that of `C`, composed with the idempotents. -/
@[simp]
theorem leftUnitor_hom_f (P : Karoubi C) :
    (λ_ P).hom.f = (𝟙 (𝟙_ C) ⊗ₘ P.p) ≫ (λ_ P.X).hom :=
  rfl

/-- The inverse left unitor of the envelope is that of `C`, composed with the idempotent. -/
@[simp]
theorem leftUnitor_inv_f (P : Karoubi C) : (λ_ P).inv.f = P.p ≫ (λ_ P.X).inv :=
  rfl

/-- The right unitor of the envelope is that of `C`, composed with the idempotents. -/
@[simp]
theorem rightUnitor_hom_f (P : Karoubi C) :
    (ρ_ P).hom.f = (P.p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ P.X).hom :=
  rfl

/-- The inverse right unitor of the envelope is that of `C`, composed with the idempotent. -/
@[simp]
theorem rightUnitor_inv_f (P : Karoubi C) : (ρ_ P).inv.f = P.p ≫ (ρ_ P.X).inv :=
  rfl

/-- On the full subcategory `C`, the tensor product of the envelope is that of `C`:
`(R, id_R) ⊗ (S, id_S) = (R ⊗ S, id_{R ⊗ S})`. -/
theorem toKaroubi_obj_tensor (X Y : C) :
    (toKaroubi C).obj X ⊗ (toKaroubi C).obj Y = (toKaroubi C).obj (X ⊗ Y) := by
  refine Karoubi.ext (P := (toKaroubi C).obj X ⊗ (toKaroubi C).obj Y)
    (Q := (toKaroubi C).obj (X ⊗ Y)) rfl ?_
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact id_tensorHom_id X Y

/-- The unit of the envelope is the unit of `C`, read in the envelope. -/
theorem tensorUnit_eq_toKaroubi : 𝟙_ (Karoubi C) = (toKaroubi C).obj (𝟙_ C) :=
  rfl

/-- The tensorator of the inclusion of `C` in its envelope: the identity of `R ⊗ S`. -/
@[simps]
def toKaroubiμIso (X Y : C) :
    (toKaroubi C).obj X ⊗ (toKaroubi C).obj Y ≅ (toKaroubi C).obj (X ⊗ Y) where
  hom := ⟨𝟙 (X ⊗ Y), by simp⟩
  inv := ⟨𝟙 (X ⊗ Y), by simp⟩
  hom_inv_id := by
    ext
    simp
  inv_hom_id := by
    ext
    simp

/-- **The inclusion of `C` in its envelope is monoidal** (Lemma 7.3 (1): on the full subcategory
`C`, the structure of the envelope is that of `C`), with identities of `C` as structure maps. -/
@[implicit_reducible]
def toKaroubiCoreMonoidal : (toKaroubi C).CoreMonoidal where
  εIso := Iso.refl _
  μIso := toKaroubiμIso
  μIso_hom_natural_left f X' := by
    ext
    simp
  μIso_hom_natural_right X' f := by
    ext
    simp
  associativity X Y Z := by
    ext
    simp
  left_unitality X := by
    ext
    simp
  right_unitality X := by
    ext
    simp

/-- **The scalars of the envelope are those of `C`** (Lemma 7.3 (1)): the morphisms
`(I, id_I) → (I, id_I)` are the morphisms `I → I` of `C`. -/
def scalarEquiv : (𝟙_ (Karoubi C) ⟶ 𝟙_ (Karoubi C)) ≃ (𝟙_ C ⟶ 𝟙_ C) where
  toFun s := s.f
  invFun s := ⟨s, by simp⟩
  left_inv s := by
    ext
    rfl
  right_inv _ := rfl

/-- The scalars of the envelope compose as those of `C`. -/
theorem scalarEquiv_comp (s t : 𝟙_ (Karoubi C) ⟶ 𝟙_ (Karoubi C)) :
    scalarEquiv (s ≫ t) = scalarEquiv s ≫ scalarEquiv t :=
  rfl

/-- The identity scalar of the envelope is that of `C`. -/
theorem scalarEquiv_id : scalarEquiv (𝟙 (𝟙_ (Karoubi C))) = 𝟙 (𝟙_ C) :=
  rfl

/-- **The points of `(R, φ)`** (Paper III, Section 7.1): the morphisms `(I, id_I) → (R, φ)` are
the points `u` of `R` with `φ ∘ u = u`. -/
def pointEquiv (P : Karoubi C) : (𝟙_ (Karoubi C) ⟶ P) ≃ {u : 𝟙_ C ⟶ P.X // u ≫ P.p = u} where
  toFun u := ⟨u.f, Karoubi.comp_p u⟩
  invFun u := ⟨u.1, by simp [u.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The tests of `(R, φ)`** (Paper III, Section 7.1): the morphisms `(R, φ) → (I, id_I)` are
the tests `x` of `R` with `x ∘ φ = x`. -/
def testEquiv (P : Karoubi C) : (P ⟶ 𝟙_ (Karoubi C)) ≃ {x : P.X ⟶ 𝟙_ C // P.p ≫ x = x} where
  toFun x := ⟨x.f, Karoubi.p_comp x⟩
  invFun x := ⟨x.1, by simp [x.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Monoidal

section Braided

variable [MonoidalCategory C] [BraidedCategory C]

/-- **The braiding of the envelope**: that of `C`, composed with the idempotents. -/
def braiding (P Q : Karoubi C) : tensorObj P Q ≅ tensorObj Q P where
  hom := homMk (tensorObj P Q) (tensorObj Q P) (β_ P.X Q.X).hom
    (BraidedCategory.braiding_naturality P.p Q.p)
  inv := homMk (tensorObj Q P) (tensorObj P Q) (β_ P.X Q.X).inv
    (BraidedCategory.braiding_inv_naturality Q.p P.p)
  hom_inv_id := by
    rw [homMk_comp]
    exact (homMk_congr _ _ (Iso.hom_inv_id _)).trans (id_eq_homMk _).symm
  inv_hom_id := by
    rw [homMk_comp]
    exact (homMk_congr _ _ (Iso.inv_hom_id _)).trans (id_eq_homMk _).symm

/-- The braiding of the envelope, as a morphism of `homMk`. -/
theorem braiding_hom (P Q : Karoubi C) :
    (braiding P Q).hom =
      homMk (tensorObj P Q) (tensorObj Q P) (β_ P.X Q.X).hom
        (BraidedCategory.braiding_naturality P.p Q.p) :=
  rfl

/-- The braiding of the envelope is natural in its second object. -/
theorem braiding_naturality_right' (P : Karoubi C) {Q R : Karoubi C} (f : Q ⟶ R) :
    tensorHom (𝟙 P) f ≫ (braiding P R).hom = (braiding P Q).hom ≫ tensorHom f (𝟙 P) := by
  rw [eq_homMk f, id_eq_homMk]
  simp only [tensorHom_homMk, braiding_hom, homMk_comp]
  exact homMk_congr _ _ (BraidedCategory.braiding_naturality _ _)

/-- The braiding of the envelope is natural in its first object. -/
theorem braiding_naturality_left' {P Q : Karoubi C} (f : P ⟶ Q) (R : Karoubi C) :
    tensorHom f (𝟙 R) ≫ (braiding Q R).hom = (braiding P R).hom ≫ tensorHom (𝟙 R) f := by
  rw [eq_homMk f, id_eq_homMk]
  simp only [tensorHom_homMk, braiding_hom, homMk_comp]
  exact homMk_congr _ _ (BraidedCategory.braiding_naturality _ _)

/-- The first hexagon identity of the envelope, from that of `C`. -/
theorem hexagon_forward' (P Q R : Karoubi C) :
    (associator P Q R).hom ≫ (braiding P (tensorObj Q R)).hom ≫ (associator Q R P).hom =
      tensorHom (braiding P Q).hom (𝟙 R) ≫ (associator Q P R).hom ≫
        tensorHom (𝟙 Q) (braiding P R).hom := by
  rw [id_eq_homMk R, id_eq_homMk Q]
  simp only [associator_hom, braiding_hom, tensorHom_homMk, homMk_comp]
  apply homMk_congr
  simp only [tensorObj_X, tensorHom_id, id_tensorHom]
  exact BraidedCategory.hexagon_forward _ _ _

/-- The second hexagon identity of the envelope, from that of `C`. -/
theorem hexagon_reverse' (P Q R : Karoubi C) :
    (associator P Q R).inv ≫ (braiding (tensorObj P Q) R).hom ≫ (associator R P Q).inv =
      tensorHom (𝟙 P) (braiding Q R).hom ≫ (associator P R Q).inv ≫
        tensorHom (braiding P R).hom (𝟙 Q) := by
  rw [id_eq_homMk P, id_eq_homMk Q]
  simp only [associator_inv, braiding_hom, tensorHom_homMk, homMk_comp]
  apply homMk_congr
  simp only [tensorObj_X, tensorHom_id, id_tensorHom]
  exact BraidedCategory.hexagon_reverse _ _ _

/-- **The envelope of a braided monoidal category is braided**, with the braiding of `C`
composed with tensor products of idempotents. -/
instance braidedCategory : BraidedCategory (Karoubi C) where
  braiding := braiding
  braiding_naturality_right := braiding_naturality_right'
  braiding_naturality_left := braiding_naturality_left'
  hexagon_forward := hexagon_forward'
  hexagon_reverse := hexagon_reverse'

/-- The braiding of the envelope is that of `C`, composed with the idempotents. -/
@[simp]
theorem braiding_hom_f (P Q : Karoubi C) :
    (β_ P Q).hom.f = (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom :=
  rfl

/-- **The inclusion of `C` in its envelope is braided** (Lemma 7.3 (1): on the full subcategory
`C`, the braiding of the envelope is that of `C`), with the monoidal structure of
`toKaroubiCoreMonoidal`, whose structure maps are identities of `C`. -/
@[implicit_reducible]
def toKaroubiBraided : (toKaroubi C).Braided where
  __ := toKaroubiCoreMonoidal.toMonoidal
  braided X Y := by
    ext
    show 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = ((𝟙 X ⊗ₘ 𝟙 Y) ≫ (β_ X Y).hom) ≫ 𝟙 (Y ⊗ X)
    simp

end Braided

section Symmetric

variable [MonoidalCategory C] [SymmetricCategory C]

/-- **The envelope of a symmetric monoidal category is symmetric** (Lemma 7.3 (1) and
Section 8.2 of Paper III: `Kar(Prog)` and `Kar(Cfg)` are symmetric monoidal). -/
instance symmetricCategory : SymmetricCategory (Karoubi C) where
  symmetry P Q := by
    change (braiding P Q).hom ≫ (braiding Q P).hom = 𝟙 (tensorObj P Q)
    rw [braiding_hom, braiding_hom, homMk_comp, id_eq_homMk]
    exact homMk_congr _ _ (SymmetricCategory.symmetry _ _)

end Symmetric

end KaroubiMonoidal

end Contraction
