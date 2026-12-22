import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import TranscendentalSyntaxMathlib.ExecutionRules.Scalars

/-!
# The category `Prog^rt`: morphisms with a record

Paper III (Logic) at main 1bc4e5e9 proves that the series at `1` form a compact closed category
`Prog` (Theorem 2.8, LOG-008). The research record of the test `⊥^rts` adds a *record* to each
morphism: a literal-free configuration, the roots of the series, kept beside it and multiplied
when morphisms compose. This module formalises the category of these pairs and the functor that
writes the record into the series. Both results are being placed in Paper III Section 3.3:
Theorem B (`Prog^rt` is compact closed) and the functor `E` of Theorem C (the records inside
`Prog`).

**The one-object category of a commutative monoid** (`OneObject M`, the record's `BM_0`): one
object, the elements of `M` as morphisms, composed by the product. Its tensor product is the
product too, the structure isomorphisms are `1`, and the object is its own dual, with
evaluation and coevaluation `1`. It is symmetric monoidal and rigid because `M` is commutative:
the interchange law reads `(g₁ g₂)(f₁ f₂) = (g₁ f₁)(g₂ f₂)` (`OneObject.instMonoidalCategory`,
`OneObject.instSymmetricCategory`, `OneObject.instRigidCategory`).

**Products.** Mathlib makes a product of monoidal categories monoidal (`prodMonoidal`); here a
product of braided, of symmetric and of rigid categories is braided, symmetric and rigid,
componentwise (`prodBraided`, `prodSymmetric`, `prodExactPairing`, `prodRigid`).

**Theorem B(1)** (`RecordedProg`): `Prog^rt := Prog × BM` is compact closed, symmetric monoidal
and rigid, for any model of the rules of execution and any commutative monoid `M` of records.
Composition and tensor multiply the records; the structure maps carry the record `1`. The
projections to `Prog` and to `BM` are strict symmetric monoidal by construction.

**The functor `E`** (`Prog.recording`): given a monoid map `rec` from `M` to the scalars, written
additively, `E(f, K) := f + rec(K)`. It is a functor by Paper III Lemma 2.13(3) (LOG-013),
`g ∘ (f + s) = (g ∘ f) + s = (g + s) ∘ f` (`Prog.addScalar_comp`, `Prog.comp_addScalar`), and
a strict monoidal functor (`Prog.recordingCoreMonoidal`, `Prog.instRecordingMonoidal`): its
tensorator and unit are identities, as `(f + s) ⊗ (g + t) = (f ⊗ g) + (s + t)`
(`Prog.tensorHom_addScalar`). That it is faithful on the record-free part needs the records to
split off the record-free series (`Prog.recording_map_injective`); for the scalars this splitting
is proved in `TranscendentalSyntaxMathlib/Connections/RecordingFocus.lean`.

It uses, of this package, `Prog`, `Prog.Hom`, `Prog.Hom.addScalar`, `Prog.addScalar_comp`,
`Prog.comp_addScalar`, `Prog.Hom.addScalar_id`, `Prog.Hom.addScalar_addScalar`,
`Prog.scalar_comp_series`, `Prog.tensorHom`, `Prog.whiskerLeft_def`, `Prog.whiskerRight_def`,
`ExecutionRules.relabel_relabel`, `ExecutionRules.relabel_congr` and the symmetric and rigid
structures of `Prog` (`TranscendentalSyntaxMathlib/ExecutionRules/`), and no declaration of the
core.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory ExecutionRules
open Function (Embedding)

universe u v w u₁ v₁ u₂ v₂

/-! ### The one-object category of a commutative monoid -/

/-- **The one-object category `B M`** of a commutative monoid `M` (the record's `BM_0`, for `M`
the literal-free configurations under the product): one object, the elements of `M` as
morphisms, composed by the product. -/
def OneObject (M : Type w) : Type := SingleObj M

namespace OneObject

variable (M : Type w) [CommMonoid M]

instance : Category.{w} (OneObject M) := SingleObj.category M

/-- The object of `B M`. -/
def star : OneObject M := SingleObj.star M

variable {M}

/-- The element of `M` that a morphism of `B M` is. -/
def toElem {X Y : OneObject M} (f : X ⟶ Y) : M := f

/-- The morphism of `B M` that an element of `M` is. -/
def ofElem {X Y : OneObject M} (a : M) : X ⟶ Y := a

@[simp] theorem toElem_ofElem {X Y : OneObject M} (a : M) : toElem (ofElem a : X ⟶ Y) = a := rfl

@[simp] theorem ofElem_toElem {X Y : OneObject M} (f : X ⟶ Y) : ofElem (toElem f) = f := rfl

@[ext] theorem hom_ext {X Y : OneObject M} {f g : X ⟶ Y} (h : toElem f = toElem g) : f = g := h

/-- Morphisms compose by the product, in the order of `Function.comp`. -/
@[simp] theorem toElem_comp {X Y Z : OneObject M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toElem (f ≫ g) = toElem g * toElem f := rfl

@[simp] theorem toElem_id {X Y : OneObject M} (Z : OneObject M) :
    toElem (X := X) (Y := Y) (𝟙 Z) = 1 := rfl

/-- `B M` is monoidal: the tensor product of morphisms is the product, and the structure
isomorphisms are `1`. The interchange law is the commutativity of `M`. -/
instance instMonoidalCategory : MonoidalCategory (OneObject M) where
  tensorObj _ _ := star M
  whiskerLeft _ _ _ f := ofElem (toElem f)
  whiskerRight f _ := ofElem (toElem f)
  tensorHom f g := ofElem (toElem f * toElem g)
  tensorUnit := star M
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := by
    ext
    simp only [toElem_ofElem, toElem_comp]
    exact mul_comm _ _
  id_tensorHom_id _ _ := by
    ext
    simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext
    simp only [toElem_ofElem, toElem_comp]
    exact mul_mul_mul_comm _ _ _ _
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    ext
    simp [mul_assoc]
  leftUnitor_naturality f := by
    ext
    simp
  rightUnitor_naturality f := by
    ext
    simp
  pentagon _ _ _ _ := by
    ext
    simp
  triangle _ _ := by
    ext
    simp

@[simp] theorem toElem_tensorHom {X₁ Y₁ X₂ Y₂ : OneObject M} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    toElem (f ⊗ₘ g) = toElem f * toElem g := rfl

@[simp] theorem toElem_whiskerLeft (X : OneObject M) {Y Z : OneObject M} (f : Y ⟶ Z) :
    toElem (X ◁ f) = toElem f := rfl

@[simp] theorem toElem_whiskerRight {Y Z : OneObject M} (f : Y ⟶ Z) (X : OneObject M) :
    toElem (f ▷ X) = toElem f := rfl

@[simp] theorem toElem_associator_hom (X Y Z : OneObject M) : toElem (α_ X Y Z).hom = 1 := rfl

@[simp] theorem toElem_associator_inv (X Y Z : OneObject M) : toElem (α_ X Y Z).inv = 1 := rfl

@[simp] theorem toElem_leftUnitor_hom (X : OneObject M) : toElem (λ_ X).hom = 1 := rfl

@[simp] theorem toElem_leftUnitor_inv (X : OneObject M) : toElem (λ_ X).inv = 1 := rfl

@[simp] theorem toElem_rightUnitor_hom (X : OneObject M) : toElem (ρ_ X).hom = 1 := rfl

@[simp] theorem toElem_rightUnitor_inv (X : OneObject M) : toElem (ρ_ X).inv = 1 := rfl

/-- `B M` is symmetric, with the braiding `1`. -/
instance instSymmetricCategory : SymmetricCategory (OneObject M) where
  braiding _ _ := Iso.refl _
  braiding_naturality_right X _ _ f := by
    show (1 : M) * toElem f = toElem f * 1
    rw [one_mul, mul_one]
  braiding_naturality_left f X := by
    show (1 : M) * toElem f = toElem f * 1
    rw [one_mul, mul_one]
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := by
    ext
    simp

@[simp] theorem toElem_braiding_hom (X Y : OneObject M) : toElem (β_ X Y).hom = 1 := rfl

/-- Every object of `B M` is its own dual, with the evaluation and coevaluation `1`. -/
instance exactPairing (X Y : OneObject M) : ExactPairing X Y where
  coevaluation' := ofElem 1
  evaluation' := ofElem 1
  coevaluation_evaluation' := by
    ext
    simp
  evaluation_coevaluation' := by
    ext
    simp

instance (X : OneObject M) : HasRightDual X := ⟨X⟩

instance (X : OneObject M) : HasLeftDual X := ⟨X⟩

/-- `B M` is rigid. -/
instance instRigidCategory : RigidCategory (OneObject M) where

end OneObject

/-! ### Products of braided, symmetric and rigid categories -/

section Products

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂]

open CategoryTheory.Prod

/-- A product of braided categories is braided, componentwise. -/
instance prodBraided [BraidedCategory C₁] [BraidedCategory C₂] : BraidedCategory (C₁ × C₂) where
  braiding X Y := (β_ X.1 Y.1).prod (β_ X.2 Y.2)
  braiding_naturality_right X _ _ f :=
    Prod.hom_ext (BraidedCategory.braiding_naturality_right X.1 f.1)
      (BraidedCategory.braiding_naturality_right X.2 f.2)
  braiding_naturality_left f X :=
    Prod.hom_ext (BraidedCategory.braiding_naturality_left f.1 X.1)
      (BraidedCategory.braiding_naturality_left f.2 X.2)
  hexagon_forward X Y Z :=
    Prod.hom_ext (BraidedCategory.hexagon_forward X.1 Y.1 Z.1)
      (BraidedCategory.hexagon_forward X.2 Y.2 Z.2)
  hexagon_reverse X Y Z :=
    Prod.hom_ext (BraidedCategory.hexagon_reverse X.1 Y.1 Z.1)
      (BraidedCategory.hexagon_reverse X.2 Y.2 Z.2)

/-- A product of symmetric categories is symmetric. -/
instance prodSymmetric [SymmetricCategory C₁] [SymmetricCategory C₂] :
    SymmetricCategory (C₁ × C₂) where
  symmetry X Y :=
    Prod.hom_ext (SymmetricCategory.symmetry X.1 Y.1) (SymmetricCategory.symmetry X.2 Y.2)

/-- The exact pairing of two pairs of objects, componentwise. -/
abbrev prodExactPairing (X Y : C₁ × C₂) [ExactPairing X.1 Y.1] [ExactPairing X.2 Y.2] :
    ExactPairing X Y where
  coevaluation' := (η_ X.1 Y.1, η_ X.2 Y.2)
  evaluation' := (ε_ X.1 Y.1, ε_ X.2 Y.2)
  coevaluation_evaluation' :=
    Prod.hom_ext (ExactPairing.coevaluation_evaluation X.1 Y.1)
      (ExactPairing.coevaluation_evaluation X.2 Y.2)
  evaluation_coevaluation' :=
    Prod.hom_ext (ExactPairing.evaluation_coevaluation X.1 Y.1)
      (ExactPairing.evaluation_coevaluation X.2 Y.2)

/-- A product of rigid categories is rigid, with the duals taken componentwise. -/
instance prodRigid [RigidCategory C₁] [RigidCategory C₂] : RigidCategory (C₁ × C₂) where
  rightDual X := @HasRightDual.mk _ _ _ X (X.1ᘁ, X.2ᘁ) (prodExactPairing _ _)
  leftDual X := @HasLeftDual.mk _ _ _ X (ᘁX.1, ᘁX.2) (prodExactPairing _ _)

end Products

/-! ### `Prog^rt` -/

/-- **The category `Prog^rt`** (Theorem B, being placed in Paper III Section 3.3): the morphisms
`R → S` are the pairs `(f, K)` of a morphism `f : R → S` of `Prog` and a record `K` in `M`;
records multiply under composition and tensor, and the structure maps carry the record `1`. -/
abbrev RecordedProg (Series : Type u → Type v) (M : Type w) := Prog Series × OneObject M

namespace RecordedProg

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {M : Type w} [CommMonoid M]

/-- **Theorem B(1)** (Theorem B, being placed in Paper III Section 3.3): `Prog^rt = Prog × BM` is
symmetric monoidal, with the symmetric structure of `Prog` (Paper III (Logic) at main 1bc4e5e9,
Theorem 2.8, LOG-008) on the first component and that of `BM` on the second. -/
noncomputable instance symmetricCategory : SymmetricCategory (RecordedProg Series M) :=
  prodSymmetric

/-- **Theorem B(1)**: `Prog^rt` is rigid, so, with `RecordedProg.symmetricCategory`, compact
closed. The dual of `(R, ⋆)` is `(R*, ⋆)`. -/
noncomputable instance rigidCategory : RigidCategory (RecordedProg Series M) :=
  prodRigid

/-- The record of a composite is the product of the records. -/
@[simp] theorem toElem_comp_snd {X Y Z : RecordedProg Series M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    OneObject.toElem (f ≫ g).2 = OneObject.toElem g.2 * OneObject.toElem f.2 := rfl

/-- The record of a tensor product is the product of the records. -/
@[simp] theorem toElem_tensorHom_snd {X₁ Y₁ X₂ Y₂ : RecordedProg Series M} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    OneObject.toElem (f ⊗ₘ g).2 = OneObject.toElem f.2 * OneObject.toElem g.2 := rfl

end RecordedProg

/-! ### The functor `E(f, K) = f + rec(K)` -/

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {M : Type w} [CommMonoid M]

/-- The scalar of `Prog` with the series `σ`, a series over no symbols. -/
def scalarOf (σ : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) :
    𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series) :=
  ⟨σ, fun a => by rcases a with a | a <;> exact PEmpty.elim a⟩

@[simp] theorem scalarOf_series (σ : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) :
    (scalarOf σ).series = σ := rfl

theorem scalarOf_zero : scalarOf (0 : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) = 𝟙 _ := by
  ext1
  exact id_unit_series.symm

/-- Adding the identity scalar `ζ` changes nothing. -/
theorem addScalar_id' {R S : Prog Series} (f : R ⟶ S) :
    f.addScalar (𝟙 (𝟙_ (Prog Series))) = f :=
  Hom.addScalar_id f

theorem scalarOf_add (σ τ : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) :
    scalarOf (σ + τ) = scalarOf σ ≫ scalarOf τ := by
  ext1
  rw [scalarOf_series, scalar_comp_series, scalarOf_series, scalarOf_series]

/-- A relabelled scalar stays the same scalar after any further relabelling. -/
theorem relabel_relabel_scalar {α β : Type u} (e : α ↪ β)
    (σ : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) :
    relabel e (relabel (Embedding.ofIsEmpty : _ ↪ α) σ) = relabel Embedding.ofIsEmpty σ := by
  rw [relabel_relabel]
  exact relabel_congr (fun a => by rcases a with a | a <;> exact PEmpty.elim a) σ

/-- **The tensor product keeps the action of scalars**: `(f + s) ⊗ (g + t) = (f ⊗ g) + (s + t)`,
as the tensor product is the sum (Paper III (Logic) at main 1bc4e5e9, Theorem 2.8, LOG-008, step
*Tensor*). -/
theorem tensorHom_addScalar {R S R' S' : Prog Series} (f : R ⟶ S) (g : R' ⟶ S')
    (s t : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)) :
    (f.addScalar s ⊗ₘ g.addScalar t) = (f ⊗ₘ g).addScalar (s ≫ t) := by
  ext1
  rw [tensorHom_def', tensorHom_def', tensorHom_series, Hom.addScalar_series,
    Hom.addScalar_series, Hom.addScalar_series, tensorHom_series, scalar_comp_series, map_add,
    map_add, map_add, relabel_relabel_scalar, relabel_relabel_scalar]
  exact add_add_add_comm _ _ _ _

theorem whiskerRight_addScalar {X Y : Prog Series} (f : X ⟶ Y) (s : 𝟙_ (Prog Series) ⟶ 𝟙_ _)
    (Z : Prog Series) : f.addScalar s ▷ Z = (f ▷ Z).addScalar s := by
  ext1
  rw [whiskerRight_def, whiskerRight_def, tensorHom_series, Hom.addScalar_series,
    Hom.addScalar_series, tensorHom_series, map_add, relabel_relabel_scalar]
  exact add_right_comm _ _ _

theorem whiskerLeft_addScalar (Z : Prog Series) {X Y : Prog Series} (f : X ⟶ Y)
    (s : 𝟙_ (Prog Series) ⟶ 𝟙_ _) : Z ◁ f.addScalar s = (Z ◁ f).addScalar s := by
  ext1
  rw [whiskerLeft_def, whiskerLeft_def, tensorHom_series, Hom.addScalar_series,
    Hom.addScalar_series, tensorHom_series, map_add, relabel_relabel_scalar, add_assoc]

variable (rec : M →* Multiplicative (Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})))

/-- The scalar `rec(K)` of a record `K`. -/
def recScalar (K : M) : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series) :=
  scalarOf (Multiplicative.toAdd (rec K))

theorem recScalar_one : recScalar rec 1 = 𝟙 _ := by
  rw [recScalar, map_one, toAdd_one, scalarOf_zero]

theorem recScalar_mul (K L : M) : recScalar rec (K * L) = recScalar rec K ≫ recScalar rec L := by
  rw [recScalar, map_mul, toAdd_mul, scalarOf_add]
  rfl

/-- **The functor `E`** of Theorem C (being placed in Paper III Section 3.3): `E(f, K) := f +
rec(K)`, from `Prog^rt` to `Prog`. It is a functor by Paper III (Logic) at main 1bc4e5e9,
Lemma 2.13(3) (LOG-013): `g ∘ (f + s) = (g ∘ f) + s = (g + s) ∘ f`. -/
noncomputable def recording : RecordedProg Series M ⥤ Prog Series where
  obj X := X.1
  map f := f.1.addScalar (recScalar rec (OneObject.toElem f.2))
  map_id X := by
    show Hom.addScalar (𝟙 X.1) (recScalar rec 1) = 𝟙 X.1
    rw [recScalar_one]
    exact addScalar_id' _
  map_comp f g := by
    show (f.1 ≫ g.1).addScalar (recScalar rec (OneObject.toElem g.2 * OneObject.toElem f.2)) =
      f.1.addScalar (recScalar rec (OneObject.toElem f.2)) ≫
        g.1.addScalar (recScalar rec (OneObject.toElem g.2))
    rw [addScalar_comp, comp_addScalar, Hom.addScalar_addScalar, recScalar_mul,
      scalar_comp_comm]

@[simp] theorem recording_obj (X : RecordedProg Series M) : (recording rec).obj X = X.1 := rfl

theorem recording_map {X Y : RecordedProg Series M} (f : X ⟶ Y) :
    (recording rec).map f = f.1.addScalar (recScalar rec (OneObject.toElem f.2)) := rfl

/-- The structure maps of `Prog^rt` carry the record `1`, so `E` sends them to those of `Prog`. -/
theorem recording_map_of_toElem_eq_one {X Y : RecordedProg Series M} (f : X ⟶ Y)
    (h : OneObject.toElem f.2 = 1) : (recording rec).map f = f.1 := by
  rw [recording_map, h, recScalar_one]
  exact addScalar_id' _

/-- **`E` is a strict monoidal functor** (Theorem C, being placed in Paper III Section 3.3): its
unit and tensorator are identities. -/
noncomputable def recordingCoreMonoidal : (recording (Series := Series) rec).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f X' := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, recording_obj, recording_map]
    exact whiskerRight_addScalar _ _ _
  μIso_hom_natural_right X' f := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, recording_obj, recording_map]
    exact whiskerLeft_addScalar _ _ _
  associativity X Y Z := by
    simp only [Iso.refl_hom, recording_obj, id_whiskerRight, whiskerLeft_id, Category.id_comp,
      Category.comp_id]
    exact (Category.id_comp _).trans (recording_map_of_toElem_eq_one rec (α_ X Y Z).hom rfl)
  left_unitality X := by
    simp only [Iso.refl_hom, recording_obj, id_whiskerRight, Category.id_comp]
    exact ((Category.id_comp _).trans (recording_map_of_toElem_eq_one rec (λ_ X).hom rfl)).symm
  right_unitality X := by
    simp only [Iso.refl_hom, recording_obj, whiskerLeft_id, Category.id_comp]
    exact ((Category.id_comp _).trans (recording_map_of_toElem_eq_one rec (ρ_ X).hom rfl)).symm

noncomputable instance instRecordingMonoidal : (recording (Series := Series) rec).Monoidal :=
  (recordingCoreMonoidal rec).toMonoidal

/-- **`E` is faithful on the record-free part** (Theorem C, being placed in Paper III Section 3.3),
for a model in which the records split off: if `f + rec(K) = f' + rec(K')` for record-free `f`
and `f'` forces `f = f'` and `K = K'`, then `E(f, K) = E(f', K')` does. In the series at `1` the
splitting holds because the clauses of `rec(K)` contain the record symbol and those of `f` do
not; for scalars it is `Weights.Recording.add_record_inj`. -/
theorem recording_map_injective {RecordFree : ∀ {R S : Prog Series}, (R ⟶ S) → Prop}
    (hsplit : ∀ {R S : Prog Series} (f f' : R ⟶ S) (K K' : M), RecordFree f → RecordFree f' →
      f.addScalar (recScalar rec K) = f'.addScalar (recScalar rec K') → f = f' ∧ K = K')
    {X Y : RecordedProg Series M} {f g : X ⟶ Y} (hf : RecordFree f.1) (hg : RecordFree g.1)
    (h : (recording rec).map f = (recording rec).map g) : f = g := by
  obtain ⟨h1, h2⟩ := hsplit _ _ _ _ hf hg h
  exact Prod.hom_ext h1 (OneObject.hom_ext h2)

end Prog

end Contraction.Logic
