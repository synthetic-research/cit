import TranscendentalSyntaxMathlib.Algebra.KaroubiMonoidal
import Mathlib.CategoryTheory.Monoidal.Bimon_

/-!
# Bimonoids in the Karoubi envelope

Paper III (Logic) at main c21fa109, Lemma 7.3 (LOG-089): on the full subcategory `C`, the monoidal
structure of the envelope Kar(C) is that of `C`. So a monoid, a comonoid or a bimonoid `M` of `C` is
one of Kar(C) at `(M, id_M)`, with the same structure maps: for instance the bimonoid of an
interface (`Cfg/Bimonoids.lean`) in Kar(Cfg), where Theorem 8.7(1) (LOG-132) takes its cofree
comonoids.

* **Monoids and comonoids** (`KaroubiMonoidal.toKaroubi_monObj`,
  `KaroubiMonoidal.toKaroubi_comonObj`), with their structure maps those of `M`
  (`KaroubiMonoidal.toKaroubi_one_f`, `KaroubiMonoidal.toKaroubi_mul_f`,
  `KaroubiMonoidal.toKaroubi_counit_f`, `KaroubiMonoidal.toKaroubi_comul_f`). Mathlib's
  `Functor.monObjObj` and `Functor.obj.instComonObj` transport monoids and comonoids along monoidal
  functors such as the inclusion (`KaroubiMonoidal.toKaroubiCoreMonoidal`), with the structure maps
  composed with those of the functor; the instances here are direct, so that their components are
  the structure maps of `M` by definition.
* **In a braided category** (`KaroubiMonoidal.toKaroubi_isCommMonObj`,
  `KaroubiMonoidal.toKaroubi_isCommComonObj`, `KaroubiMonoidal.toKaroubi_bimonObj`): commutative
  monoids, cocommutative comonoids and bimonoids, through the middle swap of the envelope
  (`KaroubiMonoidal.tensorμ_toKaroubi_f`). Mathlib transports commutative monoids along lax braided
  functors (`Functor.isCommMonObj_obj`), but neither cocommutative comonoids nor bimonoids.

Package declarations used: `KaroubiMonoidal.homMk` (from `Algebra/KaroubiMonoidal.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open CategoryTheory MonoidalCategory Idempotents

namespace KaroubiMonoidal

universe v u

variable {C : Type u} [Category.{v} C]

section Monoidal

variable [MonoidalCategory C]

/-- **A monoid of `C` is a monoid of the envelope**: `(M, id_M)` with the unit and the
multiplication of `M`. -/
instance toKaroubi_monObj (M : C) [MonObj M] : MonObj ((toKaroubi C).obj M) where
  one := homMk _ _ (MonObj.one (X := M)) (by simp)
  mul := homMk _ _ (MonObj.mul (X := M)) (by simp)
  one_mul := by ext; simp
  mul_one := by ext; simp
  mul_assoc := by ext; simp

/-- **A comonoid of `C` is a comonoid of the envelope**: `(M, id_M)` with the counit and the
comultiplication of `M`. -/
instance toKaroubi_comonObj (M : C) [ComonObj M] : ComonObj ((toKaroubi C).obj M) where
  counit := homMk _ _ (ComonObj.counit (X := M)) (by simp)
  comul := homMk _ _ (ComonObj.comul (X := M)) (by simp)
  counit_comul := by ext; simp
  comul_counit := by ext; simp
  comul_assoc := by ext; simp

/-- The unit of `(M, id_M)` is that of `M`. -/
@[simp]
theorem toKaroubi_one_f (M : C) [MonObj M] :
    (MonObj.one (X := (toKaroubi C).obj M)).f = MonObj.one (X := M) :=
  Category.id_comp _

/-- The multiplication of `(M, id_M)` is that of `M`. -/
@[simp]
theorem toKaroubi_mul_f (M : C) [MonObj M] :
    (MonObj.mul (X := (toKaroubi C).obj M)).f = MonObj.mul (X := M) := by
  rw [show (MonObj.mul (X := (toKaroubi C).obj M)).f = (𝟙 M ⊗ₘ 𝟙 M) ≫ MonObj.mul from rfl,
    id_tensorHom_id, Category.id_comp]

/-- The counit of `(M, id_M)` is that of `M`. -/
@[simp]
theorem toKaroubi_counit_f (M : C) [ComonObj M] :
    (ComonObj.counit (X := (toKaroubi C).obj M)).f = ComonObj.counit (X := M) :=
  Category.id_comp _

/-- The comultiplication of `(M, id_M)` is that of `M`. -/
@[simp]
theorem toKaroubi_comul_f (M : C) [ComonObj M] :
    (ComonObj.comul (X := (toKaroubi C).obj M)).f = ComonObj.comul (X := M) :=
  Category.id_comp _

end Monoidal

section Braided

variable [MonoidalCategory C] [BraidedCategory C]

/-- The middle swap of the envelope, on objects of `C`, is that of `C`. -/
theorem tensorμ_toKaroubi_f (W X Y Z : C) :
    (tensorμ ((toKaroubi C).obj W) ((toKaroubi C).obj X) ((toKaroubi C).obj Y)
      ((toKaroubi C).obj Z)).f = tensorμ W X Y Z := by
  simp [tensorμ]

/-- A commutative monoid of `C` is a commutative monoid of the envelope. -/
instance toKaroubi_isCommMonObj (M : C) [MonObj M] [IsCommMonObj M] :
    IsCommMonObj ((toKaroubi C).obj M) where
  mul_comm := by ext; simp

/-- A cocommutative comonoid of `C` is a cocommutative comonoid of the envelope. -/
instance toKaroubi_isCommComonObj (M : C) [ComonObj M] [IsCommComonObj M] :
    IsCommComonObj ((toKaroubi C).obj M) where
  comul_comm := by ext; simp

/-- **A bimonoid of `C` is a bimonoid of the envelope.** -/
instance toKaroubi_bimonObj (M : C) [BimonObj M] : BimonObj ((toKaroubi C).obj M) where
  mul_comul := by ext; simp [tensorμ_toKaroubi_f]
  one_comul := by ext; simp [MonObj.tensorObj.one_def]
  mul_counit := by ext; simp
  one_counit := by ext; simp

end Braided

end KaroubiMonoidal

end Contraction
