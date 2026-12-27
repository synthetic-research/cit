import TranscendentalSyntaxMathlib.Algebra.KaroubiMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The Karoubi envelope of a rigid monoidal category

Paper III (Logic) at main 53df42cb, Lemma 7.3 (1) (LOG-089), its duals: `Kar(Prog)` is compact
closed, with "the dual `(R, φ)* := (R*, φ)`, where `φ`, a series on `R* ⊗ R`, is read as a
morphism `R* → R*`"; and Section 8.2: "the Karoubi envelope of a compact closed category is
compact closed". The paper's proof argues for every compact closed category `C`: "The transpose
`φ*` of an idempotent `φ` of `R` is idempotent and slides along the unit of the duality,
`(φ* ⊗ id_R) ∘ cup_R = (id_{R*} ⊗ φ) ∘ cup_R`. So `(φ* ⊗ φ) ∘ cup_R` and `cap_R ∘ (φ ⊗ φ*)` are
a unit and a counit for `(R*, φ*)`: each composite of a zigzag identity is the zigzag composite
of `C` with copies of `φ` along its path, hence a power of `φ`, which is `φ`, the identity of
`(R, φ)`." This module proves it for every monoidal category `C` and every object with a dual,
on either side, with Mathlib's adjoint mates as the transposes; it has no model.

* **Pairings** (`KaroubiMonoidal.exactPairing`): an exact pairing of `X` and `Y` in `C`, with
  unit `η : I → X ⊗ Y` and counit `ε : Y ⊗ X → I`, and idempotents `φ` of `X` and `ψ` of `Y` that
  slide along both, `η ≫ (φ ▷ Y) = η ≫ (X ◁ ψ)` and `(ψ ▷ X) ≫ ε = (Y ◁ φ) ≫ ε`, give an exact
  pairing of `(X, φ)` and `(Y, ψ)` in the envelope, with the unit `η ≫ (X ◁ ψ)` and the counit
  `(ψ ▷ X) ≫ ε`, which the idempotents of `(X, φ) ⊗ (Y, ψ)` and `(Y, ψ) ⊗ (X, φ)` fix
  (`KaroubiMonoidal.coevaluation_comp_tensor_p`, `KaroubiMonoidal.tensor_p_comp_evaluation`).
* **Duals** (`KaroubiMonoidal.hasLeftDual`, `KaroubiMonoidal.hasRightDual`): the left dual of
  `(R, φ)` is `(ᘁR, ᘁφ)` (`KaroubiMonoidal.leftDual_X`, `KaroubiMonoidal.leftDual_p`), with `ᘁφ`
  Mathlib's left adjoint mate of `φ`, which slides along the unit and the counit of `C` (Mathlib's
  `coevaluation_comp_leftAdjointMate` and `leftAdjointMate_comp_evaluation`); its unit and counit
  are those of `C` composed with `φ` (`KaroubiMonoidal.coevaluation_leftDual_f`,
  `KaroubiMonoidal.evaluation_leftDual_f`), which are the paper's `(φ* ⊗ φ) ∘ cup_R` and
  `cap_R ∘ (φ ⊗ φ*)` (`KaroubiMonoidal.coevaluation_leftDual_f_eq_tensorHom`,
  `KaroubiMonoidal.evaluation_leftDual_f_eq_tensorHom`). In the same way the right dual is
  `(Rᘁ, φᘁ)`, with the right adjoint mate. So the envelope of a rigid monoidal category is rigid
  (`KaroubiMonoidal.rigidCategory`), and compact closed when the category is also symmetric, by
  the symmetry of `Algebra/KaroubiMonoidal.lean`.
* **The full subcategory `C`**, each `R` read as `(R, id_R)`: its duals are those of `C`, with the
  identities as idempotents and the unit and counit of `C` (`KaroubiMonoidal.toKaroubi_leftDual`,
  `KaroubiMonoidal.coevaluation_toKaroubi_leftDual_f`,
  `KaroubiMonoidal.evaluation_toKaroubi_leftDual_f`, and the same for right duals).

Package declarations used: `Contraction.KaroubiMonoidal.monoidalCategory`
(`Algebra/KaroubiMonoidal.lean`).
-/

namespace Contraction

open CategoryTheory MonoidalCategory Idempotents

namespace KaroubiMonoidal

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ## Pairings -/

section Pairing

variable {P Q : Karoubi C} [ExactPairing P.X Q.X]

/-- The unit `η ≫ (X ◁ ψ)` of a pairing of `X` and `Y` in `C` is fixed by the idempotent `φ ⊗ ψ`
of `(X, φ) ⊗ (Y, ψ)`, when `φ` and `ψ` slide along `η`. -/
theorem coevaluation_comp_tensor_p (hη : η_ P.X Q.X ≫ P.p ▷ Q.X = η_ P.X Q.X ≫ P.X ◁ Q.p) :
    η_ P.X Q.X ≫ P.X ◁ Q.p ≫ (P.p ⊗ₘ Q.p) = η_ P.X Q.X ≫ P.X ◁ Q.p := by
  rw [tensorHom_def, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, Q.idem,
    reassoc_of% hη, ← MonoidalCategory.whiskerLeft_comp, Q.idem]

/-- The counit `(ψ ▷ X) ≫ ε` of a pairing of `X` and `Y` in `C` is fixed by the idempotent
`ψ ⊗ φ` of `(Y, ψ) ⊗ (X, φ)`, when `φ` and `ψ` slide along `ε`. -/
theorem tensor_p_comp_evaluation (hε : Q.p ▷ P.X ≫ ε_ P.X Q.X = Q.X ◁ P.p ≫ ε_ P.X Q.X) :
    (Q.p ⊗ₘ P.p) ≫ Q.p ▷ P.X ≫ ε_ P.X Q.X = Q.p ▷ P.X ≫ ε_ P.X Q.X := by
  rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, Q.idem, hε,
    ← MonoidalCategory.whiskerLeft_comp_assoc, P.idem]

variable (P Q)

/-- **An exact pairing of the envelope from one of `C`** (the proof of Lemma 7.3 (1)): for an
exact pairing of `X` and `Y` in `C`, and idempotents `φ` of `X` and `ψ` of `Y` that slide along
its unit `η` and its counit `ε`, `(X, φ)` and `(Y, ψ)` are paired by the unit `η ≫ (X ◁ ψ)` and
the counit `(ψ ▷ X) ≫ ε`. Each zigzag composite is that of `C` with copies of the idempotent
along its path, moved together by the interchange law. -/
@[instance_reducible]
def exactPairing (hη : η_ P.X Q.X ≫ P.p ▷ Q.X = η_ P.X Q.X ≫ P.X ◁ Q.p)
    (hε : Q.p ▷ P.X ≫ ε_ P.X Q.X = Q.X ◁ P.p ≫ ε_ P.X Q.X) : ExactPairing P Q where
  coevaluation' :=
    { f := η_ P.X Q.X ≫ P.X ◁ Q.p
      comm := by
        change 𝟙 (𝟙_ C) ≫ (η_ P.X Q.X ≫ P.X ◁ Q.p) ≫ (P.p ⊗ₘ Q.p) = _
        rw [Category.id_comp, Category.assoc, coevaluation_comp_tensor_p hη] }
  evaluation' :=
    { f := Q.p ▷ P.X ≫ ε_ P.X Q.X
      comm := by
        change (Q.p ⊗ₘ P.p) ≫ (Q.p ▷ P.X ≫ ε_ P.X Q.X) ≫ 𝟙 (𝟙_ C) = _
        rw [Category.comp_id, tensor_p_comp_evaluation hε] }
  coevaluation_evaluation' := by
    ext
    change (Q.p ⊗ₘ (η_ P.X Q.X ≫ P.X ◁ Q.p)) ≫ ((Q.p ⊗ₘ (P.p ⊗ₘ Q.p)) ≫
        (α_ Q.X P.X Q.X).inv) ≫ ((Q.p ▷ P.X ≫ ε_ P.X Q.X) ⊗ₘ Q.p) =
      ((Q.p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Q.X).hom) ≫ (Q.p ≫ (λ_ Q.X).inv)
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, Q.idem, Category.assoc, coevaluation_comp_tensor_p hη]
    simp only [tensorHom_def]
    calc _ = Q.p ▷ 𝟙_ C ⊗≫ Q.X ◁ η_ P.X Q.X ⊗≫
          (Q.X ◁ (P.X ◁ Q.p) ≫ Q.p ▷ (P.X ⊗ Q.X)) ⊗≫ ε_ P.X Q.X ▷ Q.X ⊗≫ 𝟙_ C ◁ Q.p := by
          monoidal
      _ = Q.p ▷ 𝟙_ C ⊗≫ (Q.X ◁ η_ P.X Q.X ≫ Q.p ▷ (P.X ⊗ Q.X)) ⊗≫
          ((Q.X ⊗ P.X) ◁ Q.p ≫ ε_ P.X Q.X ▷ Q.X) ⊗≫ 𝟙_ C ◁ Q.p := by
          rw [whisker_exchange]; monoidal
      _ = (Q.p ≫ Q.p) ▷ 𝟙_ C ⊗≫ (Q.X ◁ η_ P.X Q.X ⊗≫ ε_ P.X Q.X ▷ Q.X) ⊗≫
          𝟙_ C ◁ (Q.p ≫ Q.p) := by
          rw [whisker_exchange, whisker_exchange]; monoidal
      _ = Q.p ▷ 𝟙_ C ⊗≫ 𝟙_ C ◁ Q.p := by
          rw [Q.idem, ExactPairing.coevaluation_evaluation'']; monoidal
      _ = _ := by monoidal
  evaluation_coevaluation' := by
    ext
    change ((η_ P.X Q.X ≫ P.X ◁ Q.p) ⊗ₘ P.p) ≫ (((P.p ⊗ₘ Q.p) ⊗ₘ P.p) ≫
        (α_ P.X Q.X P.X).hom) ≫ (P.p ⊗ₘ (Q.p ▷ P.X ≫ ε_ P.X Q.X)) =
      ((𝟙 (𝟙_ C) ⊗ₘ P.p) ≫ (λ_ P.X).hom) ≫ (P.p ≫ (ρ_ P.X).inv)
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, P.idem, Category.assoc, coevaluation_comp_tensor_p hη]
    simp only [tensorHom_def']
    calc _ = 𝟙_ C ◁ P.p ⊗≫ ((η_ P.X Q.X ≫ P.X ◁ Q.p) ≫ P.X ◁ Q.p) ▷ P.X ⊗≫
          P.X ◁ ε_ P.X Q.X ⊗≫ P.p ▷ 𝟙_ C := by
          monoidal
      _ = 𝟙_ C ◁ P.p ⊗≫ (η_ P.X Q.X ≫ P.p ▷ Q.X) ▷ P.X ⊗≫ P.X ◁ ε_ P.X Q.X ⊗≫
          P.p ▷ 𝟙_ C := by
          rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Q.idem, ← hη]
      _ = 𝟙_ C ◁ P.p ⊗≫ η_ P.X Q.X ▷ P.X ⊗≫ (P.p ▷ (Q.X ⊗ P.X) ≫ P.X ◁ ε_ P.X Q.X) ⊗≫
          P.p ▷ 𝟙_ C := by
          monoidal
      _ = 𝟙_ C ◁ P.p ⊗≫ (η_ P.X Q.X ▷ P.X ⊗≫ P.X ◁ ε_ P.X Q.X) ⊗≫ (P.p ≫ P.p) ▷ 𝟙_ C := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙_ C ◁ P.p ⊗≫ P.p ▷ 𝟙_ C := by
          rw [P.idem, ExactPairing.evaluation_coevaluation'']; monoidal
      _ = _ := by monoidal

end Pairing

/-! ## Duals -/

section Duals

/-- The right dual `(Rᘁ, φᘁ)` of `(R, φ)`: `φᘁ`, the right adjoint mate of `φ`, is an idempotent
of `Rᘁ`, as mates compose in the opposite order. -/
abbrev rightDualObj (P : Karoubi C) [HasRightDual P.X] : Karoubi C where
  X := P.Xᘁ
  p := rightAdjointMate P.p
  idem := by rw [← comp_rightAdjointMate, P.idem]

/-- **`(Rᘁ, φᘁ)` is a right dual of `(R, φ)`**: the right adjoint mate of `φ` slides along the
unit and the counit of `R` and `Rᘁ` (Mathlib's `coevaluation_comp_rightAdjointMate` and
`rightAdjointMate_comp_evaluation`). -/
instance hasRightDual (P : Karoubi C) [HasRightDual P.X] : HasRightDual P where
  rightDual := rightDualObj P
  exact := exactPairing P (rightDualObj P) (coevaluation_comp_rightAdjointMate P.p).symm
    (rightAdjointMate_comp_evaluation P.p)

/-- The left dual `(ᘁR, ᘁφ)` of `(R, φ)`: `ᘁφ`, the left adjoint mate of `φ`, is an idempotent
of `ᘁR`, as mates compose in the opposite order. It is Paper III's dual `(R*, φ*)`, `φ*` the
transpose. For `Prog`, `φ*` is `φ` read as a morphism `R* → R*`
(`InterfaceProg.transpose_eq_leftAdjointMate`, `InterfaceProg.toSym_transpose`); for `Cfg` this
is by hand. -/
abbrev leftDualObj (P : Karoubi C) [HasLeftDual P.X] : Karoubi C where
  X := ᘁP.X
  p := leftAdjointMate P.p
  idem := by rw [← comp_leftAdjointMate, P.idem]

/-- **`(ᘁR, ᘁφ)` is a left dual of `(R, φ)`** (Lemma 7.3 (1), Paper III's dual `(R*, φ*)`, `φ*`
the transpose; for `Prog`, `φ*` is `φ` read as a morphism `R* → R*`, and for `Cfg` this is by
hand): the left adjoint mate of `φ` slides along the unit and the counit of `ᘁR` and `R`
(Mathlib's `coevaluation_comp_leftAdjointMate` and `leftAdjointMate_comp_evaluation`), as the
paper's transpose `φ*` slides along `cup_R`. -/
instance hasLeftDual (P : Karoubi C) [HasLeftDual P.X] : HasLeftDual P where
  leftDual := leftDualObj P
  exact := exactPairing (leftDualObj P) P (coevaluation_comp_leftAdjointMate P.p)
    (leftAdjointMate_comp_evaluation P.p).symm

/-- The right dual of `(R, φ)` lies on `Rᘁ`. -/
@[simp]
theorem rightDual_X (P : Karoubi C) [HasRightDual P.X] : (Pᘁ).X = P.Xᘁ :=
  rfl

/-- The idempotent of the right dual of `(R, φ)` is the right adjoint mate of `φ`. -/
@[simp]
theorem rightDual_p (P : Karoubi C) [HasRightDual P.X] : (Pᘁ).p = rightAdjointMate P.p :=
  rfl

/-- The unit of the right dual of `(R, φ)` is that of `R` composed with the mate of `φ`. -/
@[simp]
theorem coevaluation_rightDual_f (P : Karoubi C) [HasRightDual P.X] :
    (η_ P Pᘁ).f = η_ P.X P.Xᘁ ≫ P.X ◁ rightAdjointMate P.p :=
  rfl

/-- The counit of the right dual of `(R, φ)` is that of `R` after the mate of `φ`. -/
@[simp]
theorem evaluation_rightDual_f (P : Karoubi C) [HasRightDual P.X] :
    (ε_ P Pᘁ).f = rightAdjointMate P.p ▷ P.X ≫ ε_ P.X P.Xᘁ :=
  rfl

/-- The left dual of `(R, φ)` lies on `ᘁR`. -/
@[simp]
theorem leftDual_X (P : Karoubi C) [HasLeftDual P.X] : (ᘁP).X = (ᘁP.X) :=
  rfl

/-- The idempotent of the left dual of `(R, φ)` is the left adjoint mate of `φ`. -/
@[simp]
theorem leftDual_p (P : Karoubi C) [HasLeftDual P.X] : (ᘁP).p = leftAdjointMate P.p :=
  rfl

/-- The unit of the left dual of `(R, φ)` is that of `R`, `cup_R : I → ᘁR ⊗ R`, composed with
`φ`. -/
@[simp]
theorem coevaluation_leftDual_f (P : Karoubi C) [HasLeftDual P.X] :
    (η_ (ᘁP) P).f = η_ (ᘁP.X) P.X ≫ (ᘁP.X) ◁ P.p :=
  rfl

/-- The counit of the left dual of `(R, φ)` is that of `R`, `cap_R : R ⊗ ᘁR → I`, after `φ`. -/
@[simp]
theorem evaluation_leftDual_f (P : Karoubi C) [HasLeftDual P.X] :
    (ε_ (ᘁP) P).f = P.p ▷ (ᘁP.X) ≫ ε_ (ᘁP.X) P.X :=
  rfl

/-- **The unit of the left dual of `(R, φ)` is `(φ* ⊗ φ) ∘ cup_R`**, as in the proof of
Lemma 7.3 (1), with `φ*` the left adjoint mate of `φ`. -/
theorem coevaluation_leftDual_f_eq_tensorHom (P : Karoubi C) [HasLeftDual P.X] :
    (η_ (ᘁP) P).f = η_ (ᘁP.X) P.X ≫ (leftAdjointMate P.p ⊗ₘ P.p) := by
  rw [coevaluation_leftDual_f, tensorHom_def,
    reassoc_of% (coevaluation_comp_leftAdjointMate P.p), ← MonoidalCategory.whiskerLeft_comp,
    P.idem]

/-- **The counit of the left dual of `(R, φ)` is `cap_R ∘ (φ ⊗ φ*)`**, as in the proof of
Lemma 7.3 (1), with `φ*` the left adjoint mate of `φ`. -/
theorem evaluation_leftDual_f_eq_tensorHom (P : Karoubi C) [HasLeftDual P.X] :
    (ε_ (ᘁP) P).f = (P.p ⊗ₘ leftAdjointMate P.p) ≫ ε_ (ᘁP.X) P.X := by
  rw [evaluation_leftDual_f, tensorHom_def, Category.assoc, leftAdjointMate_comp_evaluation,
    ← comp_whiskerRight_assoc, P.idem]

/-- **The envelope of a right rigid monoidal category is right rigid.** -/
instance rightRigidCategory [RightRigidCategory C] : RightRigidCategory (Karoubi C) := {}

/-- **The envelope of a left rigid monoidal category is left rigid.** -/
instance leftRigidCategory [LeftRigidCategory C] : LeftRigidCategory (Karoubi C) := {}

/-- **The envelope of a rigid monoidal category is rigid** (Lemma 7.3 (1) and Section 8.2 of
Paper III: `Kar(Prog)` and `Kar(Cfg)` are compact closed, with the symmetry of
`Algebra/KaroubiMonoidal.lean`). -/
instance rigidCategory [RigidCategory C] : RigidCategory (Karoubi C) := {}

/-! ## The full subcategory -/

/-- On the full subcategory `C`, the right dual of `(R, id_R)` is `(Rᘁ, id_{Rᘁ})`. -/
theorem toKaroubi_rightDual [RightRigidCategory C] (X : C) :
    ((toKaroubi C).obj X)ᘁ = (toKaroubi C).obj Xᘁ :=
  Karoubi.ext rfl (by
    change rightAdjointMate (𝟙 X) ≫ 𝟙 Xᘁ = 𝟙 Xᘁ ≫ 𝟙 Xᘁ
    simp)

/-- On the full subcategory `C`, the left dual of `(R, id_R)` is `(ᘁR, id_{ᘁR})`. -/
theorem toKaroubi_leftDual [LeftRigidCategory C] (X : C) :
    (ᘁ((toKaroubi C).obj X)) = (toKaroubi C).obj (ᘁX) :=
  Karoubi.ext rfl (by
    change leftAdjointMate (𝟙 X) ≫ 𝟙 (ᘁX) = 𝟙 (ᘁX) ≫ 𝟙 (ᘁX)
    simp)

/-- On the full subcategory `C`, the unit of the right dual of `(R, id_R)` is that of `C`. -/
theorem coevaluation_toKaroubi_rightDual_f [RightRigidCategory C] (X : C) :
    (η_ ((toKaroubi C).obj X) ((toKaroubi C).obj X)ᘁ).f = η_ X Xᘁ := by
  change η_ X Xᘁ ≫ X ◁ rightAdjointMate (𝟙 X) = _
  rw [rightAdjointMate_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- On the full subcategory `C`, the counit of the right dual of `(R, id_R)` is that of `C`. -/
theorem evaluation_toKaroubi_rightDual_f [RightRigidCategory C] (X : C) :
    (ε_ ((toKaroubi C).obj X) ((toKaroubi C).obj X)ᘁ).f = ε_ X Xᘁ := by
  change rightAdjointMate (𝟙 X) ▷ X ≫ ε_ X Xᘁ = _
  rw [rightAdjointMate_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- On the full subcategory `C`, the unit of the left dual of `(R, id_R)` is that of `C`. -/
theorem coevaluation_toKaroubi_leftDual_f [LeftRigidCategory C] (X : C) :
    (η_ (ᘁ((toKaroubi C).obj X)) ((toKaroubi C).obj X)).f = η_ (ᘁX) X := by
  change η_ (ᘁX) X ≫ (ᘁX) ◁ 𝟙 X = _
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- On the full subcategory `C`, the counit of the left dual of `(R, id_R)` is that of `C`. -/
theorem evaluation_toKaroubi_leftDual_f [LeftRigidCategory C] (X : C) :
    (ε_ (ᘁ((toKaroubi C).obj X)) ((toKaroubi C).obj X)).f = ε_ (ᘁX) X := by
  change 𝟙 X ▷ (ᘁX) ≫ ε_ (ᘁX) X = _
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]

end Duals

end KaroubiMonoidal

end Contraction
