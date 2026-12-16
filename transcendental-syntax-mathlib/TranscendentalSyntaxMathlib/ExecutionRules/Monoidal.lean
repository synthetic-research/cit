import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.Fintype.BigOperators
import TranscendentalSyntaxMathlib.ExecutionRules.Category

/-!
# Prog is symmetric monoidal

Paper III (Logic) at 964c2c6a, the step *Tensor* of the proof of Theorem 2.8 (LOG-008), over
any family of series with the rules of `ExecutionRules` (`TranscendentalSyntaxMathlib/ExecutionRules/Rules.lean`),
for the category `Prog` of `TranscendentalSyntaxMathlib/ExecutionRules/Category.lean`.

**Tensor.** The tensor product `R ⊗ S` of interfaces is the disjoint union of their ports
(`Prog.tensorObj`), the unit `I` has no ports (`Prog.unit`), and `f ⊗ g` is `f + g`, with `f` and
`g` placed in the two copies (`Prog.tensorHom`). Independent parts (X3) gives the interchange law
`(f₁ ⊗ f₂) ≫ (g₁ ⊗ g₂) = (f₁ ≫ g₁) ⊗ (f₂ ≫ g₂)` (`Prog.tensorHom_comp_tensorHom`), as in the
paper.

**Wires.** The wires of two relabellings compose to the wires of the composite relabelling
(`Prog.wires_comp_wires`), so the wires of a relabelling are an isomorphism (`Prog.wiresIso`).
The associativity, unit and symmetry isomorphisms are the wires of the relabellings
`Equiv.sumAssoc`, `Equiv.emptySum`, `Equiv.sumEmpty` and `Equiv.sumComm` (`Prog.Relabelling`).
They are natural because composing with wires relabels (`Prog.comp_wires`, `Prog.wires_comp`),
and they satisfy the coherence conditions (the pentagon, the triangle, the hexagons and the
symmetry) because the bijections do.

The instances are Mathlib's `MonoidalCategory` and `SymmetricCategory`.
-/

namespace Contraction.Logic

open TranscendentalSyntax (Sign)
open Function (Embedding)
open CategoryTheory ExecutionRules
open scoped MonoidalCategory

universe u v

namespace Prog

variable {Series : Type u → Type v}

/-- The tensor product `R ⊗ S` of interfaces: the disjoint union of their ports. -/
abbrev tensorObj (R S : Prog Series) : Prog Series := ⟨R.ports ⊕ S.ports, Sum.elim R.sign S.sign⟩

/-- The unit `I`: no ports. -/
abbrev unit : Prog Series := ⟨PEmpty, PEmpty.elim⟩

instance : IsEmpty (unit : Prog Series).ports := inferInstanceAs (IsEmpty PEmpty)

namespace Relabelling

variable {R S R' S' : Prog Series}

/-- The tensor product of relabellings. -/
@[simps toEquiv]
def sumCongr (e : Relabelling R S) (e' : Relabelling R' S') :
    Relabelling (tensorObj R R') (tensorObj S S') :=
  ⟨Equiv.sumCongr e.toEquiv e'.toEquiv, by
    rintro (a | b)
    · exact e.sign_apply a
    · exact e'.sign_apply b⟩

/-- The associativity relabelling. -/
@[simps toEquiv]
def assoc (R S Q : Prog Series) :
    Relabelling (tensorObj (tensorObj R S) Q) (tensorObj R (tensorObj S Q)) :=
  ⟨Equiv.sumAssoc _ _ _, by rintro ((a | b) | c) <;> rfl⟩

/-- The left unit relabelling. -/
@[simps toEquiv]
def leftUnit (R : Prog Series) : Relabelling (tensorObj unit R) R :=
  ⟨Equiv.emptySum _ _, by
    rintro (x | a)
    · exact isEmptyElim x
    · rfl⟩

/-- The right unit relabelling. -/
@[simps toEquiv]
def rightUnit (R : Prog Series) : Relabelling (tensorObj R unit) R :=
  ⟨Equiv.sumEmpty _ _, by
    rintro (a | x)
    · rfl
    · exact isEmptyElim x⟩

/-- The symmetry relabelling. -/
@[simps toEquiv]
def swap (R S : Prog Series) : Relabelling (tensorObj R S) (tensorObj S R) :=
  ⟨Equiv.sumComm _ _, by rintro (a | b) <;> rfl⟩

end Relabelling

variable [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {R S Q P R' S' : Prog Series}

/-- The tensor product `f ⊗ g := f + g` of morphisms (Theorem 2.8, LOG-008). -/
def tensorHom (f : R ⟶ S) (g : R' ⟶ S') : tensorObj R R' ⟶ tensorObj S S' where
  series := relabel (Embedding.sumMap Embedding.inl Embedding.inl) f.series +
    relabel (Embedding.sumMap Embedding.inr Embedding.inr) g.series
  liesOn := (f.liesOn.relabel (by rintro (a | b) <;> rfl)).add
    (g.liesOn.relabel (by rintro (a | b) <;> rfl))

theorem tensorHom_series (f : R ⟶ S) (g : R' ⟶ S') :
    (tensorHom f g).series = relabel (Embedding.sumMap Embedding.inl Embedding.inl) f.series +
      relabel (Embedding.sumMap Embedding.inr Embedding.inr) g.series := rfl

/-! ### The wire calculus -/

/-- **Wires compose to wires**: the wires of two relabellings compose to those of the composite
relabelling. -/
theorem wires_comp_wires (e : Relabelling R S) (e' : Relabelling S Q) :
    ((wires e : R ⟶ S) ≫ (wires e' : S ⟶ Q) : R ⟶ Q) = (wires (e.trans e') : R ⟶ Q) := by
  ext1
  rw [comp_wires_series]
  simp only [wires, wireSeries, map_sum, relabel_signedWire]
  rfl

theorem wires_congr {e e' : Relabelling R S} (h : ∀ a, e.toEquiv a = e'.toEquiv a) :
    wires e = wires e' := by
  rw [Relabelling.ext (Equiv.ext h)]

/-- The tensor product of the wires of two relabellings is the wires of their tensor
product. -/
theorem tensorHom_wires (e : Relabelling R S) (e' : Relabelling R' S') :
    tensorHom (wires e : R ⟶ S) (wires e' : R' ⟶ S') =
      (wires (e.sumCongr e') : tensorObj R R' ⟶ tensorObj S S') := by
  ext1
  simp only [tensorHom_series, wires, wireSeries, map_sum, relabel_signedWire,
    Fintype.sum_sum_type, Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr,
    Relabelling.sumCongr_toEquiv, Equiv.sumCongr_apply, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- **The isomorphism of a relabelling**: its wires, with the wires of the inverse relabelling as
inverse. Paper III's associativity, unit and symmetry isomorphisms are of this kind (the step
*Tensor* of the proof of Theorem 2.8, LOG-008). -/
noncomputable def wiresIso (e : Relabelling R S) : R ≅ S where
  hom := wires e
  inv := wires e.symm
  hom_inv_id := by
    rw [wires_comp_wires, id_eq_wires]
    exact wires_congr fun a => by simp
  inv_hom_id := by
    rw [wires_comp_wires, id_eq_wires]
    exact wires_congr fun a => by simp

@[simp] theorem wiresIso_hom (e : Relabelling R S) : (wiresIso e).hom = (wires e : R ⟶ S) := rfl

@[simp] theorem wiresIso_inv (e : Relabelling R S) : (wiresIso e).inv = (wires e.symm : S ⟶ R) :=
  rfl

theorem id_unit_series : Hom.series (𝟙 (unit : Prog Series)) = 0 := by
  rw [id_eq_wires]
  simp [wires, wireSeries]

/-! ### The interchange law -/

/-- **The interchange law** of the step *Tensor* of the proof of Theorem 2.8 (LOG-008):
`(g ⊗ g') ∘ (f ⊗ f') = (f + g + f' + g')_{S ∪ S'} = (g ∘ f) ⊗ (g' ∘ f')`, by independent parts
(X3). -/
theorem tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Prog Series} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  ext1
  let iX : (tensorObj X₁ X₂).ports ↪
      ((X₁.ports ⊕ X₂.ports) ⊕ (Z₁.ports ⊕ Z₂.ports)) ⊕ (Y₁.ports ⊕ Y₂.ports) :=
    Embedding.inl.trans Embedding.inl
  let iY : (tensorObj Y₁ Y₂).ports ↪
      ((X₁.ports ⊕ X₂.ports) ⊕ (Z₁.ports ⊕ Z₂.ports)) ⊕ (Y₁.ports ⊕ Y₂.ports) :=
    Embedding.inr
  let iZ : (tensorObj Z₁ Z₂).ports ↪
      ((X₁.ports ⊕ X₂.ports) ⊕ (Z₁.ports ⊕ Z₂.ports)) ⊕ (Y₁.ports ⊕ Y₂.ports) :=
    Embedding.inr.trans Embedding.inl
  have hXY : ∀ a b, iX a ≠ iY b := fun _ _ h => by cases h
  have hXZ : ∀ a b, iX a ≠ iZ b := fun _ _ h => by cases h
  have hYZ : ∀ a b, iY a ≠ iZ b := fun _ _ h => by cases h
  let x₁ := Embedding.inl.trans iX
  let x₂ := Embedding.inr.trans iX
  let y₁ := Embedding.inl.trans iY
  let y₂ := Embedding.inr.trans iY
  let z₁ := Embedding.inl.trans iZ
  let z₂ := Embedding.inr.trans iZ
  have h₁₁ : ∀ a b, x₁ a ≠ y₁ b := fun _ _ h => by cases h
  have h₁₂ : ∀ a b, x₁ a ≠ z₁ b := fun _ _ h => by cases h
  have h₁₃ : ∀ a b, y₁ a ≠ z₁ b := fun _ _ h => by cases h
  have h₂₁ : ∀ a b, x₂ a ≠ y₂ b := fun _ _ h => by cases h
  have h₂₂ : ∀ a b, x₂ a ≠ z₂ b := fun _ _ h => by cases h
  have h₂₃ : ∀ a b, y₂ a ≠ z₂ b := fun _ _ h => by cases h
  set F₁ := relabel (sumElimEmbedding x₁ y₁ h₁₁) f₁.series
  set F₂ := relabel (sumElimEmbedding x₂ y₂ h₂₁) f₂.series
  set G₁ := relabel (sumElimEmbedding y₁ z₁ h₁₃) g₁.series
  set G₂ := relabel (sumElimEmbedding y₂ z₂ h₂₃) g₂.series
  have hL : relabel (sumElimEmbedding iX iZ hXZ) (tensorHom f₁ f₂ ≫ tensorHom g₁ g₂).series =
      execute (Set.range iY) ((F₁ + F₂) + (G₁ + G₂)) := by
    rw [comp_def, relabel_comp iX iY iZ hXY hXZ hYZ, tensorHom_series, tensorHom_series,
      map_add, map_add, relabel_relabel, relabel_relabel, relabel_relabel, relabel_relabel]
    congr 2 <;> congr 1 <;> exact relabel_congr (by rintro (a | b) <;> rfl) _
  have hR : relabel (sumElimEmbedding iX iZ hXZ) (tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂)).series =
      execute (Set.range y₁) (F₁ + G₁) + execute (Set.range y₂) (F₂ + G₂) := by
    rw [tensorHom_series, map_add, relabel_relabel, relabel_relabel, comp_def, comp_def,
      ← relabel_comp x₁ y₁ z₁ h₁₁ h₁₂ h₁₃, ← relabel_comp x₂ y₂ z₂ h₂₁ h₂₂ h₂₃]
    congr 1 <;> exact relabel_congr (by rintro (a | b) <;> rfl) _
  have hrange : Set.range iY = Set.range y₁ ∪ Set.range y₂ := by
    ext x
    constructor
    · rintro ⟨b | b, rfl⟩
      · exact .inl ⟨b, rfl⟩
      · exact .inr ⟨b, rfl⟩
    · rintro (⟨b, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨.inl b, rfl⟩
      · exact ⟨.inr b, rfl⟩
  have hA : NoLiteralOn (F₁ + G₁) (Set.range y₂) := by
    refine NoLiteralOn.add (noLiteralOn_relabel ?_) (noLiteralOn_relabel ?_) <;>
      rintro (a | a) s - ⟨b, hb⟩ <;> cases hb
  have hB : NoLiteralOn (F₂ + G₂) (Set.range y₁) := by
    refine NoLiteralOn.add (noLiteralOn_relabel ?_) (noLiteralOn_relabel ?_) <;>
      rintro (a | a) s - ⟨b, hb⟩ <;> cases hb
  apply relabel_injective (sumElimEmbedding iX iZ hXZ)
  rw [hL, hR, hrange, add_add_add_comm, execute_add_execute_of_noLiteralOn _ _ _ _ hA hB]


/-! ### Naturality of the wire isomorphisms -/

theorem tensorHom_id_id (R S : Prog Series) : tensorHom (𝟙 R) (𝟙 S) = 𝟙 (tensorObj R S) := by
  rw [id_eq_wires, id_eq_wires, tensorHom_wires, id_eq_wires]
  exact wires_congr (by rintro (a | b) <;> rfl)

theorem tensorHom_wires_id (e : Relabelling R S) (Q : Prog Series) :
    tensorHom (wires e : R ⟶ S) (𝟙 Q) =
      (wires (e.sumCongr (Relabelling.refl Q)) : tensorObj R Q ⟶ tensorObj S Q) := by
  rw [id_eq_wires, tensorHom_wires]

theorem tensorHom_id_wires (Q : Prog Series) (e : Relabelling R S) :
    tensorHom (𝟙 Q) (wires e : R ⟶ S) =
      (wires ((Relabelling.refl Q).sumCongr e) : tensorObj Q R ⟶ tensorObj Q S) := by
  rw [id_eq_wires, tensorHom_wires]

/-- The associativity isomorphism is natural. -/
theorem tensorHom_tensorHom_comp_assoc {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Prog Series} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    tensorHom (tensorHom f₁ f₂) f₃ ≫ (wiresIso (Relabelling.assoc Y₁ Y₂ Y₃)).hom =
      (wiresIso (Relabelling.assoc X₁ X₂ X₃)).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  ext1
  rw [wiresIso_hom, wiresIso_hom, comp_wires_series, wires_comp_series]
  simp only [tensorHom_series, map_add, relabel_relabel]
  rw [add_assoc]
  congr 1
  · exact relabel_congr (by rintro (a | b) <;> rfl) _
  · congr 1 <;> exact relabel_congr (by rintro (a | b) <;> rfl) _

/-- The left unit isomorphism is natural. -/
theorem tensorHom_comp_leftUnit {X Y : Prog Series} (f : X ⟶ Y) :
    tensorHom (𝟙 unit) f ≫ (wiresIso (Relabelling.leftUnit Y)).hom =
      (wiresIso (Relabelling.leftUnit X)).hom ≫ f := by
  ext1
  rw [wiresIso_hom, wiresIso_hom, comp_wires_series, wires_comp_series, tensorHom_series,
    id_unit_series, map_zero, zero_add, relabel_relabel]
  exact relabel_congr (by rintro (a | b) <;> rfl) _

/-- The right unit isomorphism is natural. -/
theorem tensorHom_comp_rightUnit {X Y : Prog Series} (f : X ⟶ Y) :
    tensorHom f (𝟙 unit) ≫ (wiresIso (Relabelling.rightUnit Y)).hom =
      (wiresIso (Relabelling.rightUnit X)).hom ≫ f := by
  ext1
  rw [wiresIso_hom, wiresIso_hom, comp_wires_series, wires_comp_series, tensorHom_series,
    id_unit_series, map_zero, add_zero, relabel_relabel]
  exact relabel_congr (by rintro (a | b) <;> rfl) _

/-! ### Coherence -/

theorem pentagon_wires (W X Y Z : Prog Series) :
    tensorHom (wiresIso (Relabelling.assoc W X Y)).hom (𝟙 Z) ≫
        (wiresIso (Relabelling.assoc W (tensorObj X Y) Z)).hom ≫
          tensorHom (𝟙 W) (wiresIso (Relabelling.assoc X Y Z)).hom =
      (wiresIso (Relabelling.assoc (tensorObj W X) Y Z)).hom ≫
        (wiresIso (Relabelling.assoc W X (tensorObj Y Z))).hom := by
  simp only [wiresIso_hom, tensorHom_wires_id, tensorHom_id_wires, wires_comp_wires]
  exact wires_congr (by rintro (((a | b) | c) | d) <;> rfl)

theorem triangle_wires (X Y : Prog Series) :
    (wiresIso (Relabelling.assoc X unit Y)).hom ≫
        tensorHom (𝟙 X) (wiresIso (Relabelling.leftUnit Y)).hom =
      tensorHom (wiresIso (Relabelling.rightUnit X)).hom (𝟙 Y) := by
  simp only [wiresIso_hom, tensorHom_wires_id, tensorHom_id_wires, wires_comp_wires]
  refine wires_congr ?_
  rintro ((a | x) | b)
  · rfl
  · exact isEmptyElim x
  · rfl

/-- The monoidal data of `Prog`: the tensor product `⊗`, the unit `I`, and the associativity
and unit isomorphisms as wires (the step *Tensor* of the proof of Theorem 2.8, LOG-008). -/
noncomputable instance : MonoidalCategoryStruct (Prog Series) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unit
  associator X Y Z := wiresIso (Relabelling.assoc X Y Z)
  leftUnitor X := wiresIso (Relabelling.leftUnit X)
  rightUnitor X := wiresIso (Relabelling.rightUnit X)

/-- **Theorem 2.8 (LOG-008), step *Tensor*.** `Prog` is a monoidal category. -/
noncomputable instance : MonoidalCategory (Prog Series) :=
  .ofTensorHom (id_tensorHom_id := tensorHom_id_id) (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl) (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom)
    (associator_naturality := tensorHom_tensorHom_comp_assoc)
    (leftUnitor_naturality := tensorHom_comp_leftUnit)
    (rightUnitor_naturality := tensorHom_comp_rightUnit)
    (pentagon := pentagon_wires) (triangle := triangle_wires)

theorem tensorObj_def (R S : Prog Series) : R ⊗ S = tensorObj R S := rfl

theorem tensorUnit_def : 𝟙_ (Prog Series) = unit := rfl

theorem tensorHom_def' {R S R' S' : Prog Series} (f : R ⟶ S) (g : R' ⟶ S') :
    f ⊗ₘ g = tensorHom f g := rfl

theorem whiskerLeft_def (X : Prog Series) {Y Z : Prog Series} (f : Y ⟶ Z) :
    X ◁ f = tensorHom (𝟙 X) f := rfl

theorem whiskerRight_def {X Y : Prog Series} (f : X ⟶ Y) (Z : Prog Series) :
    f ▷ Z = tensorHom f (𝟙 Z) := rfl

theorem associator_hom_def (X Y Z : Prog Series) :
    (α_ X Y Z).hom = (wires (Relabelling.assoc X Y Z) : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) := rfl

theorem associator_inv_def (X Y Z : Prog Series) :
    (α_ X Y Z).inv = (wires (Relabelling.assoc X Y Z).symm : X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z) := rfl

theorem leftUnitor_hom_def (X : Prog Series) :
    (λ_ X).hom = (wires (Relabelling.leftUnit X) : 𝟙_ (Prog Series) ⊗ X ⟶ X) := rfl

theorem leftUnitor_inv_def (X : Prog Series) :
    (λ_ X).inv = (wires (Relabelling.leftUnit X).symm : X ⟶ 𝟙_ (Prog Series) ⊗ X) := rfl

theorem rightUnitor_hom_def (X : Prog Series) :
    (ρ_ X).hom = (wires (Relabelling.rightUnit X) : X ⊗ 𝟙_ (Prog Series) ⟶ X) := rfl

theorem rightUnitor_inv_def (X : Prog Series) :
    (ρ_ X).inv = (wires (Relabelling.rightUnit X).symm : X ⟶ X ⊗ 𝟙_ (Prog Series)) := rfl

/-! ### The symmetry -/

/-- The symmetry is natural. -/
theorem tensorHom_comp_swap {X Y Z W : Prog Series} (f : X ⟶ Y) (g : Z ⟶ W) :
    tensorHom f g ≫ (wiresIso (Relabelling.swap Y W)).hom =
      (wiresIso (Relabelling.swap X Z)).hom ≫ tensorHom g f := by
  ext1
  rw [wiresIso_hom, wiresIso_hom, comp_wires_series, wires_comp_series]
  simp only [tensorHom_series, map_add, relabel_relabel]
  rw [add_comm]
  congr 1 <;> exact relabel_congr (by rintro (a | b) <;> rfl) _

/-- **Theorem 2.8 (LOG-008), step *Tensor*.** `Prog` is a symmetric monoidal category, with the
symmetry given by wires. -/
noncomputable instance : SymmetricCategory (Prog Series) where
  braiding X Y := wiresIso (Relabelling.swap X Y)
  braiding_naturality_right X _ _ f := tensorHom_comp_swap (𝟙 X) f
  braiding_naturality_left f Z := tensorHom_comp_swap f (𝟙 Z)
  hexagon_forward X Y Z := by
    change (wiresIso _).hom ≫ (wiresIso _).hom ≫ (wiresIso _).hom =
      tensorHom (wiresIso _).hom (𝟙 Z) ≫ (wiresIso _).hom ≫ tensorHom (𝟙 Y) (wiresIso _).hom
    simp only [wiresIso_hom, tensorHom_wires_id, tensorHom_id_wires, wires_comp_wires]
    exact wires_congr (by rintro ((a | b) | c) <;> rfl)
  hexagon_reverse X Y Z := by
    change (wiresIso _).inv ≫ (wiresIso _).hom ≫ (wiresIso _).inv =
      tensorHom (𝟙 X) (wiresIso _).hom ≫ (wiresIso _).inv ≫ tensorHom (wiresIso _).hom (𝟙 Y)
    simp only [wiresIso_hom, wiresIso_inv, tensorHom_wires_id, tensorHom_id_wires,
      wires_comp_wires]
    exact wires_congr (by rintro (a | (b | c)) <;> rfl)
  symmetry X Y := by
    change (wiresIso _).hom ≫ (wiresIso _).hom = 𝟙 (tensorObj X Y)
    simp only [wiresIso_hom, wires_comp_wires]
    rw [id_eq_wires]
    exact wires_congr (by rintro (a | b) <;> rfl)

theorem braiding_def (R S : Prog Series) : β_ R S = wiresIso (Relabelling.swap R S) := rfl

end Prog

end Contraction.Logic
