import TranscendentalSyntaxMathlib.Algebra.KaroubiRigid
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Interfaces

/-!
# Kar(Cfg), the Karoubi envelope of Cfg, with its duals and sums

Paper III (Logic) at main 53df42cb, Section 8.2, the paragraph before Theorem 8.5 (LOG-129): "The
Karoubi envelope `Kar(Cfg)` is built as in Section 7.1. Its unit is `(I, [ ])`, as `id_I = [ ]`,
so a point of `(R, φ)` is a point `u` of `R` with `φ ∘ u = u`, and a test a test `x` with
`x ∘ φ = x`. It is compact closed, with `(R, φ) ⊗ (S, ψ) := (R ⊗ S, φ · ψ)` and
`(R, φ)* := (R*, φ)`, as `Kar(Prog)` is in Lemma 7.3 (1): the Karoubi envelope of a compact
closed category is compact closed. Its hom-sets are closed under the sums and multiples of
Theorem 8.3 (2)."

* **The category** (`KarCfg`): Mathlib's `Karoubi` of Paper III's `Cfg` on its own interfaces
  (`InterfaceCfg`). For `Sym` infinite it is symmetric monoidal by the general construction of
  `Algebra/KaroubiMonoidal.lean` (`Contraction.KaroubiMonoidal.symmetricCategory`), with the
  tensor product `(R, φ) ⊗ (S, ψ) = (R ⊗ S, φ ⊗ ψ)` (`KarCfg.tensor_p`); read in `Sym` along
  any placement of the symbols, `φ ⊗ ψ` is the product `φ · ψ` of `φ` and `ψ` read along the
  placements that it gives their symbols (`InterfaceCfg.toSym_tensorHom`).
* **Duals and the internal hom**: `Kar(Cfg)` is compact closed (`KarCfg.rigidCategory`, by the
  general construction of `Algebra/KaroubiRigid.lean` from the duals of `Cfg`,
  `InterfaceCfg.rigidCategory`): the left dual of `(R, φ)` lies on `R*` (`KarCfg.leftDual_X`),
  with the left adjoint mate of `φ` for the duals of `Cfg` as its idempotent
  (`KarCfg.leftDual_p`); the paper reads that idempotent as `φ` itself, a morphism `R* → R*`,
  which is Lean for `Prog` (`InterfaceProg.transpose_eq_leftAdjointMate`,
  `InterfaceProg.toSym_transpose`) but not yet for `Cfg`. So `Kar(Cfg)` is monoidal closed
  (`KarCfg.monoidalClosed`), the internal hom from `(R, φ)` to `(S, ψ)` being the tensor product
  of the left dual of `(R, φ)` and `(S, ψ)`, on `R* ⊗ S` (`KarCfg.ihom_obj`, `KarCfg.ihom_obj_X`).
* **Its unit, scalars, points and tests**: the unit is `(I, id_I)` (`KarCfg.tensorUnit_p`), and
  `id_I = [ ]` (`InterfaceCfg.scalarEquiv_id`); the scalars of `Kar(Cfg)` are those of `Cfg`
  (`KarCfg.scalarEquiv`), the series without literals (`InterfaceCfg.scalarEquiv`), composed by the
  product (`KarCfg.scalarEquiv_comp`, from `InterfaceCfg.scalarEquiv_comp`). A point of `(R, φ)`
  is a point `u` of `R` with `φ ∘ u = u`, and a test a test `x` of `R` with `x ∘ φ = x`
  (`Contraction.KaroubiMonoidal.pointEquiv`, `Contraction.KaroubiMonoidal.testEquiv`).
* **Sums and multiples** (`KarCfg.sum`, `KarCfg.smul`, `KarCfg.zero`): a sum, also infinite, of
  morphisms `(R, φ) → (S, ψ)` is one, since composing with `φ` and `ψ` keeps sums
  (`InterfaceCfg.comp_sum`, `InterfaceCfg.sum_comp`), and so are multiples by numbers in
  `[0, ∞]` and the zero series. Composition and the tensor product keep sums in each argument
  (`KarCfg.comp_sum`, `KarCfg.sum_comp`, `KarCfg.tensorHom_sum`, `KarCfg.sum_tensorHom`), and
  the same for multiples, and the zero series is a zero morphism (`KarCfg.comp_zero`,
  `KarCfg.zero_comp`).

Package declarations used: `Contraction.KaroubiMonoidal.symmetricCategory`,
`Contraction.KaroubiMonoidal.scalarEquiv` (`Algebra/KaroubiMonoidal.lean`);
`Contraction.KaroubiMonoidal.rigidCategory` (`Algebra/KaroubiRigid.lean`); `Interface`
(`Lists/AtOne/Prog/Interfaces.lean`); `CfgSeries` (`Lists/AtOne/Cfg/Product.lean`);
`sortedCfgSubmonoid`, `SortedCfgSeries` (`Lists/AtOne/Cfg/Rules.lean`); `CalculusCfg`
(`Lists/AtOne/Cfg/Category.lean`); `Interface.toCfg`, `InterfaceCfg`, `InterfaceCfg.dual`,
`InterfaceCfg.sum`, `InterfaceCfg.smul`, `InterfaceCfg.zero`, `InterfaceCfg.comp_sum`,
`InterfaceCfg.sum_comp`, `InterfaceCfg.comp_smul`, `InterfaceCfg.smul_comp`,
`InterfaceCfg.comp_zero`, `InterfaceCfg.zero_comp`, `InterfaceCfg.tensorHom_sum`,
`InterfaceCfg.sum_tensorHom`, `InterfaceCfg.tensorHom_smul`, `InterfaceCfg.smul_tensorHom`
(`Lists/AtOne/Cfg/Interfaces.lean`).
-/

universe u

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory Idempotents
open scoped ENNReal

/-- **Kar(Cfg)** (Paper III at main 53df42cb, Section 8.2): the Karoubi envelope of `Cfg` on
Paper III's interfaces, whose objects are the pairs `(R, φ)` of an interface and an idempotent
morphism `φ : R → R` of `Cfg`, and whose morphisms `(R, φ) → (S, ψ)` are the morphisms `f` of
`Cfg` with `ψ ∘ f = f = f ∘ φ`. -/
abbrev KarCfg (Sym : Type u) : Type u :=
  Karoubi (InterfaceCfg Sym)

namespace KarCfg

variable {Sym : Type u}

section Structure

variable [Infinite Sym]

/-- **`Kar(Cfg)` is symmetric monoidal** (Section 8.2, as `Kar(Prog)` is in Lemma 7.3 (1)), for
`Sym` infinite, by the general construction. -/
noncomputable instance symmetricCategory : SymmetricCategory (KarCfg Sym) :=
  KaroubiMonoidal.symmetricCategory

/-- The tensor product of `Kar(Cfg)`: `(R, φ) ⊗ (S, ψ) = (R ⊗ S, φ ⊗ ψ)`. -/
theorem tensor_p (P Q : KarCfg Sym) : (P ⊗ Q).p = P.p ⊗ₘ Q.p :=
  rfl

/-- The unit of `Kar(Cfg)` is `(I, id_I)`, the empty interface with its identity `[ ]`. -/
theorem tensorUnit_p : (𝟙_ (KarCfg Sym)).p = 𝟙 (𝟙_ (InterfaceCfg Sym)) :=
  rfl

/-- **The scalars of `Kar(Cfg)` are those of `Cfg`**, the morphisms `I → I` of `Cfg`, which are
the series without literals (`InterfaceCfg.scalarEquiv`). -/
noncomputable def scalarEquiv :
    (𝟙_ (KarCfg Sym) ⟶ 𝟙_ (KarCfg Sym)) ≃ (𝟙_ (InterfaceCfg Sym) ⟶ 𝟙_ (InterfaceCfg Sym)) :=
  KaroubiMonoidal.scalarEquiv

/-- The scalars of `Kar(Cfg)` compose as those of `Cfg`, by the product of series
(`InterfaceCfg.scalarEquiv_comp`). -/
theorem scalarEquiv_comp (s t : 𝟙_ (KarCfg Sym) ⟶ 𝟙_ (KarCfg Sym)) :
    scalarEquiv (s ≫ t) = scalarEquiv s ≫ scalarEquiv t :=
  rfl

/-- **`Kar(Cfg)` is compact closed** (Section 8.2, as `Kar(Prog)` is in Lemma 7.3 (1)), with the
symmetry above: by the general construction from the duals of `Cfg` (`InterfaceCfg.rigidCategory`),
every object `(R, φ)` has the dual `(R*, ᘁφ)` on the left and `(R*, φᘁ)` on the right, with
the mates of `φ` for the duals of `Cfg`. -/
noncomputable instance rigidCategory : RigidCategory (KarCfg Sym) :=
  KaroubiMonoidal.rigidCategory

/-- The left dual of `(R, φ)` lies on the dual interface `R*`. -/
theorem leftDual_X (P : KarCfg Sym) : (ᘁP).X = P.X.dual :=
  rfl

/-- The idempotent of the left dual of `(R, φ)` is the left adjoint mate of `φ` for the duals
of `Cfg`. -/
theorem leftDual_p (P : KarCfg Sym) : (ᘁP).p = leftAdjointMate P.p :=
  rfl

/-- The right dual of `(R, φ)` lies on the dual interface `R*`. -/
theorem rightDual_X (P : KarCfg Sym) : (Pᘁ).X = P.X.dual :=
  rfl

/-- **`Kar(Cfg)` is monoidal closed**, by its left duals: the internal hom from `(R, φ)` to
`(S, ψ)` is `(R*, ᘁφ) ⊗ (S, ψ)` (`ihom_obj`), on `R* ⊗ S` (`ihom_obj_X`). -/
noncomputable instance monoidalClosed : MonoidalClosed (KarCfg Sym) :=
  monoidalClosedOfLeftRigidCategory _

/-- The internal hom from `(R, φ)` to `(S, ψ)` is the tensor product of the left dual of `(R, φ)`
and `(S, ψ)`. -/
theorem ihom_obj (P Q : KarCfg Sym) : (ihom P).obj Q = (ᘁP) ⊗ Q :=
  rfl

/-- The internal hom from `(R, φ)` to `(S, ψ)` lies on `R* ⊗ S`. -/
theorem ihom_obj_X (P Q : KarCfg Sym) : ((ihom P).obj Q).X = P.X.dual ⊗ Q.X :=
  rfl

end Structure

/-! ## Sums and multiples -/

variable {P Q R : KarCfg Sym}

/-- **The sum of a family of morphisms of `Kar(Cfg)`** (Section 8.2, with Theorem 8.3 (2)), also
infinite: the sum of their morphisms of `Cfg`, which composing with the idempotents keeps. -/
noncomputable def sum {ι : Type*} (f : ι → (P ⟶ Q)) : P ⟶ Q where
  f := InterfaceCfg.sum fun i => (f i).f
  comm := by
    rw [InterfaceCfg.sum_comp, InterfaceCfg.comp_sum]
    simp only [Karoubi.p_comp, Karoubi.comp_p]

/-- **The multiple of a morphism of `Kar(Cfg)`** by a number in `[0, ∞]`. -/
noncomputable def smul (c : ℝ≥0∞) (f : P ⟶ Q) : P ⟶ Q where
  f := InterfaceCfg.smul c f.f
  comm := by
    rw [InterfaceCfg.smul_comp, InterfaceCfg.comp_smul, f.comm]

/-- **The zero morphism of `Kar(Cfg)`**: the zero series. -/
noncomputable def zero (P Q : KarCfg Sym) : P ⟶ Q where
  f := InterfaceCfg.zero P.X Q.X
  comm := by
    rw [InterfaceCfg.zero_comp, InterfaceCfg.comp_zero]

/-- The morphism of `Cfg` of a sum is the sum of theirs. -/
@[simp]
theorem sum_f {ι : Type*} (f : ι → (P ⟶ Q)) : (sum f).f = InterfaceCfg.sum fun i => (f i).f :=
  rfl

/-- The morphism of `Cfg` of a multiple is the multiple of its own. -/
@[simp]
theorem smul_f (c : ℝ≥0∞) (f : P ⟶ Q) : (smul c f).f = InterfaceCfg.smul c f.f :=
  rfl

/-- The morphism of `Cfg` of the zero morphism is the zero series. -/
@[simp]
theorem zero_f (P Q : KarCfg Sym) : (zero P Q).f = InterfaceCfg.zero P.X Q.X :=
  rfl

/-- Composition keeps sums in its second argument. -/
theorem comp_sum {ι : Type*} (f : P ⟶ Q) (g : ι → (Q ⟶ R)) :
    f ≫ sum g = sum fun i => f ≫ g i :=
  Karoubi.hom_ext _ _ (InterfaceCfg.comp_sum f.f fun i => (g i).f)

/-- Composition keeps sums in its first argument. -/
theorem sum_comp {ι : Type*} (f : ι → (P ⟶ Q)) (g : Q ⟶ R) :
    sum f ≫ g = sum fun i => f i ≫ g :=
  Karoubi.hom_ext _ _ (InterfaceCfg.sum_comp (fun i => (f i).f) g.f)

/-- Composition keeps multiples in its second argument. -/
theorem comp_smul (c : ℝ≥0∞) (f : P ⟶ Q) (g : Q ⟶ R) : f ≫ smul c g = smul c (f ≫ g) :=
  Karoubi.hom_ext _ _ (InterfaceCfg.comp_smul c f.f g.f)

/-- Composition keeps multiples in its first argument. -/
theorem smul_comp (c : ℝ≥0∞) (f : P ⟶ Q) (g : Q ⟶ R) : smul c f ≫ g = smul c (f ≫ g) :=
  Karoubi.hom_ext _ _ (InterfaceCfg.smul_comp c f.f g.f)

/-- The zero series is a zero morphism of `Kar(Cfg)`, on the right. -/
theorem comp_zero (f : P ⟶ Q) : f ≫ zero Q R = zero P R :=
  Karoubi.hom_ext _ _ (InterfaceCfg.comp_zero f.f)

/-- The zero series is a zero morphism of `Kar(Cfg)`, on the left. -/
theorem zero_comp (g : Q ⟶ R) : zero P Q ≫ g = zero P R :=
  Karoubi.hom_ext _ _ (InterfaceCfg.zero_comp g.f)

section Tensor

variable [Infinite Sym] {P' Q' : KarCfg Sym}

/-- The tensor product keeps sums in its second argument. -/
theorem tensorHom_sum {ι : Type*} (f : P ⟶ Q) (g : ι → (P' ⟶ Q')) :
    f ⊗ₘ sum g = sum fun i => f ⊗ₘ g i :=
  Karoubi.hom_ext _ _ (InterfaceCfg.tensorHom_sum f.f fun i => (g i).f)

/-- The tensor product keeps sums in its first argument. -/
theorem sum_tensorHom {ι : Type*} (f : ι → (P ⟶ Q)) (g : P' ⟶ Q') :
    sum f ⊗ₘ g = sum fun i => f i ⊗ₘ g :=
  Karoubi.hom_ext _ _ (InterfaceCfg.sum_tensorHom (fun i => (f i).f) g.f)

/-- The tensor product keeps multiples in its second argument. -/
theorem tensorHom_smul (c : ℝ≥0∞) (f : P ⟶ Q) (g : P' ⟶ Q') :
    f ⊗ₘ smul c g = smul c (f ⊗ₘ g) :=
  Karoubi.hom_ext _ _ (InterfaceCfg.tensorHom_smul c f.f g.f)

/-- The tensor product keeps multiples in its first argument. -/
theorem smul_tensorHom (c : ℝ≥0∞) (f : P ⟶ Q) (g : P' ⟶ Q') :
    smul c f ⊗ₘ g = smul c (f ⊗ₘ g) :=
  Karoubi.hom_ext _ _ (InterfaceCfg.smul_tensorHom c f.f g.f)

end Tensor

end KarCfg

end Contraction.AtOne
