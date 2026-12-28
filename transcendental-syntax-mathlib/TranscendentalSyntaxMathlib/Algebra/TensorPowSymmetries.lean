import Mathlib.GroupTheory.Perm.Fin
import TranscendentalSyntaxMathlib.Algebra.Convolution

/-!
# Symmetries of tensor powers

Paper III (Logic) at main 63647c06, Lemma 8.34 (LOG-470), in every braided monoidal category:
the symmetries of the tensor powers `X^{⊗n}` of `Algebra/CofreeComonoids.lean`
(`X^{⊗0} = 𝟙`, `X^{⊗(n + 1)} = X^{⊗n} ⊗ X`), whose average is the paper's `P_n`.

* **Moving a factor to the end** (`Comonoids.moveToLast`): for `i : Fin (n + 1)`, the
  symmetry of `X^{⊗n} ⊗ X` that moves factor `i` to the last place, past the later factors, by
  braidings of the last two factors (`Comonoids.swapLast`).
* **The symmetries** (`Comonoids.symmetry`): one for each `σ : Perm (Fin n)`, by recursion along
  Mathlib's `Equiv.Perm.decomposeFin`, which takes `σ : Perm (Fin (n + 1))` to a pair `(i, τ)`
  with `τ : Perm (Fin n)`: move factor `i` to the end, then apply the symmetry of `τ` to the
  other factors (`Comonoids.symmetry_decomposeFin_symm`).
* **Naturality** (`Comonoids.tensorHom_comp_moveToLast`, `Comonoids.tensorPowMap_comp_symmetry`):
  `f^{⊗n} ≫ σ = σ ≫ f^{⊗n}` for every morphism `f`.
* **A commutative monoid absorbs them** (`Comonoids.moveToLast_comp_mulPow`,
  `Comonoids.symmetry_comp_mulPow`): `σ ≫ μ^{(n)} = μ^{(n)}`, with the iterated multiplication
  `μ^{(n)}` of `Algebra/Convolution.lean`.

Not proved here: that `σ ↦ symmetry X n σ` runs once through the paper's symmetries, the images of
the `n!` permutations under the action of the permutations on `X^{⊗n}`; a sum of the
`symmetry X n σ` over `Perm (Fin n)` is the paper's sum over the symmetries only through that
fact. The symmetry `symmetry X n σ` need not permute the factors by `σ`.

Package declarations used: `Comonoids.tensorPow`, `Comonoids.tensorPowMap` (from
`Algebra/CofreeComonoids.lean`); `Convolution.mulPow` (from `Algebra/Convolution.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.Comonoids

open CategoryTheory MonoidalCategory
open scoped MonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The symmetry of the last two factors of `X^{⊗(n + 2)}`. -/
def swapLast (X : C) (n : ℕ) : (tensorPow X n ⊗ X) ⊗ X ⟶ (tensorPow X n ⊗ X) ⊗ X :=
  (α_ (tensorPow X n) X X).hom ≫ tensorPow X n ◁ (β_ X X).hom ≫ (α_ (tensorPow X n) X X).inv

/-- `swapLast` is natural. -/
theorem tensorHom_comp_swapLast {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    ((tensorPowMap f n ⊗ₘ f) ⊗ₘ f) ≫ swapLast Y n =
      swapLast X n ≫ ((tensorPowMap f n ⊗ₘ f) ⊗ₘ f) := by
  unfold swapLast
  rw [associator_conjugation]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_whiskerLeft_assoc,
    whiskerLeft_comp_tensorHom_assoc, BraidedCategory.braiding_naturality]

/-- **Moving factor `i` of `X^{⊗(n + 1)}` to the last place**, past the later factors. -/
def moveToLast (X : C) : (n : ℕ) → Fin (n + 1) → (tensorPow X n ⊗ X ⟶ tensorPow X n ⊗ X)
  | 0, _ => 𝟙 _
  | n + 1, i => Fin.lastCases (𝟙 _) (fun j => moveToLast X n j ▷ X ≫ swapLast X n) i

/-- The last factor stays. -/
theorem moveToLast_last (X : C) (n : ℕ) : moveToLast X n (Fin.last n) = 𝟙 _ := by
  cases n with
  | zero => rfl
  | succ n => exact Fin.lastCases_last

/-- An earlier factor moves to the last place but one, then past the last factor. -/
theorem moveToLast_castSucc (X : C) (n : ℕ) (j : Fin (n + 1)) :
    moveToLast X (n + 1) j.castSucc = moveToLast X n j ▷ X ≫ swapLast X n :=
  Fin.lastCases_castSucc j

/-- `moveToLast` is natural. -/
theorem tensorHom_comp_moveToLast {X Y : C} (f : X ⟶ Y) :
    ∀ (n : ℕ) (i : Fin (n + 1)),
      (tensorPowMap f n ⊗ₘ f) ≫ moveToLast Y n i = moveToLast X n i ≫ (tensorPowMap f n ⊗ₘ f)
  | 0, i => by
    rw [Fin.fin_one_eq_zero i]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last => rw [moveToLast_last, moveToLast_last, Category.comp_id, Category.id_comp]
    | cast j =>
      rw [moveToLast_castSucc, moveToLast_castSucc]
      change ((tensorPowMap f n ⊗ₘ f) ⊗ₘ f) ≫ moveToLast Y n j ▷ Y ≫ swapLast Y n =
        (moveToLast X n j ▷ X ≫ swapLast X n) ≫ ((tensorPowMap f n ⊗ₘ f) ⊗ₘ f)
      rw [tensorHom_comp_whiskerRight_assoc, tensorHom_comp_moveToLast f n j,
        ← whiskerRight_comp_tensorHom_assoc, tensorHom_comp_swapLast, Category.assoc]

/-- **The symmetries of `X^{⊗n}`**, one for each `σ : Perm (Fin n)`, by recursion along
`Equiv.Perm.decomposeFin`. -/
def symmetry (X : C) : (n : ℕ) → Equiv.Perm (Fin n) → (tensorPow X n ⟶ tensorPow X n)
  | 0, _ => 𝟙 _
  | n + 1, σ => moveToLast X n (Equiv.Perm.decomposeFin σ).1 ≫
      symmetry X n (Equiv.Perm.decomposeFin σ).2 ▷ X

/-- The symmetry of `X^{⊗0}` is the identity. -/
theorem symmetry_zero (X : C) (σ : Equiv.Perm (Fin 0)) : symmetry X 0 σ = 𝟙 _ :=
  rfl

/-- The symmetry of `σ` moves a factor to the end, then permutes the others. -/
theorem symmetry_succ (X : C) (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    symmetry X (n + 1) σ = moveToLast X n (Equiv.Perm.decomposeFin σ).1 ≫
      symmetry X n (Equiv.Perm.decomposeFin σ).2 ▷ X :=
  rfl

/-- The symmetry of the permutation with parts `(i, τ)`. -/
theorem symmetry_decomposeFin_symm (X : C) (n : ℕ) (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    symmetry X (n + 1) (Equiv.Perm.decomposeFin.symm (i, τ)) =
      moveToLast X n i ≫ symmetry X n τ ▷ X := by
  rw [symmetry_succ, Equiv.apply_symm_apply]

/-- **The symmetries are natural**: `f^{⊗n} ≫ σ = σ ≫ f^{⊗n}`. -/
theorem tensorPowMap_comp_symmetry {X Y : C} (f : X ⟶ Y) :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      tensorPowMap f n ≫ symmetry Y n σ = symmetry X n σ ≫ tensorPowMap f n
  | 0, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1, σ => by
    change (tensorPowMap f n ⊗ₘ f) ≫ moveToLast Y n _ ≫ symmetry Y n _ ▷ Y =
      (moveToLast X n _ ≫ symmetry X n _ ▷ X) ≫ (tensorPowMap f n ⊗ₘ f)
    rw [← Category.assoc, tensorHom_comp_moveToLast, Category.assoc, Category.assoc,
      tensorHom_comp_whiskerRight, tensorPowMap_comp_symmetry f n, whiskerRight_comp_tensorHom]

variable (N : C) [MonObj N] [IsCommMonObj N]

/-- A commutative monoid absorbs `swapLast`. -/
theorem swapLast_comp_mulPow (n : ℕ) :
    swapLast N n ≫ (Convolution.mulPow N n ▷ N ≫ μ[N]) ▷ N ≫ μ[N] =
      (Convolution.mulPow N n ▷ N ≫ μ[N]) ▷ N ≫ μ[N] := by
  unfold swapLast
  simp only [comp_whiskerRight, Category.assoc, MonObj.mul_assoc,
    associator_naturality_left_assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, IsCommMonObj.mul_comm]

/-- A commutative monoid absorbs `moveToLast`. -/
theorem moveToLast_comp_mulPow :
    ∀ (n : ℕ) (i : Fin (n + 1)),
      moveToLast N n i ≫ Convolution.mulPow N n ▷ N ≫ μ[N] = Convolution.mulPow N n ▷ N ≫ μ[N]
  | 0, i => by
    rw [Fin.fin_one_eq_zero i]
    exact Category.id_comp _
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last => rw [moveToLast_last, Category.id_comp]
    | cast j =>
      rw [moveToLast_castSucc]
      change (moveToLast N n j ▷ N ≫ swapLast N n) ≫
          (Convolution.mulPow N n ▷ N ≫ μ[N]) ▷ N ≫ μ[N] =
        (Convolution.mulPow N n ▷ N ≫ μ[N]) ▷ N ≫ μ[N]
      rw [Category.assoc, swapLast_comp_mulPow, ← comp_whiskerRight_assoc,
        moveToLast_comp_mulPow n j]

/-- **A commutative monoid absorbs the symmetries**: `σ ≫ μ^{(n)} = μ^{(n)}`. -/
theorem symmetry_comp_mulPow :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      symmetry N n σ ≫ Convolution.mulPow N n = Convolution.mulPow N n
  | 0, _ => Category.id_comp _
  | n + 1, σ => by
    change (moveToLast N n _ ≫ symmetry N n _ ▷ N) ≫ Convolution.mulPow N n ▷ N ≫ μ[N] =
      Convolution.mulPow N n ▷ N ≫ μ[N]
    rw [Category.assoc, ← comp_whiskerRight_assoc, symmetry_comp_mulPow n]
    exact moveToLast_comp_mulPow N n _

end Contraction.Comonoids
