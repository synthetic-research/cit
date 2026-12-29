import TranscendentalSyntaxMathlib.Algebra.CofreeCopies
import TranscendentalSyntaxMathlib.Algebra.DepthTrees
import TranscendentalSyntaxMathlib.Algebra.TensorPowSymmetries

/-!
# Copies and families against the symmetries

Paper III (Logic) at main 63647c06, Section 8.6, the proof of the identities of the paragraph
before Lemma 8.35 (LOG-471) in its appendix, "as `J_k` is invariant under the symmetries and so is
`Q_k`, the comultiplication being cocommutative, reordering a list permutes the factors `J_{T_i}`
and `Q_{T_i}` together", for every braided monoidal category, with the symmetries of
`Algebra/TensorPowSymmetries.lean`. This module has no model.

* **Copies absorb the symmetries**: for a commutative comonoid `X`, the iterated comultiplication
  `δ^{(n)} : X → X^{⊗n}` is invariant under the symmetries, `σ ∘ δ^{(n)} = δ^{(n)}`
  (`Comonoids.comulPow_comp_symmetry`), through `swapLast` and `moveToLast`
  (`Comonoids.comulPow_comp_swapLast`, `Comonoids.comulPow_comp_moveToLast`); and so is splitting
  a cofree commutative comonoid into copies, `σ ∘ Q_n = Q_n`
  (`CofreeCommComon.splitPow_comp_symmetry`).
* **Families move with the symmetries**: the symmetry of `σ` moves the factor `k` to the place
  `σ(k)` with its morphism, `σ ∘ (f_0 ⊗ ... ⊗ f_{n-1}) = (f_{σ⁻¹(0)} ⊗ ... ⊗ f_{σ⁻¹(n-1)}) ∘ σ`
  (`Comonoids.tensorPowMapFin_comp_symmetry`), through `swapLast` and `moveToLast`
  (`Comonoids.tensorHom_tensorHom_comp_swapLast`, `Comonoids.tensorPowMapFin_comp_moveToLast`).

That `J_k` is invariant under the symmetries is the field `IsMerging.symmetry_comp` of
`Lists/AtOne/Cfg/MergingCopies.lean`; the factors reordered between `Q_k` and `J_k` are in
`Lists/AtOne/Cfg/Logic/TreeShapes.lean`.

Package declarations used: `CofreeCommComon`, `Comonoids.comulPow`, `Comonoids.tensorPow` (from
`Algebra/CofreeComonoids.lean`); `CofreeCommComon.splitPow` (from `Algebra/CofreeCopies.lean`);
`Comonoids.tensorPowMapFin` (from `Algebra/DepthTrees.lean`); `Comonoids.castSucc_lastPart_apply`,
`Comonoids.decomposeLast`, `Comonoids.lastPart`, `Comonoids.moveToLast`,
`Comonoids.moveToLast_castSucc`, `Comonoids.moveToLast_last`, `Comonoids.swapLast`,
`Comonoids.symmetry`, `Comonoids.tensorPowMap_comp_symmetry` (from
`Algebra/TensorPowSymmetries.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open CategoryTheory MonoidalCategory ComonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace Comonoids

section Copies

variable (X : C) [ComonObj X] [IsCommComonObj X]

/-- **A cocommutative comonoid absorbs `swapLast`**: `swapLast ∘ δ^{(n+2)} = δ^{(n+2)}`. -/
theorem comulPow_comp_swapLast (n : ℕ) :
    comulPow X (n + 2) ≫ swapLast X n = comulPow X (n + 2) := by
  show (Δ[X] ≫ (Δ[X] ≫ comulPow X n ▷ X) ▷ X) ≫ swapLast X n =
    Δ[X] ≫ (Δ[X] ≫ comulPow X n ▷ X) ▷ X
  unfold swapLast
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
  rw [← ComonObj.comul_assoc_assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
    IsCommComonObj.comul_comm, ComonObj.comul_assoc_flip_assoc,
    ← associator_inv_naturality_left, whisker_exchange_assoc]

/-- **A cocommutative comonoid absorbs `moveToLast`**: `moveToLast i ∘ δ^{(n+1)} = δ^{(n+1)}`. -/
theorem comulPow_comp_moveToLast :
    ∀ (n : ℕ) (i : Fin (n + 1)), comulPow X (n + 1) ≫ moveToLast X n i = comulPow X (n + 1)
  | 0, i => by
    rw [Fin.fin_one_eq_zero i]
    exact Category.comp_id _
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [moveToLast_last]
      exact Category.comp_id _
    | cast j =>
      have ih : (Δ[X] ≫ comulPow X n ▷ X) ≫ moveToLast X n j = Δ[X] ≫ comulPow X n ▷ X :=
        comulPow_comp_moveToLast n j
      rw [moveToLast_castSucc]
      change (Δ[X] ≫ (Δ[X] ≫ comulPow X n ▷ X) ▷ X) ≫ moveToLast X n j ▷ X ≫ swapLast X n =
        Δ[X] ≫ (Δ[X] ≫ comulPow X n ▷ X) ▷ X
      rw [Category.assoc, ← comp_whiskerRight_assoc, ih, ← Category.assoc]
      exact comulPow_comp_swapLast X n

/-- **A cocommutative comonoid absorbs the symmetries**: `σ ∘ δ^{(n)} = δ^{(n)}` for every
symmetry `σ` of `X^{⊗n}`. -/
theorem comulPow_comp_symmetry :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), comulPow X n ≫ symmetry X n σ = comulPow X n
  | 0, _ => Category.comp_id _
  | n + 1, σ => by
    have h : (Δ[X] ≫ comulPow X n ▷ X) ≫ moveToLast X n (decomposeLast n σ).1 =
        Δ[X] ≫ comulPow X n ▷ X :=
      comulPow_comp_moveToLast X n _
    change (Δ[X] ≫ comulPow X n ▷ X) ≫ moveToLast X n (decomposeLast n σ).1 ≫
        symmetry X n (decomposeLast n σ).2 ▷ X = Δ[X] ≫ comulPow X n ▷ X
    rw [← Category.assoc, h, Category.assoc, ← comp_whiskerRight, comulPow_comp_symmetry n]

end Copies

/-- **`swapLast` and families**: `swapLast ∘ ((g ⊗ a) ⊗ b) = ((g ⊗ b) ⊗ a) ∘ swapLast`. -/
theorem tensorHom_tensorHom_comp_swapLast {X Y : C} (n : ℕ) (g : tensorPow X n ⟶ tensorPow Y n)
    (a b : X ⟶ Y) : ((g ⊗ₘ a) ⊗ₘ b) ≫ swapLast Y n = swapLast X n ≫ ((g ⊗ₘ b) ⊗ₘ a) := by
  unfold swapLast
  rw [associator_conjugation]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_whiskerLeft_assoc,
    BraidedCategory.braiding_naturality]
  rw [← associator_inv_naturality, whiskerLeft_comp_tensorHom_assoc]

/-- **`moveToLast` and families**: moving factor `i` to the end moves `f_i` with it,
`moveToLast i ∘ (f_0 ⊗ ... ⊗ f_n) = ((f_k)_{k ≠ i} ⊗ f_i) ∘ moveToLast i`. -/
theorem tensorPowMapFin_comp_moveToLast {X Y : C} :
    ∀ (n : ℕ) (f : Fin (n + 1) → (X ⟶ Y)) (i : Fin (n + 1)),
      tensorPowMapFin (n + 1) f ≫ moveToLast Y n i =
        moveToLast X n i ≫ ((tensorPowMapFin n fun m => f (i.succAbove m)) ⊗ₘ f i)
  | 0, f, i => by
    rw [Fin.fin_one_eq_zero i]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1, f, i => by
    induction i using Fin.lastCases with
    | last =>
      have h : (tensorPowMapFin (n + 1) fun m => f ((Fin.last (n + 1)).succAbove m)) =
          tensorPowMapFin (n + 1) fun m => f m.castSucc := by
        simp only [Fin.succAbove_last]
      rw [moveToLast_last, moveToLast_last, h]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    | cast j =>
      have ih : ((tensorPowMapFin n fun m => f m.castSucc.castSucc) ⊗ₘ f (Fin.last n).castSucc) ≫
          moveToLast Y n j = moveToLast X n j ≫
            ((tensorPowMapFin n fun m => f (j.succAbove m).castSucc) ⊗ₘ f j.castSucc) :=
        tensorPowMapFin_comp_moveToLast n (fun m => f m.castSucc) j
      rw [moveToLast_castSucc, moveToLast_castSucc]
      change (((tensorPowMapFin n fun m => f m.castSucc.castSucc) ⊗ₘ f (Fin.last n).castSucc) ⊗ₘ
          f (Fin.last (n + 1))) ≫ moveToLast Y n j ▷ Y ≫ swapLast Y n =
        (moveToLast X n j ▷ X ≫ swapLast X n) ≫
          (((tensorPowMapFin n fun m => f (j.castSucc.succAbove m.castSucc)) ⊗ₘ
            f (j.castSucc.succAbove (Fin.last n))) ⊗ₘ f j.castSucc)
      rw [tensorHom_comp_whiskerRight_assoc, ih, ← whiskerRight_comp_tensorHom_assoc,
        tensorHom_tensorHom_comp_swapLast, Category.assoc]
      simp only [Fin.castSucc_succAbove_castSucc,
        Fin.succAbove_castSucc_of_le j (Fin.last n) (Fin.le_last j), Fin.succ_last]

/-- **The symmetries and families**: the symmetry of `σ` moves factor `k` to place `σ(k)`, with
its morphism, `σ ∘ (f_0 ⊗ ... ⊗ f_{n-1}) = (f_{σ⁻¹(0)} ⊗ ... ⊗ f_{σ⁻¹(n-1)}) ∘ σ`. -/
theorem tensorPowMapFin_comp_symmetry {X Y : C} :
    ∀ (n : ℕ) (f : Fin n → (X ⟶ Y)) (σ : Equiv.Perm (Fin n)),
      tensorPowMapFin n f ≫ symmetry Y n σ =
        symmetry X n σ ≫ tensorPowMapFin n (fun i => f (σ.symm i))
  | 0, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1, f, σ => by
    have hm : ((tensorPowMapFin n fun m => f m.castSucc) ⊗ₘ f (Fin.last n)) ≫
        moveToLast Y n (σ.symm (Fin.last n)) = moveToLast X n (σ.symm (Fin.last n)) ≫
          ((tensorPowMapFin n fun m => f ((σ.symm (Fin.last n)).succAbove m)) ⊗ₘ
            f (σ.symm (Fin.last n))) :=
      tensorPowMapFin_comp_moveToLast n f _
    have hf : (fun m => f ((σ.symm (Fin.last n)).succAbove ((lastPart σ).symm m))) =
        fun m => f (σ.symm m.castSucc) := funext fun m => congrArg f (by
      rw [Equiv.eq_symm_apply, ← castSucc_lastPart_apply, Equiv.apply_symm_apply])
    change ((tensorPowMapFin n fun m => f m.castSucc) ⊗ₘ f (Fin.last n)) ≫
        moveToLast Y n (σ.symm (Fin.last n)) ≫ symmetry Y n (lastPart σ) ▷ Y =
      (moveToLast X n (σ.symm (Fin.last n)) ≫ symmetry X n (lastPart σ) ▷ X) ≫
        ((tensorPowMapFin n fun m => f (σ.symm m.castSucc)) ⊗ₘ f (σ.symm (Fin.last n)))
    rw [← Category.assoc, hm, Category.assoc, tensorHom_comp_whiskerRight,
      tensorPowMapFin_comp_symmetry n, hf, ← whiskerRight_comp_tensorHom, Category.assoc]

end Comonoids

namespace CofreeCommComon

open Comonoids

variable {Y : C} (DY : CofreeCommComon Y)

/-- **Splitting into copies absorbs the symmetries**: `σ ∘ Q_n = Q_n`. -/
theorem splitPow_comp_symmetry (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    DY.splitPow n ≫ symmetry Y n σ = DY.splitPow n := by
  unfold splitPow
  rw [Category.assoc, tensorPowMap_comp_symmetry, ← Category.assoc, comulPow_comp_symmetry]

end CofreeCommComon

end Contraction
