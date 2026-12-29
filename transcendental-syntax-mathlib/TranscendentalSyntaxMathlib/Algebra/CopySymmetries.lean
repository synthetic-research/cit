import TranscendentalSyntaxMathlib.Algebra.CofreeCopies
import TranscendentalSyntaxMathlib.Algebra.TensorPowSymmetries

/-!
# Copies against the symmetries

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

That `J_k` is invariant under the symmetries is the field `IsMerging.symmetry_comp` of
`Lists/AtOne/Cfg/MergingCopies.lean`; the factors reordered between `Q_k` and `J_k` are in
`Algebra/FamilySymmetries.lean` and `Lists/AtOne/Cfg/Logic/TreeShapes.lean`.

Package declarations used: `CofreeCommComon`, `Comonoids.comulPow` (from
`Algebra/CofreeComonoids.lean`); `CofreeCommComon.splitPow` (from `Algebra/CofreeCopies.lean`);
`Comonoids.decomposeLast`, `Comonoids.moveToLast`, `Comonoids.moveToLast_castSucc`,
`Comonoids.moveToLast_last`, `Comonoids.swapLast`, `Comonoids.symmetry`,
`Comonoids.tensorPowMap_comp_symmetry` (from `Algebra/TensorPowSymmetries.lean`).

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
