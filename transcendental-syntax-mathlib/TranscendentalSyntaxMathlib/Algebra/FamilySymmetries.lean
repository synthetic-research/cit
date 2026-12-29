import TranscendentalSyntaxMathlib.Algebra.CopySymmetries
import TranscendentalSyntaxMathlib.Algebra.DepthTrees

/-!
# Families against the symmetries

Paper III (Logic) at main 63647c06, Section 8.6, the proof of the identities of the paragraph
before Lemma 8.35 (LOG-471) in its appendix, "reordering a list permutes the factors `J_{T_i}`
and `Q_{T_i}` together", for every braided monoidal category, on the tensors of families of
`Algebra/DepthTrees.lean`. The factors of a family are different objects, and the lists of two
reordered trees have counts that are equal but not by definition, so the symmetries here take a
bijection `e : Fin m ≃ Fin n` and a morphism from each factor to its new place. This module has no
model.

* **Factorwise maps** (`Comonoids.finTensorMap`): `f_0 ⊗ ... ⊗ f_{k-1}` between two families of
  `k` objects, which composes with the morphisms into tensor powers and with those out of them
  (`Comonoids.finTensorMap_comp_finToTensorPow`, `Comonoids.tensorPowToFin_comp_finTensorMap`).
* **Swapping the last two factors** (`Comonoids.swapFactors`): `(W ⊗ A) ⊗ B → (W ⊗ B) ⊗ A`, natural
  in the three objects (`Comonoids.tensorHom_tensorHom_comp_swapFactors`); `swapLast` of
  `Algebra/TensorPowSymmetries.lean` is its value at `(X^{⊗n}, X, X)`, by definition
  (`Comonoids.swapLast_eq_swapFactors`).
* **Moving a factor to the end** (`Comonoids.familyMoveToLast`): for `p : Fin (m + 1)`, the
  morphism `Y_0 ⊗ ... ⊗ Y_m → (Z_0 ⊗ ... ⊗ Z_{m-1}) ⊗ Y_p` that moves factor `p` to the end and
  takes each other factor `c = p.succAbove b` to `Z_b` by a given morphism, by the recursion of
  `moveToLast` (`Comonoids.familyMoveToLast_zero`, `Comonoids.familyMoveToLast_last`,
  `Comonoids.familyMoveToLast_castSucc`).
* **Reindexing a family** (`Comonoids.familyReindex`): for `e : Fin m ≃ Fin n` and morphisms
  `f_a : Y_a → Z_{e(a)}`, the morphism `Y_0 ⊗ ... ⊗ Y_{m-1} → Z_0 ⊗ ... ⊗ Z_{n-1}` that moves
  factor `a` to place `e(a)` through `f_a`, by the recursion of `symmetry`: move the factor
  `e⁻¹(last)` to the end, then reindex the others along `lastPart e`.
* **Isomorphisms**: `swapFactors` is one, and `finTensorMap`, `familyMoveToLast` and
  `familyReindex` are when the given morphisms are (`Comonoids.isIso_swapFactors`,
  `Comonoids.isIso_finTensorMap`, `Comonoids.isIso_familyMoveToLast`,
  `Comonoids.isIso_familyReindex`).
* **Naturality**: between morphisms into or out of tensor powers, `familyMoveToLast` is
  `moveToLast` (`Comonoids.familyMoveToLast_comp_finToTensorPow`,
  `Comonoids.tensorPowToFin_comp_familyMoveToLast`), and the reindexing along a permutation `σ` is
  the symmetry of `σ` (`Comonoids.familyReindex_comp_finToTensorPow`,
  `Comonoids.tensorPowToFin_comp_familyReindex`).
* **Copies absorb the reindexings**: for a cofree commutative comonoid,
  `familyReindex e f ∘ (h_0 ⊗ ... ⊗ h_{m-1}) ∘ Q_m = (h'_0 ⊗ ... ⊗ h'_{n-1}) ∘ Q_n` when
  `f_a ∘ h_a = h'_{e(a)}` (`CofreeCommComon.splitPow_comp_familyReindex`), from
  `σ ∘ Q_n = Q_n` (`Algebra/CopySymmetries.lean`).

That `J_k` absorbs the reindexings, and the reorderings of trees built from them, are in
`Lists/AtOne/Cfg/Logic/TreeShapes.lean`.

Package declarations used: `CofreeCommComon`, `Comonoids.tensorPow` (from
`Algebra/CofreeComonoids.lean`); `CofreeCommComon.splitPow` (from `Algebra/CofreeCopies.lean`);
`CofreeCommComon.splitPow_comp_symmetry` (from `Algebra/CopySymmetries.lean`);
`Comonoids.finTensor`, `Comonoids.finToTensorPow`, `Comonoids.tensorPowToFin` (from
`Algebra/DepthTrees.lean`); `Comonoids.castSucc_lastPart_apply`, `Comonoids.lastPart`,
`Comonoids.moveToLast`, `Comonoids.moveToLast_castSucc`, `Comonoids.moveToLast_last`,
`Comonoids.swapLast`, `Comonoids.symmetry` (from `Algebra/TensorPowSymmetries.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Comonoids

/-- **`f_0 ⊗ ... ⊗ f_{k-1} : Y_0 ⊗ ... ⊗ Y_{k-1} → Z_0 ⊗ ... ⊗ Z_{k-1}`**, for morphisms
`f_i : Y_i → Z_i`. -/
def finTensorMap : (k : ℕ) → {Y Z : Fin k → C} → (∀ i, Y i ⟶ Z i) →
    (finTensor k Y ⟶ finTensor k Z)
  | 0, _, _, _ => 𝟙 (𝟙_ C)
  | k + 1, _, _, f => finTensorMap k (fun i => f i.castSucc) ⊗ₘ f (Fin.last k)

/-- `(g_0 ⊗ ... ⊗ g_{k-1}) ∘ (f_0 ⊗ ... ⊗ f_{k-1}) = (g_0 ∘ f_0) ⊗ ... ⊗ (g_{k-1} ∘ f_{k-1})`, for
morphisms `g_i : Z_i → X` into `X^{⊗k}`. -/
theorem finTensorMap_comp_finToTensorPow {X : C} :
    ∀ (k : ℕ) {Y Z : Fin k → C} (f : ∀ i, Y i ⟶ Z i) (g : ∀ i, Z i ⟶ X),
      finTensorMap k f ≫ finToTensorPow k g = finToTensorPow k (fun i => f i ≫ g i)
  | 0, _, _, _, _ => Category.comp_id _
  | k + 1, _, _, f, g => by
    show (finTensorMap k (fun i => f i.castSucc) ⊗ₘ f (Fin.last k)) ≫
        (finToTensorPow k (fun i => g i.castSucc) ⊗ₘ g (Fin.last k)) =
      finToTensorPow k (fun i => f i.castSucc ≫ g i.castSucc) ⊗ₘ (f (Fin.last k) ≫ g (Fin.last k))
    rw [tensorHom_comp_tensorHom, finTensorMap_comp_finToTensorPow k]

/-- `(f_0 ⊗ ... ⊗ f_{k-1}) ∘ (g_0 ⊗ ... ⊗ g_{k-1}) = (f_0 ∘ g_0) ⊗ ... ⊗ (f_{k-1} ∘ g_{k-1})`, for
morphisms `g_i : X → Y_i` out of `X^{⊗k}`. -/
theorem tensorPowToFin_comp_finTensorMap {X : C} :
    ∀ (k : ℕ) {Y Z : Fin k → C} (g : ∀ i, X ⟶ Y i) (f : ∀ i, Y i ⟶ Z i),
      tensorPowToFin k g ≫ finTensorMap k f = tensorPowToFin k (fun i => g i ≫ f i)
  | 0, _, _, _, _ => Category.comp_id _
  | k + 1, _, _, g, f => by
    show (tensorPowToFin k (fun i => g i.castSucc) ⊗ₘ g (Fin.last k)) ≫
        (finTensorMap k (fun i => f i.castSucc) ⊗ₘ f (Fin.last k)) =
      tensorPowToFin k (fun i => g i.castSucc ≫ f i.castSucc) ⊗ₘ (g (Fin.last k) ≫ f (Fin.last k))
    rw [tensorHom_comp_tensorHom, tensorPowToFin_comp_finTensorMap k]

/-- **`f_0 ⊗ ... ⊗ f_{k-1}` is an isomorphism** when each `f_i` is one. -/
theorem isIso_finTensorMap : ∀ (k : ℕ) {Y Z : Fin k → C} (f : ∀ i, Y i ⟶ Z i),
    (∀ i, IsIso (f i)) → IsIso (finTensorMap k f)
  | 0, _, _, _, _ => show IsIso (𝟙 (𝟙_ C)) from inferInstance
  | k + 1, _, _, f, hf => by
    have := isIso_finTensorMap k (fun i => f i.castSucc) fun i => hf i.castSucc
    have := hf (Fin.last k)
    show IsIso (finTensorMap k (fun i => f i.castSucc) ⊗ₘ f (Fin.last k))
    infer_instance

variable [BraidedCategory C]

/-- **Swapping the last two factors**, `(W ⊗ A) ⊗ B → (W ⊗ B) ⊗ A`, by the braiding of `A` and
`B`; `swapLast X n` is `swapFactors (X^{⊗n}) X X`, by definition. -/
def swapFactors (W A B : C) : (W ⊗ A) ⊗ B ⟶ (W ⊗ B) ⊗ A :=
  (α_ W A B).hom ≫ W ◁ (β_ A B).hom ≫ (α_ W B A).inv

/-- `swapLast X n` is `swapFactors (X^{⊗n}) X X`, by definition. -/
theorem swapLast_eq_swapFactors (X : C) (n : ℕ) :
    swapLast X n = swapFactors (tensorPow X n) X X :=
  rfl

/-- **`swapFactors` is natural**: `swapFactors ∘ ((w ⊗ a) ⊗ b) = ((w ⊗ b) ⊗ a) ∘ swapFactors`. -/
@[reassoc]
theorem tensorHom_tensorHom_comp_swapFactors {W W' A A' B B' : C} (w : W ⟶ W') (a : A ⟶ A')
    (b : B ⟶ B') :
    ((w ⊗ₘ a) ⊗ₘ b) ≫ swapFactors W' A' B' = swapFactors W A B ≫ ((w ⊗ₘ b) ⊗ₘ a) := by
  unfold swapFactors
  rw [associator_conjugation]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_whiskerLeft_assoc,
    BraidedCategory.braiding_naturality]
  rw [← associator_inv_naturality, whiskerLeft_comp_tensorHom_assoc]

/-- `swapFactors` is an isomorphism. -/
instance isIso_swapFactors (W A B : C) : IsIso (swapFactors W A B) := by
  unfold swapFactors
  infer_instance

/-- **Moving factor `p` of a family to the end**: the morphism
`Y_0 ⊗ ... ⊗ Y_m → (Z_0 ⊗ ... ⊗ Z_{m-1}) ⊗ Y_p` that takes each other factor `c = p.succAbove b`
to `Z_b` by `g c b`, by recursion on `p` at the last place as `moveToLast`: the last factor stays
at the end; and to move `j.castSucc`, move it to the end of the first `m + 1` factors, then swap it
with the last one. -/
def familyMoveToLast : (m : ℕ) → (p : Fin (m + 1)) → {Y : Fin (m + 1) → C} → {Z : Fin m → C} →
    (∀ c b, p.succAbove b = c → (Y c ⟶ Z b)) → (finTensor (m + 1) Y ⟶ finTensor m Z ⊗ Y p)
  | 0, p, Y, Z, g =>
    Fin.lastCases (motive := fun p => (∀ c b, p.succAbove b = c → (Y c ⟶ Z b)) →
        (finTensor 1 Y ⟶ finTensor 0 Z ⊗ Y p))
      (fun _ => 𝟙 _) (fun i => i.elim0) p g
  | m + 1, p, Y, Z, g =>
    Fin.lastCases (motive := fun p => (∀ c b, p.succAbove b = c → (Y c ⟶ Z b)) →
        (finTensor (m + 2) Y ⟶ finTensor (m + 1) Z ⊗ Y p))
      (fun g => finTensorMap (m + 1) (fun b => g b.castSucc b (Fin.succAbove_last_apply b)) ▷
        Y (Fin.last (m + 1)))
      (fun j g =>
        familyMoveToLast m j (Y := fun c => Y c.castSucc) (Z := fun b => Z b.castSucc)
            (fun c b e => g c.castSucc b.castSucc (by rw [Fin.castSucc_succAbove_castSucc, e])) ▷
          Y (Fin.last (m + 1)) ≫
        swapFactors _ _ _ ≫
        (finTensor m (fun b => Z b.castSucc) ◁ g (Fin.last (m + 1)) (Fin.last m)
          (by rw [Fin.succAbove_castSucc_of_le j (Fin.last m) (Fin.le_last j), Fin.succ_last])) ▷
          Y j.castSucc)
      p g

/-- With one factor, `familyMoveToLast` is the identity. -/
theorem familyMoveToLast_zero {Y : Fin 1 → C} {Z : Fin 0 → C}
    (g : ∀ c b, (Fin.last 0).succAbove b = c → (Y c ⟶ Z b)) :
    familyMoveToLast 0 (Fin.last 0) g = 𝟙 _ := by
  unfold familyMoveToLast
  exact congrFun (Fin.lastCases_last (motive := fun p =>
    (∀ c b, p.succAbove b = c → (Y c ⟶ Z b)) → (finTensor 1 Y ⟶ finTensor 0 Z ⊗ Y p))) g

/-- Moving the last factor to the end only takes the others to the `Z_b`. -/
theorem familyMoveToLast_last (m : ℕ) {Y : Fin (m + 2) → C} {Z : Fin (m + 1) → C}
    (g : ∀ c b, (Fin.last (m + 1)).succAbove b = c → (Y c ⟶ Z b)) :
    familyMoveToLast (m + 1) (Fin.last (m + 1)) g =
      finTensorMap (m + 1) (fun b => g b.castSucc b (Fin.succAbove_last_apply b)) ▷
        Y (Fin.last (m + 1)) := by
  unfold familyMoveToLast
  exact congrFun (Fin.lastCases_last (motive := fun p => (∀ c b, p.succAbove b = c → (Y c ⟶ Z b)) →
    (finTensor (m + 2) Y ⟶ finTensor (m + 1) Z ⊗ Y p))) g

/-- Moving factor `j.castSucc` to the end: move it to the end of the first `m + 1` factors, swap
it with the last factor, and take that one to `Z_{last m}`. -/
theorem familyMoveToLast_castSucc (m : ℕ) (j : Fin (m + 1)) {Y : Fin (m + 2) → C}
    {Z : Fin (m + 1) → C} (g : ∀ c b, j.castSucc.succAbove b = c → (Y c ⟶ Z b)) :
    familyMoveToLast (m + 1) j.castSucc g =
      familyMoveToLast m j (Y := fun c => Y c.castSucc) (Z := fun b => Z b.castSucc)
          (fun c b e => g c.castSucc b.castSucc (by rw [Fin.castSucc_succAbove_castSucc, e])) ▷
        Y (Fin.last (m + 1)) ≫
      swapFactors _ _ _ ≫
      (finTensor m (fun b => Z b.castSucc) ◁ g (Fin.last (m + 1)) (Fin.last m)
        (by rw [Fin.succAbove_castSucc_of_le j (Fin.last m) (Fin.le_last j), Fin.succ_last])) ▷
        Y j.castSucc := by
  rw [familyMoveToLast.eq_2]
  exact congrFun (Fin.lastCases_castSucc (motive := fun p => (∀ c b, p.succAbove b = c →
    (Y c ⟶ Z b)) → (finTensor (m + 2) Y ⟶ finTensor (m + 1) Z ⊗ Y p)) j) g

/-- **Moving a factor to the end is an isomorphism** when each `g c b` is one. -/
theorem isIso_familyMoveToLast :
    ∀ (m : ℕ) (p : Fin (m + 1)) {Y : Fin (m + 1) → C} {Z : Fin m → C}
      (g : ∀ c b, p.succAbove b = c → (Y c ⟶ Z b)), (∀ c b e, IsIso (g c b e)) →
        IsIso (familyMoveToLast m p g)
  | 0, p, Y, Z, g, _ => by
    induction p using Fin.lastCases with
    | last =>
      rw [familyMoveToLast_zero]
      exact IsIso.id _
    | cast i => exact i.elim0
  | m + 1, p, Y, Z, g, hg => by
    induction p using Fin.lastCases with
    | last =>
      rw [familyMoveToLast_last]
      have := isIso_finTensorMap (m + 1)
        (fun b => g b.castSucc b (Fin.succAbove_last_apply b)) fun b => hg _ _ _
      exact whiskerRight_isIso _ _
    | cast j =>
      rw [familyMoveToLast_castSucc]
      have := isIso_familyMoveToLast m j (Y := fun c => Y c.castSucc) (Z := fun b => Z b.castSucc)
        (fun c b e => g c.castSucc b.castSucc (by rw [Fin.castSucc_succAbove_castSucc, e]))
        fun c b e => hg _ _ _
      have := hg (Fin.last (m + 1)) (Fin.last m)
        (by rw [Fin.succAbove_castSucc_of_le j (Fin.last m) (Fin.le_last j), Fin.succ_last])
      exact IsIso.comp_isIso' (whiskerRight_isIso _ _)
        (IsIso.comp_isIso' inferInstance (whiskerRight_isIso _ _))

/-- **`familyMoveToLast` is `moveToLast`, into tensor powers**:
`((h'_0 ⊗ ... ⊗ h'_{m-1}) ⊗ h_p) ∘ familyMoveToLast p g = moveToLast p ∘ (h_0 ⊗ ... ⊗ h_m)` when
`h'_b ∘ g c b = h_c`. -/
theorem familyMoveToLast_comp_finToTensorPow {X : C} :
    ∀ (m : ℕ) (p : Fin (m + 1)) {Y : Fin (m + 1) → C} {Z : Fin m → C}
      (g : ∀ c b, p.succAbove b = c → (Y c ⟶ Z b)) (h : ∀ c, Y c ⟶ X) (h' : ∀ b, Z b ⟶ X),
      (∀ c b e, g c b e ≫ h' b = h c) →
        familyMoveToLast m p g ≫ (finToTensorPow m h' ⊗ₘ h p) =
          finToTensorPow (m + 1) h ≫ moveToLast X m p
  | 0, p, Y, Z, g, h, h', _ => by
    induction p using Fin.lastCases with
    | last =>
      rw [familyMoveToLast_zero, moveToLast_last]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | cast i => exact i.elim0
  | m + 1, p, Y, Z, g, h, h', hg => by
    induction p using Fin.lastCases with
    | last =>
      rw [familyMoveToLast_last, moveToLast_last]
      change ((finTensorMap (m + 1) fun b => g b.castSucc b (Fin.succAbove_last_apply b)) ▷
          Y (Fin.last (m + 1))) ≫ (finToTensorPow (m + 1) h' ⊗ₘ h (Fin.last (m + 1))) =
        ((finToTensorPow (m + 1) fun c => h c.castSucc) ⊗ₘ h (Fin.last (m + 1))) ≫ 𝟙 _
      have e : (fun b => g b.castSucc b (Fin.succAbove_last_apply b) ≫ h' b) =
          fun b : Fin (m + 1) => h b.castSucc := funext fun b => hg _ _ _
      rw [whiskerRight_comp_tensorHom, finTensorMap_comp_finToTensorPow, e, Category.comp_id]
    | cast j =>
      have ih : familyMoveToLast m j (Y := fun c => Y c.castSucc) (Z := fun b => Z b.castSucc)
          (fun c b e => g c.castSucc b.castSucc (by rw [Fin.castSucc_succAbove_castSucc, e])) ≫
            ((finToTensorPow m fun b => h' b.castSucc) ⊗ₘ h j.castSucc) =
          ((finToTensorPow m fun c => h c.castSucc.castSucc) ⊗ₘ h (Fin.last m).castSucc) ≫
            moveToLast X m j :=
        familyMoveToLast_comp_finToTensorPow m j _ (fun c => h c.castSucc)
          (fun b => h' b.castSucc) (fun c b e => hg _ _ _)
      have hl := hg (Fin.last (m + 1)) (Fin.last m)
        (by rw [Fin.succAbove_castSucc_of_le j (Fin.last m) (Fin.le_last j), Fin.succ_last])
      rw [familyMoveToLast_castSucc, moveToLast_castSucc]
      change ((familyMoveToLast m j (Y := fun c => Y c.castSucc) (Z := fun b => Z b.castSucc)
            (fun c b e => g c.castSucc b.castSucc (by rw [Fin.castSucc_succAbove_castSucc, e])) ▷
              Y (Fin.last (m + 1))) ≫
          swapFactors (finTensor m fun b => Z b.castSucc) (Y j.castSucc) (Y (Fin.last (m + 1))) ≫
          (finTensor m (fun b => Z b.castSucc) ◁ g (Fin.last (m + 1)) (Fin.last m) _) ▷
            Y j.castSucc) ≫
          ((finToTensorPow m (fun b => h' b.castSucc) ⊗ₘ h' (Fin.last m)) ⊗ₘ h j.castSucc) =
        (((finToTensorPow m fun c => h c.castSucc.castSucc) ⊗ₘ h (Fin.last m).castSucc) ⊗ₘ
            h (Fin.last (m + 1))) ≫ moveToLast X m j ▷ X ≫ swapFactors (tensorPow X m) X X
      rw [Category.assoc, Category.assoc, whiskerRight_comp_tensorHom,
        whiskerLeft_comp_tensorHom, hl, ← tensorHom_tensorHom_comp_swapFactors,
        whiskerRight_comp_tensorHom_assoc, ih]
      exact (tensorHom_comp_whiskerRight_assoc _ _ _ _).symm

/-- **`familyMoveToLast` is `moveToLast`, out of tensor powers**:
`familyMoveToLast p g ∘ (h_0 ⊗ ... ⊗ h_m) = ((h'_0 ⊗ ... ⊗ h'_{m-1}) ⊗ h_p) ∘ moveToLast p` when
`g c b ∘ h_c = h'_b`. -/
theorem tensorPowToFin_comp_familyMoveToLast {X : C} :
    ∀ (m : ℕ) (p : Fin (m + 1)) {Y : Fin (m + 1) → C} {Z : Fin m → C}
      (g : ∀ c b, p.succAbove b = c → (Y c ⟶ Z b)) (h : ∀ c, X ⟶ Y c) (h' : ∀ b, X ⟶ Z b),
      (∀ c b e, h c ≫ g c b e = h' b) →
        tensorPowToFin (m + 1) h ≫ familyMoveToLast m p g =
          moveToLast X m p ≫ (tensorPowToFin m h' ⊗ₘ h p)
  | 0, p, Y, Z, g, h, h', _ => by
    induction p using Fin.lastCases with
    | last =>
      rw [familyMoveToLast_zero, moveToLast_last]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    | cast i => exact i.elim0
  | m + 1, p, Y, Z, g, h, h', hg => by
    induction p using Fin.lastCases with
    | last =>
      rw [familyMoveToLast_last, moveToLast_last]
      change (tensorPowToFin (m + 1) (fun c => h c.castSucc) ⊗ₘ h (Fin.last (m + 1))) ≫ _ = _
      rw [tensorHom_comp_whiskerRight, tensorPowToFin_comp_finTensorMap]
      have e : (fun b => h b.castSucc ≫ g b.castSucc b (Fin.succAbove_last_apply b)) = h' :=
        funext fun b => hg _ _ _
      rw [e]
      exact (Category.id_comp _).symm
    | cast j =>
      have ih : ((tensorPowToFin m fun c => h c.castSucc.castSucc) ⊗ₘ h (Fin.last m).castSucc) ≫
          familyMoveToLast m j (Y := fun c => Y c.castSucc) (Z := fun b => Z b.castSucc)
            (fun c b e => g c.castSucc b.castSucc (by rw [Fin.castSucc_succAbove_castSucc, e])) =
          moveToLast X m j ≫ ((tensorPowToFin m fun b => h' b.castSucc) ⊗ₘ h j.castSucc) :=
        tensorPowToFin_comp_familyMoveToLast m j _ (fun c => h c.castSucc)
          (fun b => h' b.castSucc) (fun c b e => hg _ _ _)
      have hl := hg (Fin.last (m + 1)) (Fin.last m)
        (by rw [Fin.succAbove_castSucc_of_le j (Fin.last m) (Fin.le_last j), Fin.succ_last])
      rw [familyMoveToLast_castSucc, moveToLast_castSucc]
      change (((tensorPowToFin m fun c => h c.castSucc.castSucc) ⊗ₘ h (Fin.last m).castSucc) ⊗ₘ
          h (Fin.last (m + 1))) ≫
          (familyMoveToLast m j (Y := fun c => Y c.castSucc) (Z := fun b => Z b.castSucc)
            (fun c b e => g c.castSucc b.castSucc (by rw [Fin.castSucc_succAbove_castSucc, e])) ▷
              Y (Fin.last (m + 1))) ≫
          swapFactors (finTensor m fun b => Z b.castSucc) (Y j.castSucc) (Y (Fin.last (m + 1))) ≫
          (finTensor m (fun b => Z b.castSucc) ◁ g (Fin.last (m + 1)) (Fin.last m) _) ▷
            Y j.castSucc =
        (moveToLast X m j ▷ X ≫ swapFactors (tensorPow X m) X X) ≫
          ((tensorPowToFin m (fun b => h' b.castSucc) ⊗ₘ h' (Fin.last m)) ⊗ₘ h j.castSucc)
      refine (tensorHom_comp_whiskerRight_assoc _ _ _ _).trans ?_
      rw [ih, ← whiskerRight_comp_tensorHom_assoc, tensorHom_tensorHom_comp_swapFactors_assoc,
        tensorHom_comp_whiskerRight, tensorHom_comp_whiskerLeft, hl, Category.assoc]

/-- **Reindexing a family along `e : Fin m ≃ Fin n`**: the morphism
`Y_0 ⊗ ... ⊗ Y_{m-1} → Z_0 ⊗ ... ⊗ Z_{n-1}` that moves factor `a` to place `e a` through
`f a (e a)`, by recursion at the last place as `symmetry`: move the factor `e⁻¹ (last n)` to the
end, then reindex the others along `lastPart e`. There is no such `e` when one count is `0` and
the other is not. -/
def familyReindex : (m n : ℕ) → {Y : Fin m → C} → {Z : Fin n → C} → (e : Fin m ≃ Fin n) →
    (∀ a b, e a = b → (Y a ⟶ Z b)) → (finTensor m Y ⟶ finTensor n Z)
  | 0, 0, _, _, _, _ => 𝟙 _
  | 0, n + 1, _, _, e, _ => (e.symm (Fin.last n)).elim0
  | m + 1, 0, _, _, e, _ => (e (Fin.last m)).elim0
  | m + 1, n + 1, Y, _, e, f =>
    familyMoveToLast m (e.symm (Fin.last n)) (Z := fun b => Y ((e.symm (Fin.last n)).succAbove b))
        (fun _ _ h => eqToHom (congrArg Y h.symm)) ≫
      (familyReindex m n (lastPart e)
          (fun b b' h => f ((e.symm (Fin.last n)).succAbove b) b'.castSucc
            (by rw [← h, castSucc_lastPart_apply])) ⊗ₘ
        f (e.symm (Fin.last n)) (Fin.last n) (e.apply_symm_apply _))

/-- **Reindexing a family is an isomorphism** when each `f a b` is one. -/
theorem isIso_familyReindex :
    ∀ (m n : ℕ) {Y : Fin m → C} {Z : Fin n → C} (e : Fin m ≃ Fin n)
      (f : ∀ a b, e a = b → (Y a ⟶ Z b)), (∀ a b h, IsIso (f a b h)) →
        IsIso (familyReindex m n e f)
  | 0, 0, _, _, _, _, _ => show IsIso (𝟙 _) from inferInstance
  | 0, n + 1, _, _, e, _, _ => (e.symm (Fin.last n)).elim0
  | m + 1, 0, _, _, e, _, _ => (e (Fin.last m)).elim0
  | m + 1, n + 1, Y, _, e, f, hf => by
    have := isIso_familyMoveToLast m (e.symm (Fin.last n))
      (Z := fun b => Y ((e.symm (Fin.last n)).succAbove b))
      (fun _ _ h => eqToHom (congrArg Y h.symm)) fun _ _ _ => inferInstance
    have := isIso_familyReindex m n (lastPart e)
      (fun b b' h => f ((e.symm (Fin.last n)).succAbove b) b'.castSucc
        (by rw [← h, castSucc_lastPart_apply])) fun _ _ _ => hf _ _ _
    have := hf (e.symm (Fin.last n)) (Fin.last n) (e.apply_symm_apply _)
    show IsIso (familyMoveToLast m (e.symm (Fin.last n)) _ ≫
      (familyReindex m n (lastPart e) _ ⊗ₘ f _ _ _))
    infer_instance

/-- **The reindexing along a permutation is its symmetry, into tensor powers**:
`(h'_0 ⊗ ... ⊗ h'_{n-1}) ∘ familyReindex σ f = σ ∘ (h_0 ⊗ ... ⊗ h_{n-1})` when
`h'_b ∘ f a b = h_a`. -/
theorem familyReindex_comp_finToTensorPow {X : C} :
    ∀ (n : ℕ) {Y Z : Fin n → C} (σ : Equiv.Perm (Fin n)) (f : ∀ a b, σ a = b → (Y a ⟶ Z b))
      (h : ∀ a, Y a ⟶ X) (h' : ∀ b, Z b ⟶ X), (∀ a b e, f a b e ≫ h' b = h a) →
        familyReindex n n σ f ≫ finToTensorPow n h' = finToTensorPow n h ≫ symmetry X n σ
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, Y, Z, σ, f, h, h', hf => by
    have hm : familyMoveToLast n (σ.symm (Fin.last n))
          (Z := fun b => Y ((σ.symm (Fin.last n)).succAbove b))
          (fun _ _ e => eqToHom (congrArg Y e.symm)) ≫
            ((finToTensorPow n fun b => h ((σ.symm (Fin.last n)).succAbove b)) ⊗ₘ
              h (σ.symm (Fin.last n))) =
          ((finToTensorPow n fun a => h a.castSucc) ⊗ₘ h (Fin.last n)) ≫
            moveToLast X n (σ.symm (Fin.last n)) :=
      familyMoveToLast_comp_finToTensorPow n _ _ h _ (by intro c b e; subst e; simp)
    have ih := familyReindex_comp_finToTensorPow n (lastPart σ)
      (fun b b' e => f ((σ.symm (Fin.last n)).succAbove b) b'.castSucc
        (by rw [← e, castSucc_lastPart_apply]))
      (fun b => h ((σ.symm (Fin.last n)).succAbove b)) (fun b => h' b.castSucc)
      (fun _ _ _ => hf _ _ _)
    change (familyMoveToLast n (σ.symm (Fin.last n)) _ ≫
        (familyReindex n n (lastPart σ) _ ⊗ₘ f _ _ _)) ≫
        (finToTensorPow n (fun b => h' b.castSucc) ⊗ₘ h' (Fin.last n)) =
      ((finToTensorPow n fun a => h a.castSucc) ⊗ₘ h (Fin.last n)) ≫
        moveToLast X n (σ.symm (Fin.last n)) ≫ symmetry X n (lastPart σ) ▷ X
    rw [Category.assoc, tensorHom_comp_tensorHom, ih, hf, ← tensorHom_comp_whiskerRight,
      ← Category.assoc, hm]
    exact Category.assoc _ _ _

/-- **The reindexing along a permutation is its symmetry, out of tensor powers**:
`familyReindex σ f ∘ (h_0 ⊗ ... ⊗ h_{n-1}) = (h'_0 ⊗ ... ⊗ h'_{n-1}) ∘ σ` when
`f a b ∘ h_a = h'_b`. -/
theorem tensorPowToFin_comp_familyReindex {X : C} :
    ∀ (n : ℕ) {Y Z : Fin n → C} (σ : Equiv.Perm (Fin n)) (f : ∀ a b, σ a = b → (Y a ⟶ Z b))
      (h : ∀ a, X ⟶ Y a) (h' : ∀ b, X ⟶ Z b), (∀ a b e, h a ≫ f a b e = h' b) →
        tensorPowToFin n h ≫ familyReindex n n σ f = symmetry X n σ ≫ tensorPowToFin n h'
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, Y, Z, σ, f, h, h', hf => by
    have hm : ((tensorPowToFin n fun a => h a.castSucc) ⊗ₘ h (Fin.last n)) ≫
          familyMoveToLast n (σ.symm (Fin.last n))
            (Z := fun b => Y ((σ.symm (Fin.last n)).succAbove b))
            (fun _ _ e => eqToHom (congrArg Y e.symm)) =
          moveToLast X n (σ.symm (Fin.last n)) ≫
            ((tensorPowToFin n fun b => h ((σ.symm (Fin.last n)).succAbove b)) ⊗ₘ
              h (σ.symm (Fin.last n))) :=
      tensorPowToFin_comp_familyMoveToLast n _ _ h _ (by intro c b e; subst e; simp)
    have ih := tensorPowToFin_comp_familyReindex n (lastPart σ)
      (fun b b' e => f ((σ.symm (Fin.last n)).succAbove b) b'.castSucc
        (by rw [← e, castSucc_lastPart_apply]))
      (fun b => h ((σ.symm (Fin.last n)).succAbove b)) (fun b => h' b.castSucc)
      (fun _ _ _ => hf _ _ _)
    change ((tensorPowToFin n fun a => h a.castSucc) ⊗ₘ h (Fin.last n)) ≫
        familyMoveToLast n (σ.symm (Fin.last n)) _ ≫
        (familyReindex n n (lastPart σ) _ ⊗ₘ f _ _ _) =
      (moveToLast X n (σ.symm (Fin.last n)) ≫ symmetry X n (lastPart σ) ▷ X) ≫
        (tensorPowToFin n (fun b => h' b.castSucc) ⊗ₘ h' (Fin.last n))
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hm]
    refine (Category.assoc _ _ _).trans ?_
    rw [tensorHom_comp_tensorHom, ih, hf, ← whiskerRight_comp_tensorHom]
    exact (Category.assoc _ _ _).symm

end Comonoids

namespace CofreeCommComon

open Comonoids

variable [BraidedCategory C]

/-- **Splitting into copies absorbs the reindexings**:
`familyReindex e f ∘ (h_0 ⊗ ... ⊗ h_{m-1}) ∘ Q_m = (h'_0 ⊗ ... ⊗ h'_{n-1}) ∘ Q_n` when
`f a b ∘ h_a = h'_b`; the counts are equal, as `e` is a bijection. -/
theorem splitPow_comp_familyReindex {Y : C} (DY : CofreeCommComon Y) {m n : ℕ}
    {W : Fin m → C} {Z : Fin n → C} (e : Fin m ≃ Fin n) (f : ∀ a b, e a = b → (W a ⟶ Z b))
    (h : ∀ a, Y ⟶ W a) (h' : ∀ b, Y ⟶ Z b) (hf : ∀ a b e', h a ≫ f a b e' = h' b) :
    DY.splitPow m ≫ tensorPowToFin m h ≫ familyReindex m n e f =
      DY.splitPow n ≫ tensorPowToFin n h' := by
  obtain rfl : m = n := Fin.equiv_iff_eq.mp ⟨e⟩
  rw [tensorPowToFin_comp_familyReindex m e f h h' hf, ← Category.assoc, splitPow_comp_symmetry]

end CofreeCommComon

end Contraction
