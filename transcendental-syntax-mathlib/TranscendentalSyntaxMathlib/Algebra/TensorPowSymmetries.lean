import Mathlib.GroupTheory.Perm.Fin
import TranscendentalSyntaxMathlib.Algebra.Convolution

/-!
# Symmetries of tensor powers

Paper III (Logic) at main 63647c06, Lemma 8.34 (LOG-470), in every braided monoidal category:
one composite of braidings `symmetry X n σ` of the tensor power `X^{⊗n}` of
`Algebra/CofreeComonoids.lean` (`X^{⊗0} = 𝟙`, `X^{⊗(n + 1)} = X^{⊗n} ⊗ X`) for each
`σ : Perm (Fin n)`; in a symmetric category their average is meant as the paper's `P_n` (see
"Not proved here").

* **Moving a factor to the end** (`Comonoids.moveToLast`): for `i : Fin (n + 1)`, the composite
  of braidings of the last two factors (`Comonoids.swapLast`) that moves factor `i` of
  `X^{⊗n} ⊗ X` to the last place, past the later factors.
* **A permutation at its last place** (`Comonoids.decomposeLast`): `σ : Perm (Fin (n + 1))` has
  the parts `(i, τ)`, with `i := σ⁻¹ (last n)` the place that `σ` sends to the last place, and
  `τ := lastPart σ` the permutation of `Fin n` that `σ` induces on the other places,
  `σ (i.succAbove k) = (τ k).castSucc` (`Comonoids.lastPart`, `Comonoids.castSucc_lastPart_apply`,
  stated for every bijection `Fin (m + 1) ≃ Fin (n + 1)`, as the reindexings of families of
  `Algebra/FamilySymmetries.lean` need); `Comonoids.ofLast` puts the parts back together.
* **The symmetries** (`Comonoids.symmetry`): one for each `σ : Perm (Fin n)`, by recursion at the
  last place: move factor `i` to the end, then apply the symmetry of `τ` to the other factors
  (`Comonoids.symmetry_decomposeLast_symm`). The recursion is built so that `symmetry X n σ`
  moves factor `k` to place `σ k`; the identity permutation gives the identity
  (`Comonoids.symmetry_one`).
* **Naturality** (`Comonoids.tensorHom_comp_moveToLast`, `Comonoids.tensorPowMap_comp_symmetry`):
  `f^{⊗n} ≫ σ = σ ≫ f^{⊗n}` for every morphism `f`.
* **A commutative monoid absorbs them** (`Comonoids.moveToLast_comp_mulPow`,
  `Comonoids.symmetry_comp_mulPow`): `σ ≫ μ^{(n)} = μ^{(n)}`, with the iterated multiplication
  `μ^{(n)}` of `Algebra/Convolution.lean`.

Not proved here: that `σ ↦ symmetry X n σ` is the action of the permutations on `X^{⊗n}` in a
symmetric category, each permutation once, with `symmetry X n σ` moving factor `k` to place `σ k`.
A sum of the `symmetry X n σ` over `Perm (Fin n)` is the paper's sum over the symmetries, and
their average the paper's `P_n`, only through that fact.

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

/-- The braiding of the last two factors of `X^{⊗(n + 2)}`. -/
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

/-- **The bijection that `σ` induces on the places other than `σ⁻¹ (last n)`**, for a bijection
`σ : Fin (m + 1) ≃ Fin (n + 1)`, a permutation of `Fin n` when `σ` is one of `Fin (n + 1)`:
`σ (i.succAbove k) = (lastPart σ k).castSucc` for `i := σ⁻¹ (last n)`. -/
def lastPart {m n : ℕ} (σ : Fin (m + 1) ≃ Fin (n + 1)) : Fin m ≃ Fin n :=
  Equiv.removeNone
    ((finSuccEquiv' (σ.symm (Fin.last n))).symm.trans (σ.trans (finSuccEquiv' (Fin.last n))))

/-- `σ (i.succAbove k) = (lastPart σ k).castSucc`, for `i := σ⁻¹ (last n)`. -/
theorem castSucc_lastPart_apply {m n : ℕ} (σ : Fin (m + 1) ≃ Fin (n + 1)) (k : Fin m) :
    (lastPart σ k).castSucc = σ ((σ.symm (Fin.last n)).succAbove k) := by
  have h0 : ((finSuccEquiv' (σ.symm (Fin.last n))).symm.trans
      (σ.trans (finSuccEquiv' (Fin.last n)))) none = none := by
    rw [Equiv.trans_apply, Equiv.trans_apply, finSuccEquiv'_symm_none, Equiv.apply_symm_apply,
      finSuccEquiv'_at]
  have hs : ∃ k', ((finSuccEquiv' (σ.symm (Fin.last n))).symm.trans
      (σ.trans (finSuccEquiv' (Fin.last n)))) (some k) = some k' :=
    Option.ne_none_iff_exists'.mp fun h =>
      Option.some_ne_none k (Equiv.injective _ (h.trans h0.symm))
  have e := congrArg (finSuccEquiv' (Fin.last n)).symm (Equiv.removeNone_some _ hs)
  rw [finSuccEquiv'_symm_some, Fin.succAbove_last_apply] at e
  rw [lastPart, e, Equiv.trans_apply, Equiv.trans_apply, finSuccEquiv'_symm_some,
    Equiv.symm_apply_apply]

/-- **The permutation with the parts `(i, τ)`**: it sends `i` to the last place, and
`i.succAbove k` to `(τ k).castSucc`. -/
def ofLast {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' i).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' (Fin.last n)).symm)

/-- `ofLast i τ` sends `i` to the last place. -/
theorem ofLast_apply_self {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    ofLast i τ i = Fin.last n := by
  simp [ofLast]

/-- `ofLast i τ` sends `i.succAbove k` to `(τ k).castSucc`. -/
theorem ofLast_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    ofLast i τ (i.succAbove k) = (τ k).castSucc := by
  simp [ofLast]

/-- **A permutation at its last place**: `σ : Perm (Fin (n + 1))` has the parts
`(σ⁻¹ (last n), lastPart σ)`, the place that it sends to the last place and the permutation that
it induces on the others; `ofLast` puts them back together. -/
def decomposeLast (n : ℕ) : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) where
  toFun σ := (σ.symm (Fin.last n), lastPart σ)
  invFun p := ofLast p.1 p.2
  left_inv σ := by
    show ofLast (σ.symm (Fin.last n)) (lastPart σ) = σ
    ext x
    rcases Fin.eq_self_or_eq_succAbove (σ.symm (Fin.last n)) x with rfl | ⟨k, rfl⟩
    · rw [ofLast_apply_self, Equiv.apply_symm_apply]
    · rw [ofLast_apply_succAbove, castSucc_lastPart_apply]
  right_inv p := by
    obtain ⟨i, τ⟩ := p
    have hi : (ofLast i τ).symm (Fin.last n) = i := by
      rw [Equiv.symm_apply_eq, ofLast_apply_self]
    have hτ : lastPart (ofLast i τ) = τ := Equiv.ext fun k => Fin.castSucc_injective _ (by
      rw [castSucc_lastPart_apply, hi, ofLast_apply_succAbove])
    show ((ofLast i τ).symm (Fin.last n), lastPart (ofLast i τ)) = (i, τ)
    rw [hi, hτ]

/-- The identity has the parts `(last n, 1)`. -/
theorem decomposeLast_one (n : ℕ) : decomposeLast n 1 = (Fin.last n, 1) := by
  refine (Equiv.eq_symm_apply (decomposeLast n)).mp ?_
  show 1 = ofLast (Fin.last n) 1
  ext x
  rcases Fin.eq_self_or_eq_succAbove (Fin.last n) x with rfl | ⟨k, rfl⟩
  · rw [ofLast_apply_self, Equiv.Perm.one_apply]
  · rw [ofLast_apply_succAbove, Equiv.Perm.one_apply, Equiv.Perm.one_apply,
      Fin.succAbove_last_apply]

/-- **The symmetries of `X^{⊗n}`**, one for each `σ : Perm (Fin n)`, by recursion at the last
place: move the factor `σ⁻¹ (last n)` to the end, then permute the others by `lastPart σ`. -/
def symmetry (X : C) : (n : ℕ) → Equiv.Perm (Fin n) → (tensorPow X n ⟶ tensorPow X n)
  | 0, _ => 𝟙 _
  | n + 1, σ => moveToLast X n (decomposeLast n σ).1 ≫ symmetry X n (decomposeLast n σ).2 ▷ X

/-- The symmetry of `X^{⊗0}` is the identity. -/
theorem symmetry_zero (X : C) (σ : Equiv.Perm (Fin 0)) : symmetry X 0 σ = 𝟙 _ :=
  rfl

/-- The symmetry of `σ` moves a factor to the end, then permutes the others. -/
theorem symmetry_succ (X : C) (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    symmetry X (n + 1) σ =
      moveToLast X n (decomposeLast n σ).1 ≫ symmetry X n (decomposeLast n σ).2 ▷ X :=
  rfl

/-- The symmetry of the permutation with parts `(i, τ)`. -/
theorem symmetry_decomposeLast_symm (X : C) (n : ℕ) (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    symmetry X (n + 1) ((decomposeLast n).symm (i, τ)) =
      moveToLast X n i ≫ symmetry X n τ ▷ X := by
  rw [symmetry_succ, Equiv.apply_symm_apply]

/-- **The identity permutation gives the identity.** -/
theorem symmetry_one (X : C) : ∀ n : ℕ, symmetry X n 1 = 𝟙 _
  | 0 => rfl
  | n + 1 => by
    rw [symmetry_succ, decomposeLast_one]
    show moveToLast X n (Fin.last n) ≫ symmetry X n 1 ▷ X = 𝟙 _
    rw [symmetry_one X n, moveToLast_last, id_whiskerRight]
    exact Category.comp_id _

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
