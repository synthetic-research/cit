import TranscendentalSyntaxMathlib.Algebra.CofreeComonoids

/-!
# Trees of depth `j`, and tensors along them

Paper III (Logic) at main 63647c06, Section 8.6, the trees before Lemma 8.35 (LOG-471), for every
monoidal category: a tree of depth `0` is a leaf, and a tree of depth `j + 1` is a list
`T = (T_1, ..., T_k)`, `k ≥ 0`, of trees of depth `j` (`DepthTree`), here a family indexed by
`Fin k`. These are the trees of depth `j` of `ProofNets/Trees.lean` (`ListTree`, with its
reorderings and the groups `G_T`), formalised a second time with the depth in the type, on
which the tensors below recurse; the two agree, with the same numbers of leaves, by
`Lists/AtOne/Cfg/Logic/TreeShapes.lean`. This module has no model.

* **Tensors of families** (`Comonoids.finTensor`): `Y_0 ⊗ ... ⊗ Y_{k-1}` as
  `(... (I ⊗ Y_0) ⊗ ...) ⊗ Y_{k-1}`, from the unit and bracketed to the left as the tensor powers
  `X^{⊗k}` of `Algebra/CofreeComonoids.lean`, with the tensors of families of morphisms out of
  `X^{⊗k}` (`Comonoids.tensorPowToFin`), into `X^{⊗k}`
  (`Comonoids.finToTensorPow`) and between tensor powers (`Comonoids.tensorPowMapFin`). The first
  two compose to the third (`Comonoids.tensorPowToFin_comp_finToTensorPow`), and `g^{⊗k}` composes
  into the first (`Comonoids.tensorPowMap_comp_tensorPowToFin`).
* **The object and the point of a tree** (`DepthTree.obj`, `DepthTree.point`): `X` at each leaf,
  the paper's `A^{⊗|T|}` up to unitors and bracketing; and, for a point `u : I → X`, `u` at each
  leaf, the paper's `u^{⊗|T|}` up to unitors and bracketing, with the iterated comultiplication
  `δ^{(k)}` of the comonoid `(I, id_I, λ⁻¹)` at each node.

Package declarations used: `Comonoids.comulPow`, `Comonoids.tensorPow`, `Comonoids.tensorPowMap`
(from `Algebra/CofreeComonoids.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open CategoryTheory MonoidalCategory ComonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Comonoids

/-- **The tensor of a family of `k` objects**, `Y_0 ⊗ ... ⊗ Y_{k-1}`, bracketed to the left as
`tensorPow`: `I` for `k = 0`, and `(Y_0 ⊗ ... ⊗ Y_{k-1}) ⊗ Y_k` for `k + 1`. -/
def finTensor : (k : ℕ) → (Fin k → C) → C
  | 0, _ => 𝟙_ C
  | k + 1, Y => finTensor k (fun i => Y i.castSucc) ⊗ Y (Fin.last k)

/-- **`f_0 ⊗ ... ⊗ f_{k-1} : X^{⊗k} → Y_0 ⊗ ... ⊗ Y_{k-1}`**, for morphisms `f_i : X → Y_i`. -/
def tensorPowToFin {X : C} : (k : ℕ) → {Y : Fin k → C} → (∀ i, X ⟶ Y i) →
    (tensorPow X k ⟶ finTensor k Y)
  | 0, _, _ => 𝟙 (𝟙_ C)
  | k + 1, _, f => tensorPowToFin k (fun i => f i.castSucc) ⊗ₘ f (Fin.last k)

/-- **`f_0 ⊗ ... ⊗ f_{k-1} : Y_0 ⊗ ... ⊗ Y_{k-1} → X^{⊗k}`**, for morphisms `f_i : Y_i → X`. -/
def finToTensorPow {X : C} : (k : ℕ) → {Y : Fin k → C} → (∀ i, Y i ⟶ X) →
    (finTensor k Y ⟶ tensorPow X k)
  | 0, _, _ => 𝟙 (𝟙_ C)
  | k + 1, _, f => finToTensorPow k (fun i => f i.castSucc) ⊗ₘ f (Fin.last k)

/-- **`f_0 ⊗ ... ⊗ f_{k-1} : X^{⊗k} → Y^{⊗k}`**, for morphisms `f_i : X → Y`; for a constant
family it is `f^{⊗k}`. -/
def tensorPowMapFin {X Y : C} : (k : ℕ) → (Fin k → (X ⟶ Y)) → (tensorPow X k ⟶ tensorPow Y k)
  | 0, _ => 𝟙 (𝟙_ C)
  | k + 1, f => tensorPowMapFin k (fun i => f i.castSucc) ⊗ₘ f (Fin.last k)

/-- `(g_0 ⊗ ... ⊗ g_{k-1}) ∘ (f_0 ⊗ ... ⊗ f_{k-1}) = (g_0 ∘ f_0) ⊗ ... ⊗ (g_{k-1} ∘ f_{k-1})`. -/
theorem tensorPowToFin_comp_finToTensorPow {X Z : C} :
    ∀ (k : ℕ) {Y : Fin k → C} (f : ∀ i, X ⟶ Y i) (g : ∀ i, Y i ⟶ Z),
      tensorPowToFin k f ≫ finToTensorPow k g = tensorPowMapFin k (fun i => f i ≫ g i)
  | 0, _, _, _ => Category.comp_id _
  | k + 1, _, f, g => by
    show (tensorPowToFin k (fun i => f i.castSucc) ⊗ₘ f (Fin.last k)) ≫
        (finToTensorPow k (fun i => g i.castSucc) ⊗ₘ g (Fin.last k)) =
      tensorPowMapFin k (fun i => f i.castSucc ≫ g i.castSucc) ⊗ₘ (f (Fin.last k) ≫ g (Fin.last k))
    rw [tensorHom_comp_tensorHom, tensorPowToFin_comp_finToTensorPow k]

/-- `(f_0 ⊗ ... ⊗ f_{k-1}) ∘ g^{⊗k} = (f_0 ∘ g) ⊗ ... ⊗ (f_{k-1} ∘ g)`. -/
theorem tensorPowMap_comp_tensorPowToFin {X X' : C} (g : X ⟶ X') :
    ∀ (k : ℕ) {Y : Fin k → C} (f : ∀ i, X' ⟶ Y i),
      tensorPowMap g k ≫ tensorPowToFin k f = tensorPowToFin k (fun i => g ≫ f i)
  | 0, _, _ => Category.comp_id _
  | k + 1, _, f => by
    show (tensorPowMap g k ⊗ₘ g) ≫ (tensorPowToFin k (fun i => f i.castSucc) ⊗ₘ f (Fin.last k)) =
      tensorPowToFin k (fun i => g ≫ f i.castSucc) ⊗ₘ (g ≫ f (Fin.last k))
    rw [tensorHom_comp_tensorHom, tensorPowMap_comp_tensorPowToFin g k]

/-- **The last factor of a family**: for the family `(T_0, ..., T_{k-1}, a)`, `Fin.snoc T a`,
`f(T_0) ⊗ ... ⊗ f(T_{k-1}) ⊗ f(a) = (f(T_0) ⊗ ... ⊗ f(T_{k-1})) ⊗ f(a)`. -/
theorem tensorPowMapFin_snoc {α : Type*} {X Y : C} (f : α → (X ⟶ Y)) (k : ℕ) (T : Fin k → α)
    (a : α) :
    (tensorPowMapFin (k + 1) fun i => f (Fin.snoc (α := fun _ => α) T a i)) =
      (tensorPowMapFin k fun i => f (T i)) ⊗ₘ f a := by
  show (tensorPowMapFin k fun i => f (Fin.snoc (α := fun _ => α) T a i.castSucc)) ⊗ₘ
    f (Fin.snoc (α := fun _ => α) T a (Fin.last k)) = _
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

end Comonoids

/-- **Trees of depth `j`** (Paper III, Section 8.6): a leaf at depth `0`; at depth `j + 1`, a
list `(T_1, ..., T_k)`, `k ≥ 0`, of trees of depth `j`, as a family indexed by `Fin k`. These are
the trees of depth `j` of `ListTree` (`ProofNets/Trees.lean`), formalised a second time with the
depth in the type; the two agree by `DepthTree.equivListTree`
(`Lists/AtOne/Cfg/Logic/TreeShapes.lean`). -/
def DepthTree : ℕ → Type
  | 0 => Unit
  | j + 1 => (k : ℕ) × (Fin k → DepthTree j)

namespace DepthTree

open Comonoids

/-- **The object of a tree**, `X` at each leaf: the paper's `A^{⊗|T|}` up to unitors and
bracketing, `X` for a leaf and the tensor of the objects of `T_1, ..., T_k` for
`(T_1, ..., T_k)`. -/
def obj (X : C) : (j : ℕ) → DepthTree j → C
  | 0, _ => X
  | j + 1, T => finTensor T.1 (fun i => obj X j (T.2 i))

attribute [local instance] ComonObj.instTensorUnit

/-- **The point of a tree**, `u` at each leaf: the paper's `u^{⊗|T|}` up to unitors and
bracketing, `u` for a leaf and `(u^{⊗T_1} ⊗ ... ⊗ u^{⊗T_k}) ∘ δ^{(k)}` for `(T_1, ..., T_k)`,
with the comonoid `(I, id_I, λ⁻¹)`. -/
def point {X : C} (u : 𝟙_ C ⟶ X) : (j : ℕ) → (T : DepthTree j) → (𝟙_ C ⟶ obj X j T)
  | 0, _ => u
  | j + 1, T => comulPow (𝟙_ C) T.1 ≫ tensorPowToFin T.1 (fun i => point u j (T.2 i))

end DepthTree

end Contraction
