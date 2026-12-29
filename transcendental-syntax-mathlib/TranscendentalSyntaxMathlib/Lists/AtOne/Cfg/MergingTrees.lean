import TranscendentalSyntaxMathlib.Algebra.DepthTrees
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.MergingCopies

/-!
# The trees of merged copies

Paper III (Logic) at main 63647c06, Section 8.6, the paragraph before Lemma 8.35 (LOG-471), on
series at 1 in one set of symbols `Sym`, for `Sym` infinite. For every object `P` over at most
one symbol, in place of the object `A` of an atom: `B_j := !^j P` (`KarCfg.expPow`), with the
cofree comonoids of `KarCfg.cofree`, those of the free exponential `KarCfg.expFunctor` of
Corollary 8.8, and the family `J^{B_j}_k` that merges copies (`KarCfg.expPowMerge`, Lemma 8.34),
which is unique (`KarCfg.IsMerging.unique`).

* **The trees** (`KarCfg.treeMerge`, `KarCfg.treeSplit`): for a tree `T = (T_1, ..., T_k)` of depth
  `j + 1` (`DepthTree`, `Algebra/DepthTrees.lean`),
  `J_T := J^{B_j}_k ∘ (J_{T_1} ⊗ ... ⊗ J_{T_k})` and `Q_T := (Q_{T_1} ⊗ ... ⊗ Q_{T_k}) ∘ Q^{B_j}_k`,
  between the object of the tree (`DepthTree.obj`), the paper's `A^{⊗|T|}` up to unitors and
  bracketing, and `B_{j+1}`; for a leaf, `J_T := Q_T := id_P`.
* **The two identities**: `Σ_T J_T ∘ Q_T = id_{B_j}`, summed over the trees of depth `j`
  (`KarCfg.sum_treeSplit_comp_treeMerge`), by induction on `j` from `Σ_k J_k ∘ Q_k = id`; and
  `Q_T ∘ u_j = u^{⊗|T|}` (`KarCfg.expPowPoint_comp_treeSplit`) for a point `u` of `P`, with
  `u_0 := u` and `u_{j+1} := (u_j)^!` (`KarCfg.expPowPoint`) and the point of the tree
  (`DepthTree.point`), the paper's `u^{⊗|T|}` up to unitors and bracketing, from
  `Q_k ∘ v^! = v^{⊗k} ∘ δ^{(k)}`.
* **Sums** in Kar(Cfg) over a sigma type, a product and along an equivalence (`KarCfg.sum_sigma`,
  `KarCfg.sum_prod`, `KarCfg.sum_equiv`), over a type with one element (`KarCfg.sum_unique`), and
  over the families indexed by `Fin (k + 1)` (`KarCfg.sum_fin_succ`). So the sum over the families
  `T : Fin k → α` of `h(T_0) ⊗ ... ⊗ h(T_{k-1})` is `(Σ_a h(a))^{⊗k}`
  (`KarCfg.sum_tensorPowMapFin`).

The identities serve the proofs of Theorem 8.36, Proposition 8.38 and Lemma A.13, and Lemma 8.44
extends them to the trees of a formula.

The reorderings of a tree with their permutations of the leaves, and the groups `G_T`, are on the
trees of `ProofNets/Trees.lean` (`ListTree.Reorder`, `ListTree.Reorder.perm`,
`ListTree.reorderGroup`), which `DepthTree` formalises a second time; the two agree, and
`J_{T'} = J_T ∘ π_r`, `Q_{T'} = π_{r'} ∘ Q_T` and `J_{T'} ∘ Q_{T'} = J_T ∘ Q_T` for a reordering `r`
and its reverse `r'`, by `Cfg/Logic/TreeShapes.lean`. Not proved here: that `π_r` is the paper's
`π` and `π_{r'}` its inverse; that the object and the point of a tree are `P^{⊗|T|}` and
`u^{⊗|T|}` up to unitors and bracketing; and that the symmetries of
`Algebra/TensorPowSymmetries.lean` are the paper's, so that `P_n` is the paper's
(`Cfg/MergingCopies.lean`).

Package declarations used: `CofreeCommComon`, `Comonoids.comulPow`, `Comonoids.tensorPow`,
`Comonoids.tensorPowMap`, `Comonoids.tensorPowMap_id` (from `Algebra/CofreeComonoids.lean`);
`CofreeCommComon.promotion_comp_splitPow`, `CofreeCommComon.splitPow` (from
`Algebra/CofreeCopies.lean`); `Comonoids.finToTensorPow`, `Comonoids.tensorPowMapFin`,
`Comonoids.tensorPowMap_comp_tensorPowToFin`, `Comonoids.tensorPowToFin`,
`Comonoids.tensorPowToFin_comp_finToTensorPow`, `DepthTree`, `DepthTree.obj`, `DepthTree.point`
(from `Algebra/DepthTrees.lean`); `CofreeCommComon.promotion` (from `Algebra/FreeExponential.lean`);
the field `Logic.Prog.Hom.series`, `Logic.Prog.hom_ext` (from `ExecutionRules/Category.lean`);
`KarCfg.AtMostOneSymbol`, `KarCfg.cofree`, `KarCfg.expFunctor` (from
`Lists/AtOne/Cfg/CofreeComonoids.lean`); `KarCfg`, `KarCfg.comp_sum`, `KarCfg.sum`,
`KarCfg.sum_comp`, `KarCfg.sum_tensorHom`, `KarCfg.tensorHom_sum` (from
`Lists/AtOne/Cfg/Karoubi.lean`); `KarCfg.IsMerging`, `KarCfg.IsMerging.sum_splitPow_comp`,
`KarCfg.exists_isMerging` (from `Lists/AtOne/Cfg/MergingCopies.lean`); `CfgSeries.tsum_prod`,
`CfgSeries.tsum_sigma` (from `Lists/AtOne/Cfg/Product.lean`); `SortedCfgSeries.ext`,
`SortedCfgSeries.val` (from `Lists/AtOne/Cfg/Rules.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne.KarCfg

open CategoryTheory MonoidalCategory Idempotents Contraction.Comonoids Contraction.Logic

universe u

variable {Sym : Type u}

section Sums

variable {P Q : KarCfg Sym}

/-- **A sum over a sigma type** is the sum of the sums over its fibres. -/
theorem sum_sigma {ι : Type*} {κ : ι → Type*} (f : (Σ i, κ i) → (P ⟶ Q)) :
    sum f = sum fun i => sum fun k => f ⟨i, k⟩ :=
  Karoubi.hom_ext _ _ (InducedCategory.hom_ext (Prog.hom_ext (SortedCfgSeries.ext
    (CfgSeries.tsum_sigma fun p => (f p).f.hom.series.val))))

/-- **A sum over a product** is the sum of the sums over the second factor. -/
theorem sum_prod {ι κ : Type*} (f : ι × κ → (P ⟶ Q)) :
    sum f = sum fun i => sum fun k => f (i, k) :=
  Karoubi.hom_ext _ _ (InducedCategory.hom_ext (Prog.hom_ext (SortedCfgSeries.ext
    (CfgSeries.tsum_prod fun p => (f p).f.hom.series.val))))

/-- **A sum along an equivalence** of the index types is the same sum. -/
theorem sum_equiv {ι κ : Type*} (e : ι ≃ κ) (f : κ → (P ⟶ Q)) :
    (sum fun i => f (e i)) = sum f :=
  Karoubi.hom_ext _ _ (InducedCategory.hom_ext (Prog.hom_ext (SortedCfgSeries.ext
    (e.tsum_eq fun k => (f k).f.hom.series.val))))

/-- **A sum over a type with one element** is its term. -/
theorem sum_unique {ι : Type*} [Unique ι] (f : ι → (P ⟶ Q)) : sum f = f default :=
  Karoubi.hom_ext _ _ (InducedCategory.hom_ext (Prog.hom_ext (SortedCfgSeries.ext
    (tsum_eq_single default fun i hi => absurd (Unique.eq_default i) hi))))

/-- **A sum over the families indexed by `Fin (k + 1)`** is the sum over the last member `a` of
the sums over the families `T` indexed by `Fin k`, of the families `Fin.snoc T a`. -/
theorem sum_fin_succ {α : Type*} (k : ℕ) (F : (Fin (k + 1) → α) → (P ⟶ Q)) :
    sum F = sum fun a : α => sum fun T : Fin k → α => F (Fin.snoc (α := fun _ => α) T a) := by
  rw [← sum_equiv (Fin.snocEquiv fun _ => α) F, sum_prod]
  rfl

/-- **`Σ_T h(T_0) ⊗ ... ⊗ h(T_{k-1}) = (Σ_a h(a))^{⊗k}`**, summed over the families
`T : Fin k → α`, as the tensor product keeps sums in each argument. -/
theorem sum_tensorPowMapFin [Infinite Sym] {α : Type*} (h : α → (P ⟶ Q)) :
    ∀ k : ℕ, (sum fun T : Fin k → α => tensorPowMapFin k fun i => h (T i)) =
      tensorPowMap (sum h) k
  | 0 => by
    rw [sum_unique]
    rfl
  | k + 1 => by
    rw [sum_fin_succ]
    show (sum fun a : α => sum fun T : Fin k → α =>
        (tensorPowMapFin k fun i => h (Fin.snoc (α := fun _ => α) T a i.castSucc)) ⊗ₘ
          h (Fin.snoc (α := fun _ => α) T a (Fin.last k))) = tensorPowMap (sum h) k ⊗ₘ sum h
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← sum_tensorHom]
    rw [← tensorHom_sum, sum_tensorPowMapFin h k]

end Sums

section Trees

variable [Infinite Sym]

/-- **`B_j := !^j P`** for an object `P` over at most one symbol, with the free exponential
`KarCfg.expFunctor` (Corollary 8.8): `B_0 := P` and `B_{j+1} := !B_j`. -/
noncomputable def expPow (P : KarCfg Sym) (hP : P.AtMostOneSymbol) :
    ℕ → ObjectProperty.FullSubcategory (AtMostOneSymbol (Sym := Sym))
  | 0 => ⟨P, hP⟩
  | j + 1 => expFunctor.obj (expPow P hP j)

variable (P : KarCfg Sym) (hP : P.AtMostOneSymbol)

/-- **The cofree comonoid on `B_j`** (`KarCfg.cofree`), carried by `B_{j+1}`. -/
noncomputable abbrev expPowCofree (j : ℕ) : CofreeCommComon (expPow P hP j).obj :=
  cofree _ (expPow P hP j).property

/-- **`J^{B_j}_n : B_j^{⊗n} → B_{j+1}`**, a family that merges copies (Lemma 8.34,
`KarCfg.exists_isMerging`); it is unique (`KarCfg.IsMerging.unique`). -/
noncomputable def expPowMerge (j n : ℕ) :
    tensorPow (expPow P hP j).obj n ⟶ (expPow P hP (j + 1)).obj :=
  (exists_isMerging _ (expPow P hP j).property (expPowCofree P hP j)).choose n

/-- `J^{B_j}` merges copies. -/
theorem isMerging_expPowMerge (j : ℕ) : IsMerging (expPowCofree P hP j) (expPowMerge P hP j) :=
  (exists_isMerging _ (expPow P hP j).property (expPowCofree P hP j)).choose_spec

/-- **`J_T : P^{⊗|T|} → B_j`** for a tree `T` of depth `j`: `id_P` for a leaf, and
`J^{B_j}_k ∘ (J_{T_1} ⊗ ... ⊗ J_{T_k})` for `T = (T_1, ..., T_k)` of depth `j + 1`. -/
noncomputable def treeMerge : (j : ℕ) → (T : DepthTree j) →
    (DepthTree.obj P j T ⟶ (expPow P hP j).obj)
  | 0, _ => 𝟙 P
  | j + 1, T => finToTensorPow T.1 (fun i => treeMerge j (T.2 i)) ≫ expPowMerge P hP j T.1

/-- **`Q_T : B_j → P^{⊗|T|}`** for a tree `T` of depth `j`: `id_P` for a leaf, and
`(Q_{T_1} ⊗ ... ⊗ Q_{T_k}) ∘ Q^{B_j}_k` for `T = (T_1, ..., T_k)` of depth `j + 1`. -/
noncomputable def treeSplit : (j : ℕ) → (T : DepthTree j) →
    ((expPow P hP j).obj ⟶ DepthTree.obj P j T)
  | 0, _ => 𝟙 P
  | j + 1, T =>
    (expPowCofree P hP j).splitPow T.1 ≫ tensorPowToFin T.1 (fun i => treeSplit j (T.2 i))

/-- **`Σ_T J_T ∘ Q_T = id_{B_j}`**, summed over the trees of depth `j`: by induction on `j`,
`Σ_T J_T ∘ Q_T = Σ_k J_k ∘ (Σ_{T'} J_{T'} ∘ Q_{T'})^{⊗k} ∘ Q_k = Σ_k J_k ∘ Q_k = id`. -/
theorem sum_treeSplit_comp_treeMerge : ∀ j : ℕ,
    (sum fun T : DepthTree j => treeSplit P hP j T ≫ treeMerge P hP j T) =
      𝟙 (expPow P hP j).obj
  | 0 => by
    show (sum fun T : Unit => treeSplit P hP 0 T ≫ treeMerge P hP 0 T) = 𝟙 P
    rw [sum_unique]
    exact Category.comp_id _
  | j + 1 => by
    have e : ∀ k : ℕ, (sum fun T : Fin k → DepthTree j =>
        ((expPowCofree P hP j).splitPow k ≫ tensorPowToFin k (fun i => treeSplit P hP j (T i))) ≫
          (finToTensorPow k (fun i => treeMerge P hP j (T i)) ≫ expPowMerge P hP j k)) =
        (expPowCofree P hP j).splitPow k ≫ expPowMerge P hP j k := fun k => by
      have e₁ : ∀ T : Fin k → DepthTree j,
          ((expPowCofree P hP j).splitPow k ≫
              tensorPowToFin k (fun i => treeSplit P hP j (T i))) ≫
            (finToTensorPow k (fun i => treeMerge P hP j (T i)) ≫ expPowMerge P hP j k) =
          (expPowCofree P hP j).splitPow k ≫
            (tensorPowMapFin k fun i => treeSplit P hP j (T i) ≫ treeMerge P hP j (T i)) ≫
              expPowMerge P hP j k := fun T => by
        rw [Category.assoc, ← Category.assoc (tensorPowToFin k _),
          tensorPowToFin_comp_finToTensorPow]
      rw [congrArg sum (funext e₁), ← comp_sum, ← sum_comp,
        sum_tensorPowMapFin (fun T => treeSplit P hP j T ≫ treeMerge P hP j T) k,
        sum_treeSplit_comp_treeMerge j, tensorPowMap_id, Category.id_comp]
    show (sum fun T : (k : ℕ) × (Fin k → DepthTree j) =>
        ((expPowCofree P hP j).splitPow T.1 ≫
            tensorPowToFin T.1 (fun i => treeSplit P hP j (T.2 i))) ≫
          (finToTensorPow T.1 (fun i => treeMerge P hP j (T.2 i)) ≫ expPowMerge P hP j T.1)) = _
    rw [sum_sigma, congrArg sum (funext e)]
    exact (isMerging_expPowMerge P hP j).sum_splitPow_comp

attribute [local instance] ComonObj.instTensorUnit

/-- **`u_j : I → B_j`** for a point `u` of `P`: `u_0 := u` and `u_{j+1} := (u_j)^!`, the
promotion (`CofreeCommComon.promotion`). -/
noncomputable def expPowPoint (u : 𝟙_ (KarCfg Sym) ⟶ P) :
    (j : ℕ) → (𝟙_ (KarCfg Sym) ⟶ (expPow P hP j).obj)
  | 0 => u
  | j + 1 => (expPowCofree P hP j).promotion (expPowPoint u j)

/-- **`Q_T ∘ u_j = u^{⊗|T|}`** for a point `u` of `P` and a tree `T` of depth `j`, with the point
of the tree: by induction on `j`, from `Q_k ∘ v^! = v^{⊗k} ∘ δ^{(k)}`. -/
theorem expPowPoint_comp_treeSplit (u : 𝟙_ (KarCfg Sym) ⟶ P) :
    ∀ (j : ℕ) (T : DepthTree j), expPowPoint P hP u j ≫ treeSplit P hP j T = DepthTree.point u j T
  | 0, _ => Category.comp_id _
  | j + 1, T => by
    show (expPowCofree P hP j).promotion (expPowPoint P hP u j) ≫
        ((expPowCofree P hP j).splitPow T.1 ≫
          tensorPowToFin T.1 (fun i => treeSplit P hP j (T.2 i))) =
      comulPow (𝟙_ (KarCfg Sym)) T.1 ≫ tensorPowToFin T.1 (fun i => DepthTree.point u j (T.2 i))
    rw [← Category.assoc, CofreeCommComon.promotion_comp_splitPow, Category.assoc,
      tensorPowMap_comp_tensorPowToFin]
    exact congrArg (comulPow (𝟙_ (KarCfg Sym)) T.1 ≫ tensorPowToFin T.1 ·)
      (funext fun i => expPowPoint_comp_treeSplit u j (T.2 i))

end Trees

end Contraction.AtOne.KarCfg
