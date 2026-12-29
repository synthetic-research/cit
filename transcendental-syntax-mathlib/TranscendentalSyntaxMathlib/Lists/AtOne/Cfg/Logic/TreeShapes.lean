import TranscendentalSyntaxMathlib.Algebra.CopySymmetries
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.MergingTrees
import TranscendentalSyntaxMathlib.ProofNets.Trees

/-!
# Trees of one shape

Paper III (Logic) at main 63647c06, Section 8.6, the paragraph before Lemma 8.35 (LOG-471), for
`Sym` infinite and every object `P` over at most one symbol in place of the object of an atom, as
in `Lists/AtOne/Cfg/MergingTrees.lean`.

* **The trees of depth `j`, twice**: those of `Algebra/DepthTrees.lean` are those of
  `ProofNets/Trees.lean` of depth `j` (`DepthTree.equivListTree`, through `DepthTree.toListTree`
  and `DepthTree.ofListTree`), with the same numbers of leaves (`DepthTree.leaves`,
  `DepthTree.leaves_toListTree`, `DepthTree.leaves_ofListTree`).
* **Factors reordered between `Q_k` and `J_k`**: as `J_k` is invariant under the symmetries and so
  is `Q_k` (`Algebra/CopySymmetries.lean`),
  `J_k ∘ (g_{σ(0)} ⊗ ... ⊗ g_{σ(k-1)}) ∘ Q_k = J_k ∘ (g_0 ⊗ ... ⊗ g_{k-1}) ∘ Q_k` for every family
  `J` that merges copies (`KarCfg.IsMerging.splitPow_comp_tensorPowMapFin_perm`).
* **Trees of one shape**: for `T = (T_1, ..., T_k)`,
  `J_T ∘ Q_T = J_k ∘ (J_{T_1} ∘ Q_{T_1} ⊗ ... ⊗ J_{T_k} ∘ Q_{T_k}) ∘ Q_k`
  (`KarCfg.treeSplit_comp_treeMerge_succ`); so, by induction on the depth,
  `J_{T'} ∘ Q_{T'} = J_T ∘ Q_T` for every reordering `T'` of `T`
  (`KarCfg.treeSplit_comp_treeMerge_of_reorder`, `KarCfg.treeSplit_comp_treeMerge_of_sameShape`),
  which the paper's `J_{T'} = J_T ∘ π` and `Q_{T'} = π⁻¹ ∘ Q_T` give.

Not proved here: `J_{T'} = J_T ∘ π` and `Q_{T'} = π⁻¹ ∘ Q_T` themselves, which need the symmetries
between the objects of two trees, bracketed differently.

Package declarations used: `CofreeCommComon`, `CofreeCommComon.X`, `Comonoids.tensorPow` (from
`Algebra/CofreeComonoids.lean`); `CofreeCommComon.splitPow` (from `Algebra/CofreeCopies.lean`);
`CofreeCommComon.splitPow_comp_symmetry`, `Comonoids.tensorPowMapFin_comp_symmetry` (from
`Algebra/CopySymmetries.lean`); `Comonoids.finToTensorPow`, `Comonoids.tensorPowMapFin`,
`Comonoids.tensorPowToFin`, `Comonoids.tensorPowToFin_comp_finToTensorPow`, `DepthTree` (from
`Algebra/DepthTrees.lean`); `KarCfg.AtMostOneSymbol` (from `Lists/AtOne/Cfg/CofreeComonoids.lean`);
`KarCfg` (from `Lists/AtOne/Cfg/Karoubi.lean`); `KarCfg.IsMerging`, `KarCfg.IsMerging.symmetry_comp`
(from `Lists/AtOne/Cfg/MergingCopies.lean`); `KarCfg.expPowCofree`, `KarCfg.expPowMerge`,
`KarCfg.isMerging_expPowMerge`, `KarCfg.treeMerge`, `KarCfg.treeSplit` (from
`Lists/AtOne/Cfg/MergingTrees.lean`); `ListTree`, `ListTree.HasDepth`, `ListTree.HasDepth.leaf`,
`ListTree.HasDepth.node`, `ListTree.Reorder`, `ListTree.Reorder.hasDepth`, `ListTree.Reorder.node`,
`ListTree.SameShape`, `ListTree.hasDepth_node_iff`, `ListTree.leaf`, `ListTree.leaves`,
`ListTree.leavesList`, `ListTree.leavesList_eq`, `ListTree.node`, `ListTree.node.inj` (from
`ProofNets/Trees.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open CategoryTheory TranscendentalSyntax.ProofNets

namespace DepthTree

/-- **The tree of `ListTree`** of a tree of depth `j`: a leaf for a leaf, and the list of the trees
of `T_1, ..., T_k` for `(T_1, ..., T_k)`. -/
def toListTree : (j : ℕ) → DepthTree j → ListTree
  | 0, _ => ListTree.leaf
  | j + 1, T => ListTree.node (List.ofFn fun i => toListTree j (T.2 i))

/-- The tree of `ListTree` of a tree of depth `j` has depth `j`. -/
theorem hasDepth_toListTree : ∀ (j : ℕ) (T : DepthTree j), (toListTree j T).HasDepth j
  | 0, _ => ListTree.HasDepth.leaf
  | j + 1, T => ListTree.HasDepth.node fun t ht => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact hasDepth_toListTree j (T.2 i)

/-- Trees of depth `j` with the same tree of `ListTree` are equal. -/
theorem toListTree_injective : ∀ (j : ℕ) (T T' : DepthTree j),
    toListTree j T = toListTree j T' → T = T'
  | 0, _, _, _ => rfl
  | j + 1, T, T', h => by
    obtain ⟨k, c⟩ := T
    obtain ⟨k', c'⟩ := T'
    have h' : (List.ofFn fun i => toListTree j (c i)) = List.ofFn fun i => toListTree j (c' i) :=
      ListTree.node.inj h
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj (List.ofFn_inj'.mp h')
    have hc' : c = c' :=
      funext fun i => toListTree_injective j _ _ (congrFun (eq_of_heq hc) i)
    rw [hc']

/-- **The tree of depth `j`** of a tree of `ListTree` of depth `j`. -/
def ofListTree : (j : ℕ) → (T : ListTree) → T.HasDepth j → DepthTree j
  | 0, _, _ => ()
  | _ + 1, ListTree.leaf, h => nomatch h
  | j + 1, ListTree.node ts, h => ⟨ts.length, fun i =>
    ofListTree j ts[i] (ListTree.hasDepth_node_iff.mp h _ (List.getElem_mem i.isLt))⟩

/-- The tree of `ListTree` of the tree of depth `j` of `T` is `T`. -/
theorem toListTree_ofListTree : ∀ (j : ℕ) (T : ListTree) (h : T.HasDepth j),
    toListTree j (ofListTree j T h) = T
  | 0, _, h => by
    cases h
    rfl
  | _ + 1, ListTree.leaf, h => nomatch h
  | j + 1, ListTree.node ts, h => by
    show ListTree.node (List.ofFn fun i => toListTree j (ofListTree j ts[i] _)) = ListTree.node ts
    conv_rhs => rw [← List.ofFn_getElem (xs := ts)]
    congr 2
    funext i
    exact toListTree_ofListTree j ts[i] _

/-- **The trees of depth `j` are those of `ListTree`** of depth `j`. -/
def equivListTree (j : ℕ) : DepthTree j ≃ {T : ListTree // T.HasDepth j} where
  toFun T := ⟨toListTree j T, hasDepth_toListTree j T⟩
  invFun T := ofListTree j T.1 T.2
  left_inv T := toListTree_injective j _ T (toListTree_ofListTree j _ _)
  right_inv T := Subtype.ext (toListTree_ofListTree j T.1 T.2)

/-- **The number of leaves** `|T|` of a tree of depth `j`: `1` for a leaf, and the sum over the
children for `(T_1, ..., T_k)`. -/
def leaves : (j : ℕ) → DepthTree j → ℕ
  | 0, _ => 1
  | j + 1, T => ∑ i, leaves j (T.2 i)

/-- The number of leaves of a tree of depth `j` is that of its tree of `ListTree`. -/
theorem leaves_toListTree : ∀ (j : ℕ) (T : DepthTree j), (toListTree j T).leaves = leaves j T
  | 0, _ => rfl
  | j + 1, T => by
    show ListTree.leavesList (List.ofFn fun i => toListTree j (T.2 i)) = ∑ i, leaves j (T.2 i)
    rw [ListTree.leavesList_eq, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => leaves_toListTree j (T.2 i)

/-- The number of leaves of the tree of depth `j` of `T` is that of `T`. -/
theorem leaves_ofListTree (j : ℕ) (T : ListTree) (h : T.HasDepth j) :
    leaves j (ofListTree j T h) = T.leaves := by
  rw [← leaves_toListTree, toListTree_ofListTree]

end DepthTree

namespace AtOne.KarCfg

open Idempotents Comonoids

variable {Sym : Type*} [Infinite Sym]

/-- **Reordering the factors between `Q_k` and `J_k`**: for a family `J` that merges copies,
`J_k ∘ (g_{σ(0)} ⊗ ... ⊗ g_{σ(k-1)}) ∘ Q_k = J_k ∘ (g_0 ⊗ ... ⊗ g_{k-1}) ∘ Q_k`. -/
theorem IsMerging.splitPow_comp_tensorPowMapFin_perm {B : KarCfg Sym} {D : CofreeCommComon B}
    {J : ∀ n : ℕ, tensorPow B n ⟶ D.X} (hJ : IsMerging D J) (k : ℕ) (g : Fin k → (B ⟶ B))
    (σ : Equiv.Perm (Fin k)) :
    D.splitPow k ≫ tensorPowMapFin k (fun i => g (σ i)) ≫ J k =
      D.splitPow k ≫ tensorPowMapFin k g ≫ J k := by
  conv_rhs => rw [← hJ.symmetry_comp k σ.symm, ← Category.assoc (tensorPowMapFin k g),
    tensorPowMapFin_comp_symmetry, Category.assoc, ← Category.assoc (D.splitPow k),
    CofreeCommComon.splitPow_comp_symmetry]
  simp only [Equiv.symm_symm]

variable (P : KarCfg Sym) (hP : P.AtMostOneSymbol)

/-- **`J_T ∘ Q_T` at a node**: for `T = (T_1, ..., T_k)`,
`J_T ∘ Q_T = J_k ∘ (J_{T_1} ∘ Q_{T_1} ⊗ ... ⊗ J_{T_k} ∘ Q_{T_k}) ∘ Q_k`. -/
theorem treeSplit_comp_treeMerge_succ (j : ℕ) (T : DepthTree (j + 1)) :
    treeSplit P hP (j + 1) T ≫ treeMerge P hP (j + 1) T =
      (expPowCofree P hP j).splitPow T.1 ≫
        (tensorPowMapFin T.1 fun i => treeSplit P hP j (T.2 i) ≫ treeMerge P hP j (T.2 i)) ≫
          expPowMerge P hP j T.1 := by
  show ((expPowCofree P hP j).splitPow T.1 ≫
      tensorPowToFin T.1 (fun i => treeSplit P hP j (T.2 i))) ≫
        (finToTensorPow T.1 (fun i => treeMerge P hP j (T.2 i)) ≫ expPowMerge P hP j T.1) = _
  rw [Category.assoc, ← Category.assoc (tensorPowToFin T.1 _), tensorPowToFin_comp_finToTensorPow]

/-- **Trees of the same shape give the same composite**: `J_{T'} ∘ Q_{T'} = J_T ∘ Q_T` when the
trees of `ListTree` of `T` and `T'` are reorderings of each other, by induction on the depth. -/
theorem treeSplit_comp_treeMerge_of_sameShape : ∀ {j : ℕ} {T T' : DepthTree j},
    (DepthTree.toListTree j T).SameShape (DepthTree.toListTree j T') →
      treeSplit P hP j T ≫ treeMerge P hP j T = treeSplit P hP j T' ≫ treeMerge P hP j T'
  | 0, _, _, _ => rfl
  | j + 1, T, T', h => by
    rw [treeSplit_comp_treeMerge_succ, treeSplit_comp_treeMerge_succ]
    obtain ⟨k, c⟩ := T
    obtain ⟨k', c'⟩ := T'
    obtain ⟨r⟩ := h
    change ListTree.Reorder (ListTree.node (List.ofFn fun i => DepthTree.toListTree j (c i)))
      (ListTree.node (List.ofFn fun i => DepthTree.toListTree j (c' i))) at r
    cases r with
    | node τ rs =>
      have hk : k = k' := Fin.equiv_iff_eq.mp
        ⟨(finCongr List.length_ofFn).symm.trans (τ.trans (finCongr List.length_ofFn))⟩
      subst hk
      let e : Equiv.Perm (Fin k) :=
        (finCongr List.length_ofFn).symm.trans (τ.trans (finCongr List.length_ofFn))
      have hr : ∀ i, (DepthTree.toListTree j (c i)).SameShape
          (DepthTree.toListTree j (c' (e i))) := fun i => by
        have r' := rs ((finCongr List.length_ofFn).symm i)
          (τ ((finCongr List.length_ofFn).symm i)) rfl
        simp only [Fin.getElem_fin, List.getElem_ofFn] at r'
        exact ⟨r'⟩
      have hc : (fun i => treeSplit P hP j (c i) ≫ treeMerge P hP j (c i)) =
          fun i => treeSplit P hP j (c' (e i)) ≫ treeMerge P hP j (c' (e i)) :=
        funext fun i => treeSplit_comp_treeMerge_of_sameShape (hr i)
      dsimp only
      rw [hc]
      exact (isMerging_expPowMerge P hP j).splitPow_comp_tensorPowMapFin_perm k
        (fun i => treeSplit P hP j (c' i) ≫ treeMerge P hP j (c' i)) e

/-- **Trees of one shape, on `ListTree`**: `J_{T'} ∘ Q_{T'} = J_T ∘ Q_T` for every reordering `T'`
of a tree `T` of depth `j`, which has depth `j` too (`ListTree.Reorder.hasDepth`), with the `J_T`
and `Q_T` of their trees of depth `j`. -/
theorem treeSplit_comp_treeMerge_of_reorder {j : ℕ} {T T' : ListTree} (r : T.Reorder T')
    (h : T.HasDepth j) :
    treeSplit P hP j (DepthTree.ofListTree j T h) ≫
        treeMerge P hP j (DepthTree.ofListTree j T h) =
      treeSplit P hP j (DepthTree.ofListTree j T' (r.hasDepth h)) ≫
        treeMerge P hP j (DepthTree.ofListTree j T' (r.hasDepth h)) := by
  apply treeSplit_comp_treeMerge_of_sameShape
  rw [DepthTree.toListTree_ofListTree, DepthTree.toListTree_ofListTree]
  exact ⟨r⟩

end AtOne.KarCfg

end Contraction
