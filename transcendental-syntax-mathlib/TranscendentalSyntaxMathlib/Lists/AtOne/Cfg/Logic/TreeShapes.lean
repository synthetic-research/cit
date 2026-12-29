import TranscendentalSyntaxMathlib.Algebra.FamilySymmetries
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
* **The permutation of a reordering** (`DepthTree.reorderMap`): for a reordering `r` of a tree `T`
  of depth `j` into `T'`, the morphism `π_r` from the object of the tree of depth `j` of `T'` to
  that of `T` that moves each child of `T'` back to its place in `T`, by the reindexings of
  `Algebra/FamilySymmetries.lean`, with the children's `π` on the factors. It recurses on `r`, as
  `ListTree.Reorder.perm` does, with no casts: the children of a node of `ListTree` and those of
  its tree of depth `j` have the same indices. It is an isomorphism, as each reindexing of
  isomorphisms is one (`DepthTree.isIso_reorderMap`).
* **Trees of one shape**: `J_{T'} = J_T ∘ π_r` (`KarCfg.reorderMap_comp_treeMerge`), by induction
  on `r`, as `J_k` absorbs the reindexings (`KarCfg.IsMerging.familyReindex_comp`), and
  `π_r ∘ Q_{T'} = Q_T` (`KarCfg.treeSplit_comp_reorderMap`), as `Q_k` does. So
  `Q_{T'} = π_r⁻¹ ∘ Q_T`, the paper's form (`KarCfg.treeSplit_eq_comp_inv_reorderMap`), and
  `Q_{T'} = π_{r'} ∘ Q_T` for the reverse reordering `r'` of `T'` into `T`
  (`KarCfg.treeSplit_eq_comp_reorderMap_symm`); and `J_{T'} ∘ Q_{T'} = J_T ∘ Q_T`
  (`KarCfg.treeSplit_comp_treeMerge_of_reorder`).

Not proved here: that `π_r` is, up to unitors and bracketing, the symmetry of the inverse
`r.perm⁻¹ = r.symm.perm` of the permutation of the leaves (`ListTree.Reorder.perm`,
`ListTree.Reorder.perm_symm`): it puts at each place `p` of `T` the factor at place `r.perm p` of
`T'`, which needs the objects of the trees flattened to tensor powers; and that `π_r⁻¹` is `π_{r'}`,
which needs the reindexings to compose as the bijections do, as they do in a symmetric category such
as Kar(Cfg), and which the paper does not use.

Package declarations used: `CofreeCommComon`, `CofreeCommComon.X`, `Comonoids.tensorPow` (from
`Algebra/CofreeComonoids.lean`); `Comonoids.finToTensorPow`, `DepthTree`, `DepthTree.obj` (from
`Algebra/DepthTrees.lean`); `CofreeCommComon.splitPow_comp_familyReindex`,
`Comonoids.familyReindex`, `Comonoids.familyReindex_comp_finToTensorPow`,
`Comonoids.isIso_familyReindex` (from `Algebra/FamilySymmetries.lean`); `KarCfg.AtMostOneSymbol`
(from `Lists/AtOne/Cfg/CofreeComonoids.lean`); `KarCfg` (from `Lists/AtOne/Cfg/Karoubi.lean`);
`KarCfg.IsMerging`, `KarCfg.IsMerging.symmetry_comp` (from `Lists/AtOne/Cfg/MergingCopies.lean`);
`KarCfg.expPowCofree`, `KarCfg.isMerging_expPowMerge`, `KarCfg.treeMerge`, `KarCfg.treeSplit` (from
`Lists/AtOne/Cfg/MergingTrees.lean`); `ListTree`, `ListTree.HasDepth`, `ListTree.HasDepth.leaf`,
`ListTree.HasDepth.node`, `ListTree.Reorder`, `ListTree.Reorder.hasDepth`, `ListTree.Reorder.leaf`,
`ListTree.Reorder.node`, `ListTree.Reorder.symm`, `ListTree.hasDepth_node_iff`, `ListTree.leaf`,
`ListTree.leaves`, `ListTree.leavesList`, `ListTree.leavesList_eq`, `ListTree.node`,
`ListTree.node.inj` (from `ProofNets/Trees.lean`).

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

section Reorder

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- **The permutation `π_r` of a reordering**: for a reordering `r` of `T` into `T'` and `T` of
depth `j`, the morphism from the object of the tree of depth `j` of `T'` to that of `T` that, at
each node, moves child `b` of `T'` back to its place `τ⁻¹ b` in `T` (`Comonoids.familyReindex`),
with the children's `π` on the factors; the identity at a leaf. -/
def reorderMap (X : C) : {T T' : ListTree} → (r : T.Reorder T') → {j : ℕ} →
    (h : T.HasDepth j) → (obj X j (ofListTree j T' (r.hasDepth h)) ⟶ obj X j (ofListTree j T h))
  | _, _, .leaf, 0, _ => 𝟙 X
  | _, _, .leaf, _ + 1, h => nomatch h
  | _, _, .node _ _, 0, h => nomatch h
  | _, _, .node (ts := ts) (ts' := ts') τ rs, j + 1, h =>
    Comonoids.familyReindex ts'.length ts.length τ.symm (fun b a e =>
      reorderMap X (rs a b (by rw [← e, Equiv.apply_symm_apply]))
        (ListTree.hasDepth_node_iff.mp h _ (List.getElem_mem a.isLt)))

/-- **`π_r` is an isomorphism**, as each reindexing of isomorphisms is one. -/
theorem isIso_reorderMap (X : C) : ∀ {T T' : ListTree} (r : T.Reorder T') {j : ℕ}
    (h : T.HasDepth j), IsIso (reorderMap X r h)
  | _, _, .leaf, 0, _ => show IsIso (𝟙 X) from inferInstance
  | _, _, .leaf, _ + 1, h => nomatch h
  | _, _, .node _ _, 0, h => nomatch h
  | _, _, .node (ts := ts) (ts' := ts') τ rs, j + 1, h =>
    Comonoids.isIso_familyReindex ts'.length ts.length τ.symm _ fun b a e =>
      isIso_reorderMap X (rs a b (by rw [← e, Equiv.apply_symm_apply]))
        (ListTree.hasDepth_node_iff.mp h _ (List.getElem_mem a.isLt))

attribute [instance] isIso_reorderMap

end Reorder

end DepthTree

namespace AtOne.KarCfg

open Idempotents Comonoids

variable {Sym : Type*} [Infinite Sym]

/-- **`J_k` absorbs the reindexings**: for a family `J` that merges copies,
`J_n ∘ (h'_0 ⊗ ... ⊗ h'_{n-1}) ∘ familyReindex e f = J_m ∘ (h_0 ⊗ ... ⊗ h_{m-1})` when
`h'_b ∘ f a b = h_a`; the counts are equal, as `e` is a bijection. -/
theorem IsMerging.familyReindex_comp {B : KarCfg Sym} {D : CofreeCommComon B}
    {J : ∀ n : ℕ, tensorPow B n ⟶ D.X} (hJ : IsMerging D J) {m n : ℕ}
    {Y : Fin m → KarCfg Sym} {Z : Fin n → KarCfg Sym} (e : Fin m ≃ Fin n)
    (f : ∀ a b, e a = b → (Y a ⟶ Z b)) (h : ∀ a, Y a ⟶ B) (h' : ∀ b, Z b ⟶ B)
    (hf : ∀ a b e', f a b e' ≫ h' b = h a) :
    familyReindex m n e f ≫ finToTensorPow n h' ≫ J n = finToTensorPow m h ≫ J m := by
  obtain rfl : m = n := Fin.equiv_iff_eq.mp ⟨e⟩
  rw [← Category.assoc, familyReindex_comp_finToTensorPow m e f h h' hf, Category.assoc,
    hJ.symmetry_comp]

variable (P : KarCfg Sym) (hP : P.AtMostOneSymbol)

/-- **`J_{T'} = J_T ∘ π_r`** for a reordering `r` of a tree `T` of depth `j` into `T'`, by
induction on `r`, as `J_k` absorbs the reindexings. -/
theorem reorderMap_comp_treeMerge : ∀ {T T' : ListTree} (r : T.Reorder T') {j : ℕ}
    (h : T.HasDepth j),
    DepthTree.reorderMap P r h ≫ treeMerge P hP j (DepthTree.ofListTree j T h) =
      treeMerge P hP j (DepthTree.ofListTree j T' (r.hasDepth h))
  | _, _, .leaf, 0, _ => Category.id_comp _
  | _, _, .leaf, _ + 1, h => nomatch h
  | _, _, .node _ _, 0, h => nomatch h
  | _, _, .node (ts := ts) (ts' := ts') τ rs, j + 1, h =>
    (isMerging_expPowMerge P hP j).familyReindex_comp τ.symm _ _ _ fun b a e =>
      reorderMap_comp_treeMerge (rs a b (by rw [← e, Equiv.apply_symm_apply])) _

/-- **`π_r ∘ Q_{T'} = Q_T`** for a reordering `r` of a tree `T` of depth `j` into `T'`, by
induction on `r`, as splitting into copies absorbs the reindexings. -/
theorem treeSplit_comp_reorderMap : ∀ {T T' : ListTree} (r : T.Reorder T') {j : ℕ}
    (h : T.HasDepth j),
    treeSplit P hP j (DepthTree.ofListTree j T' (r.hasDepth h)) ≫ DepthTree.reorderMap P r h =
      treeSplit P hP j (DepthTree.ofListTree j T h)
  | _, _, .leaf, 0, _ => Category.comp_id _
  | _, _, .leaf, _ + 1, h => nomatch h
  | _, _, .node _ _, 0, h => nomatch h
  | _, _, .node (ts := ts) (ts' := ts') τ rs, j + 1, h => by
    refine (Category.assoc _ _ _).trans ?_
    exact (expPowCofree P hP j).splitPow_comp_familyReindex τ.symm _ _ _ fun b a e =>
      treeSplit_comp_reorderMap (rs a b (by rw [← e, Equiv.apply_symm_apply])) _

/-- **`Q_{T'} = π_{r'} ∘ Q_T`** for a reordering `r` of a tree `T` of depth `j` into `T'`, with
`r'` the reverse reordering of `T'` into `T` (`ListTree.Reorder.symm`). -/
theorem treeSplit_eq_comp_reorderMap_symm {T T' : ListTree} (r : T.Reorder T') {j : ℕ}
    (h : T.HasDepth j) :
    treeSplit P hP j (DepthTree.ofListTree j T' (r.hasDepth h)) =
      treeSplit P hP j (DepthTree.ofListTree j T h) ≫
        DepthTree.reorderMap P r.symm (r.hasDepth h) :=
  (treeSplit_comp_reorderMap P hP r.symm (r.hasDepth h)).symm

/-- **`Q_{T'} = π_r⁻¹ ∘ Q_T`** for a reordering `r` of a tree `T` of depth `j` into `T'`, the
paper's form, from `π_r ∘ Q_{T'} = Q_T`, as `π_r` is an isomorphism. -/
theorem treeSplit_eq_comp_inv_reorderMap {T T' : ListTree} (r : T.Reorder T') {j : ℕ}
    (h : T.HasDepth j) :
    treeSplit P hP j (DepthTree.ofListTree j T' (r.hasDepth h)) =
      treeSplit P hP j (DepthTree.ofListTree j T h) ≫ inv (DepthTree.reorderMap P r h) := by
  rw [← treeSplit_comp_reorderMap P hP r h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **Trees of one shape**: `J_{T'} ∘ Q_{T'} = J_T ∘ Q_T` for every reordering `T'` of a tree `T`
of depth `j`, which has depth `j` too (`ListTree.Reorder.hasDepth`), with the `J_T` and `Q_T` of
their trees of depth `j`: `J_{T'} ∘ Q_{T'} = J_T ∘ π_r ∘ Q_{T'} = J_T ∘ Q_T`. -/
theorem treeSplit_comp_treeMerge_of_reorder {j : ℕ} {T T' : ListTree} (r : T.Reorder T')
    (h : T.HasDepth j) :
    treeSplit P hP j (DepthTree.ofListTree j T h) ≫
        treeMerge P hP j (DepthTree.ofListTree j T h) =
      treeSplit P hP j (DepthTree.ofListTree j T' (r.hasDepth h)) ≫
        treeMerge P hP j (DepthTree.ofListTree j T' (r.hasDepth h)) := by
  rw [← reorderMap_comp_treeMerge P hP r h, ← Category.assoc, treeSplit_comp_reorderMap]

end AtOne.KarCfg

end Contraction
