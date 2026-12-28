import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.End

/-!
# Trees, reorderings and shapes

Paper III (Logic) at main c21fa109, Section 8.6, the trees of the paragraph before Lemma 8.35
(LOG-471), `s8-configurations.tex`, lines 2193 to 2206.

* **Trees** (`ListTree`). A tree of depth `0` is a leaf, and a tree of depth `j ≥ 1` is a list
  `T = (T_1, …, T_k)`, `k ≥ 0`, of trees of depth `j - 1`; the empty list is allowed. Here a tree
  is a leaf or a list of trees (`ListTree.leaf`, `ListTree.node`), and `ListTree.HasDepth T j`
  says that it has depth `j`. The empty list has every depth `j ≥ 1`, as the paper allows it at
  each depth; where the depth matters, it is given with the tree. `ListTree.leaves T` is the number
  `|T|` of its leaves, and `ListTree.leavesList ts` that of a list of trees. The name keeps apart
  Mathlib's `Tree`, its binary trees.
* **Reorderings** (`ListTree.Reorder T T'`). Reordering the lists of `T` at its nodes gives a tree
  `T'`: at each node, a bijection `τ` of the children with a reordering of each child onto its
  image. A reordering gives a permutation of the leaves (`ListTree.Reorder.perm`), numbered from
  the left, which sends each leaf of `T` to its place in `T'`. The identity, the inverse and the
  composite of reorderings are reorderings, with the identity, the inverse and the composite of
  their permutations (`ListTree.Reorder.perm_refl`, `ListTree.Reorder.perm_symm`,
  `ListTree.Reorder.perm_trans`). A reordering keeps the depth (`ListTree.Reorder.hasDepth`) and
  the number of leaves (`ListTree.Reorder.leaves_eq`).
* **Shapes** (`ListTree.Shape`). Trees that are reorderings of each other have the same shape
  (`ListTree.SameShape`), an equivalence (`ListTree.shapeSetoid`); a shape is a class of trees
  under reordering, which forgets the order of the lists.
* **The group `G_T`** (`ListTree.reorderGroup T`): the permutations of the reorderings of `T` onto
  itself form a subgroup of the permutations of the leaves.

`J_T` and `Q_T` are not defined here. The paper's `π`, with `J_{T'} = J_T ∘ π`, is the permutation
of a reordering or its inverse, depending on how a permutation acts on the tensor of the leaves;
`G_T` contains the inverse of each of its members, so it is the same either way. Section 8.7
extends trees to positive formulas with units, before Lemma 8.44; for `!^j α` its trees are those
of depth `j` here.

No core or package declarations are used.
-/

namespace TranscendentalSyntax.ProofNets

/-- A tree (Paper III, Section 8.6, before Lemma 8.35): a leaf, or a list of trees, the empty list
allowed. -/
inductive ListTree : Type where
  /-- A leaf. -/
  | leaf
  /-- The list `(T_1, …, T_k)` of trees. -/
  | node (ts : List ListTree)

namespace ListTree

/-- `T` has depth `j`: a leaf has depth `0`, and a list of trees of depth `j` has depth `j + 1`. -/
inductive HasDepth : ListTree → ℕ → Prop
  /-- A leaf has depth `0`. -/
  | leaf : HasDepth leaf 0
  /-- A list of trees of depth `j` has depth `j + 1`. -/
  | node {ts : List ListTree} {j : ℕ} : (∀ t ∈ ts, HasDepth t j) → HasDepth (node ts) (j + 1)

mutual

/-- The number `|T|` of leaves. -/
def leaves : ListTree → ℕ
  | leaf => 1
  | node ts => leavesList ts

/-- The number of leaves of a list of trees. -/
def leavesList : List ListTree → ℕ
  | [] => 0
  | t :: ts => leaves t + leavesList ts

end

/-- A leaf has one leaf. -/
@[simp] theorem leaves_leaf : leaf.leaves = 1 :=
  rfl

/-- A node has the leaves of its list. -/
@[simp] theorem leaves_node (ts : List ListTree) : (node ts).leaves = leavesList ts :=
  rfl

/-- The empty list has no leaf. -/
@[simp] theorem leavesList_nil : leavesList [] = 0 :=
  rfl

/-- The leaves of a list are those of its first tree and those of the rest. -/
@[simp] theorem leavesList_cons (t : ListTree) (ts : List ListTree) :
    leavesList (t :: ts) = t.leaves + leavesList ts :=
  rfl

/-- The leaves of a concatenation of lists of trees. -/
@[simp] theorem leavesList_append (ts ts' : List ListTree) :
    leavesList (ts ++ ts') = leavesList ts + leavesList ts' := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih, Nat.add_assoc]

/-- A node has depth `j + 1` exactly when its trees have depth `j`. -/
theorem hasDepth_node_iff {ts : List ListTree} {j : ℕ} :
    (node ts).HasDepth (j + 1) ↔ ∀ t ∈ ts, t.HasDepth j :=
  ⟨fun h => by cases h with | node h => exact h, HasDepth.node⟩

/-- The leaves of a list of trees, summed. -/
theorem leavesList_eq (ts : List ListTree) : leavesList ts = (ts.map leaves).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [leavesList, ih]

/-- The leaves of a list of trees, summed over its positions. -/
theorem leavesList_eq_sum (ts : List ListTree) :
    leavesList ts = ∑ i : Fin ts.length, (ts[i]).leaves := by
  rw [leavesList_eq]
  exact (Fin.sum_univ_fun_getElem ts leaves).symm

/-- The trees of a list are smaller than the list's node. -/
theorem sizeOf_getElem_lt (ts : List ListTree) (i : Fin ts.length) :
    sizeOf ts[i] < sizeOf (node ts) := by
  have h : sizeOf ts[i] < sizeOf ts := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  simp only [node.sizeOf_spec]
  omega

/-- Induction on trees: a property of the leaf that passes from the trees of a list to its node
holds for every tree. -/
theorem induction {P : ListTree → Prop} (hleaf : P leaf)
    (hnode : ∀ ts : List ListTree, (∀ i : Fin ts.length, P ts[i]) → P (node ts)) : ∀ T, P T
  | leaf => hleaf
  | node ts => hnode ts fun i => induction hleaf hnode ts[i]
termination_by T => sizeOf T
decreasing_by exact sizeOf_getElem_lt ts i

/-- The leaves of a node, as the sum over its children: the children's leaves, numbered from the
left, one block after the other. -/
def sigmaLeaves (ts : List ListTree) :
    (Σ i : Fin ts.length, Fin ts[i].leaves) ≃ Fin (node ts).leaves :=
  finSigmaFinEquiv.trans (finCongr (leavesList_eq_sum ts).symm)

/-- A reordering of `T` onto `T'` (Paper III, Section 8.6): `T` and `T'` are leaves, or lists
`ts` and `ts'`, with a bijection `τ` of their positions and a reordering of each `ts[i]` onto
`ts'[j]` for `j = τ i`. -/
inductive Reorder : ListTree → ListTree → Type where
  /-- A leaf is its own reordering. -/
  | leaf : Reorder leaf leaf
  /-- Lists of trees, reordered by `τ` and each tree reordered. -/
  | node {ts ts' : List ListTree} (τ : Fin ts.length ≃ Fin ts'.length)
      (r : ∀ i j, τ i = j → Reorder ts[i] ts'[j]) : Reorder (node ts) (node ts')

namespace Reorder

/-- The permutation of the leaves of a reordering: each leaf of `T` goes to its place in `T'`. -/
def perm : {T T' : ListTree} → Reorder T T' → (Fin T.leaves ≃ Fin T'.leaves)
  | _, _, leaf => Equiv.refl _
  | _, _, node (ts := ts) (ts' := ts') τ r =>
    (sigmaLeaves ts).symm.trans
      ((Equiv.sigmaCongr τ fun i => (r i (τ i) rfl).perm).trans (sigmaLeaves ts'))

/-- The identity reordering. -/
def refl : (T : ListTree) → Reorder T T
  | ListTree.leaf => leaf
  | ListTree.node ts => node (Equiv.refl _) fun i j h => by
      subst h
      exact refl ts[i]
termination_by T => sizeOf T
decreasing_by exact sizeOf_getElem_lt ts i

/-- The inverse reordering. -/
def symm : {T T' : ListTree} → Reorder T T' → Reorder T' T
  | _, _, leaf => leaf
  | _, _, node τ r => node τ.symm fun j i h => (r i j (by rw [← h, Equiv.apply_symm_apply])).symm

/-- The composite of two reorderings. -/
def trans : {T T' T'' : ListTree} → Reorder T T' → Reorder T' T'' → Reorder T T''
  | _, _, _, leaf, leaf => leaf
  | _, _, _, node τ r, node τ' r' => node (τ.trans τ') fun i k h =>
      (r i (τ i) rfl).trans (r' (τ i) k h)

/-- A reordering at a node sends the leaf `z` of the child `i` to the leaf `perm z` of the child
`τ i`. -/
theorem perm_node_apply {ts ts' : List ListTree} (τ : Fin ts.length ≃ Fin ts'.length)
    (r : ∀ i j, τ i = j → Reorder ts[i] ts'[j]) (i : Fin ts.length) (z : Fin ts[i].leaves) :
    (node τ r).perm (sigmaLeaves ts ⟨i, z⟩) = sigmaLeaves ts' ⟨τ i, (r i (τ i) rfl).perm z⟩ := by
  simp only [perm, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The identity reordering does not move the leaves. -/
theorem perm_refl : ∀ T : ListTree, (refl T).perm = Equiv.refl _ := by
  refine induction (by rw [refl]; rfl) fun ts ih => Equiv.ext fun x => ?_
  obtain ⟨⟨i, z⟩, rfl⟩ := (sigmaLeaves ts).surjective x
  rw [refl, perm_node_apply]
  show sigmaLeaves ts ⟨i, (refl ts[i]).perm z⟩ = sigmaLeaves ts ⟨i, z⟩
  rw [ih i]
  rfl

/-- The permutation of a composite is the composite of the permutations. -/
theorem perm_trans : {T T' T'' : ListTree} → (r : Reorder T T') → (r' : Reorder T' T'') →
    (r.trans r').perm = r.perm.trans r'.perm
  | _, _, _, leaf, leaf => Equiv.ext fun _ => rfl
  | _, _, _, node (ts := ts) τ r, node τ' r' => Equiv.ext fun x => by
    obtain ⟨⟨i, z⟩, rfl⟩ := (sigmaLeaves ts).surjective x
    rw [Equiv.trans_apply, perm_node_apply, perm_node_apply, trans, perm_node_apply, perm_trans]
    rfl

/-- The inverse reordering has the inverse permutation. -/
theorem perm_symm : {T T' : ListTree} → (r : Reorder T T') → r.symm.perm = r.perm.symm
  | _, _, leaf => Equiv.ext fun _ => rfl
  | _, _, node (ts := ts) (ts' := ts') τ r => by
    have hx : ∀ x, (node τ r).symm.perm ((node τ r).perm x) = x := by
      intro x
      obtain ⟨⟨i, z⟩, rfl⟩ := (sigmaLeaves ts).surjective x
      rw [perm_node_apply, symm, perm_node_apply]
      congr 1
      have key : ∀ (i' : Fin ts.length) (e : i' = i) (h : τ i' = τ i),
          (⟨i', ((r i' (τ i) h).symm).perm ((r i (τ i) rfl).perm z)⟩ :
            Σ k : Fin ts.length, Fin ts[k].leaves) = ⟨i, z⟩ := by
        rintro i' rfl h
        rw [perm_symm, Equiv.symm_apply_apply]
      exact key _ (τ.symm_apply_apply i) _
    refine Equiv.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (node τ r).perm.surjective y
    rw [hx, Equiv.symm_apply_apply]

/-- A reordering keeps the depth. -/
theorem hasDepth : {T T' : ListTree} → Reorder T T' → ∀ {j : ℕ}, T.HasDepth j → T'.HasDepth j
  | _, _, leaf, _, h => h
  | _, _, node (ts := ts) (ts' := ts') τ r, _, h => by
    cases h with
    | node hts =>
      refine HasDepth.node fun t' ht' => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht'
      exact hasDepth (r (τ.symm ⟨k, hk⟩) ⟨k, hk⟩ (τ.apply_symm_apply _))
        (hts _ (List.getElem_mem _))

/-- A reordering keeps the number of leaves. -/
theorem leaves_eq {T T' : ListTree} (r : Reorder T T') : T.leaves = T'.leaves := by
  simpa using Fintype.card_congr r.perm

end Reorder

/-- `T` and `T'` have the same shape (Paper III, Section 8.6): `T'` is a reordering of `T`. -/
def SameShape (T T' : ListTree) : Prop :=
  Nonempty (Reorder T T')

/-- Having the same shape is an equivalence. -/
theorem sameShape_equivalence : Equivalence SameShape where
  refl T := ⟨Reorder.refl T⟩
  symm := fun ⟨r⟩ => ⟨r.symm⟩
  trans := fun ⟨r⟩ ⟨r'⟩ => ⟨r.trans r'⟩

/-- Trees up to reordering. -/
def shapeSetoid : Setoid ListTree :=
  ⟨SameShape, sameShape_equivalence⟩

/-- A shape: a class of trees of the same shape. -/
def Shape : Type :=
  Quotient shapeSetoid

/-- The shape of a tree. -/
def shape (T : ListTree) : Shape :=
  Quotient.mk shapeSetoid T

/-- Two trees have one shape exactly when one is a reordering of the other. -/
theorem shape_eq_shape_iff {T T' : ListTree} : shape T = shape T' ↔ SameShape T T' :=
  Quotient.eq (r := shapeSetoid)

/-- Trees of the same shape have the same number of leaves. -/
theorem SameShape.leaves_eq {T T' : ListTree} (h : SameShape T T') : T.leaves = T'.leaves :=
  h.elim Reorder.leaves_eq

/-- Trees of the same shape have the same depths. -/
theorem SameShape.hasDepth_iff {T T' : ListTree} (h : SameShape T T') {j : ℕ} :
    T.HasDepth j ↔ T'.HasDepth j :=
  h.elim fun r => ⟨r.hasDepth, r.symm.hasDepth⟩

/-- **The group `G_T`** (Paper III, Section 8.6): the permutations of the leaves of the reorderings
of `T` onto itself. -/
def reorderGroup (T : ListTree) : Subgroup (Equiv.Perm (Fin T.leaves)) where
  carrier := {π | ∃ r : Reorder T T, r.perm = π}
  mul_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨r', rfl⟩
    exact ⟨r'.trans r, Reorder.perm_trans r' r⟩
  one_mem' := ⟨Reorder.refl T, Reorder.perm_refl T⟩
  inv_mem' := by
    rintro _ ⟨r, rfl⟩
    exact ⟨r.symm, Reorder.perm_symm r⟩

/-- The members of `G_T` are the permutations of the reorderings of `T` onto itself. -/
theorem mem_reorderGroup {T : ListTree} {π : Equiv.Perm (Fin T.leaves)} :
    π ∈ reorderGroup T ↔ ∃ r : Reorder T T, r.perm = π :=
  Iff.rfl

end ListTree

end TranscendentalSyntax.ProofNets
