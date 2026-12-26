import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union

/-!
# Formulas, switchings and blocks

Paper III (Logic) at main 1bc4e5e9, Section 5.4, the switchings and blocks of a formula used by
Lemma 5.14 (LOG-059, block tests) and Lemma 5.20 (LOG-065, block tests with closures), and by
the lemma "Recorded block tests", being placed in Section 5.6. A formula has a symbol at each
leaf (`Formula`), its leaves have distinct symbols (`Formula.DistinctLeaves`), and an atom and
its dual are leaves with their own symbols; their types and signs are given separately. A
switching (`Switching`) keeps one premise at each par. Its blocks are the leaf sets of the
components of the switched graph (`Switching.blocks`): the *root* block, which contains the
root's leaves (`Switching.root`), and the others (`Switching.others`).

* a leaf is one block, its own root;
* `G ⊗ H` joins the roots of `G` and `H` into its root; the other blocks are those of `G` and
  those of `H`;
* a par keeps the root of the side whose premise it keeps (`Switching.left`,
  `Switching.right`); the root of the other side becomes one of its other blocks, so the blocks
  of `G ⅋ H` are those of `G` and those of `H` (`Switching.blocks_left`,
  `Switching.blocks_right`).

With distinct leaves, the blocks lie in the leaves, are nonempty and pairwise disjoint, and the
root is not among the others (`Switching.wellFormed`). The blocks cover the leaves
(`Switching.biUnion_blocks`), and every formula has a switching, the one that keeps the left
premise of every par (`Switching.leftmost`).

The dual of a formula (`Formula.dual`) exchanges its tensors and pars and keeps its leaves
(`Formula.leaves_dual`); the signs of its leaves are given separately, as for every formula.

No core or package declarations are used.
-/

namespace TranscendentalSyntax.ProofNets

universe u

/-- A formula of multiplicative linear logic with a symbol at each leaf: a leaf, a tensor
`G ⊗ H` or a par `G ⅋ H`. -/
inductive Formula (Sym : Type u) : Type u where
  | leaf (a : Sym)
  | tensor (G H : Formula Sym)
  | par (G H : Formula Sym)

namespace Formula

/-- The dual formula: the same leaves, with tensors and pars exchanged. Its leaves stand for the
duals of the literals at the same leaves of the formula; their signs are given separately. -/
def dual {Sym : Type u} : Formula Sym → Formula Sym
  | leaf a => leaf a
  | tensor G H => par G.dual H.dual
  | par G H => tensor G.dual H.dual

variable {Sym : Type u} [DecidableEq Sym]

/-- The symbols of the leaves. -/
def leaves : Formula Sym → Finset Sym
  | leaf a => {a}
  | tensor G H => G.leaves ∪ H.leaves
  | par G H => G.leaves ∪ H.leaves

/-- The leaves have distinct symbols: the two sides of each connective share none. -/
def DistinctLeaves : Formula Sym → Prop
  | leaf _ => True
  | tensor G H => G.DistinctLeaves ∧ H.DistinctLeaves ∧ Disjoint G.leaves H.leaves
  | par G H => G.DistinctLeaves ∧ H.DistinctLeaves ∧ Disjoint G.leaves H.leaves

/-- The dual has the leaves of the formula. -/
theorem leaves_dual : ∀ F : Formula Sym, F.dual.leaves = F.leaves
  | leaf _ => rfl
  | tensor G H => by rw [dual, leaves, leaves, leaves_dual G, leaves_dual H]
  | par G H => by rw [dual, leaves, leaves, leaves_dual G, leaves_dual H]

end Formula

/-- A switching of a formula: at each par, the premise that it keeps. -/
inductive Switching {Sym : Type u} : Formula Sym → Type u where
  | leaf (a : Sym) : Switching (.leaf a)
  | tensor {G H : Formula Sym} (g : Switching G) (h : Switching H) : Switching (.tensor G H)
  /-- The par keeps its left premise. -/
  | left {G H : Formula Sym} (g : Switching G) (h : Switching H) : Switching (.par G H)
  /-- The par keeps its right premise. -/
  | right {G H : Formula Sym} (g : Switching G) (h : Switching H) : Switching (.par G H)

namespace Switching

variable {Sym : Type u} [DecidableEq Sym]

/-- The root block: the leaves joined to the root of the formula. -/
def root : {F : Formula Sym} → Switching F → Finset Sym
  | _, leaf a => {a}
  | _, tensor g h => g.root ∪ h.root
  | _, left g _ => g.root
  | _, right _ h => h.root

/-- The blocks other than the root. -/
def others : {F : Formula Sym} → Switching F → Finset (Finset Sym)
  | _, leaf _ => ∅
  | _, tensor g h => g.others ∪ h.others
  | _, left g h => g.others ∪ insert h.root h.others
  | _, right g h => insert g.root g.others ∪ h.others

/-- The blocks: the root and the others. -/
def blocks {F : Formula Sym} (w : Switching F) : Finset (Finset Sym) :=
  insert w.root w.others

theorem blocks_leaf (a : Sym) : (leaf a).blocks = {{a}} := rfl

theorem blocks_tensor {G H : Formula Sym} (g : Switching G) (h : Switching H) :
    (tensor g h).blocks = insert (g.root ∪ h.root) (g.others ∪ h.others) := rfl

theorem blocks_left {G H : Formula Sym} (g : Switching G) (h : Switching H) :
    (left g h).blocks = g.blocks ∪ h.blocks :=
  (Finset.insert_union _ _ _).symm

theorem blocks_right {G H : Formula Sym} (g : Switching G) (h : Switching H) :
    (right g h).blocks = g.blocks ∪ h.blocks :=
  (Finset.union_insert _ _ _).symm

theorem mem_blocks_of_mem_others {F : Formula Sym} (w : Switching F) {b : Finset Sym}
    (hb : b ∈ w.others) : b ∈ w.blocks :=
  Finset.mem_insert_of_mem hb

theorem root_mem_blocks {F : Formula Sym} (w : Switching F) : w.root ∈ w.blocks :=
  Finset.mem_insert_self _ _

omit [DecidableEq Sym] in
/-- **Every formula has a switching**: the one that keeps the left premise of every par. -/
def leftmost : (F : Formula Sym) → Switching F
  | .leaf a => .leaf a
  | .tensor G H => .tensor (leftmost G) (leftmost H)
  | .par G H => .left (leftmost G) (leftmost H)

/-- **The blocks of a switching cover the leaves**, and lie among them. -/
theorem biUnion_blocks : ∀ {F : Formula Sym} (w : Switching F), w.blocks.biUnion id = F.leaves
  | _, leaf a => by simp [blocks_leaf, Formula.leaves]
  | _, tensor g h => by
    rw [blocks_tensor, Finset.biUnion_insert, Finset.union_biUnion, Formula.leaves,
      ← biUnion_blocks g, ← biUnion_blocks h, blocks, blocks, Finset.biUnion_insert,
      Finset.biUnion_insert]
    ext x
    simp only [Finset.mem_union, id]
    tauto
  | _, left g h => by
    rw [blocks_left, Finset.union_biUnion, biUnion_blocks g, biUnion_blocks h]
    rfl
  | _, right g h => by
    rw [blocks_right, Finset.union_biUnion, biUnion_blocks g, biUnion_blocks h]
    rfl

/-- What the block tests need of the blocks of a switching. -/
structure WellFormed {F : Formula Sym} (w : Switching F) : Prop where
  subset : ∀ b ∈ w.blocks, b ⊆ F.leaves
  nonempty : ∀ b ∈ w.blocks, b.Nonempty
  disjoint : ∀ b ∈ w.blocks, ∀ b' ∈ w.blocks, b ≠ b' → Disjoint b b'
  root_not_mem : w.root ∉ w.others

omit [DecidableEq Sym] in
/-- Blocks of two sides with disjoint leaves are disjoint. -/
theorem disjoint_of_sides {L L' b b' : Finset Sym} (hL : Disjoint L L') (hb : b ⊆ L)
    (hb' : b' ⊆ L') : Disjoint b b' :=
  hL.mono hb hb'

omit [DecidableEq Sym] in
/-- Nonempty blocks of two sides with disjoint leaves differ. -/
theorem ne_of_sides {L L' b b' : Finset Sym} (hL : Disjoint L L') (hb : b ⊆ L)
    (hb' : b' ⊆ L') (hne : b.Nonempty) : b ≠ b' := by
  rintro rfl
  obtain ⟨x, hx⟩ := hne
  exact Finset.disjoint_left.1 hL (hb hx) (hb' hx)

/-- Blocks of the two sides of a connective are different blocks. -/
theorem disjoint_blocks {G H : Formula Sym} {g : Switching G} {h : Switching H}
    (hg : g.WellFormed) (hh : h.WellFormed) (hGH : Disjoint G.leaves H.leaves)
    {B B' : Finset (Finset Sym)} (hB : B ⊆ g.blocks) (hB' : B' ⊆ h.blocks) : Disjoint B B' :=
  Finset.disjoint_left.2 fun {b} hb hb' =>
    ne_of_sides hGH (hg.subset b (hB hb)) (hh.subset b (hB' hb')) (hg.nonempty b (hB hb)) rfl

/-- The blocks of a par: those of its two sides, which are disjoint. -/
theorem wellFormed_union {G H F : Formula Sym} {g : Switching G} {h : Switching H}
    {w : Switching F} (hg : g.WellFormed) (hh : h.WellFormed)
    (hGH : Disjoint G.leaves H.leaves) (hF : F.leaves = G.leaves ∪ H.leaves)
    (hw : w.blocks = g.blocks ∪ h.blocks) (hnot : w.root ∉ w.others) : w.WellFormed := by
  have hsub : ∀ b ∈ w.blocks, b ⊆ F.leaves := by
    intro b hb
    rw [hw, Finset.mem_union] at hb
    rw [hF]
    rcases hb with hb | hb
    · exact (hg.subset b hb).trans Finset.subset_union_left
    · exact (hh.subset b hb).trans Finset.subset_union_right
  refine ⟨hsub, fun b hb => ?_, fun b hb b' hb' hne => ?_, hnot⟩
  · rw [hw, Finset.mem_union] at hb
    exact hb.elim (hg.nonempty b) (hh.nonempty b)
  · rw [hw, Finset.mem_union] at hb hb'
    rcases hb with hb | hb <;> rcases hb' with hb' | hb'
    · exact hg.disjoint b hb b' hb' hne
    · exact disjoint_of_sides hGH (hg.subset b hb) (hh.subset b' hb')
    · exact (disjoint_of_sides hGH (hg.subset b' hb') (hh.subset b hb)).symm
    · exact hh.disjoint b hb b' hb' hne

/-- **The blocks of a switching are well formed** when the leaves are distinct. -/
theorem wellFormed : ∀ {F : Formula Sym} (w : Switching F), F.DistinctLeaves → w.WellFormed
  | _, leaf a, _ => by
    refine ⟨?_, ?_, ?_, Finset.notMem_empty _⟩
    · intro b hb
      rw [blocks_leaf, Finset.mem_singleton] at hb
      rw [hb]
      exact Finset.Subset.refl _
    · intro b hb
      rw [blocks_leaf, Finset.mem_singleton] at hb
      rw [hb]
      exact Finset.singleton_nonempty a
    · intro b hb b' hb' hne
      rw [blocks_leaf, Finset.mem_singleton] at hb hb'
      exact absurd (hb.trans hb'.symm) hne
  | _, tensor (G := G) (H := H) g h, hF => by
    obtain ⟨hG, hH, hGH⟩ := hF
    have hg := wellFormed g hG
    have hh := wellFormed h hH
    have hrG := hg.subset _ g.root_mem_blocks
    have hrH := hh.subset _ h.root_mem_blocks
    have hoG : ∀ b ∈ g.others, b ⊆ G.leaves := fun b hb => hg.subset b (Finset.mem_insert_of_mem hb)
    have hoH : ∀ b ∈ h.others, b ⊆ H.leaves := fun b hb => hh.subset b (Finset.mem_insert_of_mem hb)
    -- the root `rG ∪ rH` against a block of `G` other than `rG`
    have hdG : ∀ b ∈ g.others, Disjoint (g.root ∪ h.root) b := by
      intro b hb
      refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
      · exact hg.disjoint _ g.root_mem_blocks b (Finset.mem_insert_of_mem hb)
          fun he => hg.root_not_mem (he ▸ hb)
      · exact (disjoint_of_sides hGH (hoG b hb) hrH).symm
    have hdH : ∀ b ∈ h.others, Disjoint (g.root ∪ h.root) b := by
      intro b hb
      refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
      · exact disjoint_of_sides hGH hrG (hoH b hb)
      · exact hh.disjoint _ h.root_mem_blocks b (Finset.mem_insert_of_mem hb)
          fun he => hh.root_not_mem (he ▸ hb)
    have hne : (g.root ∪ h.root).Nonempty :=
      (hg.nonempty _ g.root_mem_blocks).mono Finset.subset_union_left
    have hroot : g.root ∪ h.root ∉ g.others ∪ h.others := by
      intro hm
      rcases Finset.mem_union.1 hm with hm | hm
      · exact hne.ne_empty (Finset.disjoint_self_iff_empty _ |>.1 (hdG _ hm))
      · exact hne.ne_empty (Finset.disjoint_self_iff_empty _ |>.1 (hdH _ hm))
    refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb b' hb' hbb' => ?_, hroot⟩
    · rw [blocks_tensor, Finset.mem_insert, Finset.mem_union] at hb
      show b ⊆ G.leaves ∪ H.leaves
      rcases hb with rfl | hb | hb
      · exact Finset.union_subset_union hrG hrH
      · exact (hoG b hb).trans Finset.subset_union_left
      · exact (hoH b hb).trans Finset.subset_union_right
    · rw [blocks_tensor, Finset.mem_insert, Finset.mem_union] at hb
      rcases hb with rfl | hb | hb
      · exact hne
      · exact hg.nonempty b (Finset.mem_insert_of_mem hb)
      · exact hh.nonempty b (Finset.mem_insert_of_mem hb)
    · rw [blocks_tensor, Finset.mem_insert, Finset.mem_union] at hb hb'
      rcases hb with rfl | hb | hb <;> rcases hb' with rfl | hb' | hb'
      · exact absurd rfl hbb'
      · exact hdG b' hb'
      · exact hdH b' hb'
      · exact (hdG b hb).symm
      · exact hg.disjoint b (Finset.mem_insert_of_mem hb) b' (Finset.mem_insert_of_mem hb') hbb'
      · exact disjoint_of_sides hGH (hoG b hb) (hoH b' hb')
      · exact (hdH b hb).symm
      · exact (disjoint_of_sides hGH (hoG b' hb') (hoH b hb)).symm
      · exact hh.disjoint b (Finset.mem_insert_of_mem hb) b' (Finset.mem_insert_of_mem hb') hbb'
  | _, left (G := G) (H := H) g h, hF => by
    obtain ⟨hG, hH, hGH⟩ := hF
    have hg := wellFormed g hG
    have hh := wellFormed h hH
    refine wellFormed_union hg hh hGH rfl (blocks_left g h) fun hm => ?_
    rcases Finset.mem_union.1 hm with hm | hm
    · exact hg.root_not_mem hm
    · exact ne_of_sides hGH (hg.subset _ g.root_mem_blocks) (hh.subset _ hm)
        (hg.nonempty _ g.root_mem_blocks) rfl
  | _, right (G := G) (H := H) g h, hF => by
    obtain ⟨hG, hH, hGH⟩ := hF
    have hg := wellFormed g hG
    have hh := wellFormed h hH
    refine wellFormed_union hg hh hGH rfl (blocks_right g h) fun hm => ?_
    rcases Finset.mem_union.1 hm with hm | hm
    · exact ne_of_sides hGH (hg.subset _ hm) (hh.subset _ h.root_mem_blocks)
        (hh.nonempty _ h.root_mem_blocks) rfl
    · exact hh.root_not_mem hm

end Switching

end TranscendentalSyntax.ProofNets
