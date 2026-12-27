import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import TranscendentalSyntaxMathlib.ProofNets.Switchings
import TranscendentalSyntaxMathlib.UniformPoints.SlackSoundness

/-!
# Block tests for slack types

Paper III (Logic) at main 67ceca11, the proof of Theorem 8.29 (LOG-468), item (3) at `=[ ]`:
Lemma BT, "in every interpretation at `=[ ]`, choose a leaf test `τ^l` at each leaf. Then for
every formula `F` and switching `S`: (B1) `τ(F) := ∏_l τ^l` is a test of `F`; (B2) every point
`p` of `F`, composed with `τ^l` at all leaves outside a block `b` of `S`, is a product
`∏_{l ∈ b} v^l` of leaf points, points of the atom at positive leaves and tests at negative
ones; (B3) `τ(F) ∘ p = [ ]`". Here for the slack types of `Slack.lean`, read in one set of
symbols over any model of the rules of `Execution.lean`, with the sum of the model in place of
the product. The leaf points of `Slack.lean` already carry the sign of their leaf: at a negative
leaf they are the tests of the atom.

The induction is proved once, for any family of block tests with two laws in place of the
products of leaf tests, so that it serves Lemma BT, and step (S5) through the star tests of
`StarBlockTests.lean` (where the paper's Lemma J tests by `J_b`, "As in Lemma BT"), and the block
tests `τ^b` with floors of the ladder in the proof of item (2)
(`Lists/AtOne/Cfg/Logic/LadderFloors.lean`).
As in the paper, and as in `Lists/AtOne/Logic/BlockTests.lean` for the tight types of Section 5,
(B1) at `G ⊗ H` uses (B2) for `G` at its root block, and (B2) at `G ⅋ H` uses (B1) for the other
side, so both are proved by one induction over formulas (`BlockTests.joint`). The paper's
tensor step computes `τ(G ⊗ H) ∘_G q = (τ(G) ∘ q) · τ(H) = τ(H)` by (B3); here the split law
of the family does that work.

* **Block tests** (`SlackInterpretation.BlockTests`): tests at each finite set of leaves, lying
  on it with the signs of tests, with (F1) the leaf law: at one leaf they are tests of the leaf;
  and (F2) the split law: for disjoint nonempty `B₁` and `B₂`, a test of `B₁ ∪ B₂` composed on
  `B₁` with a sum of points of the leaves of `B₁` is a test of `B₂`.
* **Lemma BT** (`BlockTests.sum_subset_tests` for (B1), `BlockTests.execute_mem_sum_leafPoints`
  for (B2), `BlockTests.meet_sum` for (B3)): for a formula with distinct leaves and a switching,
  a sum of a block test at each block is a test of the formula; a point composed with a block
  test at each block but `b` is a sum of points of the leaves of `b`; and a point meets a sum of
  a block test at each block in an accepted outcome. The parts of the induction are
  `BlockTests.TestsPart` and `BlockTests.PointsPart`.
* **Leaf tests** (`leafBlockTests`): a test `τ l` at each symbol `l` of a finite set `A`, meeting
  every point of the leaf in `0`, gives the block tests `∑ l ∈ B, τ l` at the sets `B ⊆ A`, the
  family of Lemma BT for every formula with its leaves in `A`. So (B1) to (B3) need the leaf tests
  at the leaves of the formula only, whether the paper's "each leaf" means each leaf of `F` or
  each symbol (`sum_mem_tests_of_leafTests`, `execute_sum_add_mem_sum_leafPoints`,
  `execute_add_sum_eq_zero_of_leafTests`). The split law is `execute_sum_add_sum_leafTests`:
  executing the leaves of `B₁` one at a time (`execute_sum_add`). At the focus `= 0`, the paper's
  `=[ ]`, every leaf test meets the points of its leaf in `0` (`meet_leaf_eq_zero`).
* **Sequents** (`BlockTests.execute_mem_sum_leafPoints_of_mem_seqPoints`,
  `execute_sum_add_mem_sum_leafPoints_of_mem_seqPoints`,
  `execute_add_sum_eq_zero_of_mem_seqPoints`): a point of a sequent with distinct leaves is a
  point of the par of its formulas (`seqPoints_eq_points_par`), whose switchings have for blocks
  those of switchings of the formulas; so (B2) and (B3) hold for sequents.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `Switching`, `Switching.root`, `Switching.others`, `Switching.blocks`,
`Switching.blocks_leaf`, `Switching.blocks_tensor`, `Switching.blocks_left`,
`Switching.blocks_right`, `Switching.root_mem_blocks`, `Switching.mem_blocks_of_mem_others`,
`Switching.biUnion_blocks`, `Switching.WellFormed`, `Switching.wellFormed`,
`Switching.disjoint_blocks`, `Switching.leftmost` (from `ProofNets/Switchings.lean`);
`Sequent.par`, `Sequent.leaves_par`, `Sequent.distinctLeaves_par` (from
`ProofNets/ParInversion.lean`); `Sequent.leaves`, `Sequent.DistinctLeaves` (from `ProofNets/`);
`OneSetExecution`, `NoLiteralOn`, `LiesOn`, `flipSigns`, `noLiteralOn_zero`, `NoLiteralOn.mono`,
`NoLiteralOn.add`, `NoLiteralOn.execute`, `LiesOn.add`, `LiesOn.mono`, `LiesOn.noLiteralOn`,
`liesOn_sum`, `execute_add_of_noLiteralOn`, `execute_add_of_noLiteralOn'` (from
`Execution.lean`); `SlackInterpretation`, `SlackInterpretation.points`,
`SlackInterpretation.tests`, `SlackInterpretation.liesOn_of_mem_points`,
`SlackInterpretation.meet`, `SlackInterpretation.meet_leaf`, `SlackInterpretation.seqPoints`
(from `Slack.lean`);
`SlackInterpretation.seqPoints_eq_points_par` (from `SlackSoundness.lean`).
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open TranscendentalSyntax.ProofNets
open OneSetExecution
open scoped Pointwise

universe u v

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

/-! ### Finite sums and execution -/

/-- A finite sum of series without literals on `A` has none on `A`. -/
theorem noLiteralOn_sum {ι : Type*} (I : Finset ι) {f : ι → Ser} {A : Set Sym}
    (h : ∀ i ∈ I, NoLiteralOn (f i) A) : NoLiteralOn (∑ i ∈ I, f i) A :=
  Finset.sum_induction f (fun σ => NoLiteralOn σ A) (fun _ _ hσ hτ => hσ.add hτ)
    (noLiteralOn_zero A) h

/-- A member of a finite sum of sets of series on `R` lies on `R`. -/
theorem liesOn_of_mem_finsetSum {ι : Type*} (I : Finset ι) {A : ι → Set Ser} {t : Sym → Sign}
    {R : Set Sym} (h : ∀ i ∈ I, ∀ x ∈ A i, LiesOn x t R) {z : Ser} (hz : z ∈ ∑ i ∈ I, A i) :
    LiesOn z t R := by
  obtain ⟨f, hf, rfl⟩ := (Set.mem_finsetSum I A z).1 hz
  exact liesOn_sum I fun i hi => h i hi (f i) (hf hi)

/-- **Executing leaves one at a time** (staging (X2) and independent parts (X3) of Lemma 2.6
(LOG-006)): if each `f l` has no literal on the other symbols of `B`, and `y` none on `B`,
executing `B` in `∑ l ∈ B, f l + y` executes each `f l` on its own symbol. -/
theorem execute_sum_add [DecidableEq Sym] {B : Finset Sym} {f : Sym → Ser}
    (hf : ∀ l ∈ B, NoLiteralOn (f l) ↑(B.erase l)) {y : Ser} (hy : NoLiteralOn y ↑B) :
    execute ↑B ((∑ l ∈ B, f l) + y) = (∑ l ∈ B, execute {l} (f l)) + y := by
  induction B using Finset.induction_on generalizing y with
  | empty => simp [execute_empty]
  | insert a B ha ih =>
    have hfa : NoLiteralOn (f a) ↑B := by
      have h := hf a (Finset.mem_insert_self a B)
      rwa [Finset.erase_insert ha] at h
    have hf' : ∀ l ∈ B, NoLiteralOn (f l) ↑(B.erase l) := fun l hl =>
      (hf l (Finset.mem_insert_of_mem hl)).mono
        (Finset.coe_subset.2 (Finset.erase_subset_erase l (Finset.subset_insert a B)))
    have hyB : NoLiteralOn y ↑B := hy.mono (Finset.coe_subset.2 (Finset.subset_insert a B))
    have hsa : NoLiteralOn ((∑ l ∈ B, execute {l} (f l)) + y) {a} := by
      refine (noLiteralOn_sum B fun l hl => ((hf l (Finset.mem_insert_of_mem hl)).mono ?_).execute
        {l}).add (hy.mono ?_)
      · rw [Set.singleton_subset_iff, Finset.mem_coe]
        exact Finset.mem_erase.2 ⟨fun h => ha (h ▸ hl), Finset.mem_insert_self a B⟩
      · rw [Set.singleton_subset_iff, Finset.mem_coe]
        exact Finset.mem_insert_self a B
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.coe_insert, ← Set.union_singleton,
      show f a + (∑ l ∈ B, f l) + y = ((∑ l ∈ B, f l) + y) + f a by abel,
      ← execute_add_execute _ _ _ _ hfa, ih hf' hyB, execute_add_of_noLiteralOn {a} (f a) hsa]
    abel

/-- Removing a part of each of two sets from their union, when each set misses the part removed
from the other. -/
theorem union_sdiff_union_of_disjoint {α : Type*} {A B a b : Set α} (hAb : Disjoint A b)
    (hBa : Disjoint B a) : (A ∪ B) \ (a ∪ b) = (A \ a) ∪ (B \ b) := by
  ext x
  simp only [Set.mem_union, Set.mem_sdiff, not_or]
  constructor
  · rintro ⟨hx | hx, hxa, hxb⟩
    · exact Or.inl ⟨hx, hxa⟩
    · exact Or.inr ⟨hx, hxb⟩
  · rintro (⟨hx, hxa⟩ | ⟨hx, hxb⟩)
    · exact ⟨Or.inl hx, hxa, Set.disjoint_left.1 hAb hx⟩
    · exact ⟨Or.inr hx, Set.disjoint_left.1 hBa hx, hxb⟩

/-- Removing a part of `A` from the union of `A` and a set disjoint from `A`. -/
theorem union_sdiff_of_subset_left {α : Type*} {A B b : Set α} (hb : b ⊆ A)
    (hAB : Disjoint A B) : (A ∪ B) \ b = B ∪ (A \ b) := by
  rw [Set.union_sdiff_distrib, sdiff_eq_left.2 (hAB.symm.mono_right hb), Set.union_comm]

/-! ### Blocks of a switching -/

/-- The blocks of a switching other than `b` cover the leaves outside `b`. -/
theorem _root_.TranscendentalSyntax.ProofNets.Switching.WellFormed.biUnion_erase
    [DecidableEq Sym] {F : Formula Sym} {w : Switching F} (hw : w.WellFormed) {b : Finset Sym}
    (hb : b ∈ w.blocks) : (w.blocks.erase b).biUnion id = F.leaves \ b := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_erase, id, Finset.mem_sdiff]
  constructor
  · rintro ⟨b', ⟨hne, hb'⟩, hl⟩
    exact ⟨hw.subset b' hb' hl, Finset.disjoint_left.1 (hw.disjoint b' hb' b hb hne) hl⟩
  · rintro ⟨hl, hlb⟩
    rw [← Switching.biUnion_blocks w, Finset.mem_biUnion] at hl
    obtain ⟨b', hb', hl'⟩ := hl
    exact ⟨b', ⟨fun h => hlb (h ▸ hl'), hb'⟩, hl'⟩

omit [OneSetExecution Sym Ser] in
/-- A sum over the leaves, block by block. -/
theorem sum_blocks_sum [DecidableEq Sym] {F : Formula Sym} {w : Switching F}
    (hw : w.WellFormed) (f : Sym → Ser) {B : Finset (Finset Sym)} (hB : B ⊆ w.blocks) :
    ∑ b ∈ B, ∑ l ∈ b, f l = ∑ l ∈ B.biUnion id, f l :=
  (Finset.sum_biUnion fun b hb b' hb' hne => hw.disjoint b (hB hb) b' (hB hb') hne).symm

namespace SlackInterpretation

variable [DecidableEq Sym] {q : Ser → Prop} {s : Sym → Sign}

/-- **Block tests** for an interpretation `T` (Paper III at main 67ceca11, the proof of Theorem
8.29 (LOG-468): the products of leaf tests of Lemma BT, the star tests of step (S5) in
`StarBlockTests.lean`, and the block tests `τ^b` with floors of the ladder in
`Lists/AtOne/Cfg/Logic/LadderFloors.lean`): a set
of tests at each finite set `B` of leaves, lying on `B` with the signs of tests. (F1) At one leaf
they are tests of the leaf. (F2) The split law: for disjoint nonempty `B₁` and `B₂`, a test of
`B₁ ∪ B₂`, composed on `B₁` with a sum of points of the leaves of `B₁`, is a test of `B₂`. -/
structure BlockTests (T : SlackInterpretation q s) where
  /-- The tests at a set of leaves. -/
  tests : Finset Sym → Set Ser
  /-- The tests at `B` lie on `B`, with the signs of tests. -/
  liesOn : ∀ B, ∀ x ∈ tests B, LiesOn x (flipSigns s) ↑B
  /-- (F1) At one leaf they are tests of the leaf. -/
  subset_leafTests : ∀ l, tests {l} ⊆ T.leafTests l
  /-- (F2) The split law. -/
  split : ∀ {B₁ B₂ : Finset Sym}, Disjoint B₁ B₂ → B₁.Nonempty → B₂.Nonempty →
    ∀ u ∈ (∑ l ∈ B₁, T.leafPoints l), ∀ x ∈ tests (B₁ ∪ B₂), execute ↑B₁ (u + x) ∈ tests B₂

namespace BlockTests

variable {T : SlackInterpretation q s} (X : T.BlockTests)

/-- A sum of block tests at blocks inside `R` lies on `R`, with the signs of tests. -/
theorem liesOn_of_mem_sum {B : Finset (Finset Sym)} {R : Set Sym} (hB : ∀ b ∈ B, ↑b ⊆ R)
    {y : Ser} (hy : y ∈ ∑ b ∈ B, X.tests b) : LiesOn y (flipSigns s) R :=
  liesOn_of_mem_finsetSum B (fun b hb x hx => (X.liesOn b x hx).mono (hB b hb)) hy

/-- (B1) for a set `B` of blocks: a sum of a block test at each block of `B` is a test of `F`. -/
def TestsPart (F : Formula Sym) (B : Finset (Finset Sym)) : Prop :=
  ∑ b ∈ B, X.tests b ⊆ T.tests F

/-- (B2) for a block `b`, with `B` the other blocks: a point of `F`, composed on the leaves
outside `b` with a block test at each block of `B`, is a sum of points of the leaves of `b`. -/
def PointsPart (F : Formula Sym) (B : Finset (Finset Sym)) (b : Finset Sym) : Prop :=
  ∀ y ∈ (∑ b' ∈ B, X.tests b'), ∀ p ∈ T.points F,
    execute (↑F.leaves \ ↑b) (y + p) ∈ ∑ l ∈ b, T.leafPoints l

/-- (B1) at a leaf: the leaf law. -/
theorem testsPart_leaf (a : Sym) : X.TestsPart (.leaf a) (Switching.leaf a).blocks := by
  intro y hy
  rw [Switching.blocks_leaf, Finset.sum_singleton] at hy
  exact X.subset_leafTests a hy

/-- (B2) at a leaf: nothing is composed. -/
theorem pointsPart_leaf (a : Sym) :
    ∀ b ∈ (Switching.leaf a).blocks,
      X.PointsPart (.leaf a) ((Switching.leaf a).blocks.erase b) b := by
  intro b hb y hy p hp
  rw [Switching.blocks_leaf, Finset.mem_singleton] at hb
  subst hb
  rw [Switching.blocks_leaf, Finset.erase_singleton, Finset.sum_empty, Set.mem_zero] at hy
  rw [hy, zero_add, Formula.leaves, Set.sdiff_self, execute_empty, Finset.sum_singleton]
  exact hp

/-- **(B1) at a tensor, one side**: a point `u` of `G`, composed with a block test `xr` of the
root block of `G ⊗ H` and block tests of the other blocks, is a test of `H`: by (B2) for `G` at
its root, the split law on the root of `G`, and (B1) for `H`. -/
theorem execute_mem_tests_tensor {G H : Formula Sym} {g : Switching G} {h : Switching H}
    (wg : g.WellFormed) (wh : h.WellFormed) (hGH : Disjoint G.leaves H.leaves)
    (hG2 : X.PointsPart G g.others g.root) (hH1 : X.TestsPart H h.blocks)
    {xr yg yh u : Ser} (hxr : xr ∈ X.tests (g.root ∪ h.root))
    (hyg : yg ∈ ∑ b ∈ g.others, X.tests b) (hyh : yh ∈ ∑ b ∈ h.others, X.tests b)
    (hu : u ∈ T.points G) :
    execute ↑G.leaves (u + (xr + (yg + yh))) ∈ T.tests H := by
  have hrg : g.root ⊆ G.leaves := wg.subset _ g.root_mem_blocks
  have hrh : h.root ⊆ H.leaves := wh.subset _ h.root_mem_blocks
  have hGHc : Disjoint (↑G.leaves : Set Sym) ↑H.leaves := Finset.disjoint_coe.2 hGH
  have hyhG : NoLiteralOn yh ↑G.leaves :=
    (X.liesOn_of_mem_sum (fun b hb => Finset.coe_subset.2
      (wh.subset b (h.mem_blocks_of_mem_others hb))) hyh).noLiteralOn hGHc.symm
  have hxrG : NoLiteralOn xr (↑G.leaves \ ↑g.root) := by
    refine (X.liesOn _ xr hxr).noLiteralOn ?_
    rw [Finset.coe_union, Set.disjoint_union_left]
    exact ⟨Set.disjoint_sdiff_right, hGHc.symm.mono (Finset.coe_subset.2 hrh) Set.sdiff_subset⟩
  have hx' := X.split (Finset.disjoint_of_subset_left hrg (Finset.disjoint_of_subset_right hrh hGH))
    (wg.nonempty _ g.root_mem_blocks) (wh.nonempty _ h.root_mem_blocks) _ (hG2 yg hyg u hu) xr hxr
  rw [show u + (xr + (yg + yh)) = (yg + u + xr) + yh by abel, execute_add_of_noLiteralOn' _ _ hyhG,
    ← Set.sdiff_union_of_subset (Finset.coe_subset.2 hrg), ← execute_add_execute _ _ _ _ hxrG]
  refine hH1 ?_
  rw [Switching.blocks, Finset.sum_insert wh.root_not_mem]
  exact Set.add_mem_add hx' hyh

/-- **(B2) at the root block of a tensor**: the roots of the two sides are composed apart, by
independent parts (X3), and (B2) for each side at its root applies. -/
theorem execute_mem_sum_tensor_root {G H : Formula Sym} {g : Switching G} {h : Switching H}
    (wg : g.WellFormed) (wh : h.WellFormed) (hGH : Disjoint G.leaves H.leaves)
    (hG2 : X.PointsPart G g.others g.root) (hH2 : X.PointsPart H h.others h.root)
    {yg yh u v : Ser} (hyg : yg ∈ ∑ b ∈ g.others, X.tests b)
    (hyh : yh ∈ ∑ b ∈ h.others, X.tests b) (hu : u ∈ T.points G) (hv : v ∈ T.points H) :
    execute ((↑G.leaves ∪ ↑H.leaves) \ (↑g.root ∪ ↑h.root)) (yg + yh + (u + v)) ∈
      ∑ l ∈ g.root ∪ h.root, T.leafPoints l := by
  have hrg : g.root ⊆ G.leaves := wg.subset _ g.root_mem_blocks
  have hrh : h.root ⊆ H.leaves := wh.subset _ h.root_mem_blocks
  have hGHc : Disjoint (↑G.leaves : Set Sym) ↑H.leaves := Finset.disjoint_coe.2 hGH
  have hygu : NoLiteralOn (yg + u) (↑H.leaves \ ↑h.root) :=
    (((X.liesOn_of_mem_sum (fun b hb => Finset.coe_subset.2
      (wg.subset b (g.mem_blocks_of_mem_others hb))) hyg).noLiteralOn hGHc).add
        ((T.liesOn_of_mem_points hu).noLiteralOn hGHc)).mono Set.sdiff_subset
  have hyhv : NoLiteralOn (yh + v) (↑G.leaves \ ↑g.root) :=
    (((X.liesOn_of_mem_sum (fun b hb => Finset.coe_subset.2
      (wh.subset b (h.mem_blocks_of_mem_others hb))) hyh).noLiteralOn hGHc.symm).add
        ((T.liesOn_of_mem_points hv).noLiteralOn hGHc.symm)).mono Set.sdiff_subset
  rw [union_sdiff_union_of_disjoint (hGHc.mono_right (Finset.coe_subset.2 hrh))
      (hGHc.symm.mono_right (Finset.coe_subset.2 hrg)),
    show yg + yh + (u + v) = (yg + u) + (yh + v) by abel,
    execute_union _ _ _ _ (hGHc.mono Set.sdiff_subset Set.sdiff_subset) hygu hyhv,
    Finset.sum_union (Finset.disjoint_of_subset_left hrg (Finset.disjoint_of_subset_right hrh hGH))]
  exact Set.add_mem_add (hG2 yg hyg u hu) (hH2 yh hyh v hv)

/-- **(B2) at a tensor, a block of one side other than its root**: the other side is composed
first, by (B2) at its root; the split law turns the test of the root block of `G ⊗ H` into a test
of the root of `G`; and (B2) for `G` at the block applies. -/
theorem execute_mem_sum_tensor_side {G H : Formula Sym} {g : Switching G} {h : Switching H}
    (wg : g.WellFormed) (wh : h.WellFormed) (hGH : Disjoint G.leaves H.leaves)
    (hG2 : ∀ b ∈ g.blocks, X.PointsPart G (g.blocks.erase b) b)
    (hH2 : X.PointsPart H h.others h.root) {b : Finset Sym} (hb : b ∈ g.others)
    {xr yg yh u v : Ser} (hxr : xr ∈ X.tests (h.root ∪ g.root))
    (hyg : yg ∈ ∑ b' ∈ g.others.erase b, X.tests b') (hyh : yh ∈ ∑ b' ∈ h.others, X.tests b')
    (hu : u ∈ T.points G) (hv : v ∈ T.points H) :
    execute ((↑G.leaves ∪ ↑H.leaves) \ ↑b) (xr + (yg + yh) + (u + v)) ∈
      ∑ l ∈ b, T.leafPoints l := by
  have hbG : b ⊆ G.leaves := wg.subset b (g.mem_blocks_of_mem_others hb)
  have hrg : g.root ⊆ G.leaves := wg.subset _ g.root_mem_blocks
  have hrh : h.root ⊆ H.leaves := wh.subset _ h.root_mem_blocks
  have hGHc : Disjoint (↑G.leaves : Set Sym) ↑H.leaves := Finset.disjoint_coe.2 hGH
  have hygu : NoLiteralOn (yg + u) ↑H.leaves :=
    ((X.liesOn_of_mem_sum (fun b' hb' => Finset.coe_subset.2
      (wg.subset b' (g.mem_blocks_of_mem_others (Finset.mem_of_mem_erase hb')))) hyg).noLiteralOn
        hGHc).add ((T.liesOn_of_mem_points hu).noLiteralOn hGHc)
  have hxrH : NoLiteralOn xr (↑H.leaves \ ↑h.root) := by
    refine (X.liesOn _ xr hxr).noLiteralOn ?_
    rw [Finset.coe_union, Set.disjoint_union_left]
    exact ⟨Set.disjoint_sdiff_right, hGHc.mono (Finset.coe_subset.2 hrg) Set.sdiff_subset⟩
  have hx' := X.split (Finset.disjoint_of_subset_left hrh (Finset.disjoint_of_subset_right hrg
    hGH.symm)) (wh.nonempty _ h.root_mem_blocks) (wg.nonempty _ g.root_mem_blocks) _
    (hH2 yh hyh v hv) xr hxr
  have hne : g.root ≠ b := fun h' => wg.root_not_mem (h' ▸ hb)
  have hmem : execute ↑h.root (execute (↑H.leaves \ ↑h.root) (yh + v) + xr) + yg ∈
      ∑ b' ∈ g.blocks.erase b, X.tests b' := by
    rw [Switching.blocks, Finset.erase_insert_of_ne hne,
      Finset.sum_insert fun h' => wg.root_not_mem (Finset.mem_of_mem_erase h')]
    exact Set.add_mem_add hx' hyg
  rw [union_sdiff_of_subset_left (Finset.coe_subset.2 hbG) hGHc,
    show xr + (yg + yh) + (u + v) = (yh + v + xr) + (yg + u) by abel,
    ← execute_add_execute _ _ _ _ hygu, ← Set.sdiff_union_of_subset (Finset.coe_subset.2 hrh),
    ← execute_add_execute _ _ _ _ hxrH, ← add_assoc]
  exact hG2 b (g.mem_blocks_of_mem_others hb) _ hmem u hu

/-- **(B2) at a par, a block of one side**: a point of `G ⅋ H` carries the tests of `H` to points
of `G`, and (B2) for `G` applies. -/
theorem execute_mem_sum_par_side {G H : Formula Sym} {g : Switching G} (wg : g.WellFormed)
    (hGH : Disjoint G.leaves H.leaves) (hG2 : ∀ b ∈ g.blocks, X.PointsPart G (g.blocks.erase b) b)
    {b : Finset Sym} (hb : b ∈ g.blocks) {yg yh p : Ser}
    (hyg : yg ∈ ∑ b' ∈ g.blocks.erase b, X.tests b')
    (hp : execute ↑H.leaves (yh + p) ∈ T.points G) :
    execute ((↑G.leaves ∪ ↑H.leaves) \ ↑b) (yg + yh + p) ∈ ∑ l ∈ b, T.leafPoints l := by
  have hygH : NoLiteralOn yg ↑H.leaves :=
    (X.liesOn_of_mem_sum (fun b' hb' => Finset.coe_subset.2
      (wg.subset b' (Finset.mem_of_mem_erase hb'))) hyg).noLiteralOn (Finset.disjoint_coe.2 hGH)
  rw [union_sdiff_of_subset_left (Finset.coe_subset.2 (wg.subset b hb))
      (Finset.disjoint_coe.2 hGH), show yg + yh + p = (yh + p) + yg by abel,
    ← execute_add_execute _ _ _ _ hygH, add_comm _ yg]
  exact hG2 b hb yg hyg _ hp

/-- (B1) and (B2) at a tensor, from (B1) and (B2) at its two sides. -/
theorem joint_tensor {G H : Formula Sym} {g : Switching G} {h : Switching H}
    (hF : (Formula.tensor G H).DistinctLeaves)
    (ihg : X.TestsPart G g.blocks ∧ ∀ b ∈ g.blocks, X.PointsPart G (g.blocks.erase b) b)
    (ihh : X.TestsPart H h.blocks ∧ ∀ b ∈ h.blocks, X.PointsPart H (h.blocks.erase b) b) :
    X.TestsPart (.tensor G H) (Switching.tensor g h).blocks ∧
      ∀ b ∈ (Switching.tensor g h).blocks,
        X.PointsPart (.tensor G H) ((Switching.tensor g h).blocks.erase b) b := by
  have wF := (Switching.tensor g h).wellFormed hF
  obtain ⟨hG, hH, hGH⟩ := hF
  have wg := g.wellFormed hG
  have wh := h.wellFormed hH
  have hrF : g.root ∪ h.root ∉ g.others ∪ h.others := wF.root_not_mem
  have hoo : Disjoint g.others h.others :=
    Switching.disjoint_blocks wg wh hGH (Finset.subset_insert _ _) (Finset.subset_insert _ _)
  have hG2r : X.PointsPart G g.others g.root := by
    have h' := ihg.2 g.root g.root_mem_blocks
    rwa [Switching.blocks, Finset.erase_insert wg.root_not_mem] at h'
  have hH2r : X.PointsPart H h.others h.root := by
    have h' := ihh.2 h.root h.root_mem_blocks
    rwa [Switching.blocks, Finset.erase_insert wh.root_not_mem] at h'
  refine ⟨?_, ?_⟩
  · intro z hz
    have hzl := X.liesOn_of_mem_sum (fun b hb => Finset.coe_subset.2 (wF.subset b hb)) hz
    rw [Switching.blocks_tensor, Finset.sum_insert hrF, Finset.sum_union hoo] at hz
    obtain ⟨xr, hxr, y, ⟨yg, hyg, yh, hyh, rfl⟩, rfl⟩ := hz
    have hxr' : xr ∈ X.tests (h.root ∪ g.root) := by rwa [Finset.union_comm]
    rw [Formula.leaves, Finset.coe_union] at hzl
    rw [SlackInterpretation.tests_tensor]
    refine ⟨hzl, fun u hu => X.execute_mem_tests_tensor wg wh hGH hG2r ihh.1 hxr hyg hyh hu,
      fun v hv => ?_⟩
    have h' := X.execute_mem_tests_tensor wh wg hGH.symm hH2r ihg.1 hxr' hyh hyg hv
    rwa [add_comm yh yg] at h'
  · intro b hb y hy p hp
    obtain ⟨u, hu, v, hv, rfl⟩ := hp
    rw [Switching.blocks_tensor] at hb hy
    rw [Formula.leaves, Finset.coe_union]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [Finset.erase_insert hrF, Finset.sum_union hoo] at hy
      obtain ⟨yg, hyg, yh, hyh, rfl⟩ := hy
      rw [Finset.coe_union]
      exact X.execute_mem_sum_tensor_root wg wh hGH hG2r hH2r hyg hyh hu hv
    · have hne : g.root ∪ h.root ≠ b := fun h' => hrF (h' ▸ hb')
      rcases Finset.mem_union.1 hb' with hbg | hbh
      · rw [Finset.erase_insert_of_ne hne, Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hoo hbg),
          Finset.sum_insert fun h' => hrF (Finset.union_subset_union (Finset.erase_subset b _)
            (Finset.Subset.refl _) h'),
          Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset b _) hoo)] at hy
        obtain ⟨xr, hxr, y', ⟨yg, hyg, yh, hyh, rfl⟩, rfl⟩ := hy
        have hxr' : xr ∈ X.tests (h.root ∪ g.root) := by rwa [Finset.union_comm]
        exact X.execute_mem_sum_tensor_side wg wh hGH ihg.2 hH2r hbg hxr' hyg hyh hu hv
      · rw [Finset.erase_insert_of_ne hne, Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hoo hbh),
          Finset.sum_insert fun h' => hrF (Finset.union_subset_union (Finset.Subset.refl _)
            (Finset.erase_subset b _) h'),
          Finset.sum_union (Finset.disjoint_of_subset_right (Finset.erase_subset b _) hoo)] at hy
        obtain ⟨xr, hxr, y', ⟨yg, hyg, yh, hyh, rfl⟩, rfl⟩ := hy
        have h' := X.execute_mem_sum_tensor_side wh wg hGH.symm ihh.2 hG2r hbh hxr hyh hyg hv hu
        rwa [Set.union_comm, add_comm yh yg, add_comm v u] at h'

/-- (B1) and (B2) at a par, for a switching whose blocks are those of the two sides. -/
theorem joint_par {G H : Formula Sym} {g : Switching G} {h : Switching H}
    {w : Switching (.par G H)} (hw : w.blocks = g.blocks ∪ h.blocks)
    (hF : (Formula.par G H).DistinctLeaves)
    (ihg : X.TestsPart G g.blocks ∧ ∀ b ∈ g.blocks, X.PointsPart G (g.blocks.erase b) b)
    (ihh : X.TestsPart H h.blocks ∧ ∀ b ∈ h.blocks, X.PointsPart H (h.blocks.erase b) b) :
    X.TestsPart (.par G H) w.blocks ∧
      ∀ b ∈ w.blocks, X.PointsPart (.par G H) (w.blocks.erase b) b := by
  obtain ⟨hG, hH, hGH⟩ := hF
  have wg := g.wellFormed hG
  have wh := h.wellFormed hH
  have hgh : Disjoint g.blocks h.blocks :=
    Switching.disjoint_blocks wg wh hGH (Finset.Subset.refl _) (Finset.Subset.refl _)
  rw [hw]
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [Finset.sum_union hgh] at hz
    exact Set.add_subset_add ihg.1 ihh.1 hz
  · intro b hb y hy p hp
    rw [Formula.leaves, Finset.coe_union]
    rcases Finset.mem_union.1 hb with hbg | hbh
    · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hgh hbg),
        Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset b _) hgh)] at hy
      obtain ⟨yg, hyg, yh, hyh, rfl⟩ := hy
      exact X.execute_mem_sum_par_side wg hGH ihg.2 hbg hyg (hp.2.2 yh (ihh.1 hyh))
    · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hgh hbh),
        Finset.sum_union (Finset.disjoint_of_subset_right (Finset.erase_subset b _) hgh)] at hy
      obtain ⟨yg, hyg, yh, hyh, rfl⟩ := hy
      have h' := X.execute_mem_sum_par_side wh hGH.symm ihh.2 hbh hyh (hp.2.1 yg (ihg.1 hyg))
      rwa [Set.union_comm, add_comm yh yg] at h'

/-- **Lemma BT, (B1) and (B2) together**, by one induction over formulas: at `G ⊗ H`, (B1) uses
(B2) for `G` at its root, and at `G ⅋ H`, (B2) uses (B1) for the other side. -/
theorem joint : ∀ {F : Formula Sym} (w : Switching F), F.DistinctLeaves →
    X.TestsPart F w.blocks ∧ ∀ b ∈ w.blocks, X.PointsPart F (w.blocks.erase b) b
  | _, .leaf a, _ => ⟨X.testsPart_leaf a, X.pointsPart_leaf a⟩
  | _, .tensor g h, hF => X.joint_tensor hF (joint g hF.1) (joint h hF.2.1)
  | _, .left g h, hF => X.joint_par (Switching.blocks_left g h) hF (joint g hF.1) (joint h hF.2.1)
  | _, .right g h, hF => X.joint_par (Switching.blocks_right g h) hF (joint g hF.1) (joint h hF.2.1)

/-- **Lemma BT, (B1)**: for a formula with distinct leaves and a switching, a sum of a block test
at each block is a test of the formula. -/
theorem sum_subset_tests {F : Formula Sym} (w : Switching F) (hF : F.DistinctLeaves) :
    ∑ b ∈ w.blocks, X.tests b ⊆ T.tests F :=
  (X.joint w hF).1

/-- **Lemma BT, (B2)**: a point of a formula with distinct leaves, composed on the leaves outside
a block `b` of a switching with a block test at each other block, is a sum of points of the leaves
of `b`. -/
theorem execute_mem_sum_leafPoints {F : Formula Sym} (w : Switching F) (hF : F.DistinctLeaves)
    {b : Finset Sym} (hb : b ∈ w.blocks) {y : Ser} (hy : y ∈ ∑ b' ∈ w.blocks.erase b, X.tests b')
    {p : Ser} (hp : p ∈ T.points F) :
    execute (↑F.leaves \ ↑b) (y + p) ∈ ∑ l ∈ b, T.leafPoints l :=
  (X.joint w hF).2 b hb y hy p hp

/-- **Lemma BT, (B3)**: a point of a formula with distinct leaves meets a sum of a block test at
each block of a switching in an outcome that the focus accepts, by (B1). -/
theorem meet_sum {F : Formula Sym} (w : Switching F) (hF : F.DistinctLeaves) {y : Ser}
    (hy : y ∈ ∑ b ∈ w.blocks, X.tests b) {p : Ser} (hp : p ∈ T.points F) :
    q (execute ↑F.leaves (p + y)) :=
  T.meet hF p hp y (X.sum_subset_tests w hF hy)

/-- **(B2) for a sequent**: a point of a sequent with distinct leaves is a point of the par of
its formulas, and (B2) holds for every switching of that par. -/
theorem execute_mem_sum_leafPoints_of_mem_seqPoints {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) (w : Switching (Sequent.par G Γ)) {b : Finset Sym}
    (hb : b ∈ w.blocks) {y : Ser} (hy : y ∈ ∑ b' ∈ w.blocks.erase b, X.tests b') {p : Ser}
    (hp : p ∈ T.seqPoints (G :: Γ)) :
    execute (↑(Sequent.leaves (G :: Γ)) \ ↑b) (y + p) ∈ ∑ l ∈ b, T.leafPoints l := by
  rw [T.seqPoints_eq_points_par hd] at hp
  have h' := X.execute_mem_sum_leafPoints w ((Sequent.distinctLeaves_par G Γ).2 hd) hb hy hp
  rwa [Sequent.leaves_par] at h'

end BlockTests

/-! ### The leaf tests of Lemma BT -/

variable (T : SlackInterpretation q s)

/-- **The split law for leaf tests**: composing on `B₁` the leaf tests of `B₁ ∪ B₂` with points
`v l` of the leaves of `B₁`, each meeting its test in `0`, leaves the leaf tests of `B₂`. -/
theorem execute_sum_add_sum_leafTests {τ : Sym → Ser} {B₁ B₂ : Finset Sym}
    (hτ : ∀ l ∈ B₁ ∪ B₂, τ l ∈ T.leafTests l) (hd : Disjoint B₁ B₂) {v : Sym → Ser}
    (hv : ∀ l ∈ B₁, v l ∈ T.leafPoints l) (h0 : ∀ l ∈ B₁, execute {l} (v l + τ l) = 0) :
    execute ↑B₁ ((∑ l ∈ B₁, v l) + ∑ l ∈ B₁ ∪ B₂, τ l) = ∑ l ∈ B₂, τ l := by
  have hlit : ∀ l ∈ B₁, NoLiteralOn (v l + τ l) ↑(B₁.erase l) := fun l hl => by
    have hd' : Disjoint ({l} : Set Sym) ↑(B₁.erase l) := by
      rw [Set.disjoint_singleton_left, Finset.mem_coe]
      exact Finset.notMem_erase l B₁
    exact ((T.liesOn_leafPoints l (v l) (hv l hl)).noLiteralOn hd').add
      ((T.liesOn_leafTests l (τ l) (hτ l (Finset.mem_union_left B₂ hl))).noLiteralOn hd')
  have hB₂ : NoLiteralOn (∑ l ∈ B₂, τ l) ↑B₁ := by
    refine (liesOn_sum B₂ (t := flipSigns s) (R := ↑B₂) fun l hl =>
      (T.liesOn_leafTests l (τ l) (hτ l (Finset.mem_union_right B₁ hl))).mono ?_).noLiteralOn
        (Finset.disjoint_coe.2 hd.symm)
    rw [Set.singleton_subset_iff, Finset.mem_coe]
    exact hl
  rw [Finset.sum_union hd, ← add_assoc, ← Finset.sum_add_distrib, execute_sum_add hlit hB₂,
    Finset.sum_congr rfl h0, Finset.sum_const_zero, zero_add]

/-- **The leaf tests of Lemma BT** as block tests: a test `τ l` at each symbol `l` of a finite
set `A`, meeting every point of the leaf in `0`, gives at each set `B ⊆ A` of leaves the one test
`∑ l ∈ B, τ l`, and no test at the other sets. -/
def leafBlockTests (A : Finset Sym) (τ : Sym → Ser) (hτ : ∀ l ∈ A, τ l ∈ T.leafTests l)
    (h0 : ∀ l ∈ A, ∀ v ∈ T.leafPoints l, execute {l} (v + τ l) = 0) : T.BlockTests where
  tests B := {x | B ⊆ A ∧ x = ∑ l ∈ B, τ l}
  liesOn B x hx := by
    obtain ⟨hBA, rfl⟩ := hx
    refine liesOn_sum B fun l hl => (T.liesOn_leafTests l (τ l) (hτ l (hBA hl))).mono ?_
    rw [Set.singleton_subset_iff, Finset.mem_coe]
    exact hl
  subset_leafTests l x hx := by
    obtain ⟨hlA, rfl⟩ := hx
    rw [Finset.sum_singleton]
    exact hτ l (hlA (Finset.mem_singleton_self l))
  split {B₁ B₂} hd _ _ u hu x hx := by
    obtain ⟨hBA, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := (Set.mem_finsetSum B₁ _ u).1 hu
    exact ⟨Finset.subset_union_right.trans hBA, T.execute_sum_add_sum_leafTests
      (fun l hl => hτ l (hBA hl)) hd (fun l hl => hv hl)
      fun l hl => h0 l (hBA (Finset.mem_union_left B₂ hl)) (v l) (hv hl)⟩

omit [DecidableEq Sym] in
/-- **At the focus `= 0`, the paper's `=[ ]`, every leaf test meets the points of its leaf in
`0`**, by the meet of the leaf: there the hypothesis `h0` of `leafBlockTests` holds for every
choice of leaf tests. -/
theorem meet_leaf_eq_zero (T : SlackInterpretation (fun x : Ser => x = 0) s) {l : Sym}
    {v x : Ser} (hv : v ∈ T.leafPoints l) (hx : x ∈ T.leafTests l) :
    execute {l} (v + x) = 0 :=
  T.meet_leaf l v hv x hx

variable {T}

/-- **Lemma BT, (B1)**: the sum of the leaf tests of the leaves of a formula is a test of the
formula. -/
theorem sum_mem_tests_of_leafTests {F : Formula Sym} {τ : Sym → Ser}
    (hτ : ∀ l ∈ F.leaves, τ l ∈ T.leafTests l)
    (h0 : ∀ l ∈ F.leaves, ∀ v ∈ T.leafPoints l, execute {l} (v + τ l) = 0)
    (hF : F.DistinctLeaves) : ∑ l ∈ F.leaves, τ l ∈ T.tests F := by
  have w := Switching.leftmost F
  have hw := w.wellFormed hF
  refine (T.leafBlockTests F.leaves τ hτ h0).sum_subset_tests w hF ?_
  have hsum : ∑ l ∈ F.leaves, τ l = ∑ b ∈ w.blocks, ∑ l ∈ b, τ l := by
    rw [sum_blocks_sum hw τ (Finset.Subset.refl _), Switching.biUnion_blocks w]
  rw [hsum]
  exact Set.finsetSum_mem_finsetSum _ _ _ fun b hb => ⟨hw.subset b hb, rfl⟩

/-- **Lemma BT, (B2)**: a point of a formula with distinct leaves, composed with the leaf tests
of the leaves outside a block `b` of a switching, is a sum of points of the leaves of `b`. -/
theorem execute_sum_add_mem_sum_leafPoints {F : Formula Sym} {τ : Sym → Ser}
    (hτ : ∀ l ∈ F.leaves, τ l ∈ T.leafTests l)
    (h0 : ∀ l ∈ F.leaves, ∀ v ∈ T.leafPoints l, execute {l} (v + τ l) = 0)
    (w : Switching F) (hF : F.DistinctLeaves) {b : Finset Sym} (hb : b ∈ w.blocks) {p : Ser}
    (hp : p ∈ T.points F) :
    execute (↑F.leaves \ ↑b) ((∑ l ∈ F.leaves \ b, τ l) + p) ∈ ∑ l ∈ b, T.leafPoints l := by
  have hw := w.wellFormed hF
  refine (T.leafBlockTests F.leaves τ hτ h0).execute_mem_sum_leafPoints w hF hb ?_ hp
  rw [← hw.biUnion_erase hb, ← sum_blocks_sum hw τ (Finset.erase_subset b _)]
  exact Set.finsetSum_mem_finsetSum _ _ _ fun b' hb' =>
    ⟨hw.subset b' (Finset.mem_of_mem_erase hb'), rfl⟩

/-- **Lemma BT, (B3)**: a point of a formula with distinct leaves meets the sum of the leaf tests
in `0`, when each leaf test meets every point of its leaf in `0`, as at `=[ ]`
(`meet_leaf_eq_zero`); away from `=[ ]` this hypothesis is what makes (B3) hold. By (B2) at a
block `b`, then the leaves of `b` one at a time. -/
theorem execute_add_sum_eq_zero_of_leafTests {F : Formula Sym} {τ : Sym → Ser}
    (hτ : ∀ l ∈ F.leaves, τ l ∈ T.leafTests l)
    (h0 : ∀ l ∈ F.leaves, ∀ v ∈ T.leafPoints l, execute {l} (v + τ l) = 0)
    (hF : F.DistinctLeaves) {p : Ser} (hp : p ∈ T.points F) :
    execute ↑F.leaves (p + ∑ l ∈ F.leaves, τ l) = 0 := by
  have w := Switching.leftmost F
  have hw := w.wellFormed hF
  have hb := w.root_mem_blocks
  have hbF : w.root ⊆ F.leaves := hw.subset _ hb
  obtain ⟨v, hv, hveq⟩ := (Set.mem_finsetSum _ _ _).1
    (execute_sum_add_mem_sum_leafPoints hτ h0 w hF hb hp)
  have hτb : NoLiteralOn (∑ l ∈ w.root, τ l) (↑F.leaves \ ↑w.root) := by
    refine (liesOn_sum w.root (t := flipSigns s) (R := ↑w.root) fun l hl =>
      (T.liesOn_leafTests l (τ l) (hτ l (hbF hl))).mono ?_).noLiteralOn Set.disjoint_sdiff_right
    rw [Set.singleton_subset_iff, Finset.mem_coe]
    exact hl
  rw [← Finset.sum_sdiff hbF, show p + ((∑ l ∈ F.leaves \ w.root, τ l) + ∑ l ∈ w.root, τ l) =
      ((∑ l ∈ F.leaves \ w.root, τ l) + p) + ∑ l ∈ w.root, τ l by abel,
    ← Set.sdiff_union_of_subset (Finset.coe_subset.2 hbF), ← execute_add_execute _ _ _ _ hτb,
    ← hveq]
  have h := T.execute_sum_add_sum_leafTests (B₁ := w.root) (B₂ := ∅)
    (fun l hl => hτ l (hbF ((Finset.mem_union.1 hl).resolve_right (Finset.notMem_empty l))))
    (Finset.disjoint_empty_right w.root) (fun l hl => hv hl)
    fun l hl => h0 l (hbF hl) (v l) (hv hl)
  rwa [Finset.union_empty, Finset.sum_empty] at h

/-- **Lemma BT, (B2), for a sequent**: a point of a sequent with distinct leaves, composed with
the leaf tests of the leaves outside a block `b` of a switching of the par of its formulas, is a
sum of points of the leaves of `b`. -/
theorem execute_sum_add_mem_sum_leafPoints_of_mem_seqPoints {G : Formula Sym}
    {Γ : List (Formula Sym)} {τ : Sym → Ser}
    (hτ : ∀ l ∈ Sequent.leaves (G :: Γ), τ l ∈ T.leafTests l)
    (h0 : ∀ l ∈ Sequent.leaves (G :: Γ), ∀ v ∈ T.leafPoints l, execute {l} (v + τ l) = 0)
    (hd : Sequent.DistinctLeaves (G :: Γ)) (w : Switching (Sequent.par G Γ)) {b : Finset Sym}
    (hb : b ∈ w.blocks) {p : Ser} (hp : p ∈ T.seqPoints (G :: Γ)) :
    execute (↑(Sequent.leaves (G :: Γ)) \ ↑b)
        ((∑ l ∈ Sequent.leaves (G :: Γ) \ b, τ l) + p) ∈ ∑ l ∈ b, T.leafPoints l := by
  rw [T.seqPoints_eq_points_par hd] at hp
  have h' := execute_sum_add_mem_sum_leafPoints (F := Sequent.par G Γ)
    (fun l hl => hτ l (by rwa [Sequent.leaves_par] at hl))
    (fun l hl => h0 l (by rwa [Sequent.leaves_par] at hl)) w
    ((Sequent.distinctLeaves_par G Γ).2 hd) hb hp
  rwa [Sequent.leaves_par] at h'

/-- **Lemma BT, (B3), for a sequent**: a point of a sequent with distinct leaves meets the sum of
the leaf tests of all its leaves in `0`, when each leaf test meets every point of its leaf in
`0`, as at `=[ ]`; by (B3) for the par of its formulas. -/
theorem execute_add_sum_eq_zero_of_mem_seqPoints {G : Formula Sym} {Γ : List (Formula Sym)}
    {τ : Sym → Ser} (hτ : ∀ l ∈ Sequent.leaves (G :: Γ), τ l ∈ T.leafTests l)
    (h0 : ∀ l ∈ Sequent.leaves (G :: Γ), ∀ v ∈ T.leafPoints l, execute {l} (v + τ l) = 0)
    (hd : Sequent.DistinctLeaves (G :: Γ)) {p : Ser} (hp : p ∈ T.seqPoints (G :: Γ)) :
    execute ↑(Sequent.leaves (G :: Γ)) (p + ∑ l ∈ Sequent.leaves (G :: Γ), τ l) = 0 := by
  rw [T.seqPoints_eq_points_par hd] at hp
  have h' := execute_add_sum_eq_zero_of_leafTests (F := Sequent.par G Γ)
    (fun l hl => hτ l (by rwa [Sequent.leaves_par] at hl))
    (fun l hl => h0 l (by rwa [Sequent.leaves_par] at hl))
    ((Sequent.distinctLeaves_par G Γ).2 hd) hp
  rwa [Sequent.leaves_par] at h'

end SlackInterpretation

end Contraction.UniformPoints
