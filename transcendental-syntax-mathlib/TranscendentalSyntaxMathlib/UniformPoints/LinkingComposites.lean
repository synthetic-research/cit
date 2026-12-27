import TranscendentalSyntaxMathlib.UniformPoints.SlackBlockTests

/-!
# The composite law of block tests

Paper III (Logic) at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (2), in
`app-proofs-configurations.tex`: "As in Lemma BT, `τ_S := ∏_b τ^b` is a test of each formula, and
every point composed with `τ^{b'}` for `b' ≠ b` fixes the `P_l` of the leaves of `b`: at the root
block of `G ⊗ H`, composing `τ^b` with fixed `P_l = k_l` on `b_G` gives the test of `b_H` with the
floor `max(K_b, max_l k_l)`, and the exponents add up. [...] the composite with `e^π` sums over the
solutions of the link equations and of the equations of the tested blocks. As `π` is a mix net, `o`
is a pendant vertex of the forest, [...] and each link has one end with `P > T`. So the composite
is `s^{χ - 1} p_{P_o}`". Here in one set of symbols over any model of the rules of
`Execution.lean`, with the sum of the model in place of the product, at any focus, for any family
of block tests of `SlackBlockTests.lean`, in any interpretation by slack types with the snake
property in which every point of a leaf meets every test of the leaf in one scalar `σ`, as the
ladder's `q_j ∘ p_i = s`.

* **Block tests from one leaf at a time** (`SlackInterpretation.BlockTests.ofErase`,
  `SlackInterpretation.BlockTests.split_of_erase`): tests at the finite sets of leaves, lying on
  them with the signs of tests, with the leaf law, and the split law for one leaf: a point of a
  leaf `l` of `B`, composed with a test of `B`, gives a test of `B` without `l` when that is
  nonempty. The split law of block tests follows, one leaf at a time, by staging (X2). This is
  the form of the paper's floors: composing `τ^b` with a point at one leaf raises the floor of the
  other leaves.
* **The exact meet of a block** (`SlackInterpretation.ExactLeafMeet`,
  `SlackInterpretation.BlockTests.execute_add_eq_of_exactLeafMeet`): when every point of a leaf
  meets every test of the leaf in `σ`, a sum of points of the leaves of a nonempty block meets
  every block test of the block in `σ`, by the split law down to one leaf.
* **The composite law** (`SlackInterpretation.BlockTests.Composite`,
  `SlackInterpretation.BlockTests.composite`,
  `SlackInterpretation.BlockTests.exists_execute_add_linkSeries_of_switching`): for a proof of a
  sequent with distinct leaves, with the linking `L` and `m` mix rules counted
  (`CountedProofLinking`), at every block `b` of every switching of the sequent, the series of
  `L`, composed on the leaves outside `b` with a block test at each other block, is `m • σ` plus a
  sum of points of the leaves of `b`; in the product notation `s^m ∏_{l ∈ b} p^l`, the paper's
  `s^{χ - 1} p_{P_o}`. By induction on the proof: at an axiom, the snake property
  (`composite_axiom`); at a par and under exchange, the blocks and the leaves do not change
  (`composite_par`, `composite_perm`); at a tensor (`composite_tensor`), at the merged root each
  side is composed apart at its root, by independent parts (X3), and at a block of one side the
  other side is composed first, to points of its root, and the split law turns the test of the
  merged root into a test of the root of the first side, the paper's new floor
  (`exists_execute_tensor_side`); at a mix rule, the side without `b` is fully tested and gives
  `(m' + 1) • σ` (`composite_mix`).
* **The fully tested law** (`SlackInterpretation.BlockTests.Composite.execute_add_linkSeries_eq`,
  `SlackInterpretation.BlockTests.execute_add_linkSeries_eq`): the series of `L`, composed on all
  the leaves with a block test at each block of a switching, is `(m + 1) • σ`.

One difference from the paper's proof: the composite is computed by induction on a proof of the
mix net with its mix rules counted, which exists by Fleury and Retoré's theorem, at any block of
any switching; it is not computed by the walk over the forest from an atom component that is a
pendant vertex, so no atom component is needed. The family of block tests is any. In the proof of
item (2) the law is applied to the ladder, which `Lists/AtOne/Cfg/Logic/Ladders.lean` builds, and
to its block tests with floors, which `Lists/AtOne/Cfg/Logic/LadderFloors.lean` builds.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaf`,
`Formula.leaves`, `Formula.DistinctLeaves`, `Switching`, `Switching.tensor`, `Switching.root`,
`Switching.others`, `Switching.blocks`, `Switching.blocks_leaf`, `Switching.blocks_tensor`,
`Switching.blocks_left`, `Switching.blocks_right`, `Switching.root_mem_blocks`,
`Switching.WellFormed`, `Switching.wellFormed`, `Sequent.leaves`, `Sequent.leaves_cons`,
`Sequent.leaves_nil`, `Sequent.leaves_append`, `Sequent.leaves_perm`, `Sequent.DistinctLeaves`,
`Sequent.DistinctLeaves.perm`, `Sequent.distinctLeaves_cons`, `Sequent.distinctLeaves_append`,
`Sequent.distinctLeaves_cons_cons_of_par`, `Sequent.distinctLeaves_of_tensor`,
`Sequent.SwitchingBlocks`, `Sequent.switchingBlocks_append`, `Sequent.switchingBlocks_perm`,
`Sequent.SwitchingBlocks.subset_nonempty`, `ProofLinking.mem_leaves`,
`ProofLinking.disjoint_of_disjoint_leaves`, `CountedProofLinking`,
`CountedProofLinking.proofLinking` (from `ProofNets/`); `OneSetExecution`, `NoLiteralOn`,
`IsScalar`, `LiesOn`, `flipSigns`, `isScalar_zero`, `IsScalar.add`, `IsScalar.noLiteralOn`,
`NoLiteralOn.mono`, `NoLiteralOn.add`, `LiesOn.mono`, `LiesOn.noLiteralOn`,
`execute_add_of_noLiteralOn` (from `Execution.lean`); `linkSeries`, `linkSeries_union`,
`linkSeries_singleton`, `liesOn_linkSeries` (from `Formulas.lean`); `distinctLeaves_singleton` (from
`Soundness.lean`); `SlackInterpretation`, `SlackInterpretation.leafPoints`,
`SlackInterpretation.leafTests`, `SlackInterpretation.liesOn_leafPoints` (from `Slack.lean`);
`SlackInterpretation.Snake`, `SlackInterpretation.leaves_pair` (from `SlackSoundness.lean`);
`liesOn_of_mem_finsetSum`, `union_sdiff_union_of_disjoint`, `union_sdiff_of_subset_left`,
`SlackInterpretation.BlockTests`, `SlackInterpretation.BlockTests.liesOn_of_mem_sum` (from
`SlackBlockTests.lean`).
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open TranscendentalSyntax.ProofNets
open OneSetExecution
open scoped Pointwise

universe u v w

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

/-! ### Scalars, sums and execution -/

/-- A multiple of a scalar is a scalar. -/
theorem IsScalar.nsmul {σ : Ser} (h : IsScalar σ) : ∀ n : ℕ, IsScalar (n • σ)
  | 0 => by rw [zero_nsmul]; exact isScalar_zero
  | n + 1 => by rw [succ_nsmul]; exact (IsScalar.nsmul h n).add h

variable [DecidableEq Sym] {q : Ser → Prop} {s : Sym → Sign} {Atom : Type w}

/-- Executing the leaves outside a block `b` of the first of two parts with disjoint leaves, in a
sum of a series of each part: by independent parts (X3), each part apart. -/
theorem execute_union_sdiff_add {Λ₁ Λ₂ b : Finset Sym} (hΛ : Disjoint Λ₁ Λ₂) (hb : b ⊆ Λ₁)
    {z₁ z₂ : Ser} (h₁ : NoLiteralOn z₁ ↑Λ₂) (h₂ : NoLiteralOn z₂ ↑Λ₁) :
    execute (↑(Λ₁ ∪ Λ₂) \ ↑b) (z₁ + z₂) = execute (↑Λ₁ \ ↑b) z₁ + execute ↑Λ₂ z₂ := by
  have hΛc : Disjoint (↑Λ₁ : Set Sym) ↑Λ₂ := Finset.disjoint_coe.2 hΛ
  rw [Finset.coe_union, union_sdiff_of_subset_left (Finset.coe_subset.2 hb) hΛc, Set.union_comm,
    execute_union _ _ _ _ (hΛc.mono_left Set.sdiff_subset) h₁ (h₂.mono Set.sdiff_subset)]

/-- Executing the leaves outside a block `r₁` of the first part and a block `r₂` of the second, of
two parts with disjoint leaves, in a sum of a series of each part: each part apart. -/
theorem execute_union_sdiff_union_add {Λ₁ Λ₂ r₁ r₂ : Finset Sym} (hΛ : Disjoint Λ₁ Λ₂)
    (hr₁ : r₁ ⊆ Λ₁) (hr₂ : r₂ ⊆ Λ₂) {z₁ z₂ : Ser} (h₁ : NoLiteralOn z₁ ↑Λ₂)
    (h₂ : NoLiteralOn z₂ ↑Λ₁) :
    execute (↑(Λ₁ ∪ Λ₂) \ ↑(r₁ ∪ r₂)) (z₁ + z₂) =
      execute (↑Λ₁ \ ↑r₁) z₁ + execute (↑Λ₂ \ ↑r₂) z₂ := by
  have hΛc : Disjoint (↑Λ₁ : Set Sym) ↑Λ₂ := Finset.disjoint_coe.2 hΛ
  rw [Finset.coe_union, Finset.coe_union,
    union_sdiff_union_of_disjoint (hΛc.mono_right (Finset.coe_subset.2 hr₂))
      (hΛc.symm.mono_right (Finset.coe_subset.2 hr₁)),
    execute_union _ _ _ _ (hΛc.mono Set.sdiff_subset Set.sdiff_subset) (h₁.mono Set.sdiff_subset)
      (h₂.mono Set.sdiff_subset)]

omit [DecidableEq Sym] [AddCommMonoid Ser] [OneSetExecution Sym Ser] in
/-- A set `c` that shares a member with `Λ` is none of the sets of a family inside a set `Λ'`
disjoint from `Λ`. -/
theorem notMem_of_disjoint {A : Finset (Finset Sym)} {Λ Λ' c d : Finset Sym}
    (hA : ∀ b ∈ A, b ⊆ Λ') (hdc : d ⊆ c) (hd : d ⊆ Λ) (hn : d.Nonempty) (hΛ : Disjoint Λ Λ') :
    c ∉ A := by
  intro hc
  obtain ⟨a, ha⟩ := hn
  exact Finset.disjoint_left.1 hΛ (hd ha) (hA c hc (hdc ha))

omit [AddCommMonoid Ser] [OneSetExecution Sym Ser] in
/-- The conclusion of a proof with counted mix rules is not empty. -/
theorem _root_.TranscendentalSyntax.ProofNets.CountedProofLinking.ne_nil {atom : Sym → Atom}
    {m : ℕ} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : CountedProofLinking atom s m Γ L) : Γ ≠ [] := by
  induction h with
  | axiomRule => exact List.cons_ne_nil _ _
  | par => exact List.cons_ne_nil _ _
  | tensor => exact List.cons_ne_nil _ _
  | exchange hp _ ih =>
    intro h'
    subst h'
    exact ih hp.eq_nil
  | mix _ _ ih _ => exact fun h' => ih (List.append_eq_nil_iff.1 h').1

/-- The series of the linking of a proof with counted mix rules lies on the leaves of its
conclusion, with the signs of the points. -/
theorem liesOn_linkSeries_of_counted {atom : Sym → Atom} {m : ℕ} {Γ : List (Formula Sym)}
    {L : Finset (Sym × Sym)} (h : CountedProofLinking atom s m Γ L) :
    LiesOn (linkSeries L : Ser) s ↑(Sequent.leaves Γ) :=
  liesOn_linkSeries fun p hp =>
    ⟨(h.proofLinking.mem_leaves p hp).1, (h.proofLinking.mem_leaves p hp).2.1,
      (h.proofLinking.mem_leaves p hp).2.2.1, (h.proofLinking.mem_leaves p hp).2.2.2.1⟩

namespace SlackInterpretation

/-- **Exact leaf meets in `σ`**: every point of a leaf meets every test of the leaf in `σ`. -/
def ExactLeafMeet (T : SlackInterpretation q s) (σ : Ser) : Prop :=
  ∀ l, ∀ v ∈ T.leafPoints l, ∀ x ∈ T.leafTests l, execute {l} (v + x) = σ

omit [DecidableEq Sym] in
/-- A sum of points of the leaves of `B` lies on `B`, with the signs of points. -/
theorem liesOn_of_mem_sum_leafPoints (T : SlackInterpretation q s) {B : Finset Sym} {u : Ser}
    (hu : u ∈ ∑ l ∈ B, T.leafPoints l) : LiesOn u s ↑B :=
  liesOn_of_mem_finsetSum B (fun l hl x hx => (T.liesOn_leafPoints l x hx).mono
    (Set.singleton_subset_iff.2 (Finset.mem_coe.2 hl))) hu

namespace BlockTests

variable {T : SlackInterpretation q s}

/-! ### Block tests from one leaf at a time, and exact meets -/

/-- **The split law from one leaf at a time**: if composing a point of a leaf `l` of `B` with a
test of `B` gives a test of `B` without `l` when that is nonempty, then composing a sum of points
of the leaves of `B₁` with a test of `B₁ ∪ B₂`, for `B₂` nonempty and disjoint from `B₁`, gives a
test of `B₂`: the leaves of `B₁` one at a time, by staging (X2). -/
theorem split_of_erase {tests : Finset Sym → Set Ser}
    (erase : ∀ {B : Finset Sym} {l : Sym}, l ∈ B → (B.erase l).Nonempty →
      ∀ v ∈ T.leafPoints l, ∀ x ∈ tests B, execute {l} (v + x) ∈ tests (B.erase l))
    {B₂ : Finset Sym} (h₂ : B₂.Nonempty) :
    ∀ B₁ : Finset Sym, Disjoint B₁ B₂ → ∀ u ∈ (∑ l ∈ B₁, T.leafPoints l),
      ∀ x ∈ tests (B₁ ∪ B₂), execute ↑B₁ (u + x) ∈ tests B₂ := by
  intro B₁
  induction B₁ using Finset.induction_on with
  | empty =>
    intro _ u hu x hx
    rw [Finset.sum_empty, Set.mem_zero] at hu
    rw [Finset.empty_union] at hx
    rwa [hu, zero_add, Finset.coe_empty, execute_empty]
  | insert a B ha ih =>
    intro hd u hu x hx
    rw [Finset.sum_insert ha] at hu
    obtain ⟨v, hv, u', hu', rfl⟩ := Set.mem_add.1 hu
    have haB₂ : a ∉ B₂ := Finset.disjoint_left.1 hd (Finset.mem_insert_self a B)
    have haBB : a ∉ B ∪ B₂ := Finset.notMem_union.2 ⟨ha, haB₂⟩
    have hx' : execute {a} (v + x) ∈ tests (B ∪ B₂) := by
      have hmem : a ∈ insert a B ∪ B₂ := Finset.mem_union_left _ (Finset.mem_insert_self a B)
      have hne : ((insert a B ∪ B₂).erase a).Nonempty := by
        rw [Finset.insert_union, Finset.erase_insert haBB]
        exact h₂.mono Finset.subset_union_right
      have h' := erase hmem hne v hv x hx
      rwa [Finset.insert_union, Finset.erase_insert haBB] at h'
    have hu'a : NoLiteralOn u' ({a} : Set Sym) :=
      (T.liesOn_of_mem_sum_leafPoints hu').noLiteralOn
        (Set.disjoint_singleton_right.2 (Finset.mem_coe.not.2 ha))
    have h := ih (Finset.disjoint_of_subset_left (Finset.subset_insert a B) hd) u' hu' _ hx'
    rw [Finset.coe_insert, Set.insert_eq, show v + u' + x = (v + x) + u' by abel,
      ← execute_add_execute _ _ _ _ hu'a, add_comm]
    exact h

/-- **Block tests from one leaf at a time**: a set of tests at each finite set of leaves, lying on
it with the signs of tests, with the leaf law (F1), and the split law for one leaf: composing a
point of a leaf `l` of `B` with a test of `B` gives a test of `B` without `l` when that is
nonempty. The split law (F2) follows (`split_of_erase`). -/
def ofErase (T : SlackInterpretation q s) (tests : Finset Sym → Set Ser)
    (liesOn : ∀ B, ∀ x ∈ tests B, LiesOn x (flipSigns s) ↑B)
    (subset_leafTests : ∀ l, tests {l} ⊆ T.leafTests l)
    (erase : ∀ {B : Finset Sym} {l : Sym}, l ∈ B → (B.erase l).Nonempty →
      ∀ v ∈ T.leafPoints l, ∀ x ∈ tests B, execute {l} (v + x) ∈ tests (B.erase l)) :
    T.BlockTests where
  tests := tests
  liesOn := liesOn
  subset_leafTests := subset_leafTests
  split {B₁ _} hd _ h₂ u hu x hx := split_of_erase erase h₂ B₁ hd u hu x hx

variable (X : T.BlockTests)

/-- **The exact meet of a block**: with exact leaf meets in `σ`, a sum of points of the leaves of
a nonempty block meets each block test of it in `σ`: by the split law down to one leaf. -/
theorem execute_add_eq_of_exactLeafMeet {σ : Ser} (hmeet : T.ExactLeafMeet σ) {b : Finset Sym}
    (hb : b.Nonempty) {u x : Ser} (hu : u ∈ ∑ l ∈ b, T.leafPoints l) (hx : x ∈ X.tests b) :
    execute ↑b (u + x) = σ := by
  obtain ⟨l, hl⟩ := hb
  have hbl : b = insert l (b.erase l) := (Finset.insert_erase hl).symm
  rw [hbl, Finset.sum_insert (Finset.notMem_erase l b)] at hu
  obtain ⟨v, hv, u', hu', rfl⟩ := Set.mem_add.1 hu
  rcases (b.erase l).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, Set.mem_zero] at hu'
    rw [he, Finset.insert_empty] at hbl
    subst hu' hbl
    simp only [add_zero, Finset.coe_singleton]
    exact hmeet l v hv x (X.subset_leafTests l hx)
  · have hx' : x ∈ X.tests (b.erase l ∪ {l}) := by
      rwa [Finset.union_comm, ← Finset.insert_eq, ← hbl]
    have hy := X.split (Finset.disjoint_singleton_right.2 (Finset.notMem_erase l b)) hne
      (Finset.singleton_nonempty l) u' hu' x hx'
    have hvl : NoLiteralOn v ↑(b.erase l) :=
      (T.liesOn_leafPoints l v hv).noLiteralOn
        (Set.disjoint_singleton_left.2 (Finset.mem_coe.not.2 (Finset.notMem_erase l b)))
    have hbs : (↑b : Set Sym) = ↑(b.erase l) ∪ {l} := by
      rw [← Finset.coe_singleton, ← Finset.coe_union, Finset.union_comm, ← Finset.insert_eq,
        ← hbl]
    rw [hbs, show v + u' + x = (u' + x) + v by abel, ← execute_add_execute _ _ _ _ hvl, add_comm]
    exact hmeet l v hv _ (X.subset_leafTests l hy)

/-! ### The composite law -/

/-- **The composite law** for a proof with linking `L` and `m` counted mix rules, of the sequent
`Γ`: for the blocks `B` of every switching of `Γ` (`Sequent.SwitchingBlocks`) and every block `b`
of it, the series of `L`, composed on the leaves outside `b` with a block test at each other
block, is `m • σ` plus a sum of points of the leaves of `b`. -/
def Composite (σ : Ser) (m : ℕ) (Γ : List (Formula Sym)) (L : Finset (Sym × Sym)) : Prop :=
  ∀ B, Sequent.SwitchingBlocks Γ B → ∀ b ∈ B, ∀ y ∈ ∑ b' ∈ B.erase b, X.tests b',
    ∃ u ∈ ∑ l ∈ b, T.leafPoints l,
      execute (↑(Sequent.leaves Γ) \ ↑b) (y + linkSeries L) = m • σ + u

/-- **The composite law at an axiom**: by the snake property, the wire carries the test of one
leaf to a point of the other. -/
theorem composite_axiom {atom : Sym → Atom} (hT : T.Snake atom) {σ : Ser} {i j : Sym}
    (hi : s i = .pos) (hj : s j = .neg) (hij : atom i = atom j)
    (hΓ : Sequent.DistinctLeaves [Formula.leaf j, .leaf i]) :
    X.Composite σ 0 [.leaf j, .leaf i] {(i, j)} := by
  have hne : i ≠ j := by
    intro h'
    obtain ⟨-, hd', -⟩ := Sequent.distinctLeaves_cons.1 hΓ
    simp only [Formula.leaves, Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty,
      Finset.disjoint_singleton] at hd'
    exact hd' h'.symm
  have hji : ({j} : Finset Sym) ≠ {i} := fun h' => hne (Finset.singleton_injective h').symm
  rintro B ⟨wj, _, ⟨wi, B', hB', rfl⟩, rfl⟩ b hb y hy
  rw [show B' = ∅ from hB'] at hb hy
  cases wj
  cases wi
  simp only [Switching.blocks_leaf, Finset.union_empty] at hb hy
  rw [linkSeries_singleton, leaves_pair]
  rcases Finset.mem_union.1 hb with hb | hb <;> rw [Finset.mem_singleton] at hb <;> subst hb
  · rw [Finset.erase_union_distrib, Finset.erase_singleton, Finset.empty_union,
      Finset.erase_eq_of_notMem (Finset.mem_singleton.not.2 hji), Finset.sum_singleton] at hy
    refine ⟨execute {i} (y + wire i j), ?_, ?_⟩
    · rw [Finset.sum_singleton]
      exact (hT i j hi hj hij hne).2 y (X.subset_leafTests i hy)
    · rw [zero_nsmul, zero_add, Finset.coe_singleton, Set.union_sdiff_left,
        Set.sdiff_singleton_eq_self (Set.mem_singleton_iff.not.2 hne.symm)]
  · rw [Finset.erase_union_distrib, Finset.erase_singleton, Finset.union_empty,
      Finset.erase_eq_of_notMem (Finset.mem_singleton.not.2 hji.symm), Finset.sum_singleton] at hy
    refine ⟨execute {j} (y + wire i j), ?_, ?_⟩
    · rw [Finset.sum_singleton]
      exact (hT i j hi hj hij hne).1 y (X.subset_leafTests j hy)
    · rw [zero_nsmul, zero_add, Finset.coe_singleton, Set.union_sdiff_right,
        Set.sdiff_singleton_eq_self (Set.mem_singleton_iff.not.2 hne)]

/-- **The composite law at a par**: the blocks of a switching of `G ⅋ H` are those of switchings
of `G` and of `H`, and the leaves do not change. -/
theorem composite_par {σ : Ser} {m : ℕ} {G H : Formula Sym} {Γ : List (Formula Sym)}
    {L : Finset (Sym × Sym)} (ih : X.Composite σ m (G :: H :: Γ) L) :
    X.Composite σ m (.par G H :: Γ) L := by
  rintro B ⟨w, B', hB', rfl⟩ b hb y hy
  have hl : Sequent.leaves (.par G H :: Γ) = Sequent.leaves (G :: H :: Γ) := by
    simp only [Sequent.leaves_cons, Formula.leaves, Finset.union_assoc]
  rw [hl]
  cases w with
  | left g k =>
    rw [Switching.blocks_left, Finset.union_assoc] at hb hy
    exact ih _ ⟨g, k.blocks ∪ B', ⟨k, B', hB', rfl⟩, rfl⟩ b hb y hy
  | right g k =>
    rw [Switching.blocks_right, Finset.union_assoc] at hb hy
    exact ih _ ⟨g, k.blocks ∪ B', ⟨k, B', hB', rfl⟩, rfl⟩ b hb y hy

/-- **The composite law under exchange**: a permutation keeps the blocks and the leaves. -/
theorem composite_perm {σ : Ser} {m : ℕ} {Γ Δ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (hp : Γ.Perm Δ) (ih : X.Composite σ m Γ L) : X.Composite σ m Δ L := by
  intro B hB
  rw [← Sequent.leaves_perm hp]
  exact ih B ((Sequent.switchingBlocks_perm hp).2 hB)

/-- **The composite law at a tensor, a block `b` of one side other than its root**: the other
side is composed first, on its leaves outside its root `r₂`, to `m₂ • σ` plus a sum `u₂` of
points of the leaves of `r₂`; the split law carries the test `xr` of the merged root to a test of
the root `r₁` of the first side; and the first side is composed at `b`. -/
theorem exists_execute_tensor_side {σ : Ser} (hσ : IsScalar σ) {Λ₁ Λ₂ r₁ r₂ b : Finset Sym}
    (hΛ : Disjoint Λ₁ Λ₂) (hr₁ : r₁ ⊆ Λ₁) (hr₂ : r₂ ⊆ Λ₂) (hb : b ⊆ Λ₁) (hn₁ : r₁.Nonempty)
    (hn₂ : r₂.Nonempty) {xr y₁ z₂ u₂ : Ser} {m₁ m₂ : ℕ} (hxr : xr ∈ X.tests (r₂ ∪ r₁))
    (hy₁ : NoLiteralOn y₁ ↑Λ₂) (hz₂ : execute (↑Λ₂ \ ↑r₂) z₂ = m₂ • σ + u₂)
    (hu₂ : u₂ ∈ ∑ l ∈ r₂, T.leafPoints l)
    (ih : ∀ x ∈ X.tests r₁, ∃ u ∈ ∑ l ∈ b, T.leafPoints l,
      execute (↑Λ₁ \ ↑b) (x + y₁) = m₁ • σ + u) :
    ∃ u ∈ ∑ l ∈ b, T.leafPoints l,
      execute (↑(Λ₁ ∪ Λ₂) \ ↑b) (xr + y₁ + z₂) = (m₁ + m₂) • σ + u := by
  have hΛc : Disjoint (↑Λ₁ : Set Sym) ↑Λ₂ := Finset.disjoint_coe.2 hΛ
  obtain ⟨u, hu, he⟩ := ih _ (X.split (Finset.disjoint_of_subset_left hr₂
    (Finset.disjoint_of_subset_right hr₁ hΛ.symm)) hn₂ hn₁ u₂ hu₂ xr hxr)
  refine ⟨u, hu, ?_⟩
  have hrest : NoLiteralOn (xr + y₁) (↑Λ₂ \ ↑r₂) := by
    refine ((X.liesOn _ xr hxr).noLiteralOn ?_).add (hy₁.mono Set.sdiff_subset)
    rw [Finset.coe_union, Set.disjoint_union_left]
    exact ⟨Set.disjoint_sdiff_right, hΛc.mono (Finset.coe_subset.2 hr₁) Set.sdiff_subset⟩
  have hsets : (↑(Λ₁ ∪ Λ₂) \ ↑b : Set Sym) = (↑Λ₂ \ ↑r₂) ∪ (↑r₂ ∪ (↑Λ₁ \ ↑b)) := by
    rw [Finset.coe_union, union_sdiff_of_subset_left (Finset.coe_subset.2 hb) hΛc,
      ← Set.union_assoc, Set.sdiff_union_of_subset (Finset.coe_subset.2 hr₂)]
  rw [hsets, show xr + y₁ + z₂ = z₂ + (xr + y₁) by abel, ← execute_add_execute _ _ _ _ hrest,
    hz₂, add_assoc (m₂ • σ), execute_add_of_noLiteralOn _ _ ((hσ.nsmul m₂).noLiteralOn _),
    ← add_assoc u₂, ← execute_add_execute _ _ _ _ (hy₁.mono (Finset.coe_subset.2 hr₂)), he,
    add_nsmul]
  abel

/-- **The composite law at a tensor**: at the merged root, each side is composed apart at its root,
by independent parts (X3); at a block of one side, by `exists_execute_tensor_side`. -/
theorem composite_tensor {σ : Ser} (hσ : IsScalar σ) {m m' : ℕ} {G H : Formula Sym}
    {Γ Δ : List (Formula Sym)} {L L' : Finset (Sym × Sym)}
    (hΓ : Sequent.DistinctLeaves (.tensor G H :: (Γ ++ Δ)))
    (hL : LiesOn (linkSeries L : Ser) s ↑(Sequent.leaves (G :: Γ)))
    (hL' : LiesOn (linkSeries L' : Ser) s ↑(Sequent.leaves (H :: Δ))) (hLL' : Disjoint L L')
    (ih : X.Composite σ m (G :: Γ) L) (ih' : X.Composite σ m' (H :: Δ) L') :
    X.Composite σ (m + m') (.tensor G H :: (Γ ++ Δ)) (L ∪ L') := by
  obtain ⟨hD₁, hD₂, hΛ⟩ := Sequent.distinctLeaves_of_tensor hΓ
  obtain ⟨hG, hGΓ, hΓ₁⟩ := Sequent.distinctLeaves_cons.1 hD₁
  obtain ⟨hH, hHΔ, hΔ₁⟩ := Sequent.distinctLeaves_cons.1 hD₂
  have hΛc : Disjoint (↑(Sequent.leaves (G :: Γ)) : Set Sym) ↑(Sequent.leaves (H :: Δ)) :=
    Finset.disjoint_coe.2 hΛ
  have hleaves : Sequent.leaves (.tensor G H :: (Γ ++ Δ)) =
      Sequent.leaves (G :: Γ) ∪ Sequent.leaves (H :: Δ) := by
    simp only [Sequent.leaves_cons, Sequent.leaves_append, Formula.leaves]
    exact Finset.union_union_union_comm _ _ _ _
  rintro B ⟨w, B₀, hB₀, rfl⟩ b hb y hy
  obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := Sequent.switchingBlocks_append.1 hB₀
  cases w with
  | tensor g k =>
  have wg := g.wellFormed hG
  have wk := k.wellFormed hH
  have hP₁ : Sequent.SwitchingBlocks (G :: Γ) (insert g.root (g.others ∪ B₁)) :=
    ⟨g, B₁, hB₁, by rw [Switching.blocks, Finset.insert_union]⟩
  have hP₂ : Sequent.SwitchingBlocks (H :: Δ) (insert k.root (k.others ∪ B₂)) :=
    ⟨k, B₂, hB₂, by rw [Switching.blocks, Finset.insert_union]⟩
  have hs₁ := hP₁.subset_nonempty hD₁
  have hs₂ := hP₂.subset_nonempty hD₂
  have hr₁ := hs₁ _ (Finset.mem_insert_self _ _)
  have hr₂ := hs₂ _ (Finset.mem_insert_self _ _)
  have hO₁ : ∀ c ∈ g.others ∪ B₁, c ⊆ Sequent.leaves (G :: Γ) :=
    fun c hc => (hs₁ c (Finset.mem_insert_of_mem hc)).1
  have hO₂ : ∀ c ∈ k.others ∪ B₂, c ⊆ Sequent.leaves (H :: Δ) :=
    fun c hc => (hs₂ c (Finset.mem_insert_of_mem hc)).1
  have hg₁ : g.root ∉ g.others ∪ B₁ := Finset.notMem_union.2 ⟨wg.root_not_mem,
    notMem_of_disjoint (fun c hc => (hB₁.subset_nonempty hΓ₁ c hc).1) subset_rfl
      (wg.subset _ g.root_mem_blocks) (wg.nonempty _ g.root_mem_blocks) hGΓ⟩
  have hk₂ : k.root ∉ k.others ∪ B₂ := Finset.notMem_union.2 ⟨wk.root_not_mem,
    notMem_of_disjoint (fun c hc => (hB₂.subset_nonempty hΔ₁ c hc).1) subset_rfl
      (wk.subset _ k.root_mem_blocks) (wk.nonempty _ k.root_mem_blocks) hHΔ⟩
  have hmr : g.root ∪ k.root ∉ (g.others ∪ B₁) ∪ (k.others ∪ B₂) := Finset.notMem_union.2
    ⟨notMem_of_disjoint hO₁ Finset.subset_union_right hr₂.1 hr₂.2 hΛ.symm,
      notMem_of_disjoint hO₂ Finset.subset_union_left hr₁.1 hr₁.2 hΛ⟩
  have hO₁₂ : Disjoint (g.others ∪ B₁) (k.others ∪ B₂) := Finset.disjoint_left.2 fun {c} hc₁ hc₂ =>
    notMem_of_disjoint hO₂ subset_rfl (hO₁ _ hc₁) (hs₁ _ (Finset.mem_insert_of_mem hc₁)).2 hΛ hc₂
  have hB : (Switching.tensor g k).blocks ∪ (B₁ ∪ B₂) =
      insert (g.root ∪ k.root) ((g.others ∪ B₁) ∪ (k.others ∪ B₂)) := by
    rw [Switching.blocks_tensor, Finset.insert_union, Finset.union_union_union_comm]
  -- the tests of blocks of one side lie on its leaves
  have hl₁ : ∀ {c : Finset (Finset Sym)} {y₁ : Ser}, c ⊆ g.others ∪ B₁ →
      y₁ ∈ ∑ b' ∈ c, X.tests b' → NoLiteralOn (y₁ + linkSeries L) ↑(Sequent.leaves (H :: Δ)) :=
    fun hc hy₁ => ((X.liesOn_of_mem_sum (fun c' hc' => Finset.coe_subset.2 (hO₁ c' (hc hc')))
      hy₁).noLiteralOn hΛc).add (hL.noLiteralOn hΛc)
  have hl₂ : ∀ {c : Finset (Finset Sym)} {y₂ : Ser}, c ⊆ k.others ∪ B₂ →
      y₂ ∈ ∑ b' ∈ c, X.tests b' → NoLiteralOn (y₂ + linkSeries L') ↑(Sequent.leaves (G :: Γ)) :=
    fun hc hy₂ => ((X.liesOn_of_mem_sum (fun c' hc' => Finset.coe_subset.2 (hO₂ c' (hc hc')))
      hy₂).noLiteralOn hΛc.symm).add (hL'.noLiteralOn hΛc.symm)
  rw [hB] at hb hy
  rw [hleaves, linkSeries_union hLL']
  rcases Finset.mem_insert.1 hb with rfl | hb
  · rw [Finset.erase_insert hmr, Finset.sum_union hO₁₂] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_add.1 hy
    obtain ⟨u₁, hu₁, he₁⟩ := ih _ hP₁ g.root (Finset.mem_insert_self _ _) y₁
      (by rwa [Finset.erase_insert hg₁])
    obtain ⟨u₂, hu₂, he₂⟩ := ih' _ hP₂ k.root (Finset.mem_insert_self _ _) y₂
      (by rwa [Finset.erase_insert hk₂])
    refine ⟨u₁ + u₂, ?_, ?_⟩
    · rw [Finset.sum_union (Finset.disjoint_of_subset_left hr₁.1
        (Finset.disjoint_of_subset_right hr₂.1 hΛ))]
      exact Set.add_mem_add hu₁ hu₂
    · rw [show y₁ + y₂ + (linkSeries L + linkSeries L') =
          (y₁ + linkSeries L) + (y₂ + linkSeries L') by abel,
        execute_union_sdiff_union_add hΛ hr₁.1 hr₂.1 (hl₁ subset_rfl hy₁) (hl₂ subset_rfl hy₂),
        he₁, he₂, add_nsmul]
      abel
  · have hne : g.root ∪ k.root ≠ b := fun h' => hmr (h' ▸ hb)
    rw [Finset.erase_insert_of_ne hne] at hy
    rcases Finset.mem_union.1 hb with hb₁ | hb₂
    · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hO₁₂ hb₁),
        Finset.sum_insert fun h' => hmr (Finset.union_subset_union (Finset.erase_subset b _)
          (Finset.Subset.refl _) h'),
        Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset b _) hO₁₂)] at hy
      obtain ⟨xr, hxr, y', hy', rfl⟩ := Set.mem_add.1 hy
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_add.1 hy'
      obtain ⟨u₂, hu₂, he₂⟩ := ih' _ hP₂ k.root (Finset.mem_insert_self _ _) y₂
        (by rwa [Finset.erase_insert hk₂])
      have hgb : g.root ≠ b := fun h' => hg₁ (h' ▸ hb₁)
      obtain ⟨u, hu, he⟩ := X.exists_execute_tensor_side hσ hΛ hr₁.1 hr₂.1 (hO₁ b hb₁) hr₁.2
        hr₂.2 (by rwa [Finset.union_comm] at hxr) (hl₁ (Finset.erase_subset b _) hy₁) he₂ hu₂
        fun x hx => by
          have h' := ih _ hP₁ b (Finset.mem_insert_of_mem hb₁) (x + y₁) (by
            rw [Finset.erase_insert_of_ne hgb,
              Finset.sum_insert fun h'' => hg₁ (Finset.mem_of_mem_erase h'')]
            exact Set.add_mem_add hx hy₁)
          rwa [add_assoc] at h'
      refine ⟨u, hu, Eq.trans ?_ he⟩
      congr 1
      abel
    · rw [Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hO₁₂ hb₂),
        Finset.sum_insert fun h' => hmr (Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.erase_subset b _) h'),
        Finset.sum_union (Finset.disjoint_of_subset_right (Finset.erase_subset b _) hO₁₂)] at hy
      obtain ⟨xr, hxr, y', hy', rfl⟩ := Set.mem_add.1 hy
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_add.1 hy'
      obtain ⟨u₁, hu₁, he₁⟩ := ih _ hP₁ g.root (Finset.mem_insert_self _ _) y₁
        (by rwa [Finset.erase_insert hg₁])
      have hkb : k.root ≠ b := fun h' => hk₂ (h' ▸ hb₂)
      obtain ⟨u, hu, he⟩ := X.exists_execute_tensor_side hσ hΛ.symm hr₂.1 hr₁.1 (hO₂ b hb₂)
        hr₂.2 hr₁.2 hxr (hl₂ (Finset.erase_subset b _) hy₂) he₁ hu₁
        fun x hx => by
          have h' := ih' _ hP₂ b (Finset.mem_insert_of_mem hb₂) (x + y₂) (by
            rw [Finset.erase_insert_of_ne hkb,
              Finset.sum_insert fun h'' => hk₂ (Finset.mem_of_mem_erase h'')]
            exact Set.add_mem_add hx hy₂)
          rwa [add_assoc] at h'
      refine ⟨u, hu, ?_⟩
      rw [Finset.union_comm, add_comm m'] at he
      refine Eq.trans ?_ he
      congr 1
      abel

variable {X} in
/-- **The fully tested law**: with exact leaf meets in a scalar `σ`, if the composite law holds
for a proof with `m` counted mix rules of a nonempty sequent with distinct leaves, then the series
of its linking, composed on all the leaves with a block test at each block of a switching, is
`(m + 1) • σ`: by the composite law at the root of the switching of the first formula, and the
exact meet of that block. -/
theorem Composite.execute_add_linkSeries_eq {σ : Ser} (hσ : IsScalar σ)
    (hmeet : T.ExactLeafMeet σ) {m : ℕ} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (hc : X.Composite σ m Γ L) (hΓ : Sequent.DistinctLeaves Γ) (hne : Γ ≠ [])
    {B : Finset (Finset Sym)} (hB : Sequent.SwitchingBlocks Γ B) {y : Ser}
    (hy : y ∈ ∑ b ∈ B, X.tests b) :
    execute ↑(Sequent.leaves Γ) (y + linkSeries L) = (m + 1) • σ := by
  obtain ⟨G, Γ', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨w, B', hB', rfl⟩ := hB
  have hb₀ : w.root ∈ w.blocks ∪ B' := Finset.mem_union_left _ w.root_mem_blocks
  have hsub := Sequent.SwitchingBlocks.subset_nonempty (Γ := G :: Γ') ⟨w, B', hB', rfl⟩ hΓ
    w.root hb₀
  rw [← Finset.insert_erase hb₀, Finset.sum_insert (Finset.notMem_erase _ _)] at hy
  obtain ⟨x₀, hx₀, y', hy', rfl⟩ := Set.mem_add.1 hy
  obtain ⟨u, hu, he⟩ := hc _ ⟨w, B', hB', rfl⟩ w.root hb₀ y' hy'
  have hx₀l : NoLiteralOn x₀ (↑(Sequent.leaves (G :: Γ')) \ ↑w.root) :=
    (X.liesOn _ x₀ hx₀).noLiteralOn Set.disjoint_sdiff_right
  rw [← Set.sdiff_union_of_subset (Finset.coe_subset.2 hsub.1),
    show x₀ + y' + linkSeries L = (y' + linkSeries L) + x₀ by abel,
    ← execute_add_execute _ _ _ _ hx₀l, he, add_assoc,
    execute_add_of_noLiteralOn _ _ ((hσ.nsmul m).noLiteralOn _),
    X.execute_add_eq_of_exactLeafMeet hmeet hsub.2 hu hx₀, succ_nsmul]

/-- **The composite law at a mix rule**: the side without `b` is fully tested, and gives
`(m' + 1) • σ` (`Composite.execute_add_linkSeries_eq`); the two sides are composed apart, by
independent parts (X3). -/
theorem composite_mix {σ : Ser} (hσ : IsScalar σ) (hmeet : T.ExactLeafMeet σ) {m m' : ℕ}
    {Γ Δ : List (Formula Sym)} {L L' : Finset (Sym × Sym)}
    (hΓΔ : Sequent.DistinctLeaves (Γ ++ Δ)) (hne : Γ ≠ []) (hne' : Δ ≠ [])
    (hL : LiesOn (linkSeries L : Ser) s ↑(Sequent.leaves Γ))
    (hL' : LiesOn (linkSeries L' : Ser) s ↑(Sequent.leaves Δ)) (hLL' : Disjoint L L')
    (ih : X.Composite σ m Γ L) (ih' : X.Composite σ m' Δ L') :
    X.Composite σ (m + m' + 1) (Γ ++ Δ) (L ∪ L') := by
  obtain ⟨hΓ, hΔ, hΛ⟩ := Sequent.distinctLeaves_append.1 hΓΔ
  have hΛc : Disjoint (↑(Sequent.leaves Γ) : Set Sym) ↑(Sequent.leaves Δ) :=
    Finset.disjoint_coe.2 hΛ
  rintro B hB b hb y hy
  obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := Sequent.switchingBlocks_append.1 hB
  have hs₁ := hB₁.subset_nonempty hΓ
  have hs₂ := hB₂.subset_nonempty hΔ
  have hB₁₂ : Disjoint B₁ B₂ := Finset.disjoint_left.2 fun {c} hc₁ hc₂ =>
    notMem_of_disjoint (fun c hc => (hs₂ c hc).1) subset_rfl (hs₁ _ hc₁).1 (hs₁ _ hc₁).2 hΛ hc₂
  rw [Sequent.leaves_append, linkSeries_union hLL']
  rcases Finset.mem_union.1 hb with hb₁ | hb₂
  · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hB₁₂ hb₁),
      Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset b _) hB₁₂)] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_add.1 hy
    obtain ⟨u, hu, he⟩ := ih B₁ hB₁ b hb₁ y₁ hy₁
    refine ⟨u, hu, ?_⟩
    have h₁ : NoLiteralOn (y₁ + linkSeries L) ↑(Sequent.leaves Δ) :=
      ((X.liesOn_of_mem_sum (fun c hc => Finset.coe_subset.2
        (hs₁ c (Finset.mem_of_mem_erase hc)).1) hy₁).noLiteralOn hΛc).add (hL.noLiteralOn hΛc)
    have h₂ : NoLiteralOn (y₂ + linkSeries L') ↑(Sequent.leaves Γ) :=
      ((X.liesOn_of_mem_sum (fun c hc => Finset.coe_subset.2 (hs₂ c hc).1) hy₂).noLiteralOn
        hΛc.symm).add (hL'.noLiteralOn hΛc.symm)
    rw [show y₁ + y₂ + (linkSeries L + linkSeries L') =
        (y₁ + linkSeries L) + (y₂ + linkSeries L') by abel,
      execute_union_sdiff_add hΛ (hs₁ b hb₁).1 h₁ h₂, he,
      ih'.execute_add_linkSeries_eq hσ hmeet hΔ hne' hB₂ hy₂]
    simp only [add_nsmul, one_nsmul]
    abel
  · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hB₁₂ hb₂),
      Finset.sum_union (Finset.disjoint_of_subset_right (Finset.erase_subset b _) hB₁₂)] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_add.1 hy
    obtain ⟨u, hu, he⟩ := ih' B₂ hB₂ b hb₂ y₂ hy₂
    refine ⟨u, hu, ?_⟩
    have h₁ : NoLiteralOn (y₁ + linkSeries L) ↑(Sequent.leaves Δ) :=
      ((X.liesOn_of_mem_sum (fun c hc => Finset.coe_subset.2 (hs₁ c hc).1) hy₁).noLiteralOn
        hΛc).add (hL.noLiteralOn hΛc)
    have h₂ : NoLiteralOn (y₂ + linkSeries L') ↑(Sequent.leaves Γ) :=
      ((X.liesOn_of_mem_sum (fun c hc => Finset.coe_subset.2
        (hs₂ c (Finset.mem_of_mem_erase hc)).1) hy₂).noLiteralOn hΛc.symm).add
          (hL'.noLiteralOn hΛc.symm)
    rw [Finset.union_comm (Sequent.leaves Γ), show y₁ + y₂ + (linkSeries L + linkSeries L') =
        (y₂ + linkSeries L') + (y₁ + linkSeries L) by abel,
      execute_union_sdiff_add hΛ.symm (hs₂ b hb₂).1 h₂ h₁, he,
      ih.execute_add_linkSeries_eq hσ hmeet hΓ hne hB₁ hy₁]
    simp only [add_nsmul, one_nsmul]
    abel

/-- **The composite law** for every proof with counted mix rules of a sequent with distinct
leaves, in an interpretation with the snake property and exact leaf meets in a scalar `σ`: by
induction on the proof. -/
theorem composite {atom : Sym → Atom} (hT : T.Snake atom) {σ : Ser} (hσ : IsScalar σ)
    (hmeet : T.ExactLeafMeet σ) {m : ℕ} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : CountedProofLinking atom s m Γ L) (hΓ : Sequent.DistinctLeaves Γ) :
    X.Composite σ m Γ L := by
  induction h with
  | axiomRule hi hj hij => exact X.composite_axiom hT hi hj hij hΓ
  | par _ ih => exact X.composite_par (ih (Sequent.distinctLeaves_cons_cons_of_par hΓ))
  | tensor h₁ h₂ ih ih' =>
    obtain ⟨hD₁, hD₂, hdisj⟩ := Sequent.distinctLeaves_of_tensor hΓ
    exact X.composite_tensor hσ hΓ (liesOn_linkSeries_of_counted h₁)
      (liesOn_linkSeries_of_counted h₂)
      (h₁.proofLinking.disjoint_of_disjoint_leaves h₂.proofLinking hdisj) (ih hD₁) (ih' hD₂)
  | exchange hp _ ih => exact X.composite_perm hp (ih (hΓ.perm hp.symm))
  | mix h₁ h₂ ih ih' =>
    obtain ⟨hΓ', hΔ', hdisj⟩ := Sequent.distinctLeaves_append.1 hΓ
    exact X.composite_mix hσ hmeet hΓ h₁.ne_nil h₂.ne_nil (liesOn_linkSeries_of_counted h₁)
      (liesOn_linkSeries_of_counted h₂)
      (h₁.proofLinking.disjoint_of_disjoint_leaves h₂.proofLinking hdisj) (ih hΓ') (ih' hΔ')

/-- **The fully tested law** for every proof with `m` counted mix rules of a sequent with distinct
leaves: the series of its linking, composed on all the leaves with a block test at each block of
a switching, is `(m + 1) • σ`. -/
theorem execute_add_linkSeries_eq {atom : Sym → Atom} (hT : T.Snake atom) {σ : Ser}
    (hσ : IsScalar σ) (hmeet : T.ExactLeafMeet σ) {m : ℕ} {Γ : List (Formula Sym)}
    {L : Finset (Sym × Sym)} (h : CountedProofLinking atom s m Γ L)
    (hΓ : Sequent.DistinctLeaves Γ) {B : Finset (Finset Sym)} (hB : Sequent.SwitchingBlocks Γ B)
    {y : Ser} (hy : y ∈ ∑ b ∈ B, X.tests b) :
    execute ↑(Sequent.leaves Γ) (y + linkSeries L) = (m + 1) • σ :=
  (X.composite hT hσ hmeet h hΓ).execute_add_linkSeries_eq hσ hmeet hΓ h.ne_nil hB hy

/-- **The composite law for one formula**: for a proof of a formula `F` with distinct leaves, with
the linking `L` and `m` counted mix rules, at every block `b` of every switching of `F`, the
series of `L`, composed on the leaves outside `b` with a block test at each other block, is
`m • σ` plus a sum of points of the leaves of `b`. -/
theorem exists_execute_add_linkSeries_of_switching {atom : Sym → Atom} (hT : T.Snake atom)
    {σ : Ser} (hσ : IsScalar σ) (hmeet : T.ExactLeafMeet σ) {m : ℕ} {F : Formula Sym}
    {L : Finset (Sym × Sym)} (h : CountedProofLinking atom s m [F] L) (hF : F.DistinctLeaves)
    (w : Switching F) {b : Finset Sym} (hb : b ∈ w.blocks) {y : Ser}
    (hy : y ∈ ∑ b' ∈ w.blocks.erase b, X.tests b') :
    ∃ u ∈ ∑ l ∈ b, T.leafPoints l,
      execute (↑F.leaves \ ↑b) (y + linkSeries L) = m • σ + u := by
  have h' := X.composite hT hσ hmeet h (distinctLeaves_singleton hF) (w.blocks ∪ ∅)
    ⟨w, ∅, rfl, rfl⟩ b (by rwa [Finset.union_empty]) y (by rwa [Finset.union_empty])
  rwa [Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty] at h'

end BlockTests

end SlackInterpretation

end Contraction.UniformPoints
