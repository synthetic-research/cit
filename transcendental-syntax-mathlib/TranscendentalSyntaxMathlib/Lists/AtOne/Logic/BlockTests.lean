import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.InterfacePolars
import TranscendentalSyntaxMathlib.ProofNets.Switchings

/-!
# Block tests from two facts at each leaf

Paper III (Logic) at main 1bc4e5e9, the lemma "Recorded block tests" (LOG-153), being placed in
Section 5.6, parts (1) and (2) for one switching, proved as the paper's appendix proves it: by the
induction of Lemma 5.20 (LOG-065, block tests with closures), with two facts at each leaf in place
of the computation at a leaf. Part (1) cannot be proved alone, since at `G ⊗ H` it uses part (2)
for `G`; so both parts are proved by one induction over formulas (`blockTests_joint`).

The setting is abstract, so that the one induction serves several interpretations. The lemma is
stated and proved for series at 1, not for the tight types of Prog. For a formula with distinct
leaves whose generators lie on their leaves, `Formula.type` is, read in `Sym`, the tight type of
the formula in Prog built with the tensor and the par of `Types/` (`ProgPolars`:
`Formula.image_progPoints`, `Formula.progType_tensor`, `Formula.progType_par`).

* The focus is any predicate `q` on series, and the types are those of the paper's one set of
  symbols (`polarOn`, `closureOn` from `InterfacePolars`).
* The leaves of a formula are symbols, with the signs `s` of their points. The type of a leaf `a`
  is given by generators `V a` of its points; for a polar leaf they are all its points.
* The shifts and their records are any `Shifts`: configurations without literals, closed under
  products, with an additive record map whose values have no literals. `recordShifts` (in
  `RecordedBlockTests`) is the record focus; the shift `1` with the record `0` gives the block
  tests of Lemma 5.14 (LOG-059).
* A leaf part, a main clause `μ a` and auxiliary clauses `aux a`, is any data with the two facts
  of the paper (`LeafPart`): (L1) `μ^a M + aux^a + rec(M)` is a test of the leaf for every shift
  `M`; (L2) for a generator `v` of the leaf and `E` without literals at `a`, executing `a` in
  `v + μ^a E + aux^a` gives `E M_v + rec(M_v)` for a shift `M_v`. (L1) follows from (L2) when the
  focus accepts `δ_K + rec(K)` for every shift `K` (`LeafPart.of_execute`).

Contents.

* **Types of formulas** (`Formula.type`, `Formula.points`, `Formula.tests`): Definition 4.9
  (LOG-036) read in one set of symbols. The points of `G ⊗ H` are the closure of the sums of
  points of `G` and `H`, and its tests their polar; dually for `G ⅋ H`. The types are tight
  (`Formula.tests_eq_polarOn`, `Formula.points_eq_polarOn`).
* **Block tests** (`blockTest`, `blockTests`): the recorded block test
  `θ^b = (∏_{i ∈ b} μ^i) M_b + Σ_{i ∈ b} aux^i + rec(M_b)` and the sum over blocks.
* **A block at once** (`execution_block`): executing the leaves of `b` in a sum of generators plus
  `(∏_{i ∈ b} μ^i) E + Σ_{i ∈ b} aux^i` gives `E M_V + rec(M_V)`, one leaf at a time by (L2) and
  staging; the shifts multiply along the leaves, as `rec` is additive.
* **The cases** (`testsPart_leaf`, `pointsPart_leaf`, `testsPart_par`, `pointsPart_par`,
  `testsPart_tensor`, `pointsPart_tensor`): the steps of the appendix proof. At a tensor, part (1)
  takes the point that part (2) for `G` gives at its root block and transfers it
  (`polarOn_transfer`) to the tests of `H`; part (2) uses transfer for its other blocks and
  stability (`add_mem_closureOn`) for the root.
* **The lemma** (`blockTests_joint`, `blockTests_mem_tests` for part (1), `execution_mem_block`
  and `execution_mem_tensor` for part (2)). The tensor `T_b` of the types of the leaves of a
  block, bracketed in any way (`Formula.TensorOnly`), has for its points the closure of the sum
  of their generators (`Formula.points_of_tensorOnly`).

Core declarations used: `Sign`, `Sign.flip`. Package declarations used: `Configuration`,
`Configuration.Free`, `Configuration.free_mul`, `Configuration.free_union` (from
`ConfigurationAlgebra`); `Configuration.free_iff_heads`, `Series.single`, `Series.LiesOn`,
`Series.NoLiteralOn` (from `AtOne.Series` and `AtOne.Scalars`); `Series.execution`,
`Series.execution_staging`, `Series.execution_empty` (from `AtOne.Staging`);
`Series.execution_add_inert`, `Series.execution_independent` (from `AtOne.Parts`); and the
declarations of `InterfacePolars` and `Switchings`.
-/

namespace Contraction.AtOne

universe u

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open scoped Pointwise

/-- **Shifts and their records**: the configurations allowed as the shifts `M_b` of the block
tests, without literals and closed under products, with an additive map `rec` to series without
literals. At the record focus they are the configurations without literals and free of records,
with their records (`recordShifts`); the shift `1` alone, with the record `0`, gives the block
tests of Lemma 5.14 (LOG-059). -/
structure Shifts (Sym : Type u) where
  /-- The configurations allowed as shifts. -/
  IsShift : Configuration Sym → Prop
  /-- The record `rec(M)` of a shift `M`. -/
  record : Configuration Sym → Series Sym
  isShift_one : IsShift 1
  isShift_mul : ∀ {C D : Configuration Sym}, IsShift C → IsShift D → IsShift (C * D)
  free_of_isShift : ∀ {C : Configuration Sym}, IsShift C → C.Free Set.univ
  record_one : record 1 = 0
  record_mul : ∀ C D : Configuration Sym, record (C * D) = record C + record D
  noLiteralOn_record : ∀ {C : Configuration Sym}, IsShift C → (record C).NoLiteralOn Set.univ

variable {Sym : Type u} [DecidableEq Sym]

section Definitions

variable (q : Series Sym → Prop) (s : Sym → Sign) (V : Sym → Set (Series Sym))
  (S : Shifts Sym) (μ : Sym → Configuration Sym) (aux : Sym → Series Sym)

/-- **A leaf part at the leaf `a`, with its two facts**: a main clause `μ^a` and auxiliary
clauses `aux^a` on `a`, with the sign of the tests of the leaf, such that (L1) and (L2) of the
proof of the lemma "Recorded block tests" hold, for the generators `V a` of the points of the
leaf. -/
structure LeafPart (a : Sym) : Prop where
  /-- The generators lie on `a`, with the sign of the points. -/
  generators_liesOn : ∀ v ∈ V a, v.LiesOn (signedOn s {a})
  /-- The literals of the main clause are on `a`, with the sign of the tests. -/
  heads_main : (μ a).heads ⊆ signedOn (flipSigns s) {a}
  /-- So are those of the auxiliary clauses. -/
  aux_liesOn : (aux a).LiesOn (signedOn (flipSigns s) {a})
  /-- (L1): for every shift `M`, `μ^a M + aux^a + rec(M)` is a test of the leaf. -/
  test : ∀ M : Configuration Sym, S.IsShift M →
    Series.single (μ a * M) 1 + aux a + S.record M ∈ polarOn q (flipSigns s) {a} (V a)
  /-- (L2): for every generator `v` there is a shift `M_v` such that executing `a` in
  `v + μ^a E + aux^a` gives `E M_v + rec(M_v)`, for every `E` without literals on `a`. -/
  execute : ∀ v ∈ V a, ∃ Mv : Configuration Sym, S.IsShift Mv ∧
    ∀ E : Configuration Sym, E.Free {a} →
      (v + Series.single (μ a * E) 1 + aux a).execution {a} =
        Series.single (E * Mv) 1 + S.record Mv

/-- **The recorded block test** `θ^b = (∏_{i ∈ b} μ^i) M + Σ_{i ∈ b} aux^i + rec(M)` of the block
`b` with the shift `M`. -/
noncomputable def blockTest (M : Configuration Sym) (b : Finset Sym) : Series Sym :=
  Series.single ((∏ i ∈ b, μ i) * M) 1 + ∑ i ∈ b, aux i + S.record M

/-- The sum of the block tests of the blocks `B`, with the shifts `M`. -/
noncomputable def blockTests (M : Finset Sym → Configuration Sym) (B : Finset (Finset Sym)) :
    Series Sym :=
  ∑ b ∈ B, blockTest S μ aux (M b) b

section Formula

open TranscendentalSyntax.ProofNets.Formula

/-- The points and the tests of a formula: Definition 4.9 (LOG-036) for tight types, read in one
set of symbols. A leaf `a` has for its points the closure of its generators `V a`. The points of
`G ⊗ H` are the closure of the sums of points of `G` and `H`, and its tests their polar, which are
the maps from `G` to the dual of `H` by staging; dually, the tests of `G ⅋ H` are the closure of
the sums of tests of `G` and `H`, and its points their polar. -/
def _root_.TranscendentalSyntax.ProofNets.Formula.type :
    Formula Sym → Set (Series Sym) × Set (Series Sym)
  | leaf a => (closureOn q s {a} (V a), polarOn q (flipSigns s) {a} (V a))
  | tensor G H =>
    (closureOn q s ↑(G.leaves ∪ H.leaves) ((type G).1 + (type H).1),
      polarOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) ((type G).1 + (type H).1))
  | par G H =>
    (polarOn q s ↑(G.leaves ∪ H.leaves) ((type G).2 + (type H).2),
      closureOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) ((type G).2 + (type H).2))

/-- The points of a formula. -/
def _root_.TranscendentalSyntax.ProofNets.Formula.points (F : Formula Sym) : Set (Series Sym) :=
  (type q s V F).1

/-- The tests of a formula. -/
def _root_.TranscendentalSyntax.ProofNets.Formula.tests (F : Formula Sym) : Set (Series Sym) :=
  (type q s V F).2

end Formula

/-- Part (1) of the lemma, for the tests `X` and the blocks `B`: with any shifts `M b`, the sum
of the block tests is in `X`. -/
def TestsPart (X : Set (Series Sym)) (B : Finset (Finset Sym)) : Prop :=
  ∀ M : Finset Sym → Configuration Sym, (∀ b ∈ B, S.IsShift (M b)) → blockTests S μ aux M B ∈ X

/-- Part (2) of the lemma, for the points `U` on the leaves `R` and the blocks `B`: for each block
`b`, with any shifts at the other blocks, executing the leaves outside `b` in a point plus the
block tests of the other blocks gives a point of the closure of the generators of `b`. -/
def PointsPart (R : Finset Sym) (U : Set (Series Sym)) (B : Finset (Finset Sym)) : Prop :=
  ∀ M : Finset Sym → Configuration Sym, ∀ b ∈ B, (∀ b' ∈ B, b' ≠ b → S.IsShift (M b')) →
    ∀ u ∈ U, (u + blockTests S μ aux M (B.erase b)).execution (↑R \ ↑b) ∈
      closureOn q s ↑b (∑ i ∈ b, V i)

end Definitions

section Lemmas

variable {q : Series Sym → Prop} {s : Sym → Sign} {V : Sym → Set (Series Sym)}
  {S : Shifts Sym} {μ : Sym → Configuration Sym} {aux : Sym → Series Sym}

omit [DecidableEq Sym] in
theorem singleton_subset_coe_of_mem {a : Sym} {b : Finset Sym} (h : a ∈ b) :
    ({a} : Set Sym) ⊆ ↑b :=
  Set.singleton_subset_iff.2 (Finset.mem_coe.2 h)

/-- **(L1) from (L2)**, when the focus accepts `δ_K + rec(K)` for every shift `K`: executing the
leaf in `v + μ M + aux + rec(M)` gives `δ_{M M_v} + rec(M M_v)`. -/
theorem LeafPart.of_execute {a : Sym}
    (hacc : ∀ K : Configuration Sym, S.IsShift K → q (Series.single K 1 + S.record K))
    (hV : ∀ v ∈ V a, v.LiesOn (signedOn s {a}))
    (hμ : (μ a).heads ⊆ signedOn (flipSigns s) {a})
    (haux : (aux a).LiesOn (signedOn (flipSigns s) {a}))
    (hexec : ∀ v ∈ V a, ∃ Mv : Configuration Sym, S.IsShift Mv ∧
      ∀ E : Configuration Sym, E.Free {a} →
        (v + Series.single (μ a * E) 1 + aux a).execution {a} =
          Series.single (E * Mv) 1 + S.record Mv) :
    LeafPart q s V S μ aux a where
  generators_liesOn := hV
  heads_main := hμ
  aux_liesOn := haux
  test M hM := by
    refine ⟨((Series.liesOn_single 1 ?_).add haux).add ((S.noLiteralOn_record hM).liesOn _),
      fun v hv => ?_⟩
    · rw [Configuration.heads_mul]
      exact Set.union_subset hμ (Configuration.heads_subset_of_free_univ (S.free_of_isShift hM) _)
    · obtain ⟨Mv, hMv, hE⟩ := hexec v hv
      rw [show v + (Series.single (μ a * M) 1 + aux a + S.record M) =
          (v + Series.single (μ a * M) 1 + aux a) + S.record M by abel,
        Series.execution_add_inert _ _ ((S.noLiteralOn_record hM).mono (Set.subset_univ _)),
        hE M ((S.free_of_isShift hM).mono (Set.subset_univ _)), add_assoc, ← S.record_mul,
        mul_comm Mv M]
      exact hacc _ (S.isShift_mul hM hMv)
  execute := hexec

/-! ### Block tests -/

theorem blockTests_insert {r : Finset Sym} {o : Finset (Finset Sym)} (hr : r ∉ o)
    (M : Finset Sym → Configuration Sym) :
    blockTests S μ aux M (insert r o) = blockTest S μ aux (M r) r + blockTests S μ aux M o :=
  Finset.sum_insert hr

theorem blockTests_union {B B' : Finset (Finset Sym)} (h : Disjoint B B')
    (M : Finset Sym → Configuration Sym) :
    blockTests S μ aux M (B ∪ B') = blockTests S μ aux M B + blockTests S μ aux M B' :=
  Finset.sum_union h

/-- Changing the shift of one block `r` outside `o`. -/
theorem blockTests_update {r : Finset Sym} {o : Finset (Finset Sym)} (hr : r ∉ o)
    (M : Finset Sym → Configuration Sym) (X : Configuration Sym) :
    blockTests S μ aux (Function.update M r X) (insert r o) =
      blockTest S μ aux X r + blockTests S μ aux M o := by
  rw [blockTests_insert hr, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun b hb => by
    rw [Function.update_of_ne (fun h : b = r => hr (h ▸ hb))]

theorem isShift_update {r : Finset Sym} {o : Finset (Finset Sym)}
    {M : Finset Sym → Configuration Sym} {X : Configuration Sym} (hX : S.IsShift X)
    {P : Finset Sym → Prop} (hM : ∀ b ∈ o, P b → S.IsShift (M b)) :
    ∀ b ∈ insert r o, P b → S.IsShift (Function.update M r X b) := by
  intro b hb hP
  by_cases h : b = r
  · subst h
    rw [Function.update_self]
    exact hX
  · rw [Function.update_of_ne h]
    exact hM b ((Finset.mem_insert.1 hb).resolve_left h) hP

theorem blockTest_liesOn {b : Finset Sym} (hb : ∀ a ∈ b, LeafPart q s V S μ aux a)
    {M : Configuration Sym} (hM : S.IsShift M) :
    (blockTest S μ aux M b).LiesOn (signedOn (flipSigns s) ↑b) := by
  refine ((Series.liesOn_single 1 ?_).add (Series.liesOn_sum b aux fun i hi => ?_)).add
    ((S.noLiteralOn_record hM).liesOn _)
  · rw [Configuration.heads_mul]
    exact Set.union_subset
      (Configuration.heads_prod_subset b μ fun i hi =>
        (hb i hi).heads_main.trans (signedOn_mono _ (singleton_subset_coe_of_mem hi)))
      (Configuration.heads_subset_of_free_univ (S.free_of_isShift hM) _)
  · exact (hb i hi).aux_liesOn.mono (signedOn_mono _ (singleton_subset_coe_of_mem hi))

theorem blockTests_liesOn {B : Finset (Finset Sym)} {R : Set Sym}
    (hB : ∀ b ∈ B, (↑b : Set Sym) ⊆ R) (hL : ∀ b ∈ B, ∀ a ∈ b, LeafPart q s V S μ aux a)
    {M : Finset Sym → Configuration Sym} (hM : ∀ b ∈ B, S.IsShift (M b)) :
    (blockTests S μ aux M B).LiesOn (signedOn (flipSigns s) R) :=
  Series.liesOn_sum B _ fun b hb =>
    (blockTest_liesOn (hL b hb) (hM b hb)).mono (signedOn_mono _ (hB b hb))

theorem liesOn_of_mem_generators {b : Finset Sym} (hb : ∀ a ∈ b, LeafPart q s V S μ aux a) :
    ∀ v ∈ ∑ i ∈ b, V i, v.LiesOn (signedOn s ↑b) :=
  liesOn_of_mem_sum b V fun i hi v hv =>
    ((hb i hi).generators_liesOn v hv).mono (signedOn_mono _ (singleton_subset_coe_of_mem hi))

theorem free_prod_main {b : Finset Sym} (hb : ∀ a ∈ b, LeafPart q s V S μ aux a) {A : Set Sym}
    (hA : Disjoint (↑b : Set Sym) A) : (∏ i ∈ b, μ i).Free A :=
  Configuration.free_iff_heads.2 fun _ hp => Set.disjoint_left.1 hA
    (Configuration.heads_prod_subset b μ (fun i hi =>
      (hb i hi).heads_main.trans (signedOn_mono _ (singleton_subset_coe_of_mem hi))) hp).1

/-- **The block fact (**).** -/
theorem execution_block {b : Finset Sym} (hb : ∀ a ∈ b, LeafPart q s V S μ aux a)
    {v : Sym → Series Sym} (hv : ∀ i ∈ b, v i ∈ V i) :
    ∃ MV : Configuration Sym, S.IsShift MV ∧ ∀ E : Configuration Sym, E.Free ↑b →
      (∑ i ∈ b, v i + Series.single ((∏ i ∈ b, μ i) * E) 1 + ∑ i ∈ b, aux i).execution ↑b =
        Series.single (E * MV) 1 + S.record MV := by
  induction b using Finset.induction_on with
  | empty =>
    refine ⟨1, S.isShift_one, fun E _ => ?_⟩
    simp [S.record_one, Series.execution_empty]
  | insert j b hj ih =>
    have hbj : ∀ a ∈ b, LeafPart q s V S μ aux a := fun a ha => hb a (Finset.mem_insert_of_mem ha)
    obtain ⟨MV, hMV, hMVE⟩ := ih hbj fun i hi => hv i (Finset.mem_insert_of_mem hi)
    obtain ⟨Mj, hMj, hMjE⟩ :=
      (hb j (Finset.mem_insert_self j b)).execute (v j) (hv j (Finset.mem_insert_self j b))
    refine ⟨Mj * MV, S.isShift_mul hMj hMV, fun E hE => ?_⟩
    have hcoe : (↑(insert j b) : Set Sym) = {j} ∪ ↑b := by
      rw [Finset.coe_insert, Set.insert_eq]
    rw [hcoe, Configuration.free_union] at hE
    have hjb : Disjoint (↑b : Set Sym) {j} :=
      Set.disjoint_singleton_right.2 (Finset.mem_coe.not.2 hj)
    have hrest : (∑ i ∈ b, v i + ∑ i ∈ b, aux i).NoLiteralOn {j} :=
      (noLiteralOn_of_liesOn (Series.liesOn_sum b v fun i hi =>
          ((hbj i hi).generators_liesOn (v i) (hv i (Finset.mem_insert_of_mem hi))).mono
            (signedOn_mono _ (singleton_subset_coe_of_mem hi))) hjb).add
        (noLiteralOn_of_liesOn (Series.liesOn_sum b aux fun i hi =>
          (hbj i hi).aux_liesOn.mono (signedOn_mono _ (singleton_subset_coe_of_mem hi))) hjb)
    have hfree : ((∏ i ∈ b, μ i) * E).Free {j} :=
      Configuration.free_mul.2 ⟨free_prod_main hbj hjb, hE.1⟩
    have hfree' : (E * Mj).Free ↑b :=
      Configuration.free_mul.2 ⟨hE.2, (S.free_of_isShift hMj).mono (Set.subset_univ _)⟩
    have hsplit : ∑ i ∈ insert j b, v i + Series.single ((∏ i ∈ insert j b, μ i) * E) 1 +
        ∑ i ∈ insert j b, aux i =
        (v j + Series.single (μ j * ((∏ i ∈ b, μ i) * E)) 1 + aux j) +
          (∑ i ∈ b, v i + ∑ i ∈ b, aux i) := by
      rw [Finset.sum_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, mul_assoc]
      abel
    have hmove : Series.single ((∏ i ∈ b, μ i) * E * Mj) 1 + S.record Mj +
        (∑ i ∈ b, v i + ∑ i ∈ b, aux i) =
        (∑ i ∈ b, v i + Series.single ((∏ i ∈ b, μ i) * (E * Mj)) 1 + ∑ i ∈ b, aux i) +
          S.record Mj := by
      rw [mul_assoc]
      abel
    rw [hsplit, hcoe, ← Series.execution_staging _ _ hrest, hMjE _ hfree, hmove,
      Series.execution_add_inert _ _ ((S.noLiteralOn_record hMj).mono (Set.subset_univ _)),
      hMVE _ hfree', S.record_mul, mul_assoc]
    abel

/-- Executing the leaves of `b₁` in a sum of generators and the block test of `b₁ ∪ b₂` leaves
the block test of `b₂`, with its shift multiplied by `M_V`. -/
theorem execution_add_blockTest_union {b₁ b₂ : Finset Sym} (h12 : Disjoint b₁ b₂)
    (hL : ∀ a ∈ b₁ ∪ b₂, LeafPart q s V S μ aux a) {M : Configuration Sym} (hM : S.IsShift M)
    {v : Series Sym} (hv : v ∈ ∑ i ∈ b₁, V i) :
    ∃ MV : Configuration Sym, S.IsShift MV ∧
      (v + blockTest S μ aux M (b₁ ∪ b₂)).execution ↑b₁ = blockTest S μ aux (M * MV) b₂ := by
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum b₁ V v).1 hv
  have hL1 : ∀ a ∈ b₁, LeafPart q s V S μ aux a := fun a ha => hL a (Finset.mem_union_left _ ha)
  have hL2 : ∀ a ∈ b₂, LeafPart q s V S μ aux a := fun a ha => hL a (Finset.mem_union_right _ ha)
  obtain ⟨MV, hMV, hE⟩ := execution_block hL1 (v := g) fun i hi => hg hi
  refine ⟨MV, hMV, ?_⟩
  have h12' : Disjoint (↑b₂ : Set Sym) ↑b₁ := Finset.disjoint_coe.2 h12.symm
  have hfree : ((∏ i ∈ b₂, μ i) * M).Free ↑b₁ :=
    Configuration.free_mul.2
      ⟨free_prod_main hL2 h12', (S.free_of_isShift hM).mono (Set.subset_univ _)⟩
  have hinert : (∑ i ∈ b₂, aux i + S.record M).NoLiteralOn ↑b₁ :=
    (noLiteralOn_of_liesOn (Series.liesOn_sum b₂ aux fun i hi =>
      (hL2 i hi).aux_liesOn.mono (signedOn_mono _ (singleton_subset_coe_of_mem hi))) h12').add
      ((S.noLiteralOn_record hM).mono (Set.subset_univ _))
  have hsplit : ∑ i ∈ b₁, g i + blockTest S μ aux M (b₁ ∪ b₂) =
      (∑ i ∈ b₁, g i + Series.single ((∏ i ∈ b₁, μ i) * ((∏ i ∈ b₂, μ i) * M)) 1 +
        ∑ i ∈ b₁, aux i) + (∑ i ∈ b₂, aux i + S.record M) := by
    rw [blockTest, Finset.prod_union h12, Finset.sum_union h12, mul_assoc]
    abel
  rw [hsplit, Series.execution_add_inert _ _ hinert, hE _ hfree, blockTest, S.record_mul,
    mul_assoc]
  abel

/-! ### Staging steps -/

omit [DecidableEq Sym] in
theorem union_eq_sdiff_union {R R' r : Set Sym} (hr : r ⊆ R) : R ∪ R' = (R \ r) ∪ (r ∪ R') := by
  ext x
  simp only [Set.mem_union, Set.mem_sdiff]
  have := @hr x
  tauto

/-- The two stagings of part (1) at a tensor: execute first the leaves of `G` outside its root,
then its root, then the leaves of `H`. -/
theorem execution_tensor_tests {RG RH rG : Set Sym} (hrG : rG ⊆ RG)
    {uG uH θ ΘG ΘH : Series Sym} (hno1 : (uH + (θ + ΘH)).NoLiteralOn (RG \ rG))
    (hno2 : uH.NoLiteralOn rG) :
    (uG + uH + (θ + (ΘG + ΘH))).execution (RG ∪ RH) =
      (((uG + ΘG).execution (RG \ rG) + (θ + ΘH)).execution rG + uH).execution RH := by
  rw [union_eq_sdiff_union hrG,
    show uG + uH + (θ + (ΘG + ΘH)) = (uG + ΘG) + (uH + (θ + ΘH)) by abel,
    ← Series.execution_staging _ _ hno1,
    show (uG + ΘG).execution (RG \ rG) + (uH + (θ + ΘH)) =
      ((uG + ΘG).execution (RG \ rG) + (θ + ΘH)) + uH by abel,
    ← Series.execution_staging _ _ hno2]

/-- Part (2) at a tensor, for its root block: independent parts. -/
theorem execution_tensor_root {RG RH rG rH : Set Sym} (hrG : rG ⊆ RG) (hrH : rH ⊆ RH)
    (hd : Disjoint RG RH) {uG uH ΘG ΘH : Series Sym}
    (hG : (uG + ΘG).NoLiteralOn (RH \ rH)) (hH : (uH + ΘH).NoLiteralOn (RG \ rG)) :
    (uG + uH + (ΘG + ΘH)).execution ((RG ∪ RH) \ (rG ∪ rH)) =
      (uG + ΘG).execution (RG \ rG) + (uH + ΘH).execution (RH \ rH) := by
  have hset : (RG ∪ RH) \ (rG ∪ rH) = (RG \ rG) ∪ (RH \ rH) := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    have h1 := @hrG x
    have h2 := @hrH x
    have h3 : x ∈ RG → x ∉ RH := fun h => Set.disjoint_left.1 hd h
    tauto
  rw [hset, show uG + uH + (ΘG + ΘH) = (uG + ΘG) + (uH + ΘH) by abel,
    Series.execution_independent _ _ hG hH]

/-- Part (2) at a tensor, for a block `b` of one side `X`: execute first the leaves of the other
side `Y` outside its root. -/
theorem execution_tensor_side {RX RY rY b : Set Sym} (hb : b ⊆ RX) (hrY : rY ⊆ RY)
    (hd : Disjoint RX RY) {uX uY θ ΘX ΘY : Series Sym}
    (hno : (uX + θ + ΘX).NoLiteralOn (RY \ rY)) :
    (uX + uY + (θ + (ΘX + ΘY))).execution ((RX ∪ RY) \ b) =
      ((uY + ΘY).execution (RY \ rY) + (uX + θ + ΘX)).execution (rY ∪ (RX \ b)) := by
  have hset : (RX ∪ RY) \ b = (RY \ rY) ∪ (rY ∪ (RX \ b)) := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    have h1 := @hb x
    have h2 := @hrY x
    have h3 : x ∈ RX → x ∉ RY := fun h => Set.disjoint_left.1 hd h
    tauto
  rw [hset, show uX + uY + (θ + (ΘX + ΘY)) = (uY + ΘY) + (uX + θ + ΘX) by abel,
    ← Series.execution_staging _ _ hno]

/-- The step of the side case after the transfer: execute the root of `Y`, then the rest. -/
theorem execution_side_step {rY RXb : Set Sym} {v uX θ ΘX : Series Sym}
    (hno : (uX + ΘX).NoLiteralOn rY) :
    (v + (uX + θ + ΘX)).execution (rY ∪ RXb) =
      ((v + θ).execution rY + (uX + ΘX)).execution RXb := by
  rw [Series.execution_staging _ _ hno]
  congr 1
  abel

/-- Part (2) at a par, for a block `b` of `G`: execute first the leaves of `H`. -/
theorem execution_par_side {RG RH b : Set Sym} (hb : b ⊆ RG) (hd : Disjoint RG RH)
    {u ΘG xH : Series Sym} (hno : ΘG.NoLiteralOn RH) :
    (u + (ΘG + xH)).execution ((RG ∪ RH) \ b) =
      ((u + xH).execution RH + ΘG).execution (RG \ b) := by
  have hset : (RG ∪ RH) \ b = RH ∪ (RG \ b) := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    have h1 := @hb x
    have h3 : x ∈ RG → x ∉ RH := fun h => Set.disjoint_left.1 hd h
    tauto
  rw [hset, Series.execution_staging _ _ hno]
  congr 1
  abel

/-! ### The types of formulas -/

section Formula

open TranscendentalSyntax.ProofNets.Formula

theorem _root_.TranscendentalSyntax.ProofNets.Formula.points_leaf (a : Sym) :
    (leaf a).points q s V = closureOn q s {a} (V a) := rfl

theorem _root_.TranscendentalSyntax.ProofNets.Formula.tests_leaf (a : Sym) :
    (leaf a).tests q s V = polarOn q (flipSigns s) {a} (V a) := rfl

theorem _root_.TranscendentalSyntax.ProofNets.Formula.points_tensor (G H : Formula Sym) :
    (tensor G H).points q s V =
      closureOn q s ↑(G.leaves ∪ H.leaves) (G.points q s V + H.points q s V) := rfl

theorem _root_.TranscendentalSyntax.ProofNets.Formula.tests_tensor (G H : Formula Sym) :
    (tensor G H).tests q s V =
      polarOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) (G.points q s V + H.points q s V) := rfl

theorem _root_.TranscendentalSyntax.ProofNets.Formula.points_par (G H : Formula Sym) :
    (par G H).points q s V =
      polarOn q s ↑(G.leaves ∪ H.leaves) (G.tests q s V + H.tests q s V) := rfl

theorem _root_.TranscendentalSyntax.ProofNets.Formula.tests_par (G H : Formula Sym) :
    (par G H).tests q s V =
      closureOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) (G.tests q s V + H.tests q s V) := rfl

theorem _root_.TranscendentalSyntax.ProofNets.Formula.liesOn_of_mem_points {F : Formula Sym}
    {u : Series Sym} (hu : u ∈ F.points q s V) : u.LiesOn (signedOn s ↑F.leaves) := by
  cases F with
  | leaf a =>
    show u.LiesOn (signedOn s ↑({a} : Finset Sym))
    rw [Finset.coe_singleton]
    exact hu.1
  | tensor G H => exact hu.1
  | par G H => exact hu.1

theorem _root_.TranscendentalSyntax.ProofNets.Formula.liesOn_of_mem_tests {F : Formula Sym}
    {x : Series Sym} (hx : x ∈ F.tests q s V) : x.LiesOn (signedOn (flipSigns s) ↑F.leaves) := by
  cases F with
  | leaf a =>
    show x.LiesOn (signedOn (flipSigns s) ↑({a} : Finset Sym))
    rw [Finset.coe_singleton]
    exact hx.1
  | tensor G H => exact hx.1
  | par G H => exact hx.1

theorem _root_.TranscendentalSyntax.ProofNets.Formula.liesOn_of_mem_add_points {G H : Formula Sym} :
    ∀ u ∈ G.points q s V + H.points q s V, u.LiesOn (signedOn s ↑(G.leaves ∪ H.leaves)) :=
  liesOn_of_mem_add
    (fun _ hu => (liesOn_of_mem_points hu).mono
      (signedOn_mono _ (Finset.coe_subset.2 Finset.subset_union_left)))
    (fun _ hu => (liesOn_of_mem_points hu).mono
      (signedOn_mono _ (Finset.coe_subset.2 Finset.subset_union_right)))

theorem _root_.TranscendentalSyntax.ProofNets.Formula.liesOn_of_mem_add_tests {G H : Formula Sym} :
    ∀ x ∈ G.tests q s V + H.tests q s V,
      x.LiesOn (signedOn (flipSigns s) ↑(G.leaves ∪ H.leaves)) :=
  liesOn_of_mem_add
    (fun _ hx => (liesOn_of_mem_tests hx).mono
      (signedOn_mono _ (Finset.coe_subset.2 Finset.subset_union_left)))
    (fun _ hx => (liesOn_of_mem_tests hx).mono
      (signedOn_mono _ (Finset.coe_subset.2 Finset.subset_union_right)))

/-- **The types of formulas are tight**, on the side of the tests. -/
theorem _root_.TranscendentalSyntax.ProofNets.Formula.tests_eq_polarOn {F : Formula Sym}
    (hV : ∀ a ∈ F.leaves, ∀ v ∈ V a, v.LiesOn (signedOn s {a})) :
    F.tests q s V = polarOn q (flipSigns s) ↑F.leaves (F.points q s V) := by
  cases F with
  | leaf a =>
    show polarOn q (flipSigns s) {a} (V a) =
      polarOn q (flipSigns s) ↑({a} : Finset Sym) (closureOn q s {a} (V a))
    rw [Finset.coe_singleton, polarOn_closureOn (hV a (Finset.mem_singleton_self a))]
  | tensor G H =>
    show polarOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) (G.points q s V + H.points q s V) =
      polarOn q (flipSigns s) ↑(G.leaves ∪ H.leaves)
        (closureOn q s ↑(G.leaves ∪ H.leaves) (G.points q s V + H.points q s V))
    rw [polarOn_closureOn liesOn_of_mem_add_points]
  | par G H =>
    show closureOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) (G.tests q s V + H.tests q s V) =
      polarOn q (flipSigns s) ↑(G.leaves ∪ H.leaves)
        (polarOn q s ↑(G.leaves ∪ H.leaves) (G.tests q s V + H.tests q s V))
    rw [closureOn, flipSigns_flipSigns]

/-- **The types of formulas are tight**, on the side of the points. -/
theorem _root_.TranscendentalSyntax.ProofNets.Formula.points_eq_polarOn {F : Formula Sym} :
    F.points q s V = polarOn q s ↑F.leaves (F.tests q s V) := by
  cases F with
  | leaf a =>
    show closureOn q s {a} (V a) =
      polarOn q s ↑({a} : Finset Sym) (polarOn q (flipSigns s) {a} (V a))
    rw [Finset.coe_singleton]
    rfl
  | tensor G H => rfl
  | par G H =>
    have := polarOn_closureOn (q := q) (t := flipSigns s) (R := ↑(G.leaves ∪ H.leaves))
      (U := G.tests q s V + H.tests q s V) (liesOn_of_mem_add_tests (q := q) (V := V))
    rw [flipSigns_flipSigns] at this
    show polarOn q s ↑(G.leaves ∪ H.leaves) (G.tests q s V + H.tests q s V) =
      polarOn q s ↑(G.leaves ∪ H.leaves)
        (closureOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) (G.tests q s V + H.tests q s V))
    rw [this]

end Formula

/-! ### The four cases of the induction -/

/-- Part (1) at a leaf: (L1). -/
theorem testsPart_leaf {a : Sym} (ha : LeafPart q s V S μ aux a) :
    TestsPart S μ aux ((Formula.leaf a).tests q s V) (Switching.leaf a).blocks := by
  intro M hM
  rw [Switching.blocks_leaf, blockTests, Finset.sum_singleton, blockTest, Finset.prod_singleton,
    Finset.sum_singleton]
  exact ha.test _ (hM {a} (Finset.mem_singleton_self _))

/-- Part (2) at a leaf: nothing to execute. -/
theorem pointsPart_leaf (a : Sym) :
    PointsPart q s V S μ aux (Formula.leaf a).leaves ((Formula.leaf a).points q s V)
      (Switching.leaf a).blocks := by
  intro M b hb _ u hu
  rw [Switching.blocks_leaf, Finset.mem_singleton] at hb
  subst hb
  rw [Switching.blocks_leaf, Finset.erase_singleton, blockTests, Finset.sum_empty, add_zero]
  show u.execution (↑({a} : Finset Sym) \ ↑({a} : Finset Sym)) ∈ _
  rw [Set.sdiff_self, Series.execution_empty, Finset.sum_singleton, Finset.coe_singleton]
  exact hu

/-- Part (1) at a par: a test of `G` plus a test of `H`. -/
theorem testsPart_par {RG RH : Finset Sym} {XG XH : Set (Series Sym)}
    {BG BH : Finset (Finset Sym)} (hB : Disjoint BG BH)
    (hXG : ∀ x ∈ XG, x.LiesOn (signedOn (flipSigns s) ↑RG))
    (hXH : ∀ x ∈ XH, x.LiesOn (signedOn (flipSigns s) ↑RH))
    (hG : TestsPart S μ aux XG BG) (hH : TestsPart S μ aux XH BH) :
    TestsPart S μ aux (closureOn q (flipSigns s) ↑(RG ∪ RH) (XG + XH)) (BG ∪ BH) := by
  intro M hM
  rw [blockTests_union hB]
  refine subset_closureOn ?_ ⟨_, hG M fun b hb => hM b (Finset.mem_union_left _ hb), _,
    hH M fun b hb => hM b (Finset.mem_union_right _ hb), rfl⟩
  exact liesOn_of_mem_add
    (fun x hx => (hXG x hx).mono (signedOn_mono _ (Finset.coe_subset.2 Finset.subset_union_left)))
    (fun x hx => (hXH x hx).mono
      (signedOn_mono _ (Finset.coe_subset.2 Finset.subset_union_right)))

/-- Part (2) at a par, for a block of the left side. -/
theorem pointsPart_par_left {RG RH : Finset Sym} {UG XG XH : Set (Series Sym)}
    {BG BH : Finset (Finset Sym)} (hRGH : Disjoint RG RH) (hB : Disjoint BG BH)
    (hBG : ∀ b ∈ BG, b ⊆ RG) (hLG : ∀ a ∈ RG, LeafPart q s V S μ aux a)
    (hXG : ∀ x ∈ XG, x.LiesOn (signedOn (flipSigns s) ↑RG))
    (hXH : ∀ x ∈ XH, x.LiesOn (signedOn (flipSigns s) ↑RH))
    (hUG : UG = polarOn q s ↑RG XG)
    (hG : PointsPart q s V S μ aux RG UG BG) (hH : TestsPart S μ aux XH BH)
    (M : Finset Sym → Configuration Sym) {b : Finset Sym} (hb : b ∈ BG)
    (hM : ∀ b' ∈ BG ∪ BH, b' ≠ b → S.IsShift (M b'))
    {u : Series Sym} (hu : u ∈ polarOn q s ↑(RG ∪ RH) (XG + XH)) :
    (u + blockTests S μ aux M ((BG ∪ BH).erase b)).execution (↑(RG ∪ RH) \ ↑b) ∈
      closureOn q s ↑b (∑ i ∈ b, V i) := by
  have hbH : b ∉ BH := Finset.disjoint_left.1 hB hb
  have hRG_RH : Disjoint (↑RG : Set Sym) ↑RH := Finset.disjoint_coe.2 hRGH
  rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hbH,
    blockTests_union (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hB)]
  have hxH : blockTests S μ aux M BH ∈ XH :=
    hH M fun b' hb' => hM b' (Finset.mem_union_right _ hb') fun h => hbH (h ▸ hb')
  have hΘ : (blockTests S μ aux M (BG.erase b)).NoLiteralOn ↑RH :=
    noLiteralOn_of_liesOn (R := ↑RG)
      (blockTests_liesOn
        (fun b' hb' => Finset.coe_subset.2 (hBG b' (Finset.mem_of_mem_erase hb')))
        (fun b' hb' a ha => hLG a (hBG b' (Finset.mem_of_mem_erase hb') ha))
        fun b' hb' => hM b' (Finset.mem_union_left _ (Finset.mem_of_mem_erase hb'))
          (Finset.ne_of_mem_erase hb'))
      hRG_RH
  rw [Finset.coe_union, execution_par_side (Finset.coe_subset.2 (hBG b hb)) hRG_RH hΘ]
  refine hG M b hb (fun b' hb' hne => hM b' (Finset.mem_union_left _ hb') hne) _ ?_
  rw [hUG]
  refine ⟨?_, fun x hx => ?_⟩
  · have h0 : (u + blockTests S μ aux M BH).LiesOn
        (signedOn s ↑(RG ∪ RH) ∪ signedOn (flipSigns s) ↑RH) :=
      (hu.1.mono Set.subset_union_left).add ((hXH _ hxH).mono Set.subset_union_right)
    refine h0.execution_of ?_
    rintro p (⟨hp, hps⟩ | ⟨hp, -⟩) hpR
    · refine ⟨?_, hps⟩
      rw [Finset.coe_union] at hp
      exact hp.resolve_right hpR
    · exact absurd hp hpR
  · have hxno : x.NoLiteralOn ↑RH := noLiteralOn_of_liesOn (hXG x hx) hRG_RH
    rw [add_comm x, Series.execution_staging _ _ hxno]
    have := hu.2 (x + blockTests S μ aux M BH) ⟨x, hx, _, hxH, rfl⟩
    rw [Finset.coe_union, Set.union_comm] at this
    rw [show u + blockTests S μ aux M BH + x = x + blockTests S μ aux M BH + u by abel]
    exact this

/-- Part (2) at a par. -/
theorem pointsPart_par {RG RH : Finset Sym} {UG UH XG XH : Set (Series Sym)}
    {BG BH : Finset (Finset Sym)} (hRGH : Disjoint RG RH) (hB : Disjoint BG BH)
    (hBG : ∀ b ∈ BG, b ⊆ RG) (hBH : ∀ b ∈ BH, b ⊆ RH)
    (hLG : ∀ a ∈ RG, LeafPart q s V S μ aux a) (hLH : ∀ a ∈ RH, LeafPart q s V S μ aux a)
    (hXG : ∀ x ∈ XG, x.LiesOn (signedOn (flipSigns s) ↑RG))
    (hXH : ∀ x ∈ XH, x.LiesOn (signedOn (flipSigns s) ↑RH))
    (hUG : UG = polarOn q s ↑RG XG) (hUH : UH = polarOn q s ↑RH XH)
    (hG2 : PointsPart q s V S μ aux RG UG BG) (hH2 : PointsPart q s V S μ aux RH UH BH)
    (hG1 : TestsPart S μ aux XG BG) (hH1 : TestsPart S μ aux XH BH) :
    PointsPart q s V S μ aux (RG ∪ RH) (polarOn q s ↑(RG ∪ RH) (XG + XH)) (BG ∪ BH) := by
  intro M b hb hM u hu
  rcases Finset.mem_union.1 hb with hb | hb
  · exact pointsPart_par_left hRGH hB hBG hLG hXG hXH hUG hG2 hH1 M hb hM hu
  · have := pointsPart_par_left hRGH.symm hB.symm hBH hLH hXH hXG hUH hH2 hG1 M hb
      (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm, add_comm])
    rwa [Finset.union_comm BH BG, Finset.union_comm RH RG] at this

/-- Part (1) at a tensor. -/
theorem testsPart_tensor {RG RH rG rH : Finset Sym} {oG oH : Finset (Finset Sym)}
    {UG UH XH : Set (Series Sym)}
    (hRGH : Disjoint RG RH) (hrG : rG ⊆ RG) (hrH : rH ⊆ RH)
    (hoG : ∀ b ∈ oG, b ⊆ RG) (hoH : ∀ b ∈ oH, b ⊆ RH)
    (hrGo : rG ∉ oG) (hrHo : rH ∉ oH) (hrFo : rG ∪ rH ∉ oG ∪ oH) (hoGH : Disjoint oG oH)
    (hL : ∀ a ∈ RG ∪ RH, LeafPart q s V S μ aux a)
    (hUH : ∀ u ∈ UH, u.LiesOn (signedOn s ↑RH))
    (hXH : XH ⊆ polarOn q (flipSigns s) ↑RH UH)
    (hG : PointsPart q s V S μ aux RG UG (insert rG oG))
    (hH : TestsPart S μ aux XH (insert rH oH)) :
    TestsPart S μ aux (polarOn q (flipSigns s) ↑(RG ∪ RH) (UG + UH))
      (insert (rG ∪ rH) (oG ∪ oH)) := by
  intro M hM
  have hrGH : Disjoint rG rH := hRGH.mono hrG hrH
  have hLG : ∀ a ∈ RG, LeafPart q s V S μ aux a := fun a ha => hL a (Finset.mem_union_left _ ha)
  have hLH : ∀ a ∈ RH, LeafPart q s V S μ aux a := fun a ha => hL a (Finset.mem_union_right _ ha)
  have hLF : ∀ a ∈ rG ∪ rH, LeafPart q s V S μ aux a :=
    fun a ha => hL a (Finset.union_subset_union hrG hrH ha)
  have hMF : S.IsShift (M (rG ∪ rH)) := hM _ (Finset.mem_insert_self _ _)
  have hMG : ∀ b ∈ oG, S.IsShift (M b) :=
    fun b hb => hM b (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb))
  have hMH : ∀ b ∈ oH, S.IsShift (M b) :=
    fun b hb => hM b (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb))
  have hRG_RH : Disjoint (↑RG : Set Sym) ↑RH := Finset.disjoint_coe.2 hRGH
  have hrG_RH : Disjoint (↑rG : Set Sym) ↑RH := hRG_RH.mono_left (Finset.coe_subset.2 hrG)
  have hθF : (blockTest S μ aux (M (rG ∪ rH)) (rG ∪ rH)).LiesOn
      (signedOn (flipSigns s) (↑rG ∪ ↑RH)) :=
    (blockTest_liesOn hLF hMF).mono (signedOn_mono _ (by
      rw [Finset.coe_union]
      exact Set.union_subset_union_right _ (Finset.coe_subset.2 hrH)))
  have hΘG : (blockTests S μ aux M oG).LiesOn (signedOn (flipSigns s) ↑RG) :=
    blockTests_liesOn (fun b hb => Finset.coe_subset.2 (hoG b hb))
      (fun b hb a ha => hLG a (hoG b hb ha)) hMG
  have hΘH : (blockTests S μ aux M oH).LiesOn (signedOn (flipSigns s) ↑RH) :=
    blockTests_liesOn (fun b hb => Finset.coe_subset.2 (hoH b hb))
      (fun b hb a ha => hLH a (hoH b hb ha)) hMH
  have hψ : (blockTest S μ aux (M (rG ∪ rH)) (rG ∪ rH) + blockTests S μ aux M oH).LiesOn
      (signedOn (flipSigns s) (↑rG ∪ ↑RH)) :=
    hθF.add (hΘH.mono (signedOn_mono _ Set.subset_union_right))
  rw [blockTests_insert hrFo, blockTests_union hoGH]
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_union]
    exact (hθF.mono (signedOn_mono _
      (Set.union_subset_union_left _ (Finset.coe_subset.2 hrG)))).add
      ((hΘG.mono (signedOn_mono _ Set.subset_union_left)).add
        (hΘH.mono (signedOn_mono _ Set.subset_union_right)))
  rintro _ ⟨uG, huG, uH, huH, rfl⟩
  have hr := hG M rG (Finset.mem_insert_self _ _)
    (fun b hb hne => hMG b ((Finset.mem_insert.1 hb).resolve_left hne)) uG huG
  rw [Finset.erase_insert hrGo] at hr
  have hsd : Disjoint (↑RH : Set Sym) (↑RG \ ↑rG) := hRG_RH.symm.mono_right Set.sdiff_subset
  have hno1 : (uH + (blockTest S μ aux (M (rG ∪ rH)) (rG ∪ rH) +
      blockTests S μ aux M oH)).NoLiteralOn (↑RG \ ↑rG) :=
    (noLiteralOn_of_liesOn (hUH uH huH) hsd).add
      (noLiteralOn_of_liesOn hψ (Set.disjoint_union_left.2 ⟨Set.disjoint_sdiff_right, hsd⟩))
  have hno2 : uH.NoLiteralOn ↑rG := noLiteralOn_of_liesOn (hUH uH huH) hrG_RH.symm
  rw [Finset.coe_union, execution_tensor_tests (Finset.coe_subset.2 hrG) hno1 hno2]
  have htr := polarOn_transfer (q := q) (P := ↑rG) (A := ↑rG) (B := ↑RH) (tP := s)
    (tB := flipSigns s) (V := ∑ i ∈ rG, V i) (W := UH)
    (Ψ := blockTest S μ aux (M (rG ∪ rH)) (rG ∪ rH) + blockTests S μ aux M oH)
    hrG_RH Set.subset_union_left
    (liesOn_of_mem_generators fun a ha => hLF a (Finset.mem_union_left _ ha))
    (fun w hw => by rw [flipSigns_flipSigns]; exact hUH w hw)
    (fun r hr' => by
      refine ((hr'.mono Set.subset_union_left).add (hψ.mono Set.subset_union_right)).execution_of ?_
      rintro p (⟨hp, -⟩ | ⟨hp, hps⟩) hpr
      · exact absurd hp hpr
      · exact ⟨hp.resolve_left hpr, hps⟩)
    (fun w hw => by
      refine (((hUH w hw).mono Set.subset_union_left).add
        (hψ.mono Set.subset_union_right)).execution_of ?_
      rintro p (⟨hp, -⟩ | ⟨hp, hps⟩) hpX
      · exact absurd ⟨Or.inr hp, Set.disjoint_right.1 hrG_RH hp⟩ hpX
      · refine ⟨?_, hps⟩
        by_contra hn
        exact hpX ⟨hp, hn⟩)
    (fun v hv => by
      obtain ⟨MV, hMV, hEq⟩ := execution_add_blockTest_union hrGH hLF hMF hv
      have hΘHno : (blockTests S μ aux M oH).NoLiteralOn ↑rG :=
        noLiteralOn_of_liesOn hΘH hrG_RH.symm
      rw [← add_assoc, Series.execution_add_inert _ _ hΘHno, hEq, ← blockTests_update hrHo]
      exact hXH (hH _ fun b hb => isShift_update (P := fun _ => True) (S.isShift_mul hMF hMV)
        (fun b' hb' _ => hMH b' hb') b hb trivial))
    hr
  rw [add_comm _ uH]
  exact htr.2 uH huH

/-- Part (2) at a tensor, for a block `b` of the side `X` other than its root. -/
theorem pointsPart_tensor_side {RX RY rX rY b : Finset Sym} {oX oY : Finset (Finset Sym)}
    {UX UY : Set (Series Sym)}
    (hRXY : Disjoint RX RY) (hrX : rX ⊆ RX) (hrY : rY ⊆ RY) (hoX : ∀ b' ∈ oX, b' ⊆ RX)
    (hrXo : rX ∉ oX) (hrYo : rY ∉ oY) (hrFo : rX ∪ rY ∉ oX ∪ oY) (hoXY : Disjoint oX oY)
    (hb : b ∈ oX) (hdX : ∀ b' ∈ insert rX oX, b' ≠ b → Disjoint b' b)
    (hL : ∀ a ∈ RX ∪ RY, LeafPart q s V S μ aux a)
    (hUX : ∀ u ∈ UX, u.LiesOn (signedOn s ↑RX))
    (hX : PointsPart q s V S μ aux RX UX (insert rX oX))
    (hY : PointsPart q s V S μ aux RY UY (insert rY oY))
    (M : Finset Sym → Configuration Sym)
    (hM : ∀ b' ∈ insert (rX ∪ rY) (oX ∪ oY), b' ≠ b → S.IsShift (M b'))
    {uX uY : Series Sym} (huX : uX ∈ UX) (huY : uY ∈ UY) :
    (uX + uY + blockTests S μ aux M ((insert (rX ∪ rY) (oX ∪ oY)).erase b)).execution
      (↑(RX ∪ RY) \ ↑b) ∈ closureOn q s ↑b (∑ i ∈ b, V i) := by
  have hbF : rX ∪ rY ≠ b := fun h => hrFo (h ▸ Finset.mem_union_left _ hb)
  have hbY : b ∉ oY := Finset.disjoint_left.1 hoXY hb
  have hrXb : rX ≠ b := fun h => hrXo (h ▸ hb)
  have hbRX : b ⊆ RX := hoX b hb
  have hrXY : Disjoint rX rY := hRXY.mono hrX hrY
  have hRX_RY : Disjoint (↑RX : Set Sym) ↑RY := Finset.disjoint_coe.2 hRXY
  have hdrX : Disjoint (↑rX : Set Sym) ↑b :=
    Finset.disjoint_coe.2 (hdX rX (Finset.mem_insert_self _ _) hrXb)
  have hrY_b : Disjoint (↑rY : Set Sym) ↑b :=
    hRX_RY.symm.mono (Finset.coe_subset.2 hrY) (Finset.coe_subset.2 hbRX)
  have hRX_rY : Disjoint (↑RX : Set Sym) ↑rY := hRX_RY.mono_right (Finset.coe_subset.2 hrY)
  have hLX : ∀ a ∈ RX, LeafPart q s V S μ aux a := fun a ha => hL a (Finset.mem_union_left _ ha)
  have hLF : ∀ a ∈ rY ∪ rX, LeafPart q s V S μ aux a := fun a ha => hL a (by
    rcases Finset.mem_union.1 ha with ha | ha
    · exact Finset.mem_union_right _ (hrY ha)
    · exact Finset.mem_union_left _ (hrX ha))
  have herase : (insert (rX ∪ rY) (oX ∪ oY)).erase b = insert (rX ∪ rY) (oX.erase b ∪ oY) := by
    rw [Finset.erase_insert_of_ne hbF, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hbY]
  have hrF' : rX ∪ rY ∉ oX.erase b ∪ oY := fun h =>
    hrFo (Finset.union_subset_union (Finset.erase_subset _ _) (Finset.Subset.refl _) h)
  rw [herase, blockTests_insert hrF',
    blockTests_union (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hoXY)]
  have hMF : S.IsShift (M (rX ∪ rY)) := hM _ (Finset.mem_insert_self _ _) hbF
  have hMX : ∀ b' ∈ oX, b' ≠ b → S.IsShift (M b') := fun b' hb' hne =>
    hM b' (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb')) hne
  have hMY : ∀ b' ∈ oY, S.IsShift (M b') := fun b' hb' =>
    hM b' (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb')) fun h => hbY (h ▸ hb')
  have hA_sub : (↑(rX ∪ rY) : Set Sym) ⊆ ↑rY ∪ (↑RX \ ↑b) := by
    intro x hx
    rw [Finset.coe_union] at hx
    rcases hx with hx | hx
    · exact Or.inr ⟨Finset.coe_subset.2 hrX hx, Set.disjoint_left.1 hdrX hx⟩
    · exact Or.inl hx
  have hθF : (blockTest S μ aux (M (rX ∪ rY)) (rX ∪ rY)).LiesOn
      (signedOn (flipSigns s) (↑rY ∪ (↑RX \ ↑b))) :=
    (blockTest_liesOn (fun a ha => hL a (Finset.union_subset_union hrX hrY ha)) hMF).mono
      (signedOn_mono _ hA_sub)
  have hΘX : (blockTests S μ aux M (oX.erase b)).LiesOn (signedOn (flipSigns s) (↑RX \ ↑b)) :=
    blockTests_liesOn
      (fun b' hb' => Set.subset_sdiff.2
        ⟨Finset.coe_subset.2 (hoX b' (Finset.mem_of_mem_erase hb')),
          Finset.disjoint_coe.2 (hdX b' (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hb'))
            (Finset.ne_of_mem_erase hb'))⟩)
      (fun b' hb' a ha => hLX a (hoX b' (Finset.mem_of_mem_erase hb') ha))
      fun b' hb' => hMX b' (Finset.mem_of_mem_erase hb') (Finset.ne_of_mem_erase hb')
  have hr := hY M rY (Finset.mem_insert_self _ _)
    (fun b' hb' hne => hMY b' ((Finset.mem_insert.1 hb').resolve_left hne)) uY huY
  rw [Finset.erase_insert hrYo] at hr
  have hd1 : Disjoint (↑RX : Set Sym) (↑RY \ ↑rY) := hRX_RY.mono_right Set.sdiff_subset
  have hno : (uX + blockTest S μ aux (M (rX ∪ rY)) (rX ∪ rY) +
      blockTests S μ aux M (oX.erase b)).NoLiteralOn (↑RY \ ↑rY) :=
    ((noLiteralOn_of_liesOn (hUX uX huX) hd1).add (noLiteralOn_of_liesOn hθF
      (Set.disjoint_union_left.2 ⟨Set.disjoint_sdiff_right, hd1.mono_left Set.sdiff_subset⟩))).add
      (noLiteralOn_of_liesOn hΘX (hd1.mono_left Set.sdiff_subset))
  rw [Finset.coe_union, execution_tensor_side (Finset.coe_subset.2 hbRX) (Finset.coe_subset.2 hrY)
    hRX_RY hno]
  refine polarOn_transfer (q := q) (P := ↑rY) (A := ↑rY ∪ (↑RX \ ↑b)) (B := ↑b) (tP := s)
    (tB := s) (V := ∑ i ∈ rY, V i) (W := polarOn q (flipSigns s) ↑b (∑ i ∈ b, V i))
    (Set.disjoint_union_left.2 ⟨hrY_b, Set.disjoint_sdiff_left⟩)
    (Set.subset_union_left.trans Set.subset_union_left)
    (liesOn_of_mem_generators fun a ha => hLF a (Finset.mem_union_left _ ha))
    (fun w hw => hw.1) ?_ ?_ ?_ hr
  · intro r hr'
    refine ((hr'.mono (Set.subset_union_left.trans Set.subset_union_left)).add
      ((((hUX uX huX).mono (Set.subset_union_right.trans Set.subset_union_left)).add
        (hθF.mono Set.subset_union_right)).add
          (hΘX.mono ((signedOn_mono _ Set.subset_union_right).trans
            Set.subset_union_right)))).execution_of ?_
    rintro p ((⟨hp, -⟩ | ⟨hp, hps⟩) | ⟨hp, -⟩) hpA
    · exact absurd (Or.inl hp) hpA
    · refine ⟨?_, hps⟩
      by_contra hn
      exact hpA (Or.inr ⟨hp, hn⟩)
    · exact absurd hp hpA
  · intro w hw
    refine ((hw.1.mono (Set.subset_union_left.trans Set.subset_union_left)).add
      ((((hUX uX huX).mono (Set.subset_union_right.trans Set.subset_union_left)).add
        (hθF.mono Set.subset_union_right)).add
          (hΘX.mono ((signedOn_mono _ Set.subset_union_right).trans
            Set.subset_union_right)))).execution_of ?_
    rintro p ((⟨hp, -⟩ | ⟨hp, -⟩) | ⟨hp, hps⟩) hpX
    · exact absurd ⟨Or.inr hp, Set.disjoint_right.1 hrY_b hp⟩ hpX
    · have hnY : p.2 ∉ (↑rY : Set Sym) := Set.disjoint_left.1 hRX_rY hp
      by_cases hpb : p.2 ∈ (↑b : Set Sym)
      · exact absurd ⟨Or.inr hpb, hnY⟩ hpX
      · exact absurd ⟨Or.inl (Or.inr ⟨hp, hpb⟩), hnY⟩ hpX
    · rcases hp with hp | hp
      · exact ⟨hp, hps⟩
      · exact absurd ⟨Or.inl (Or.inr hp), Set.disjoint_left.1 hRX_rY hp.1⟩ hpX
  · intro v hv
    obtain ⟨MV, hMV, hEq⟩ := execution_add_blockTest_union hrXY.symm hLF hMF hv
    rw [Finset.union_comm rY rX] at hEq
    have hno' : (uX + blockTests S μ aux M (oX.erase b)).NoLiteralOn ↑rY :=
      (noLiteralOn_of_liesOn (hUX uX huX) hRX_rY).add
        (noLiteralOn_of_liesOn hΘX (hRX_rY.mono_left Set.sdiff_subset))
    rw [execution_side_step hno', hEq,
      show blockTest S μ aux (M (rX ∪ rY) * MV) rX + (uX + blockTests S μ aux M (oX.erase b)) =
        uX + (blockTest S μ aux (M (rX ∪ rY) * MV) rX + blockTests S μ aux M (oX.erase b)) by abel,
      ← blockTests_update (fun h => hrXo (Finset.mem_of_mem_erase h)),
      ← Finset.erase_insert_of_ne hrXb]
    exact hX _ b (Finset.mem_insert_of_mem hb) (isShift_update (S.isShift_mul hMF hMV) hMX) uX huX

/-- Part (2) at a tensor. -/
theorem pointsPart_tensor {RG RH rG rH : Finset Sym} {oG oH : Finset (Finset Sym)}
    {UG UH : Set (Series Sym)}
    (hRGH : Disjoint RG RH) (hrG : rG ⊆ RG) (hrH : rH ⊆ RH)
    (hoG : ∀ b ∈ oG, b ⊆ RG) (hoH : ∀ b ∈ oH, b ⊆ RH)
    (hrGo : rG ∉ oG) (hrHo : rH ∉ oH) (hrFo : rG ∪ rH ∉ oG ∪ oH) (hoGH : Disjoint oG oH)
    (hdG : ∀ b ∈ insert rG oG, ∀ b' ∈ insert rG oG, b ≠ b' → Disjoint b b')
    (hdH : ∀ b ∈ insert rH oH, ∀ b' ∈ insert rH oH, b ≠ b' → Disjoint b b')
    (hdF : ∀ b ∈ insert (rG ∪ rH) (oG ∪ oH), ∀ b' ∈ insert (rG ∪ rH) (oG ∪ oH), b ≠ b' →
      Disjoint b b')
    (hL : ∀ a ∈ RG ∪ RH, LeafPart q s V S μ aux a)
    (hUG : ∀ u ∈ UG, u.LiesOn (signedOn s ↑RG)) (hUH : ∀ u ∈ UH, u.LiesOn (signedOn s ↑RH))
    (hG : PointsPart q s V S μ aux RG UG (insert rG oG))
    (hH : PointsPart q s V S μ aux RH UH (insert rH oH)) :
    PointsPart q s V S μ aux (RG ∪ RH) (closureOn q s ↑(RG ∪ RH) (UG + UH))
      (insert (rG ∪ rH) (oG ∪ oH)) := by
  intro M b hb hM u hu
  have hBF : ∀ b' ∈ insert (rG ∪ rH) (oG ∪ oH), b' ⊆ RG ∪ RH := by
    intro b' hb'
    rcases Finset.mem_insert.1 hb' with rfl | hb'
    · exact Finset.union_subset_union hrG hrH
    · rcases Finset.mem_union.1 hb' with hb' | hb'
      · exact (hoG b' hb').trans Finset.subset_union_left
      · exact (hoH b' hb').trans Finset.subset_union_right
  have hΘ : (blockTests S μ aux M ((insert (rG ∪ rH) (oG ∪ oH)).erase b)).LiesOn
      (signedOn (flipSigns s) (↑(RG ∪ RH) \ ↑b)) :=
    blockTests_liesOn
      (fun b' hb' => Set.subset_sdiff.2
        ⟨Finset.coe_subset.2 (hBF b' (Finset.mem_of_mem_erase hb')),
          Finset.disjoint_coe.2 (hdF b' (Finset.mem_of_mem_erase hb') b hb
            (Finset.ne_of_mem_erase hb'))⟩)
      (fun b' hb' a ha => hL a (hBF b' (Finset.mem_of_mem_erase hb') ha))
      fun b' hb' => hM b' (Finset.mem_of_mem_erase hb') (Finset.ne_of_mem_erase hb')
  refine polarOn_transfer (q := q) (P := ↑(RG ∪ RH)) (A := ↑(RG ∪ RH) \ ↑b) (B := ↑b) (tP := s)
    (tB := s) (V := UG + UH) (W := polarOn q (flipSigns s) ↑b (∑ i ∈ b, V i))
    Set.disjoint_sdiff_left (Set.subset_sdiff_union _ _)
    (liesOn_of_mem_add
      (fun u hu => (hUG u hu).mono
        (signedOn_mono _ (Finset.coe_subset.2 Finset.subset_union_left)))
      (fun u hu => (hUH u hu).mono
        (signedOn_mono _ (Finset.coe_subset.2 Finset.subset_union_right))))
    (fun w hw => hw.1) ?_ ?_ ?_ hu
  · intro r hr
    refine ((hr.mono Set.subset_union_left).add (hΘ.mono Set.subset_union_right)).execution_of ?_
    rintro p (⟨hp, hps⟩ | ⟨hp, -⟩) hpA
    · refine ⟨?_, hps⟩
      by_contra hn
      exact hpA ⟨hp, hn⟩
    · exact absurd hp hpA
  · intro w hw
    have hbR : (↑b : Set Sym) ⊆ ↑(RG ∪ RH) := Finset.coe_subset.2 (hBF b hb)
    exact ((hw.1.mono (signedOn_mono _ hbR)).add
      (hΘ.mono (signedOn_mono _ Set.sdiff_subset))).execution_of fun p hp _ => hp
  · rintro _ ⟨uG, huG, uH, huH, rfl⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · -- the root block: independent parts and stability
      have hrGH : Disjoint rG rH := hRGH.mono hrG hrH
      have hRG_RH : Disjoint (↑RG : Set Sym) ↑RH := Finset.disjoint_coe.2 hRGH
      have hMG : ∀ b' ∈ oG, S.IsShift (M b') := fun b' hb' =>
        hM b' (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb'))
          fun h => hrFo (h ▸ Finset.mem_union_left _ hb')
      have hMH : ∀ b' ∈ oH, S.IsShift (M b') := fun b' hb' =>
        hM b' (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb'))
          fun h => hrFo (h ▸ Finset.mem_union_right _ hb')
      have hΘG : (blockTests S μ aux M oG).LiesOn (signedOn (flipSigns s) ↑RG) :=
        blockTests_liesOn (fun b' hb' => Finset.coe_subset.2 (hoG b' hb'))
          (fun b' hb' a ha => hL a (Finset.mem_union_left _ (hoG b' hb' ha))) hMG
      have hΘH : (blockTests S μ aux M oH).LiesOn (signedOn (flipSigns s) ↑RH) :=
        blockTests_liesOn (fun b' hb' => Finset.coe_subset.2 (hoH b' hb'))
          (fun b' hb' a ha => hL a (Finset.mem_union_right _ (hoH b' hb' ha))) hMH
      have hno1 : (uG + blockTests S μ aux M oG).NoLiteralOn (↑RH \ ↑rH) :=
        (noLiteralOn_of_liesOn (hUG uG huG) (hRG_RH.mono_right Set.sdiff_subset)).add
          (noLiteralOn_of_liesOn hΘG (hRG_RH.mono_right Set.sdiff_subset))
      have hno2 : (uH + blockTests S μ aux M oH).NoLiteralOn (↑RG \ ↑rG) :=
        (noLiteralOn_of_liesOn (hUH uH huH) (hRG_RH.symm.mono_right Set.sdiff_subset)).add
          (noLiteralOn_of_liesOn hΘH (hRG_RH.symm.mono_right Set.sdiff_subset))
      rw [Finset.erase_insert hrFo, blockTests_union hoGH, Finset.coe_union RG RH,
        Finset.coe_union rG rH, execution_tensor_root (Finset.coe_subset.2 hrG)
          (Finset.coe_subset.2 hrH) hRG_RH hno1 hno2]
      have hrG' := hG M rG (Finset.mem_insert_self _ _)
        (fun b' hb' hne => hMG b' ((Finset.mem_insert.1 hb').resolve_left hne)) uG huG
      rw [Finset.erase_insert hrGo] at hrG'
      have hrH' := hH M rH (Finset.mem_insert_self _ _)
        (fun b' hb' hne => hMH b' ((Finset.mem_insert.1 hb').resolve_left hne)) uH huH
      rw [Finset.erase_insert hrHo] at hrH'
      have := add_mem_closureOn (Finset.disjoint_coe.2 hrGH)
        (liesOn_of_mem_generators fun a ha => hL a (Finset.mem_union_left _ (hrG ha)))
        (liesOn_of_mem_generators fun a ha => hL a (Finset.mem_union_right _ (hrH ha))) hrG' hrH'
      rwa [← Finset.sum_union hrGH] at this
    · rcases Finset.mem_union.1 hb with hb | hb
      · exact pointsPart_tensor_side hRGH hrG hrH hoG hrGo hrHo hrFo hoGH hb
          (fun b' hb' hne => hdG b' hb' b (Finset.mem_insert_of_mem hb) hne) hL hUG hG hH M hM
          huG huH
      · have := pointsPart_tensor_side hRGH.symm hrH hrG hoH hrHo hrGo
          (by rwa [Finset.union_comm rH rG, Finset.union_comm oH oG]) hoGH.symm hb
          (fun b' hb' hne => hdH b' hb' b (Finset.mem_insert_of_mem hb) hne)
          (fun a ha => hL a (Finset.union_comm RH RG ▸ ha)) hUH hH hG M
          (by rwa [Finset.union_comm rH rG, Finset.union_comm oH oG]) huH huG
        rwa [Finset.union_comm rH rG, Finset.union_comm oH oG, Finset.union_comm RH RG,
          add_comm uH uG] at this

/-! ### The type of a block -/

/-- A formula built from its leaves by tensors alone, such as the tensor `T_b` of the leaves of a
block, bracketed in any way. -/
def _root_.TranscendentalSyntax.ProofNets.Formula.TensorOnly : Formula Sym → Prop
  | .leaf _ => True
  | .tensor G H => G.TensorOnly ∧ H.TensorOnly
  | .par _ _ => False

/-- **The type of a block.** The points of a tensor of leaves with distinct symbols, bracketed in
any way, are the closure of the sum of their generators: by stability (`add_mem_closureOn`) and
as the closure is idempotent. -/
theorem _root_.TranscendentalSyntax.ProofNets.Formula.points_of_tensorOnly :
    ∀ {T : Formula Sym}, T.TensorOnly → T.DistinctLeaves →
    (∀ i ∈ T.leaves, ∀ v ∈ V i, v.LiesOn (signedOn s {i})) →
    T.points q s V = closureOn q s ↑T.leaves (∑ i ∈ T.leaves, V i)
  | .leaf a, _, _, _ => by
    show closureOn q s {a} (V a) = closureOn q s ↑({a} : Finset Sym) (∑ i ∈ {a}, V i)
    rw [Finset.coe_singleton, Finset.sum_singleton]
  | .tensor G H, hT, hD, hV => by
    obtain ⟨hG, hH⟩ := hT
    obtain ⟨hDG, hDH, hGH⟩ := hD
    have hVG : ∀ i ∈ G.leaves, ∀ v ∈ V i, v.LiesOn (signedOn s {i}) :=
      fun i hi => hV i (Finset.mem_union_left _ hi)
    have hVH : ∀ i ∈ H.leaves, ∀ v ∈ V i, v.LiesOn (signedOn s {i}) :=
      fun i hi => hV i (Finset.mem_union_right _ hi)
    have hsum : ∀ (R : Finset Sym), (∀ i ∈ R, ∀ v ∈ V i, v.LiesOn (signedOn s {i})) →
        ∀ v ∈ ∑ i ∈ R, V i, v.LiesOn (signedOn s ↑R) := fun R hR =>
      liesOn_of_mem_sum R V fun i hi v hv =>
        (hR i hi v hv).mono (signedOn_mono _ (singleton_subset_coe_of_mem hi))
    show closureOn q s ↑(G.leaves ∪ H.leaves) (G.points q s V + H.points q s V) =
      closureOn q s ↑(G.leaves ∪ H.leaves) (∑ i ∈ G.leaves ∪ H.leaves, V i)
    rw [points_of_tensorOnly hG hDG hVG, points_of_tensorOnly hH hDH hVH,
      Finset.sum_union hGH]
    refine Set.Subset.antisymm ?_ (closureOn_mono (Set.add_subset_add
      (subset_closureOn (hsum _ hVG)) (subset_closureOn (hsum _ hVH))))
    refine (closureOn_mono ?_).trans (closureOn_closureOn ?_).subset
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [Finset.coe_union]
      exact add_mem_closureOn (Finset.disjoint_coe.2 hGH) (hsum _ hVG) (hsum _ hVH) hx hy
    · rw [← Finset.sum_union hGH]
      exact hsum _ hV
  | .par _ _, hT, _, _ => hT.elim

/-! ### The joint induction -/

/-- **Parts (1) and (2) together**, by one induction over formulas: at `G ⊗ H`, part (1) uses
part (2) for `G`. -/
theorem blockTests_joint : ∀ {F : Formula Sym} (w : Switching F), F.DistinctLeaves →
    (∀ a ∈ F.leaves, LeafPart q s V S μ aux a) →
    TestsPart S μ aux (F.tests q s V) w.blocks ∧
      PointsPart q s V S μ aux F.leaves (F.points q s V) w.blocks
  | _, .leaf a, _, hL => ⟨testsPart_leaf (hL a (Finset.mem_singleton_self a)), pointsPart_leaf a⟩
  | _, .tensor (G := G) (H := H) g h, hF, hL => by
    obtain ⟨hDG, hDH, hGH⟩ := hF
    have hLG : ∀ a ∈ G.leaves, LeafPart q s V S μ aux a :=
      fun a ha => hL a (Finset.mem_union_left _ ha)
    have hLH : ∀ a ∈ H.leaves, LeafPart q s V S μ aux a :=
      fun a ha => hL a (Finset.mem_union_right _ ha)
    obtain ⟨-, hG2⟩ := blockTests_joint g hDG hLG
    obtain ⟨hH1, hH2⟩ := blockTests_joint h hDH hLH
    have wg := g.wellFormed hDG
    have wh := h.wellFormed hDH
    have wF := (Switching.tensor g h).wellFormed ⟨hDG, hDH, hGH⟩
    have hoG : ∀ b ∈ g.others, b ⊆ G.leaves :=
      fun b hb => wg.subset b (g.mem_blocks_of_mem_others hb)
    have hoH : ∀ b ∈ h.others, b ⊆ H.leaves :=
      fun b hb => wh.subset b (h.mem_blocks_of_mem_others hb)
    have hoGH : Disjoint g.others h.others :=
      Switching.disjoint_blocks wg wh hGH (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    have hrFo : g.root ∪ h.root ∉ g.others ∪ h.others := wF.root_not_mem
    have hdF : ∀ b ∈ insert (g.root ∪ h.root) (g.others ∪ h.others),
        ∀ b' ∈ insert (g.root ∪ h.root) (g.others ∪ h.others), b ≠ b' → Disjoint b b' :=
      wF.disjoint
    have h1 : TestsPart S μ aux
        (polarOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) (G.points q s V + H.points q s V))
        (insert (g.root ∪ h.root) (g.others ∪ h.others)) :=
      testsPart_tensor hGH (wg.subset _ g.root_mem_blocks) (wh.subset _ h.root_mem_blocks)
        hoG hoH wg.root_not_mem wh.root_not_mem hrFo hoGH hL
        (fun u hu => Formula.liesOn_of_mem_points hu)
        (Formula.tests_eq_polarOn fun a ha => (hLH a ha).generators_liesOn).subset hG2 hH1
    have h2 : PointsPart q s V S μ aux (G.leaves ∪ H.leaves)
        (closureOn q s ↑(G.leaves ∪ H.leaves) (G.points q s V + H.points q s V))
        (insert (g.root ∪ h.root) (g.others ∪ h.others)) :=
      pointsPart_tensor hGH (wg.subset _ g.root_mem_blocks) (wh.subset _ h.root_mem_blocks)
        hoG hoH wg.root_not_mem wh.root_not_mem hrFo hoGH wg.disjoint wh.disjoint hdF hL
        (fun u hu => Formula.liesOn_of_mem_points hu) (fun u hu => Formula.liesOn_of_mem_points hu)
        hG2 hH2
    exact ⟨h1, h2⟩
  | _, .left (G := G) (H := H) g h, hF, hL => by
    obtain ⟨hDG, hDH, hGH⟩ := hF
    have hLG : ∀ a ∈ G.leaves, LeafPart q s V S μ aux a :=
      fun a ha => hL a (Finset.mem_union_left _ ha)
    have hLH : ∀ a ∈ H.leaves, LeafPart q s V S μ aux a :=
      fun a ha => hL a (Finset.mem_union_right _ ha)
    obtain ⟨hG1, hG2⟩ := blockTests_joint g hDG hLG
    obtain ⟨hH1, hH2⟩ := blockTests_joint h hDH hLH
    have wg := g.wellFormed hDG
    have wh := h.wellFormed hDH
    have hB : Disjoint g.blocks h.blocks :=
      Switching.disjoint_blocks wg wh hGH (Finset.Subset.refl _) (Finset.Subset.refl _)
    have h1 : TestsPart S μ aux
        (closureOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) (G.tests q s V + H.tests q s V))
        (g.blocks ∪ h.blocks) :=
      testsPart_par hB (fun x hx => Formula.liesOn_of_mem_tests hx)
        (fun x hx => Formula.liesOn_of_mem_tests hx) hG1 hH1
    have h2 : PointsPart q s V S μ aux (G.leaves ∪ H.leaves)
        (polarOn q s ↑(G.leaves ∪ H.leaves) (G.tests q s V + H.tests q s V))
        (g.blocks ∪ h.blocks) :=
      pointsPart_par hGH hB wg.subset wh.subset hLG hLH
        (fun x hx => Formula.liesOn_of_mem_tests hx) (fun x hx => Formula.liesOn_of_mem_tests hx)
        Formula.points_eq_polarOn Formula.points_eq_polarOn hG2 hH2 hG1 hH1
    rw [Switching.blocks_left]
    exact ⟨h1, h2⟩
  | _, .right (G := G) (H := H) g h, hF, hL => by
    obtain ⟨hDG, hDH, hGH⟩ := hF
    have hLG : ∀ a ∈ G.leaves, LeafPart q s V S μ aux a :=
      fun a ha => hL a (Finset.mem_union_left _ ha)
    have hLH : ∀ a ∈ H.leaves, LeafPart q s V S μ aux a :=
      fun a ha => hL a (Finset.mem_union_right _ ha)
    obtain ⟨hG1, hG2⟩ := blockTests_joint g hDG hLG
    obtain ⟨hH1, hH2⟩ := blockTests_joint h hDH hLH
    have wg := g.wellFormed hDG
    have wh := h.wellFormed hDH
    have hB : Disjoint g.blocks h.blocks :=
      Switching.disjoint_blocks wg wh hGH (Finset.Subset.refl _) (Finset.Subset.refl _)
    have h1 : TestsPart S μ aux
        (closureOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) (G.tests q s V + H.tests q s V))
        (g.blocks ∪ h.blocks) :=
      testsPart_par hB (fun x hx => Formula.liesOn_of_mem_tests hx)
        (fun x hx => Formula.liesOn_of_mem_tests hx) hG1 hH1
    have h2 : PointsPart q s V S μ aux (G.leaves ∪ H.leaves)
        (polarOn q s ↑(G.leaves ∪ H.leaves) (G.tests q s V + H.tests q s V))
        (g.blocks ∪ h.blocks) :=
      pointsPart_par hGH hB wg.subset wh.subset hLG hLH
        (fun x hx => Formula.liesOn_of_mem_tests hx) (fun x hx => Formula.liesOn_of_mem_tests hx)
        Formula.points_eq_polarOn Formula.points_eq_polarOn hG2 hH2 hG1 hH1
    rw [Switching.blocks_right]
    exact ⟨h1, h2⟩

/-- **Block tests from leaf parts, part (1).** The sum of the block tests of a switching, with
any shifts, is a test of the formula. -/
theorem blockTests_mem_tests {F : Formula Sym} (w : Switching F) (hF : F.DistinctLeaves)
    (hL : ∀ a ∈ F.leaves, LeafPart q s V S μ aux a) {M : Finset Sym → Configuration Sym}
    (hM : ∀ b ∈ w.blocks, S.IsShift (M b)) : blockTests S μ aux M w.blocks ∈ F.tests q s V :=
  (blockTests_joint w hF hL).1 M hM

/-- **Block tests from leaf parts, part (2).** For each block `b` and each point `u` of the
formula, executing the leaves outside `b` in `u` plus the block tests of the other blocks gives
a point of the closure of the generators of the leaves of `b`. -/
theorem execution_mem_block {F : Formula Sym} (w : Switching F) (hF : F.DistinctLeaves)
    (hL : ∀ a ∈ F.leaves, LeafPart q s V S μ aux a) {M : Finset Sym → Configuration Sym}
    {b : Finset Sym} (hb : b ∈ w.blocks) (hM : ∀ b' ∈ w.blocks, b' ≠ b → S.IsShift (M b'))
    {u : Series Sym} (hu : u ∈ F.points q s V) :
    (u + blockTests S μ aux M (w.blocks.erase b)).execution (↑F.leaves \ ↑b) ∈
      closureOn q s ↑b (∑ i ∈ b, V i) :=
  (blockTests_joint w hF hL).2 M b hb hM u hu

/-- **Block tests from leaf parts, part (2)**, with the tensor `T_b` of the leaves of the block
`b`, bracketed in any way: the outcome is a point of `T_b`. -/
theorem execution_mem_tensor {F : Formula Sym} (w : Switching F) (hF : F.DistinctLeaves)
    (hL : ∀ a ∈ F.leaves, LeafPart q s V S μ aux a) {M : Finset Sym → Configuration Sym}
    {b : Finset Sym} (hb : b ∈ w.blocks) (hM : ∀ b' ∈ w.blocks, b' ≠ b → S.IsShift (M b'))
    {T : Formula Sym} (hT : T.TensorOnly) (hTd : T.DistinctLeaves) (hTb : T.leaves = b)
    {u : Series Sym} (hu : u ∈ F.points q s V) :
    (u + blockTests S μ aux M (w.blocks.erase b)).execution (↑F.leaves \ ↑b) ∈ T.points q s V := by
  rw [Formula.points_of_tensorOnly hT hTd fun i hi =>
    (hL i ((w.wellFormed hF).subset b hb (hTb ▸ hi))).generators_liesOn, hTb]
  exact execution_mem_block w hF hL hb hM hu

end Lemmas

end Contraction.AtOne
