import Mathlib.Logic.Equiv.Fin.Rotate
import TranscendentalSyntaxMathlib.ProofNets.FormulaSteps
import TranscendentalSyntaxMathlib.ProofNets.Switchings

/-!
# Cycles of linkings that are not mix nets

Paper III (Logic) at main c907da17, Section 5.1, the paragraph "Blocks and cycles" (in the
setting of Theorem 5.7, LOG-052), and the facts (i) to (iii) of the appendix proof of Theorem 5.7
(the paragraph "Straddling"), which the trap test of Lemma 5.83 (LOG-196) and Theorem 5.84
(LOG-194) uses. If a linking is not a mix net, some switching has a cycle through distinct blocks
`b_1, …, b_k`, along distinct pairs, the `i`th of which joins a leaf `o_i` of `b_i` to a leaf
`ι_{i+1}` of `b_{i+1}`. The lowest common ancestor `n_i` of `ι_i` and `o_i` is a tensor. The
proofs here use only the blocks; the pairs are recorded for the tests that run along the cycle.

* **Blocks against a subterm** (`Formula.Subterm.trans`, `Formula.Subterm.exists_restriction`): for
  a subterm `P` of `F`, with distinct leaves, and a switching `w` of `F`, there is a switching `v`
  of `P`, its restriction, such that every block of `w` misses the leaves of `P`, is a block of
  `v` other than its root, or meets the leaves of `P` in the root of `v`; and so does the root of
  `w`, without the second case.
* **At most one block crosses a subterm** (`Formula.Subterm.eq_of_crosses`): two blocks of `w`
  that meet the leaves of `P` without lying in them are equal, as both meet them in the root of
  `v`. **No block meets both premises of a par** (`Formula.Subterm.not_mem_par`).
* **Cycle data** (`CycleData`): a switching, distinct blocks `b_i`, leaves `ι_i ≠ o_i` in `b_i`, and
  distinct pairs of the linking joining `o_i` to `ι_{i+1}`. The leaves of the cycle are distinct
  leaves of the formula (`CycleData.inLeaf_injective`, `CycleData.inLeaf_ne_outLeaf`, …).
* **Straddling** (`CycleData.Straddles`, `CycleData.Splits`): `δ_i` straddles a subformula when
  exactly one of `ι_i` and `o_i` is among its leaves; a node `G ∘ H` splits `i` when its premises
  separate `ι_i` and `o_i`: it is then their lowest common ancestor `n_i`.
* **Straddled parts** (`CycleData.straddles_of_subset`, `CycleData.splits_of_straddles`): the end
  of a straddling `δ_i` in a part of the leaves makes it straddle that part; two disjoint parts
  that `δ_i` both straddles split `i`.
* **The three facts**, for subformulas of a formula with distinct leaves: (i) at most one `δ_i`
  straddles a subformula (`CycleData.eq_of_straddles`); (ii) a node that splits some `i` is a
  tensor (`CycleData.not_splits_par`), no `δ_j` straddles it
  (`CycleData.not_straddles_of_splits`), and it splits only one `i`
  (`CycleData.eq_of_splits`), so the `n_i` are distinct; (iii) if `δ_i` straddles a premise of a
  node that does not split `i`, it straddles the node (`CycleData.straddles_union_left`,
  `CycleData.straddles_union_right`).

Package declarations used: `Formula`, `Formula.leaves`, `Formula.DistinctLeaves`,
`Formula.Subterm`, `Formula.Subterm.leaves_subset`, `Formula.Subterm.distinctLeaves` (from
`FormulaSteps.lean`), `Switching`, `Switching.root`, `Switching.others`, `Switching.blocks`,
`Switching.blocks_left`, `Switching.blocks_right`, `Switching.root_mem_blocks`,
`Switching.mem_blocks_of_mem_others`, `Switching.wellFormed` (from `Switchings.lean`).
-/

namespace TranscendentalSyntax.ProofNets

universe u

variable {Sym : Type u} [DecidableEq Sym]

namespace Formula.Subterm

omit [DecidableEq Sym] in
/-- **Subterms of subterms are subterms.** -/
theorem trans {P Q F : Formula Sym} (hPQ : Subterm P Q) (hQF : Subterm Q F) : Subterm P F := by
  induction hQF with
  | refl => exact hPQ
  | tensorLeft H _ ih => exact .tensorLeft H ih
  | tensorRight G _ ih => exact .tensorRight G ih
  | parLeft H _ ih => exact .parLeft H ih
  | parRight G _ ih => exact .parRight G ih

omit [DecidableEq Sym] in
theorem tensor_left {A B F : Formula Sym} (h : Subterm (.tensor A B) F) : Subterm A F :=
  trans (.tensorLeft B .refl) h

omit [DecidableEq Sym] in
theorem tensor_right {A B F : Formula Sym} (h : Subterm (.tensor A B) F) : Subterm B F :=
  trans (.tensorRight A .refl) h

omit [DecidableEq Sym] in
theorem par_left {A B F : Formula Sym} (h : Subterm (.par A B) F) : Subterm A F :=
  trans (.parLeft B .refl) h

omit [DecidableEq Sym] in
theorem par_right {A B F : Formula Sym} (h : Subterm (.par A B) F) : Subterm B F :=
  trans (.parRight A .refl) h

omit [DecidableEq Sym] in
private theorem disjoint_of_subset_sides {b X G H : Finset Sym} (hb : b ⊆ H) (hX : X ⊆ G)
    (hGH : Disjoint G H) : Disjoint b X :=
  (hGH.mono hX hb).symm

/-- **Blocks against a subterm**: for a subterm `P` of a formula with distinct leaves and a
switching `w` of the formula, the restriction `v` of `w` to `P` is a switching of `P` such that
every block of `w` misses the leaves of `P`, is a block of `v` other than its root, or meets the
leaves of `P` in the root of `v`; the root of `w` misses them or meets them in the root of `v`. -/
theorem exists_restriction {P F : Formula Sym} (h : Subterm P F) (hF : F.DistinctLeaves)
    (w : Switching F) :
    ∃ v : Switching P,
      (∀ b ∈ w.blocks, Disjoint b P.leaves ∨ b ∈ v.others ∨ b ∩ P.leaves = v.root) ∧
        (Disjoint w.root P.leaves ∨ w.root ∩ P.leaves = v.root) := by
  induction h with
  | refl =>
    have hw := Switching.wellFormed w hF
    have hroot : w.root ∩ P.leaves = w.root :=
      Finset.inter_eq_left.2 (hw.subset _ w.root_mem_blocks)
    refine ⟨w, fun b hb => ?_, Or.inr hroot⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact Or.inr (Or.inr hroot)
    · exact Or.inr (Or.inl hb)
  | @tensorLeft G H hPG ih =>
    obtain ⟨hG, hH, hGH⟩ := hF
    have hPsub := hPG.leaves_subset
    cases w with
    | tensor g k =>
      obtain ⟨v, hv, hroot⟩ := ih hG g
      have hk := Switching.wellFormed k hH
      have hkP : Disjoint k.root P.leaves :=
        disjoint_of_subset_sides (hk.subset _ k.root_mem_blocks) hPsub hGH
      have hroot' : Disjoint (g.root ∪ k.root) P.leaves ∨ (g.root ∪ k.root) ∩ P.leaves = v.root := by
        rcases hroot with hroot | hroot
        · exact Or.inl (Finset.disjoint_union_left.2 ⟨hroot, hkP⟩)
        · refine Or.inr ?_
          rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hkP,
            Finset.union_empty, hroot]
      refine ⟨v, fun b hb => ?_, hroot'⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hroot'.elim Or.inl (fun h => Or.inr (Or.inr h))
      rcases Finset.mem_union.1 hb with hb | hb
      · exact hv b (g.mem_blocks_of_mem_others hb)
      · exact Or.inl (disjoint_of_subset_sides (hk.subset b (k.mem_blocks_of_mem_others hb))
          hPsub hGH)
  | @tensorRight G H hPH ih =>
    obtain ⟨hG, hH, hGH⟩ := hF
    have hPsub := hPH.leaves_subset
    cases w with
    | tensor k g =>
      obtain ⟨v, hv, hroot⟩ := ih hH g
      have hk := Switching.wellFormed k hG
      have hkP : Disjoint k.root P.leaves :=
        disjoint_of_subset_sides (hk.subset _ k.root_mem_blocks) hPsub hGH.symm
      have hroot' : Disjoint (k.root ∪ g.root) P.leaves ∨ (k.root ∪ g.root) ∩ P.leaves = v.root := by
        rcases hroot with hroot | hroot
        · exact Or.inl (Finset.disjoint_union_left.2 ⟨hkP, hroot⟩)
        · refine Or.inr ?_
          rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hkP,
            Finset.empty_union, hroot]
      refine ⟨v, fun b hb => ?_, hroot'⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hroot'.elim Or.inl (fun h => Or.inr (Or.inr h))
      rcases Finset.mem_union.1 hb with hb | hb
      · exact Or.inl (disjoint_of_subset_sides (hk.subset b (k.mem_blocks_of_mem_others hb))
          hPsub hGH.symm)
      · exact hv b (g.mem_blocks_of_mem_others hb)
  | @parLeft G H hPG ih =>
    obtain ⟨hG, hH, hGH⟩ := hF
    have hPsub := hPG.leaves_subset
    have hkb : ∀ k : Switching H, ∀ b ∈ k.blocks, Disjoint b P.leaves := fun k b hb =>
      disjoint_of_subset_sides ((Switching.wellFormed k hH).subset b hb) hPsub hGH
    cases w with
    | left g k =>
      obtain ⟨v, hv, hroot⟩ := ih hG g
      refine ⟨v, fun b hb => ?_, hroot⟩
      rw [Switching.blocks_left] at hb
      rcases Finset.mem_union.1 hb with hb | hb
      · exact hv b hb
      · exact Or.inl (hkb k b hb)
    | right g k =>
      obtain ⟨v, hv, -⟩ := ih hG g
      refine ⟨v, fun b hb => ?_, Or.inl (hkb k _ k.root_mem_blocks)⟩
      rw [Switching.blocks_right] at hb
      rcases Finset.mem_union.1 hb with hb | hb
      · exact hv b hb
      · exact Or.inl (hkb k b hb)
  | @parRight G H hPH ih =>
    obtain ⟨hG, hH, hGH⟩ := hF
    have hPsub := hPH.leaves_subset
    have hkb : ∀ k : Switching G, ∀ b ∈ k.blocks, Disjoint b P.leaves := fun k b hb =>
      disjoint_of_subset_sides ((Switching.wellFormed k hG).subset b hb) hPsub hGH.symm
    cases w with
    | left k g =>
      obtain ⟨v, hv, -⟩ := ih hH g
      refine ⟨v, fun b hb => ?_, Or.inl (hkb k _ k.root_mem_blocks)⟩
      rw [Switching.blocks_left] at hb
      rcases Finset.mem_union.1 hb with hb | hb
      · exact Or.inl (hkb k b hb)
      · exact hv b hb
    | right k g =>
      obtain ⟨v, hv, hroot⟩ := ih hH g
      refine ⟨v, fun b hb => ?_, hroot⟩
      rw [Switching.blocks_right] at hb
      rcases Finset.mem_union.1 hb with hb | hb
      · exact Or.inl (hkb k b hb)
      · exact hv b hb

/-- **At most one block crosses a subterm**: two blocks of a switching of a formula with distinct
leaves that meet the leaves of a subterm without lying among them are equal: both meet them in
the root of the restriction. -/
theorem eq_of_crosses {P F : Formula Sym} (h : Subterm P F) (hF : F.DistinctLeaves)
    (w : Switching F) {b b' : Finset Sym} (hb : b ∈ w.blocks) (hb' : b' ∈ w.blocks)
    (hbm : ¬Disjoint b P.leaves) (hbs : ¬b ⊆ P.leaves) (hbm' : ¬Disjoint b' P.leaves)
    (hbs' : ¬b' ⊆ P.leaves) : b = b' := by
  obtain ⟨v, hv, -⟩ := h.exists_restriction hF w
  have hvw := Switching.wellFormed v (h.distinctLeaves hF)
  have hroot : ∀ c ∈ w.blocks, ¬Disjoint c P.leaves → ¬c ⊆ P.leaves → c ∩ P.leaves = v.root := by
    intro c hc hcm hcs
    rcases hv c hc with hd | ho | hr
    · exact absurd hd hcm
    · exact absurd (hvw.subset c (v.mem_blocks_of_mem_others ho)) hcs
    · exact hr
  have h1 := hroot b hb hbm hbs
  have h2 := hroot b' hb' hbm' hbs'
  obtain ⟨x, hx⟩ := hvw.nonempty _ v.root_mem_blocks
  by_contra hne
  have hx1 : x ∈ b := (Finset.mem_inter.1 (h1 ▸ hx : x ∈ b ∩ P.leaves)).1
  have hx2 : x ∈ b' := (Finset.mem_inter.1 (h2 ▸ hx : x ∈ b' ∩ P.leaves)).1
  exact Finset.disjoint_left.1 ((Switching.wellFormed w hF).disjoint b hb b' hb' hne) hx1 hx2

/-- **No block meets both premises of a par**: in a switching of a formula with distinct leaves,
no block has a leaf of each premise of a par subterm. -/
theorem not_mem_par {A B F : Formula Sym} (h : Subterm (.par A B) F) (hF : F.DistinctLeaves)
    (w : Switching F) {b : Finset Sym} (hb : b ∈ w.blocks) {a c : Sym} (hab : a ∈ b)
    (haA : a ∈ A.leaves) (hcb : c ∈ b) (hcB : c ∈ B.leaves) : False := by
  obtain ⟨v, hv, -⟩ := h.exists_restriction hF w
  have hP := h.distinctLeaves hF
  have hvw := Switching.wellFormed v hP
  obtain ⟨hA, hB, hAB⟩ := hP
  -- the leaves of `b` among those of `A ⅋ B` lie in one block of `v`
  obtain ⟨K, hK, haK, hcK⟩ : ∃ K ∈ v.blocks, a ∈ K ∧ c ∈ K := by
    have haP : a ∈ (Formula.par A B).leaves := Finset.mem_union_left _ haA
    have hcP : c ∈ (Formula.par A B).leaves := Finset.mem_union_right _ hcB
    rcases hv b hb with hd | ho | hr
    · exact absurd haP (Finset.disjoint_left.1 hd hab)
    · exact ⟨b, v.mem_blocks_of_mem_others ho, hab, hcb⟩
    · exact ⟨v.root, v.root_mem_blocks, hr ▸ Finset.mem_inter.2 ⟨hab, haP⟩,
        hr ▸ Finset.mem_inter.2 ⟨hcb, hcP⟩⟩
  have hside : ∀ {g : Switching A} {k : Switching B}, K ∈ g.blocks ∪ k.blocks → False := by
    intro g k hK
    rcases Finset.mem_union.1 hK with hK | hK
    · exact Finset.disjoint_left.1 hAB ((Switching.wellFormed g hA).subset K hK hcK) hcB
    · exact Finset.disjoint_left.1 hAB haA ((Switching.wellFormed k hB).subset K hK haK)
  cases v with
  | left g k => exact hside (Switching.blocks_left g k ▸ hK)
  | right g k => exact hside (Switching.blocks_right g k ▸ hK)

end Formula.Subterm

/-! ## Cycle data -/

/-- **Cycle data** of a linking `L` of a formula `F` (Paper III at main c907da17, Section 5.1, the
paragraph "Blocks and cycles"): a switching with a cycle through distinct blocks `b_i`, for `i` in
`Fin k` with `k ≥ 1`, entered at a leaf `ι_i` (`inLeaf`) and left at a leaf `o_i ≠ ι_i`
(`outLeaf`) of `b_i`, along distinct pairs of `L`, the `i`th joining `o_i` to `ι_{i+1}`. -/
structure CycleData (F : Formula Sym) (L : Finset (Sym × Sym)) where
  /-- The switching. -/
  switching : Switching F
  /-- The number `k` of blocks on the cycle. -/
  length : ℕ
  length_pos : 0 < length
  /-- The blocks `b_i`. -/
  block : Fin length → Finset Sym
  /-- The leaf `ι_i` at which the cycle enters `b_i`. -/
  inLeaf : Fin length → Sym
  /-- The leaf `o_i` at which the cycle leaves `b_i`. -/
  outLeaf : Fin length → Sym
  /-- The pair from `o_i` to `ι_{i+1}`. -/
  pair : Fin length → Sym × Sym
  block_mem : ∀ i, block i ∈ switching.blocks
  block_injective : Function.Injective block
  inLeaf_mem : ∀ i, inLeaf i ∈ block i
  outLeaf_mem : ∀ i, outLeaf i ∈ block i
  inLeaf_ne_outLeaf' : ∀ i, inLeaf i ≠ outLeaf i
  pair_mem : ∀ i, pair i ∈ L
  pair_injective : Function.Injective pair
  pair_joins : ∀ i, pair i = (outLeaf i, inLeaf (finRotate length i)) ∨
    pair i = (inLeaf (finRotate length i), outLeaf i)

namespace CycleData

variable {F : Formula Sym} {L : Finset (Sym × Sym)} (D : CycleData F L)

/-- A leaf of the cycle: some `ι_i` or `o_i`. -/
def IsCycleLeaf (a : Sym) : Prop :=
  ∃ i, D.inLeaf i = a ∨ D.outLeaf i = a

/-- `δ_i` **straddles** the leaves `X` when exactly one of `ι_i` and `o_i` is among them. -/
def Straddles (X : Finset Sym) (i : Fin D.length) : Prop :=
  (D.inLeaf i ∈ X ∧ D.outLeaf i ∉ X) ∨ (D.outLeaf i ∈ X ∧ D.inLeaf i ∉ X)

/-- The premises with the leaves `X` and `Y` **split** `i` when they separate `ι_i` and `o_i`. -/
def Splits (X Y : Finset Sym) (i : Fin D.length) : Prop :=
  (D.inLeaf i ∈ X ∧ D.outLeaf i ∈ Y) ∨ (D.outLeaf i ∈ X ∧ D.inLeaf i ∈ Y)

variable {D}

theorem block_disjoint (hF : F.DistinctLeaves) {i j : Fin D.length} (hij : i ≠ j) :
    Disjoint (D.block i) (D.block j) :=
  (Switching.wellFormed D.switching hF).disjoint _ (D.block_mem i) _ (D.block_mem j)
    (D.block_injective.ne hij)

theorem inLeaf_ne_outLeaf (hF : F.DistinctLeaves) (i j : Fin D.length) :
    D.inLeaf i ≠ D.outLeaf j := by
  by_cases hij : i = j
  · subst hij
    exact D.inLeaf_ne_outLeaf' i
  · exact fun h => Finset.disjoint_left.1 (block_disjoint hF hij) (D.inLeaf_mem i)
      (h ▸ D.outLeaf_mem j)

theorem inLeaf_injective (hF : F.DistinctLeaves) : Function.Injective D.inLeaf := by
  intro i j h
  by_contra hij
  exact Finset.disjoint_left.1 (block_disjoint hF hij) (D.inLeaf_mem i) (h ▸ D.inLeaf_mem j)

theorem outLeaf_injective (hF : F.DistinctLeaves) : Function.Injective D.outLeaf := by
  intro i j h
  by_contra hij
  exact Finset.disjoint_left.1 (block_disjoint hF hij) (D.outLeaf_mem i) (h ▸ D.outLeaf_mem j)

/-- If a leaf of the cycle is an end of `δ_i` and of `δ_j`, then `i = j`. -/
theorem eq_of_mem_ends (hF : F.DistinctLeaves) {i j : Fin D.length} {a : Sym}
    (hi : a = D.inLeaf i ∨ a = D.outLeaf i) (hj : a = D.inLeaf j ∨ a = D.outLeaf j) : i = j := by
  rcases hi with rfl | rfl <;> rcases hj with h | h
  · exact inLeaf_injective hF h
  · exact absurd h (inLeaf_ne_outLeaf hF i j)
  · exact absurd h.symm (inLeaf_ne_outLeaf hF j i)
  · exact outLeaf_injective hF h

theorem inLeaf_mem_leaves (hF : F.DistinctLeaves) (i : Fin D.length) : D.inLeaf i ∈ F.leaves :=
  (Switching.wellFormed D.switching hF).subset _ (D.block_mem i) (D.inLeaf_mem i)

theorem outLeaf_mem_leaves (hF : F.DistinctLeaves) (i : Fin D.length) :
    D.outLeaf i ∈ F.leaves :=
  (Switching.wellFormed D.switching hF).subset _ (D.block_mem i) (D.outLeaf_mem i)

/-- No `δ_i` straddles the whole formula: the leaves of the cycle are leaves of it. -/
theorem not_straddles_leaves (hF : F.DistinctLeaves) (i : Fin D.length) :
    ¬D.Straddles F.leaves i := by
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact h (outLeaf_mem_leaves hF i)
  · exact h (inLeaf_mem_leaves hF i)

/-- A leaf of the cycle is straddled as a formula: its partner is another leaf. -/
theorem straddles_singleton (hF : F.DistinctLeaves) {i : Fin D.length} {a : Sym}
    (ha : a = D.inLeaf i ∨ a = D.outLeaf i) : D.Straddles {a} i := by
  rcases ha with rfl | rfl
  · exact Or.inl ⟨Finset.mem_singleton_self _, fun h =>
      inLeaf_ne_outLeaf hF i i (Finset.mem_singleton.1 h).symm⟩
  · exact Or.inr ⟨Finset.mem_singleton_self _, fun h =>
      inLeaf_ne_outLeaf hF i i (Finset.mem_singleton.1 h)⟩

/-- An end in the leaves `{a}` of a straddling `δ_i` is `a`, a leaf of the cycle. -/
theorem isCycleLeaf_of_straddles_singleton {i : Fin D.length} {a : Sym}
    (h : D.Straddles {a} i) : D.IsCycleLeaf a := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨i, Or.inl (Finset.mem_singleton.1 h)⟩
  · exact ⟨i, Or.inr (Finset.mem_singleton.1 h)⟩

/-- **Fact (i)**: at most one `δ_i` straddles a subformula. If `δ_i` straddles it, its block
`b_i` meets the leaves of the subformula without lying among them, and at most one block does
(`Formula.Subterm.eq_of_crosses`); the blocks `b_i` are distinct. -/
theorem eq_of_straddles (hF : F.DistinctLeaves) {H : Formula Sym} (hH : H.Subterm F)
    {i j : Fin D.length} (hi : D.Straddles H.leaves i) (hj : D.Straddles H.leaves j) : i = j := by
  have hcross : ∀ k, D.Straddles H.leaves k →
      ¬Disjoint (D.block k) H.leaves ∧ ¬D.block k ⊆ H.leaves := by
    rintro k (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun hd => Finset.disjoint_left.1 hd (D.inLeaf_mem k) h1,
        fun hs => h2 (hs (D.outLeaf_mem k))⟩
    · exact ⟨fun hd => Finset.disjoint_left.1 hd (D.outLeaf_mem k) h1,
        fun hs => h2 (hs (D.inLeaf_mem k))⟩
  exact D.block_injective (hH.eq_of_crosses hF D.switching (D.block_mem i) (D.block_mem j)
    (hcross i hi).1 (hcross i hi).2 (hcross j hj).1 (hcross j hj).2)

/-- **Fact (ii), first part**: a par splits no `i`, so the lowest common ancestor `n_i` of `ι_i`
and `o_i` is a tensor: the two leaves share the block `b_i`, and no block meets both premises of
a par. -/
theorem not_splits_par (hF : F.DistinctLeaves) {A B : Formula Sym} (h : (Formula.par A B).Subterm F)
    (i : Fin D.length) : ¬D.Splits A.leaves B.leaves i := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact h.not_mem_par hF D.switching (D.block_mem i) (D.inLeaf_mem i) h1 (D.outLeaf_mem i) h2
  · exact h.not_mem_par hF D.switching (D.block_mem i) (D.outLeaf_mem i) h1 (D.inLeaf_mem i) h2

/-- A node that splits `i` has both ends of `δ_i` among its leaves. -/
theorem not_straddles_union_of_splits {X Y : Finset Sym} {i : Fin D.length}
    (h : D.Splits X Y i) : ¬D.Straddles (X ∪ Y) i := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact h (Finset.mem_union_right _ h2)
  · exact h (Finset.mem_union_left _ h1)
  · exact h (Finset.mem_union_left _ h1)
  · exact h (Finset.mem_union_right _ h2)

/-- If disjoint premises split `i`, then `δ_i` straddles the left premise. -/
theorem straddles_left_of_splits {X Y : Finset Sym} (hXY : Disjoint X Y) {i : Fin D.length}
    (h : D.Splits X Y i) : D.Straddles X i := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, Finset.disjoint_right.1 hXY h2⟩
  · exact Or.inr ⟨h1, Finset.disjoint_right.1 hXY h2⟩

/-- If disjoint premises split `i`, then `δ_i` straddles the right premise. -/
theorem straddles_right_of_splits {X Y : Finset Sym} (hXY : Disjoint X Y) {i : Fin D.length}
    (h : D.Splits X Y i) : D.Straddles Y i := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, Finset.disjoint_left.1 hXY h1⟩
  · exact Or.inl ⟨h2, Finset.disjoint_left.1 hXY h1⟩

/-- If disjoint sets of leaves are both straddled by `δ_i`, they split `i`. -/
theorem splits_of_straddles {X Y : Finset Sym} (hXY : Disjoint X Y) {i : Fin D.length}
    (hX : D.Straddles X i) (hY : D.Straddles Y i) : D.Splits X Y i := by
  rcases hX with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases hY with ⟨h3, -⟩ | ⟨h3, -⟩
  · exact absurd h3 (Finset.disjoint_left.1 hXY h1)
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr ⟨h1, h3⟩
  · exact absurd h3 (Finset.disjoint_left.1 hXY h1)

/-- If `δ_i` straddles `X` and its end `r` in `X` lies in `Y ⊆ X`, it straddles `Y`. -/
theorem straddles_of_subset {X Y : Finset Sym} (hYX : Y ⊆ X) {i : Fin D.length}
    (h : D.Straddles X i) {r : Sym} (hr : r ∈ Y) (hre : r = D.inLeaf i ∨ r = D.outLeaf i) :
    D.Straddles Y i := by
  rcases hre with rfl | rfl <;> rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl ⟨hr, fun h' => h (hYX h')⟩
  · exact absurd (hYX hr) h
  · exact absurd (hYX hr) h
  · exact Or.inr ⟨hr, fun h' => h (hYX h')⟩

/-- **Fact (iii)**, at the left premise: if `δ_i` straddles the left premise of a node that does
not split `i`, it straddles the node. -/
theorem straddles_union_left {X Y : Finset Sym} {i : Fin D.length} (h : D.Straddles X i)
    (hs : ¬D.Splits X Y i) : D.Straddles (X ∪ Y) i := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨Finset.mem_union_left _ h1, fun h => ?_⟩
    rcases Finset.mem_union.1 h with h | h
    · exact h2 h
    · exact hs (Or.inl ⟨h1, h⟩)
  · refine Or.inr ⟨Finset.mem_union_left _ h1, fun h => ?_⟩
    rcases Finset.mem_union.1 h with h | h
    · exact h2 h
    · exact hs (Or.inr ⟨h1, h⟩)

/-- **Fact (iii)**, at the right premise. -/
theorem straddles_union_right {X Y : Finset Sym} {i : Fin D.length} (h : D.Straddles Y i)
    (hs : ¬D.Splits X Y i) : D.Straddles (X ∪ Y) i := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨Finset.mem_union_right _ h1, fun h => ?_⟩
    rcases Finset.mem_union.1 h with h | h
    · exact hs (Or.inr ⟨h, h1⟩)
    · exact h2 h
  · refine Or.inr ⟨Finset.mem_union_right _ h1, fun h => ?_⟩
    rcases Finset.mem_union.1 h with h | h
    · exact hs (Or.inl ⟨h, h1⟩)
    · exact h2 h

/-- **Fact (ii), second part**: no `δ_j` straddles a tensor that splits some `i`. A `δ_j` that
straddles it straddles one of its premises, which `δ_i` straddles too, so `j = i` by fact (i);
but both ends of `δ_i` are leaves of the tensor. -/
theorem not_straddles_of_splits (hF : F.DistinctLeaves) {A B : Formula Sym}
    (h : (Formula.tensor A B).Subterm F) {i j : Fin D.length}
    (hi : D.Splits A.leaves B.leaves i) : ¬D.Straddles (A.leaves ∪ B.leaves) j := by
  intro hj
  have hAB : Disjoint A.leaves B.leaves := (h.distinctLeaves hF).2.2
  have hji : j = i := by
    -- the end of `δ_j` among the leaves of the tensor lies in one premise
    have hside : D.Straddles A.leaves j ∨ D.Straddles B.leaves j := by
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · exact Or.inl (Or.inl ⟨h1, fun h => h2 (Finset.mem_union_left _ h)⟩)
        · exact Or.inr (Or.inl ⟨h1, fun h => h2 (Finset.mem_union_right _ h)⟩)
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · exact Or.inl (Or.inr ⟨h1, fun h => h2 (Finset.mem_union_left _ h)⟩)
        · exact Or.inr (Or.inr ⟨h1, fun h => h2 (Finset.mem_union_right _ h)⟩)
    rcases hside with hs | hs
    · exact eq_of_straddles hF h.tensor_left hs (straddles_left_of_splits hAB hi)
    · exact eq_of_straddles hF h.tensor_right hs (straddles_right_of_splits hAB hi)
  subst hji
  exact not_straddles_union_of_splits hi hj

/-- **Fact (ii), third part**: a tensor splits at most one `i`, so the nodes `n_i` are distinct:
two indices that it splits straddle its left premise, so they are equal by fact (i). -/
theorem eq_of_splits (hF : F.DistinctLeaves) {A B : Formula Sym}
    (h : (Formula.tensor A B).Subterm F) {i j : Fin D.length}
    (hi : D.Splits A.leaves B.leaves i) (hj : D.Splits A.leaves B.leaves j) : i = j := by
  have hAB : Disjoint A.leaves B.leaves := (h.distinctLeaves hF).2.2
  exact eq_of_straddles hF h.tensor_left (straddles_left_of_splits hAB hi)
    (straddles_left_of_splits hAB hj)

end CycleData

end TranscendentalSyntax.ProofNets
