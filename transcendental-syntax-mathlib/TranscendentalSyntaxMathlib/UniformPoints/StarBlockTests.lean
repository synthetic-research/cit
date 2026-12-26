import TranscendentalSyntaxMathlib.UniformPoints.SlackBlockTests

/-!
# Star tests for slack types

Paper III (Logic) at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (3) at `=[ ]`,
`app-proofs-configurations.tex`, step (S5) (Lemma J): "As in Lemma BT, `J_S` is a test of each
formula, every point composed with `J_{b'}` for all `b' ≠ b` is `∏_{l ∈ b}` of `P` and `T`, and
`J_S ∘ p = [ ]`". The paper's `J_b` is one clause with a literal at each leaf of the block `b`.
The Lean proof of (S5) tests instead with a clause on two leaves of a block, a star, beside the
leaf tests of the other leaves, and only on the blocks of one cycle. This module proves that
these tests are block tests in the sense of `SlackBlockTests.lean`, so that Lemma BT applies to
them, over every model of the rules of execution in one set of symbols. The family is
`SlackInterpretation.leafBlockTests` with the stars added.

* **A star with an end in `B₁`** (`SlackInterpretation.execute_sum_add_star_add_sum`): composing
  on `B₁` a star `J` on `a ∈ B₁` and `a'`, beside the leaf tests of the other leaves of
  `B₁ ∪ B₂`, with points `v l` of the leaves of `B₁`, leaves the leaf tests of `B₂`, when `J`
  meets the point at `a` in the leaf test at `a'` and each leaf test meets the point of its leaf
  in `0`. Executing `a` first turns the star into the leaf test at `a'`
  (`execute_execute`), and then `execute_sum_add_sum_leafTests` executes the rest of `B₁`.
* **A star inside `B₂`** (`SlackInterpretation.execute_sum_add_star_add_sum_of_mem`): a star on
  two leaves of `B₂` has no literal on `B₁`, so composing on `B₁` passes it unchanged
  (`execute_add_of_noLiteralOn`).
* **Star block tests** (`SlackInterpretation.starBlockTests`): at the sets `B ⊆ A`, the sum of
  the leaf tests `τ l` of the leaves of `B`, or a star `J a a'` on two distinct leaves of `B`
  beside the leaf tests of the other leaves of `B`. The leaf law holds as a star needs two
  leaves. The split law has three cases: no star; a star with an end in `B₁`, either end, by the
  symmetry of `J`; and a star inside `B₂`. The hypotheses: each leaf test meets the points of its
  leaf in `0`, and each star lies on its two leaves with the signs of tests, is symmetric, and
  meets every point of one end in the leaf test of the other end.

Core declarations used: `Sign`. Package declarations used: `OneSetExecution`,
`OneSetExecution.execute`, `NoLiteralOn`, `NoLiteralOn.add`, `LiesOn`, `LiesOn.add`, `LiesOn.mono`,
`LiesOn.noLiteralOn`, `liesOn_sum`, `flipSigns`, `execute_execute`, `execute_add_of_noLiteralOn`,
`execute_add_of_noLiteralOn'` (from `Execution.lean`); `SlackInterpretation`,
`SlackInterpretation.leafPoints`, `SlackInterpretation.leafTests`,
`SlackInterpretation.liesOn_leafPoints`, `SlackInterpretation.liesOn_leafTests` (from `Slack.lean`);
`SlackInterpretation.BlockTests`, `SlackInterpretation.execute_sum_add_sum_leafTests` (from
`SlackBlockTests.lean`).
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open OneSetExecution
open scoped Pointwise

universe u v

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

namespace SlackInterpretation

variable [DecidableEq Sym] {q : Ser → Prop} {s : Sym → Sign} (T : SlackInterpretation q s)

/-- **A star at a leaf of `B₁`**: composing on `B₁` the star `J` on `a ∈ B₁` and `a'`, beside the
leaf tests of the other leaves of `B₁ ∪ B₂`, with points `v l` of the leaves of `B₁`, leaves the
leaf tests of `B₂`, when `J` meets the point at `a` in the leaf test at `a'` and each leaf test
meets the point of its leaf in `0`. -/
theorem execute_sum_add_star_add_sum {τ : Sym → Ser} {B₁ B₂ : Finset Sym}
    (hτ : ∀ l ∈ B₁ ∪ B₂, τ l ∈ T.leafTests l) (hd : Disjoint B₁ B₂) {v : Sym → Ser}
    (hv : ∀ l ∈ B₁, v l ∈ T.leafPoints l) (h0 : ∀ l ∈ B₁, execute {l} (v l + τ l) = 0)
    {J : Ser} {a a' : Sym} (ha : a ∈ B₁) (ha' : a' ∈ B₁ ∪ B₂) (haa' : a ≠ a')
    (hJ0 : execute {a} (v a + J) = τ a') :
    execute ↑B₁ ((∑ l ∈ B₁, v l) + (J + ∑ l ∈ ((B₁ ∪ B₂).erase a).erase a', τ l)) =
      ∑ l ∈ B₂, τ l := by
  set C := B₁.erase a with hC
  have haB₂ : a ∉ B₂ := Finset.disjoint_left.1 hd ha
  have hCB : (B₁ ∪ B₂).erase a = C ∪ B₂ := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem haB₂]
  have ha'C : a' ∈ C ∪ B₂ := by
    rw [← hCB]
    exact Finset.mem_erase.2 ⟨haa'.symm, ha'⟩
  have hcoe : (↑B₁ : Set Sym) = {a} ∪ ↑C := by
    rw [hC, Finset.coe_erase, Set.union_sdiff_self, Set.union_eq_right.2
      (Set.singleton_subset_iff.2 (Finset.mem_coe.2 ha))]
  -- the rest has no literal on `a`
  have hvC : NoLiteralOn (∑ l ∈ C, v l) {a} := by
    refine (liesOn_sum C (t := s) (R := ↑C) fun l hl =>
      (T.liesOn_leafPoints l (v l) (hv l (Finset.mem_of_mem_erase hl))).mono ?_).noLiteralOn ?_
    · rw [Set.singleton_subset_iff, Finset.mem_coe]
      exact hl
    · rw [Set.disjoint_singleton_right, Finset.mem_coe]
      exact Finset.notMem_erase a B₁
  have hτC : NoLiteralOn (∑ l ∈ (C ∪ B₂).erase a', τ l) {a} := by
    refine (liesOn_sum _ (t := flipSigns s) (R := ↑((C ∪ B₂).erase a')) fun l hl =>
      (T.liesOn_leafTests l (τ l) (hτ l ?_)).mono ?_).noLiteralOn ?_
    · rw [← hCB] at hl
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)
    · rw [Set.singleton_subset_iff, Finset.mem_coe]
      exact hl
    · rw [Set.disjoint_singleton_right, Finset.mem_coe, ← hCB]
      exact fun h => Finset.notMem_erase a _ (Finset.mem_of_mem_erase h)
  rw [hcoe, ← execute_execute, ← Finset.add_sum_erase B₁ v ha, ← hC, hCB,
    show v a + (∑ l ∈ C, v l) + (J + ∑ l ∈ (C ∪ B₂).erase a', τ l) =
      (v a + J) + ((∑ l ∈ C, v l) + ∑ l ∈ (C ∪ B₂).erase a', τ l) by abel,
    execute_add_of_noLiteralOn' {a} _ (hvC.add hτC), hJ0,
    show τ a' + ((∑ l ∈ C, v l) + ∑ l ∈ (C ∪ B₂).erase a', τ l) =
      (∑ l ∈ C, v l) + (τ a' + ∑ l ∈ (C ∪ B₂).erase a', τ l) by abel,
    Finset.add_sum_erase _ τ ha'C]
  have hτ' : ∀ l ∈ C ∪ B₂, τ l ∈ T.leafTests l := fun l hl => by
    rw [← hCB] at hl
    exact hτ l (Finset.mem_of_mem_erase hl)
  exact T.execute_sum_add_sum_leafTests hτ'
    (Finset.disjoint_of_subset_left (Finset.erase_subset a B₁) hd)
    (fun l hl => hv l (Finset.mem_of_mem_erase hl))
    fun l hl => h0 l (Finset.mem_of_mem_erase hl)

/-- **A star inside `B₂`** passes: composing on `B₁` the star `J` on `a, a' ∈ B₂`, beside the leaf
tests of the other leaves of `B₁ ∪ B₂`, with points `v l` of the leaves of `B₁`, leaves `J` beside
the leaf tests of the other leaves of `B₂`. -/
theorem execute_sum_add_star_add_sum_of_mem {τ : Sym → Ser} {B₁ B₂ : Finset Sym}
    (hτ : ∀ l ∈ B₁ ∪ B₂, τ l ∈ T.leafTests l) (hd : Disjoint B₁ B₂) {v : Sym → Ser}
    (hv : ∀ l ∈ B₁, v l ∈ T.leafPoints l) (h0 : ∀ l ∈ B₁, execute {l} (v l + τ l) = 0)
    {J : Ser} {a a' : Sym} (ha : a ∈ B₂) (ha' : a' ∈ B₂)
    (hJ : LiesOn J (flipSigns s) ↑({a, a'} : Finset Sym)) :
    execute ↑B₁ ((∑ l ∈ B₁, v l) + (J + ∑ l ∈ ((B₁ ∪ B₂).erase a).erase a', τ l)) =
      J + ∑ l ∈ (B₂.erase a).erase a', τ l := by
  have haB₁ : a ∉ B₁ := Finset.disjoint_right.1 hd ha
  have ha'B₁ : a' ∉ B₁ := Finset.disjoint_right.1 hd ha'
  have hrest : ((B₁ ∪ B₂).erase a).erase a' = B₁ ∪ (B₂.erase a).erase a' := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem haB₁, Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem ha'B₁]
  have hJB₁ : NoLiteralOn J ↑B₁ := hJ.noLiteralOn (by
    rw [Finset.disjoint_coe]
    exact Finset.disjoint_of_subset_left (Finset.insert_subset_iff.2
      ⟨ha, Finset.singleton_subset_iff.2 ha'⟩) hd.symm)
  rw [hrest, show (∑ l ∈ B₁, v l) + (J + ∑ l ∈ B₁ ∪ (B₂.erase a).erase a', τ l) =
      J + ((∑ l ∈ B₁, v l) + ∑ l ∈ B₁ ∪ (B₂.erase a).erase a', τ l) by abel,
    execute_add_of_noLiteralOn _ _ hJB₁]
  congr 1
  refine T.execute_sum_add_sum_leafTests (fun l hl => hτ l ?_) ?_ hv h0
  · rcases Finset.mem_union.1 hl with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  · exact Finset.disjoint_of_subset_right
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hd

/-- **Star block tests**: the leaf tests `τ l` of Lemma BT at the sets `B ⊆ A`, and in addition,
at each such `B`, a star `J a a'` on two distinct leaves `a, a'` of `B` beside the leaf tests of
the other leaves of `B`. The family has the two laws of block tests when each leaf test meets the
points of its leaf in `0`, and each star lies on its two leaves with the signs of tests, is
symmetric, and meets every point of one end in the leaf test of the other end. -/
def starBlockTests (A : Finset Sym) (τ : Sym → Ser) (J : Sym → Sym → Ser)
    (hτ : ∀ l ∈ A, τ l ∈ T.leafTests l)
    (h0 : ∀ l ∈ A, ∀ v ∈ T.leafPoints l, execute {l} (v + τ l) = 0)
    (hJ : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → LiesOn (J a a') (flipSigns s) ↑({a, a'} : Finset Sym))
    (hJc : ∀ a a', J a a' = J a' a)
    (hJ0 : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ v ∈ T.leafPoints a, execute {a} (v + J a a') = τ a') :
    T.BlockTests where
  tests B := {x | B ⊆ A ∧ (x = ∑ l ∈ B, τ l ∨
    ∃ a ∈ B, ∃ a' ∈ B, a ≠ a' ∧ x = J a a' + ∑ l ∈ (B.erase a).erase a', τ l)}
  liesOn B x hx := by
    obtain ⟨hBA, rfl | ⟨a, ha, a', ha', haa', rfl⟩⟩ := hx
    · refine liesOn_sum B fun l hl => (T.liesOn_leafTests l (τ l) (hτ l (hBA hl))).mono ?_
      rw [Set.singleton_subset_iff, Finset.mem_coe]
      exact hl
    · refine ((hJ a (hBA ha) a' (hBA ha') haa').mono ?_).add
        (liesOn_sum _ fun l hl => (T.liesOn_leafTests l (τ l)
          (hτ l (hBA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))))).mono ?_)
      · rw [Finset.coe_subset]
        exact Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 ha'⟩
      · rw [Set.singleton_subset_iff, Finset.mem_coe]
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)
  subset_leafTests l x hx := by
    obtain ⟨hlA, rfl | ⟨a, ha, a', ha', haa', rfl⟩⟩ := hx
    · rw [Finset.sum_singleton]
      exact hτ l (hlA (Finset.mem_singleton_self l))
    · exact absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 ha').symm) haa'
  split {B₁ B₂} hd _ _ u hu x hx := by
    obtain ⟨hBA, hx⟩ := hx
    obtain ⟨v, hv, rfl⟩ := (Set.mem_finsetSum B₁ _ u).1 hu
    have hτ' : ∀ l ∈ B₁ ∪ B₂, τ l ∈ T.leafTests l := fun l hl => hτ l (hBA hl)
    have h0' : ∀ l ∈ B₁, execute {l} (v l + τ l) = 0 := fun l hl =>
      h0 l (hBA (Finset.mem_union_left B₂ hl)) (v l) (hv hl)
    refine ⟨Finset.subset_union_right.trans hBA, ?_⟩
    rcases hx with rfl | ⟨a, ha, a', ha', haa', rfl⟩
    · exact Or.inl (T.execute_sum_add_sum_leafTests hτ' hd (fun l hl => hv hl) h0')
    · by_cases ha₁ : a ∈ B₁
      · exact Or.inl (T.execute_sum_add_star_add_sum hτ' hd (fun l hl => hv hl) h0' ha₁ ha' haa'
          (hJ0 a (hBA ha) a' (hBA ha') haa' (v a) (hv ha₁)))
      · by_cases ha'₁ : a' ∈ B₁
        · rw [hJc a a', Finset.erase_right_comm]
          exact Or.inl (T.execute_sum_add_star_add_sum hτ' hd (fun l hl => hv hl) h0' ha'₁ ha
            haa'.symm (hJ0 a' (hBA ha') a (hBA ha) haa'.symm (v a') (hv ha'₁)))
        · have ha₂ : a ∈ B₂ := (Finset.mem_union.1 ha).resolve_left ha₁
          have ha'₂ : a' ∈ B₂ := (Finset.mem_union.1 ha').resolve_left ha'₁
          exact Or.inr ⟨a, ha₂, a', ha'₂, haa', T.execute_sum_add_star_add_sum_of_mem hτ' hd
            (fun l hl => hv hl) h0' ha₂ ha'₂ (hJ a (hBA ha) a' (hBA ha') haa')⟩

end SlackInterpretation

end Contraction.UniformPoints
