import TranscendentalSyntax.Composition.Hiding.Fibres

/-!
# The decomposition lemma

The first paper at 0a8a6b16, the step *Fullness* of the proof of Theorem 6.33 (symmetric hiding
adequacy): the `A`-components of an expansion are its copies and its single instances of clauses
of `W`, since an accepted interaction over `X ∖ A + W` has no link on `A` (the proof of its
Theorem 6.11, step *Expansion*).

The core proves the two halves for staged programmes, in `Composition/Injectivity.lean` ("the
units of an expansion are its copies"): two instances in one unit of an expansion lie in one copy
(`Staging.copyOf_eq_of_same`), and the instances of the copy of a piece are in one unit
(`Staging.same_of_copy`). A unit (`Staging.Same`, `Staging.unitOf`, in `Composition/Blocks.lean`)
is a component of the links that join two instances of clauses of the first stage on a symbol of
`A` (`Staging.Inner`); the copy of an instance of the expansion is the instance of the staged
interaction whose block contains it (`Staging.copyOf`).

* **The decomposition lemma** (`same_expand_iff`). Let `ε` be an interaction over the staged
  programme, admissible on some `C`, over pieces that are exposed (`Staging.ExposedPieces`). Two
  instances of the expansion of `ε` lie in one unit exactly when they lie in one copy. An instance
  of the rest is a unit on its own (`same_expand_inl_iff`), and the unit of an instance of the
  expansion is its copy (`unitOf_expand`).
* **For hiding** (`same_expand_hide_iff`). Let `ε` be admissible over `W ⊎ Hide_A(X)` on `B`
  (`W.union (X.hide A)`, the paper's `X ∖ A + W`). Read as an interaction over the staged
  programme whose pieces are the representatives of the classes of `X` on `A`
  (`EnrichedObject.values_union_hide`), it satisfies the decomposition lemma, since the
  representatives are exposed (`EnrichedObject.exposedPieces_rep`).
* **The units are the `A`-components** (`inner_iff_of_avoids`, `inner_expand_iff`). The paper's
  `A`-components keep the links whose labels have their symbol in `A`; a label and its value have
  the same symbol (the paper's (W1)), and links are read here on values. When `W` is free of `A`
  (`EnrichedObject.Avoids`), a link of an interaction over `W ⊎ X` admissible on `B` has its
  symbol in `A` exactly when it is inner, by the core's `Staging.inner_of_link`. For `A ⊆ B` the
  expansion of `ε` is admissible on `B` (`Staging.admissible_expand`), so its units are its
  `A`-components, and the decomposition lemma for hiding is the paper's statement.

Core declarations used: `Staging.copyOf_eq_of_same`, `Staging.same_of_copy`,
`Staging.copyOf_offset_add`, `Staging.exists_block`, `Staging.same_inl_iff`,
`Staging.getElem?_expand_inl`, `Staging.inner_of_link`, `Staging.literal_direct_eq_some`,
`Staging.admissible_expand`, `EnrichedObject.values_union_hide`,
`EnrichedObject.values_union_eq_direct`, `EnrichedObject.exposedPieces_rep`,
`EnrichedObject.Avoids.not_mem_values`.
-/

namespace Contraction

open TranscendentalSyntax Staging

universe u u' w v

section Staged

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v} [DecidableEq Symbol]
  {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {rep : K → TranscendentalSyntax.Interaction ι}
  {A C : Symbol → Prop} {ε : TranscendentalSyntax.Interaction (ι' ⊕ K)}

/-- **The decomposition lemma** (the first paper at 0a8a6b16, the step *Fullness* of the proof of
Theorem 6.33), for staged programmes: over exposed pieces, two instances of the expansion of an
admissible interaction lie in one unit exactly when they lie in one copy. -/
theorem same_expand_iff (hε : ε.Admissible (staged Ψ' Ψ rep) C) (hp : ExposedPieces Ψ rep A)
    {N M : Nat} (hN : N < (expand Ψ rep ε).instances.length)
    (hM : M < (expand Ψ rep ε).instances.length) :
    Same Ψ' Ψ A (expand Ψ rep ε) N M ↔ copyOf rep ε N = copyOf rep ε M := by
  refine ⟨copyOf_eq_of_same hε hp, fun h => ?_⟩
  obtain ⟨n, s, hs, m, hm, rfl⟩ := exists_block (Ψ := Ψ) hN
  obtain ⟨n', s', hs', m', hm', rfl⟩ := exists_block (Ψ := Ψ) hM
  rw [copyOf_offset_add hs hm, copyOf_offset_add hs' hm'] at h
  subst h
  rw [hs] at hs'
  cases hs'
  cases s with
  | inl j =>
      have h0 : m = 0 := by simpa using hm
      have h0' : m' = 0 := by simpa using hm'
      subst h0 h0'
      exact Same.refl _
  | inr k =>
      exact (same_of_copy hp.admissible hs (by simpa using hm)).symm.trans
        (same_of_copy hp.admissible hs (by simpa using hm'))

omit [DecidableEq Symbol] in
/-- An instance of the rest is a unit on its own in the expansion. -/
theorem same_expand_inl_iff {n : Nat} {j : ι'} (hs : ε.instances[n]? = some (.inl j)) {M : Nat} :
    Same Ψ' Ψ A (expand Ψ rep ε) (offset rep ε n) M ↔ M = offset rep ε n :=
  same_inl_iff (getElem?_expand_inl hs)

/-- The unit of an instance of the expansion is its copy: the instances that lie in one copy with
it, in increasing order. -/
theorem unitOf_expand (hε : ε.Admissible (staged Ψ' Ψ rep) C) (hp : ExposedPieces Ψ rep A)
    {N : Nat} (hN : N < (expand Ψ rep ε).instances.length) :
    unitOf Ψ' Ψ A (expand Ψ rep ε) N =
      (List.range (expand Ψ rep ε).instances.length).filter
        fun M => decide (copyOf rep ε N = copyOf rep ε M) := by
  unfold unitOf
  refine List.filter_congr fun M hM => ?_
  rw [Bool.eq_iff_iff, sameTest_eq_true, decide_eq_true_iff]
  exact same_expand_iff hε hp hN (List.mem_range.1 hM)

end Staged

section Hiding

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : EnrichedObject ι Symbol}
  {A B : Symbol → Prop} {W : EnrichedObject κ Symbol}

/-- **The decomposition lemma for hiding** (the first paper at 0a8a6b16, the step *Fullness* of
the proof of Theorem 6.33). For an interaction `ε` over `X ∖ A + W` admissible on `B`, two
instances of its expansion lie in one unit exactly when they lie in one copy; the instances of
clauses of `W` are units on their own (`same_expand_inl_iff`). With `A ⊆ B` and `W` free of `A`,
the units are the paper's `A`-components (`inner_expand_iff`). -/
theorem same_expand_hide_iff
    {ε : TranscendentalSyntax.Interaction (κ ⊕ EnrichedExecution X A)}
    (hε : ε.Admissible (W.union (X.hide A)).values B) {N M : Nat}
    (hN : N < (expand X.values (EnrichedExecution.rep X A) ε).instances.length)
    (hM : M < (expand X.values (EnrichedExecution.rep X A) ε).instances.length) :
    Same W.values X.values A (expand X.values (EnrichedExecution.rep X A) ε) N M ↔
      copyOf (EnrichedExecution.rep X A) ε N = copyOf (EnrichedExecution.rep X A) ε M := by
  rw [EnrichedObject.values_union_hide] at hε
  exact same_expand_iff hε EnrichedObject.exposedPieces_rep hN hM

omit [DecidableEq Symbol] in
/-- When `W` is free of `A`, a link of an interaction over `W ⊎ X` admissible on `B` is inner
exactly when its symbol is in `A`: the units are the `A`-components (the paper's step 0 of the
proof of Theorem 6.11: a link on `A` joins two instances of clauses of `X`). -/
theorem inner_iff_of_avoids (hW : W.Avoids A) {δ : TranscendentalSyntax.Interaction (κ ⊕ ι)}
    (hδ : δ.Admissible (W.union X).values B) {l : Link} (hl : l ∈ δ.links) :
    Inner W.values X.values A δ l ↔
      ∃ a, δ.literal (W.union X).values l.1 = some a ∧ A a.symbol := by
  rw [EnrichedObject.values_union_eq_direct] at hδ ⊢
  refine ⟨fun h => h.2.2, fun ⟨a, ha, hA⟩ => ?_⟩
  have hnotW : ∀ (o' : Occurrence) (b : Literal Symbol) (j : κ),
      δ.instances[o'.inst]? = some (.inl j) → (W.values j)[o'.pos]? = some (.literal b) →
        b.symbol = a.symbol → False := fun _ _ _ _ hp hbs =>
    hW.not_mem_values (List.mem_of_getElem? hp) (hbs ▸ hA)
  have hinr : IsInr δ l.1.inst := by
    rcases literal_direct_eq_some.1 ha with ⟨j, hj, hp⟩ | ⟨i, hi, -⟩
    · exact (hnotW _ _ j hj hp rfl).elim
    · exact ⟨i, hi⟩
  exact inner_of_link hδ hl (Or.inl rfl) hinr ha hA
    fun o' b j _ hj hp hbs => hnotW o' b j hj hp hbs

/-- **The units of an expansion are its `A`-components.** For `A ⊆ B` and `W` free of `A`, a link
of the expansion of an interaction over `X ∖ A + W` admissible on `B` is inner exactly when its
symbol is in `A`. -/
theorem inner_expand_iff (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    {ε : TranscendentalSyntax.Interaction (κ ⊕ EnrichedExecution X A)}
    (hε : ε.Admissible (W.union (X.hide A)).values B) {l : Link}
    (hl : l ∈ (expand X.values (EnrichedExecution.rep X A) ε).links) :
    Inner W.values X.values A (expand X.values (EnrichedExecution.rep X A) ε) l ↔
      ∃ a, (expand X.values (EnrichedExecution.rep X A) ε).literal (W.union X).values l.1 =
        some a ∧ A a.symbol := by
  rw [EnrichedObject.values_union_hide] at hε
  refine inner_iff_of_avoids (B := B) hW ?_ hl
  rw [EnrichedObject.values_union_eq_direct]
  exact admissible_expand hAB hε fun c => (EnrichedExecution.rep_accepted X A c).admissible

end Hiding

end Contraction
