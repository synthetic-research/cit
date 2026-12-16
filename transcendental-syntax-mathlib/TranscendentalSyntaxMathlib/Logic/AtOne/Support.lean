import TranscendentalSyntaxMathlib.Logic.AtOne.Series

/-!
# The support of an execution at 1

Paper III at 964c2c6a, Theorem 2.8 (LOG-008), the paragraph *Composition* of its proof: the
execution `(f + g)_S` has no literal on `S`, and its other literals are literals of `f` or of
`g`, with their symbols and signs, under a substitution. Here for any series and any set `R`.

* **Items of a resolvent** (`exists_unlinked_of_mem_resolvent`): each comes from an unlinked
  occurrence, with the sign and symbol of its item (the core's `Interaction.resolventWith`
  renames and substitutes, which keeps heads: the package's `Item.head_subst`).
* **No literal on `R`** (`listFree_resolvent`, `Programme.execution_noLiteralOn`,
  `Series.execution_noLiteralOn`): under closure, every occurrence of a literal on `R` of an
  accepted interaction is linked, so its resolvent has no literal on `R`; hence `σ_R` has no
  literal on `R`.
* **Literals of `σ`** (`Programme.heads_execution`, `Series.heads_execution`): a configuration
  of nonzero weight in `σ_R` has as heads only heads of clauses of `σ`. A class of nonzero weight
  has only instances of nonzero weight (`Programme.weight_ne_zero_of_mem`). So `σ_R` lies on every
  set of signed symbols that `σ` lies on (`Series.LiesOn.execution`), and has no literal on the
  sets on which `σ` has none (`Series.NoLiteralOn.execution`).

Core declarations used: `Interaction.resolventWith`, `Interaction.mem_unlinked`,
`Interaction.item_eq_some`, `Interaction.literal_eq_some`, `Execution.rep_accepted`. Package
declarations used: `Item.head`, `Item.head_subst`, `Item.head_rename`, `isLiteralOn_iff_head`,
`Configuration.Free`, `interactionWeight`, `groupoidWeight`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u v

/-! ## Items of a resolvent -/

section Resolvents

variable {Symbol : Type v} [DecidableEq Symbol] {ι : Type u} {P : ι → Clause Symbol}
  {δ : Interaction ι}

/-- Each item of a resolvent comes from an unlinked occurrence, with the head of its item. -/
theorem exists_unlinked_of_mem_resolvent {y : Item Symbol} (hy : y ∈ δ.resolvent P) :
    ∃ o ∈ δ.unlinked P, ∃ x, δ.item P o = some x ∧ Item.head y = Item.head x := by
  unfold Interaction.resolvent Interaction.resolventWith at hy
  obtain ⟨o, ho, hx⟩ := List.mem_filterMap.1 hy
  cases hxo : δ.item P o with
  | none => simp [hxo] at hx
  | some x =>
    rw [hxo, Option.map_some] at hx
    refine ⟨o, ho, x, hxo, ?_⟩
    rw [← Option.some_inj.1 hx, Item.head_subst, Item.head_rename]

/-- **An accepted interaction leaves no literal on `R`.** Under closure, every occurrence of a
literal on `R` is linked, so the resolvent has no literal on `R`. -/
theorem listFree_resolvent {R : Set Symbol} (h : δ.Accepted P (· ∈ R) .closed) :
    ListFree R (δ.resolvent P) := by
  intro y hy hyR
  obtain ⟨o, ho, x, hx, hxy⟩ := exists_unlinked_of_mem_resolvent hy
  obtain ⟨s, f, hp, hf⟩ := isLiteralOn_iff_head.1 hyR
  rw [hxy] at hp
  cases x with
  | term t => simp [Item.head] at hp
  | literal a =>
    simp only [Item.head, Option.some.injEq, Prod.mk.injEq] at hp
    have hlit : δ.literal P o = some a := Interaction.literal_eq_some.2 hx
    have hR : a.symbol ∈ R := hp.2 ▸ hf
    exact (Interaction.mem_unlinked.1 ho).2 (h.complete o a hlit hR)

end Resolvents

/-! ## No literal on `R` -/

namespace Programme

variable {Symbol : Type v} [DecidableEq Symbol] {I : Type u} (P : Programme Symbol I)

/-- The residual of a class on `R` has no literal on `R`. -/
theorem residual_free (R : Set Symbol) (κ : Execution P.clause (· ∈ R) .closed) :
    (P.residual R κ).Free R := by
  rw [residual, Configuration.free_mk]
  exact listFree_resolvent (Execution.rep_accepted _ _ _ κ)

/-- **The execution on `R` has no literal on `R`.** -/
theorem execution_noLiteralOn (R : Set Symbol) : (P.execution R).NoLiteralOn R := by
  intro D hD
  by_contra hfree
  refine hD (ENNReal.tsum_eq_zero.2 fun κ => absurd ?_ hfree)
  rw [← κ.2]
  exact P.residual_free R κ.1

end Programme

/-! ## Literals of the execution -/

namespace Programme

variable {Symbol : Type v} [DecidableEq Symbol] {I : Type u} {P : Programme Symbol I}

omit [DecidableEq Symbol] in
/-- A class of nonzero weight has only instances of nonzero weight. -/
theorem weight_ne_zero_of_mem {R : Set Symbol} {κ : Execution P.clause (· ∈ R) .closed}
    (hκ : P.classWeight R κ ≠ 0) {i : I}
    (hi : i ∈ (Execution.rep P.clause (· ∈ R) .closed κ).instances) : P.weight i ≠ 0 := by
  intro h0
  apply hκ
  rw [classWeight, groupoidWeight, interactionWeight,
    List.prod_eq_zero (List.mem_map.2 ⟨i, hi, h0⟩), ENNReal.zero_div]

/-- **The literals of `σ_R` are literals of `σ`, with their signs and symbols.** Each head of a
configuration of nonzero weight in the execution is the head of an item of a list of nonzero
weight. -/
theorem heads_execution {R : Set Symbol} {D : Configuration Symbol}
    (hD : P.execution R D ≠ 0) {p : Sign × Symbol} (hp : p ∈ D.heads) :
    ∃ i, P.weight i ≠ 0 ∧ p ∈ listHeads (P.clause i) := by
  by_contra hno
  refine hD (ENNReal.tsum_eq_zero.2 fun κ => ?_)
  by_contra hκ
  have hp' : p ∈ listHeads (Execution.resolvent P.clause (· ∈ R) .closed κ.1) := by
    have := κ.2
    rw [residual] at this
    rw [← this, Configuration.heads_mk] at hp
    exact hp
  obtain ⟨y, hy, hyp⟩ := hp'
  obtain ⟨o, -, x, hx, hxy⟩ := exists_unlinked_of_mem_resolvent hy
  obtain ⟨i, hi, hk⟩ := Interaction.item_eq_some.1 hx
  exact hno ⟨i, weight_ne_zero_of_mem hκ (List.mem_of_getElem? hi),
    ⟨x, List.mem_of_getElem? hk, hxy ▸ hyp⟩⟩

end Programme

namespace Series

variable {Symbol : Type u} [DecidableEq Symbol]

/-- **`σ_R` has no literal on `R`** (Paper III at 964c2c6a, Theorem 2.8 (LOG-008), proof,
paragraph *Composition*). -/
theorem execution_noLiteralOn (σ : Series Symbol) (R : Set Symbol) :
    (σ.execution R).NoLiteralOn R :=
  σ.programme.execution_noLiteralOn R

/-- **The literals of `σ_R` are literals of `σ`, with their signs and symbols** (Paper III at
964c2c6a, Theorem 2.8 (LOG-008), proof, paragraph *Composition*). -/
theorem heads_execution {σ : Series Symbol} {R : Set Symbol} {D : Configuration Symbol}
    (hD : σ.execution R D ≠ 0) {p : Sign × Symbol} (hp : p ∈ D.heads) :
    ∃ E, σ E ≠ 0 ∧ p ∈ E.heads := by
  obtain ⟨E, hE, hpE⟩ := Programme.heads_execution hD hp
  refine ⟨E, hE, ?_⟩
  rw [← Configuration.mk_out E, Configuration.heads_mk]
  exact hpE

/-- Execution keeps lying on a set of signed symbols. -/
theorem LiesOn.execution {σ : Series Symbol} {H : Set (Sign × Symbol)} (h : σ.LiesOn H)
    (R : Set Symbol) : (σ.execution R).LiesOn H := by
  intro D hD p hp
  obtain ⟨E, hE, hpE⟩ := heads_execution hD hp
  exact h E hE hpE

/-- Execution keeps having no literal on a set of symbols. -/
theorem NoLiteralOn.execution {σ : Series Symbol} {S : Set Symbol} (h : σ.NoLiteralOn S)
    (R : Set Symbol) : (σ.execution R).NoLiteralOn S := by
  intro D hD
  rw [Configuration.free_iff_heads]
  intro p hp
  obtain ⟨E, hE, hpE⟩ := heads_execution hD hp
  exact (Configuration.free_iff_heads.1 (h E hE)) p hpE

end Series

end Contraction.AtOne
