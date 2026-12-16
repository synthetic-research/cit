import TranscendentalSyntaxMathlib.Lists.Families.Measurement
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Staging

/-!
# The staged family and weighted staging

The contraction paper at a38b294d, Section 7: Definition 7.1 (the staged family), the sentence
after it (the staged family presents `Ex_A(P)`) and Theorem 7.2 (weighted staging).

* **Definition 7.1.** The staged family `⟨P⟩_A` (`Family.staged`) is indexed by the isomorphism
  classes of connected, solvable, closed interactions of `P` on `A` (`Family.StagedIndex`, a
  subtype of the quotient by isomorphism). The index `κ` has as clause a representative list of
  the residual `res(κ)`, degree `deg κ` and weight `w(κ)/|Aut κ|`, all read on the
  representative `κ.out`, as in the weighted execution (Definition 6.3). Its degrees are at least
  `1` since a connected interaction has an instance (`Interaction.one_le_degree`), and it has
  finitely many indices of each degree by `Labelled.finite_classes`. The sum `P + Q` of two
  families is `Family.sum`.
* **The sentence after Definition 7.1.** `⟨P⟩_A` presents `Ex_A(P)` (`Family.programme_staged`),
  and so `Ex_A(P) = H_A(S_P)` by Theorem 6.4.
* **Theorem 7.2.** If no literal of `Q` has its symbol in `A` (`Family.Free`, which makes the
  programme of `Q` `A`-free: `Family.isFreeSeries_programme`), then
  `Ex_B(⟨P⟩_A + Q) = Ex_{A ∪ B}(P + Q)` (`Family.weightedExecution_staged_sum`), and in
  particular `Ex_B(⟨P⟩_A) = Ex_{A ∪ B}(P)` (`Family.weightedExecution_staged`). The proof is the
  paper's: Theorem 6.4 three times and Corollary 5.4.

The index type of `⟨P⟩_A` has a classical decidable equality. The weighted execution takes one
as an argument, and the two theorems hold for every choice of it, so that a different instance
does not block rewriting.
-/

namespace Contraction

open TranscendentalSyntax Configuration PowerSeries

universe u v w

variable {k : Type*} {Symbol : Type u} {I : Type v} {J : Type w}

/-- A connected interaction has degree at least `1`: it has an instance, of degree at least
`1`. -/
theorem Interaction.one_le_degree {P : Family k Symbol I} {A : Set Symbol} {Γ : Interaction P A}
    (h : Γ.Connected) : 1 ≤ Γ.degree := by
  obtain ⟨v, hv⟩ := h.1
  calc 1 ≤ P.degree v.1 := P.one_le_degree v.1
    _ ≤ Γ.degree :=
      Finset.single_le_sum (f := fun v : I × ℕ => P.degree v.1) (fun _ _ => Nat.zero_le _) hv

namespace Family

/-! ## Families with no literal on a set of symbols -/

/-- A family has *no literal on `A`* (is *`A`-free*) when no item of its clauses is a literal
whose symbol is in `A`. -/
def Free (A : Set Symbol) (Q : Family k Symbol J) : Prop := ∀ j, ListFree A (Q.clause j)

/-- A family with no literal on `A` presents an `A`-free programme. -/
theorem isFreeSeries_programme [Field k] {A : Set Symbol} {Q : Family k Symbol J}
    (hQ : Q.Free A) : IsFreeSeries k A Q.programme := fun d => by
  rw [programme, coeff_mk]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (single_mem_freeSubmodule (free_mk.2 (hQ j)))

/-! ## The staged family -/

section Staged

variable [DecidableEq I] (P : Family k Symbol I) (A : Set Symbol)

/-- The indices of the staged family `⟨P⟩_A`: the isomorphism classes of connected, solvable,
closed interactions of `P` on `A`. -/
abbrev StagedIndex : Type v :=
  {q : Quotient (Interaction.isoSetoid P A) // q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed}

noncomputable instance : DecidableEq (P.StagedIndex A) := Classical.decEq _

/-- **Definition 7.1 (staged family).** The staged family `⟨P⟩_A` has one index for each class
`κ` of connected, solvable, closed interactions of `P` on `A`, with configuration `res(κ)`,
degree `deg κ` and weight `w(κ)/|Aut κ|`, read on the representative `κ.out`. -/
noncomputable def staged [Field k] : Family k Symbol (P.StagedIndex A) where
  clause κ := Quotient.out (s := variantSetoid) κ.1.out.residual
  degree κ := κ.1.out.degree
  weight κ := κ.1.out.weight / (κ.1.out.autCard : k)
  one_le_degree κ := Interaction.one_le_degree κ.2.1
  finite_degree d :=
    ((Labelled.finite_classes (P := P) (A := A) d).preimage Subtype.val_injective.injOn).subset
      fun κ hκ => ⟨κ.2.1, κ.2.2.1, κ.2.2.2, hκ⟩

variable {P A}

/-- The configuration of the index `κ` of `⟨P⟩_A` is the residual of `κ`. -/
@[simp] theorem mk_clause_staged [Field k] (κ : P.StagedIndex A) :
    Configuration.mk ((P.staged A).clause κ) = κ.1.out.residual :=
  Quotient.out_eq _

variable (P A)

/-- **The sentence after Definition 7.1.** The staged family presents `Ex_A(P)`:
`S_{⟨P⟩_A} = Ex_A(P)`. -/
theorem programme_staged [Field k] [CharZero k] :
    (P.staged A).programme = P.weightedExecution A := by
  refine PowerSeries.ext fun d => ?_
  rw [programme, coeff_mk, weightedExecution, coeff_mk, eq_comm,
    finsum_eq_sum_of_support_subset _
      (s := ((P.staged A).finite_degree d).toFinset.map (Function.Embedding.subtype _)) ?_]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [Set.Finite.mem_toFinset] at hκ
    rw [Function.Embedding.subtype_apply, ite_eq_left ⟨κ.2.1, κ.2.2.1, κ.2.2.2, hκ⟩,
      mk_clause_staged]
    rfl
  · intro q hq
    rw [Function.mem_support] at hq
    by_contra h
    refine hq (ite_eq_right fun hc => h ?_)
    rw [Finset.coe_map, Set.mem_image]
    exact ⟨⟨q, hc.1, hc.2.1, hc.2.2.1⟩, by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact hc.2.2.2, rfl⟩

end Staged

/-! ## Weighted staging -/

section WeightedStaging

variable [Field k] [CharZero k] [DecidableEq I] (P : Family k Symbol I) (A : Set Symbol)

/-- **Theorem 7.2 (weighted staging), in particular.** `Ex_B(⟨P⟩_A) = Ex_{A ∪ B}(P)`, for every
decidable equality on the classes. -/
theorem weightedExecution_staged [DecidableEq (P.StagedIndex A)] (B : Set Symbol) :
    (P.staged A).weightedExecution B = P.weightedExecution (A ∪ B) := by
  rw [← hide_programme, programme_staged, ← hide_programme,
    hide_hide A B P.constantCoeff_programme, hide_programme]

/-- **Theorem 7.2 (weighted staging).** If no literal of `Q` has its symbol in `A`, then
`Ex_B(⟨P⟩_A + Q) = Ex_{A ∪ B}(P + Q)`, for every decidable equality on the indices. -/
theorem weightedExecution_staged_sum [DecidableEq (P.StagedIndex A ⊕ J)] [DecidableEq (I ⊕ J)]
    {Q : Family k Symbol J} (hQ : Q.Free A) (B : Set Symbol) :
    ((P.staged A).sum Q).weightedExecution B = (P.sum Q).weightedExecution (A ∪ B) := by
  rw [← hide_programme, programme_sum, programme_staged, ← hide_programme,
    hide_hide_add A B P.constantCoeff_programme Q.constantCoeff_programme
      (isFreeSeries_programme hQ),
    ← programme_sum, hide_programme]

end WeightedStaging

end Family

end Contraction
