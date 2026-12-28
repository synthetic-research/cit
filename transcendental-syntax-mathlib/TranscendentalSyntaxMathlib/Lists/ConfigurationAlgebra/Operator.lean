import Mathlib.Data.Fintype.Powerset
import TranscendentalSyntaxMathlib.Algebra.Exponential
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Matching

/-!
# The contraction operator

The contraction paper at a38b294d, Section 4: Definition 4.1 (the contraction operator), the
properties listed after it, Proposition 4.6 (laws of contraction) and Proposition 4.7 (the matching
identity).

* **Definition 4.1** (`contraction`): `D_A C = ∑ C/P` over the solvable pairs `P` on `A` of `C`, in
  a representing family; it is linear on the configuration algebra. In any representing family it
  is `pairSum` (`contraction_ofFamily`), since the sum does not depend on the family
  (`pairSum_congr`).
* After Definition 4.1: `D_A C = 0` for `A`-free `C` (`contraction_eq_zero_of_mem_free`),
  `D_{A ∪ B} = D_A + D_B` for disjoint `A` and `B` (`contraction_union`), and `D_A` is locally
  nilpotent (`locallyNilpotent_contraction`).
* **Proposition 4.6**: (1) `D_A D_B = D_B D_A` (`contraction_comm`); (2) `π_A D_B = D_B π_A` for
  disjoint `A` and `B` (`closure_comp_contraction`); (3) `D_A (F G) = D_A(F) G` for `A`-free `G`
  (`contraction_mul_of_mem_free`).
* **Proposition 4.7** (`contraction_pow_ofFamily`, `locExp_contraction_ofFamily`):
  `D_Aᵏ C / k! = ∑ C/M` over the solvable matchings on `A` with `k` pairs, and
  `e^{D_A} C = ∑ C/M` over all solvable matchings on `A`.
* On `A`-free elements `D_B` acts as `D_{B \ A}` and keeps them `A`-free
  (`contraction_apply_eq_of_mem_free`, `contraction_mem_free`), as the proof of Theorem 5.3(3)
  uses.

The fusion bracket (Definition 4.3) and Propositions 4.4 and 4.5 are not formalised in this module:
the expectation and its tower law (Theorem 5.3) do not use them. In Paper II (Algebra) at main
c21fa109 the bracket is Definition 3.9 (ALG-017), formalised for any linear operator as
`fusionBracket` (`TranscendentalSyntaxMathlib/ContractionSystems/OrderTwoOperators.lean`).
Proposition 3.10 there (ALG-018), *Fusion is binary resolution*, and Proposition 3.11 (ALG-019),
*Contraction is of order two*, are formalised for linear contraction systems with (C2) and (C3) as
`fusionBracket_classContraction_single` and `orderAtMostTwo_classContraction`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`), and Proposition 3.11
for this operator as `orderAtMostTwo_contraction_of_listSystem`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/OrderTwo.lean`).
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification Configuration MonoidAlgebra

universe u

variable {Symbol : Type u}

/-! ## Sums over pairs and matchings of a family -/

section Families

variable {ι : Type*}

section Finite

variable [Fintype ι]

open Classical in
/-- The solvable pairs on `A` of a family. -/
noncomputable def solvablePairs (A : Set Symbol) (e : ι → Item Symbol) : Finset (ι × ι) :=
  Finset.univ.filter fun P => IsPair A e P ∧ Solvable e {P}

theorem mem_solvablePairs {A : Set Symbol} {e : ι → Item Symbol} {P : ι × ι} :
    P ∈ solvablePairs A e ↔ IsPair A e P ∧ Solvable e {P} := by
  simp [solvablePairs]

open Classical in
/-- The solvable matchings on `A` of a family. -/
noncomputable def solvableMatchings (A : Set Symbol) (e : ι → Item Symbol) :
    Finset (Finset (ι × ι)) :=
  Finset.univ.filter fun M => IsMatching A e M ∧ Solvable e M

theorem mem_solvableMatchings {A : Set Symbol} {e : ι → Item Symbol} {M : Finset (ι × ι)} :
    M ∈ solvableMatchings A e ↔ IsMatching A e M ∧ Solvable e M := by
  simp [solvableMatchings]

/-- A matching has at most as many pairs as there are positions. -/
theorem IsMatching.card_le {A : Set Symbol} {e : ι → Item Symbol} {M : Finset (ι × ι)}
    (h : IsMatching A e M) : M.card ≤ Fintype.card ι := by
  classical
  rw [← Finset.card_image_of_injOn (f := Prod.fst) fun P hP Q hQ hPQ => h.fst_inj P hP Q hQ hPQ]
  exact Finset.card_le_univ _

theorem solvablePairs_eq_empty {A : Set Symbol} {e : ι → Item Symbol}
    (h : ∀ i, ¬ IsLiteralOn A (e i)) : solvablePairs A e = ∅ :=
  Finset.eq_empty_of_forall_notMem fun P hP =>
    h P.1 (mem_solvablePairs.1 hP).1.isLiteralOn_fst

theorem solvablePairs_diff_of_free {A B : Set Symbol} {e : ι → Item Symbol}
    (h : ∀ i, ¬ IsLiteralOn A (e i)) : solvablePairs B e = solvablePairs (B \ A) e := by
  ext P
  simp only [mem_solvablePairs]
  constructor
  · rintro ⟨⟨f, hf, h₁, h₂⟩, hs⟩
    exact ⟨⟨f, ⟨hf, fun hfA => h P.1 (isLiteralOn_iff_head.2 ⟨_, f, h₁, hfA⟩)⟩, h₁, h₂⟩, hs⟩
  · rintro ⟨hP, hs⟩
    exact ⟨hP.mono Set.sdiff_subset, hs⟩

end Finite

variable [DecidableEq ι]

theorem union_singleton_eq_insert (M : Finset (ι × ι)) (P : ι × ι) : M ∪ {P} = insert P M := by
  rw [Finset.insert_eq, Finset.union_comm]

theorem not_mem_of_fst_not_mem_support {M : Finset (ι × ι)} {P : ι × ι}
    (h : P.1 ∉ support M) : P ∉ M :=
  fun hP => h (fst_mem_support hP)

/-- Adding a pair outside the pairs of a matching gives a matching. -/
theorem IsMatching.insert {A : Set Symbol} {e : ι → Item Symbol} {M : Finset (ι × ι)} {P : ι × ι}
    (hM : IsMatching A e M) (hP : IsPair A e P) (h₁ : P.1 ∉ support M) (h₂ : P.2 ∉ support M) :
    IsMatching A e (insert P M) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' h => ?_, fun Q hQ Q' hQ' h => ?_⟩
  · rcases Finset.mem_insert.1 hQ with hQP | hQM
    · exact hQP ▸ hP
    · exact hM.isPair Q hQM
  · rcases Finset.mem_insert.1 hQ with hQP | hQM <;>
      rcases Finset.mem_insert.1 hQ' with hQ'P | hQ'M
    · rw [hQP, hQ'P]
    · subst hQP
      exact (h₁ (by rw [h]; exact fst_mem_support hQ'M)).elim
    · subst hQ'P
      exact (h₁ (by rw [← h]; exact fst_mem_support hQM)).elim
    · exact hM.fst_inj Q hQM Q' hQ'M h
  · rcases Finset.mem_insert.1 hQ with hQP | hQM <;>
      rcases Finset.mem_insert.1 hQ' with hQ'P | hQ'M
    · rw [hQP, hQ'P]
    · subst hQP
      exact (h₂ (by rw [h]; exact snd_mem_support hQ'M)).elim
    · subst hQ'P
      exact (h₂ (by rw [← h]; exact snd_mem_support hQM)).elim
    · exact hM.snd_inj Q hQM Q' hQ'M h

/-- Removing a pair of a matching leaves its ends outside the pairs of the rest. -/
theorem IsMatching.not_mem_support_erase {A : Set Symbol} {e : ι → Item Symbol}
    {M : Finset (ι × ι)} {P : ι × ι} (hM : IsMatching A e M) (hP : P ∈ M) :
    P.1 ∉ support (M.erase P) ∧ P.2 ∉ support (M.erase P) := by
  constructor
  · intro h
    obtain ⟨Q, hQ, h⟩ := mem_support.1 h
    obtain ⟨hQP, hQ⟩ := Finset.mem_erase.1 hQ
    rcases h with h | h
    · exact hQP (hM.fst_inj Q hQ P hP h)
    · exact (hM.isPair P hP).fst_ne_snd (hM.isPair Q hQ) h.symm
  · intro h
    obtain ⟨Q, hQ, h⟩ := mem_support.1 h
    obtain ⟨hQP, hQ⟩ := Finset.mem_erase.1 hQ
    rcases h with h | h
    · exact (hM.isPair Q hQ).fst_ne_snd (hM.isPair P hP) h
    · exact hQP (hM.snd_inj Q hQ P hP h)

variable [Fintype ι]

open Classical in
/-- The pairs on `A` that extend a set of pairs `M` to a solvable one: pairs outside the pairs of
`M` whose addition to `M` is solvable. -/
noncomputable def extensions (A : Set Symbol) (e : ι → Item Symbol) (M : Finset (ι × ι)) :
    Finset (ι × ι) :=
  Finset.univ.filter fun P =>
    IsPair A e P ∧ P.1 ∉ support M ∧ P.2 ∉ support M ∧ Solvable e (insert P M)

theorem mem_extensions {A : Set Symbol} {e : ι → Item Symbol} {M : Finset (ι × ι)} {P : ι × ι} :
    P ∈ extensions A e M ↔
      IsPair A e P ∧ P.1 ∉ support M ∧ P.2 ∉ support M ∧ Solvable e (insert P M) := by
  simp [extensions]

/-- **Counting orders of contraction.** Each solvable matching with `n + 1` pairs arises in
`n + 1` ways from a solvable matching with `n` pairs and an extension. -/
theorem sum_sum_extensions {V : Type*} [AddCommMonoid V] {A : Set Symbol} {e : ι → Item Symbol}
    (f : Finset (ι × ι) → V) (n : ℕ) :
    ∑ M ∈ solvableMatchings A e with M.card = n, ∑ P ∈ extensions A e M, f (insert P M) =
      (n + 1) • ∑ M ∈ solvableMatchings A e with M.card = n + 1, f M := by
  rw [Finset.smul_sum]
  have hR : ∀ M ∈ (solvableMatchings A e).filter (·.card = n + 1),
      (n + 1) • f M = ∑ _P ∈ M, f M := by
    intro M hM
    rw [Finset.sum_const, (Finset.mem_filter.1 hM).2]
  rw [Finset.sum_congr rfl hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun y _ => ⟨y.1.erase y.2, y.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨M, P⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_solvableMatchings, mem_extensions] at hx
    obtain ⟨⟨⟨hM, -⟩, hcard⟩, hP, h₁, h₂, hsol⟩ := hx
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_solvableMatchings, Finset.mem_insert,
      true_or, and_true]
    refine ⟨⟨hM.insert hP h₁ h₂, hsol⟩, ?_⟩
    rw [Finset.card_insert_of_notMem (not_mem_of_fst_not_mem_support h₁), hcard]
  · rintro ⟨M, P⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_solvableMatchings] at hy
    obtain ⟨⟨⟨hM, hsol⟩, hcard⟩, hP⟩ := hy
    obtain ⟨h₁, h₂⟩ := hM.not_mem_support_erase hP
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_solvableMatchings, mem_extensions]
    refine ⟨⟨⟨hM.subset (Finset.erase_subset _ _), hsol.mono (Finset.erase_subset _ _)⟩, ?_⟩,
      hM.isPair P hP, h₁, h₂, by rwa [Finset.insert_erase hP]⟩
    rw [Finset.card_erase_of_mem hP, hcard, Nat.add_sub_cancel]
  · rintro ⟨M, P⟩ hx
    simp only [Finset.mem_sigma, mem_extensions] at hx
    simp only [Finset.erase_insert (not_mem_of_fst_not_mem_support hx.2.2.1)]
  · rintro ⟨M, P⟩ hy
    simp only [Finset.mem_sigma] at hy
    simp only [Finset.insert_erase hy.2]

variable (k : Type*) [Field k]

/-- The contraction operator on a family (Definition 4.1): the sum of the contractions along its
solvable pairs on `A`. -/
noncomputable def pairSum (A : Set Symbol) (e : ι → Item Symbol) : ConfigurationAlgebra k Symbol :=
  ∑ P ∈ solvablePairs A e, single (residual e {P}) 1

/-- The sum of the contractions along the solvable matchings on `A` with `n` pairs. -/
noncomputable def matchingSum (A : Set Symbol) (e : ι → Item Symbol) (n : ℕ) :
    ConfigurationAlgebra k Symbol :=
  ∑ M ∈ solvableMatchings A e with M.card = n, single (residual e M) 1

theorem matchingSum_eq_zero {A : Set Symbol} {e : ι → Item Symbol} {n : ℕ}
    (hn : Fintype.card ι < n) : matchingSum k A e n = 0 := by
  refine Finset.sum_eq_zero fun M hM => ?_
  rw [Finset.mem_filter, mem_solvableMatchings] at hM
  exact absurd (hM.1.1.card_le) (by omega)

theorem matchingSum_zero (A : Set Symbol) (e : ι → Item Symbol) :
    matchingSum k A e 0 = single (ofFamily e) 1 := by
  have : (solvableMatchings A e).filter (·.card = 0) = {∅} := by
    ext M
    simp only [Finset.mem_filter, mem_solvableMatchings, Finset.card_eq_zero,
      Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨⟨isMatching_empty A e, solvable_empty e⟩, rfl⟩
  rw [matchingSum, this, Finset.sum_singleton, residual_empty]

end Families

/-! ## Changing the representing family -/

section Transport

variable {ι κ : Type*}

theorem mapPairs_singleton (β : ι ≃ κ) (P : ι × ι) : mapPairs β {P} = {(β P.1, β P.2)} := by
  rw [mapPairs, Finset.map_singleton]
  rfl

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {e : ι → Item Symbol} {e' : κ → Item Symbol}

variable (k : Type*) [Field k]

/-- The contraction operator does not depend on the representing family. -/
theorem pairSum_congr (A : Set Symbol) (β : ι ≃ κ) (σ : Equiv.Perm ℕ)
    (h : ∀ i, e' (β i) = (e i).rename σ) : pairSum k A e' = pairSum k A e := by
  rw [pairSum, pairSum]
  symm
  refine Finset.sum_equiv (β.prodCongr β) (fun P => ?_) (fun P hP => ?_)
  · change P ∈ solvablePairs A e ↔ (β P.1, β P.2) ∈ solvablePairs A e'
    rw [mem_solvablePairs, mem_solvablePairs, isPair_map h, ← mapPairs_singleton,
      solvable_mapPairs h]
  · rw [mem_solvablePairs] at hP
    change single (residual e {P}) 1 = single (residual e' {(β P.1, β P.2)}) 1
    rw [← mapPairs_singleton, residual_mapPairs h hP.2]

end Transport

/-! ## Definition 4.1: the contraction operator -/

/-- A chosen representing family of a configuration. -/
noncomputable def Configuration.size (C : Configuration Symbol) : ℕ := (exists_ofFamily C).choose

/-- A chosen representing family of a configuration. -/
noncomputable def Configuration.family (C : Configuration Symbol) : Fin C.size → Item Symbol :=
  (exists_ofFamily C).choose_spec.choose

theorem Configuration.ofFamily_family (C : Configuration Symbol) : ofFamily C.family = C :=
  (exists_ofFamily C).choose_spec.choose_spec

variable (k : Type*) [Field k]

/-- **Definition 4.1.** The *contraction operator* `D_A`: on a configuration, the sum of its
contractions along its solvable pairs on `A`, in a representing family; extended linearly. -/
noncomputable def contraction (A : Set Symbol) : Module.End k (ConfigurationAlgebra k Symbol) :=
  (MonoidAlgebra.basis (Configuration Symbol) k).constr k fun C => pairSum k A C.family

theorem contraction_single (A : Set Symbol) (C : Configuration Symbol) :
    contraction k A (single C 1) = pairSum k A C.family := by
  rw [contraction, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]

/-- The contraction operator on a configuration, in any representing family. -/
theorem contraction_ofFamily (A : Set Symbol) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → Item Symbol) : contraction k A (single (ofFamily e) 1) = pairSum k A e := by
  rw [contraction_single]
  obtain ⟨β, σ, h⟩ := ofFamily_eq_ofFamily_iff.1 (ofFamily_family (ofFamily e)).symm
  exact pairSum_congr k A β σ h

/-- Two linear maps on the configuration algebra agree when they agree on configurations. -/
theorem linearMap_ext_configuration {M : Type*} [AddCommMonoid M] [Module k M]
    {f g : ConfigurationAlgebra k Symbol →ₗ[k] M} (h : ∀ C, f (single C 1) = g (single C 1)) :
    f = g :=
  MonoidAlgebra.lhom_ext' fun C => LinearMap.ext_ring (h C)

/-- Two operators on the configuration algebra agree when they agree on every configuration, given
by any representing family. -/
theorem End_ext_ofFamily {f g : Module.End k (ConfigurationAlgebra k Symbol)}
    (h : ∀ (n : ℕ) (e : Fin n → Item Symbol), f (single (ofFamily e) 1) = g (single (ofFamily e) 1)) :
    f = g :=
  linearMap_ext_configuration k fun C => by
    rw [← ofFamily_family C]
    exact h _ _

/-- The contraction of a configuration along a solvable set of pairs, contracted further: a sum over
the extensions (Lemma 2.8). -/
theorem contraction_residual {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → Item Symbol}
    {M : Finset (ι × ι)} (hM : Solvable e M) (B : Set Symbol) :
    contraction k B (single (residual e M) 1) =
      ∑ P ∈ extensions B e M, single (residual e (insert P M)) 1 := by
  obtain ⟨θ, hθ⟩ := exists_principal hM
  rw [residual_eq hθ, contraction_ofFamily, pairSum]
  refine Finset.sum_bij (fun Q _ => (Q.1.1, Q.2.1)) (fun Q hQ => ?_) (fun Q _ Q' _ h => ?_)
    (fun P hP => ?_) (fun Q hQ => ?_)
  · rw [mem_solvablePairs] at hQ
    have := (solvable_residualFamily_iff hθ).1 hQ.2
    rw [liftPairs_singleton, union_singleton_eq_insert] at this
    exact mem_extensions.2 ⟨isPair_residualFamily.1 hQ.1, Q.1.2, Q.2.2, this⟩
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · obtain ⟨hP, h₁, h₂, hsol⟩ := mem_extensions.1 hP
    refine ⟨(⟨P.1, h₁⟩, ⟨P.2, h₂⟩), mem_solvablePairs.2 ⟨isPair_residualFamily.2 hP, ?_⟩, rfl⟩
    rw [solvable_residualFamily_iff hθ, liftPairs_singleton, union_singleton_eq_insert]
    exact hsol
  · rw [mem_solvablePairs] at hQ
    rw [residual_residualFamily hθ hQ.2, liftPairs_singleton, union_singleton_eq_insert]

/-! ## Properties after Definition 4.1 -/

/-- `D_A C = 0` for an `A`-free configuration `C`. -/
theorem contraction_single_of_free {A : Set Symbol} {C : Configuration Symbol} (hC : C.Free A) :
    contraction k A (single C 1) = 0 := by
  rw [contraction_single, pairSum, solvablePairs_eq_empty, Finset.sum_empty]
  rw [← ofFamily_family C, free_ofFamily] at hC
  exact hC

/-- `D_A F = 0` for an `A`-free element `F`. -/
theorem contraction_eq_zero_of_mem_free {A : Set Symbol} {x : ConfigurationAlgebra k Symbol}
    (hx : x ∈ freeSubmodule k A) : contraction k A x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨C, hC, rfl⟩ := hy
      exact contraction_single_of_free k hC
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- **`D_{A ∪ B} = D_A + D_B`** for disjoint `A` and `B`. -/
theorem contraction_union {A B : Set Symbol} (hAB : Disjoint A B) :
    contraction k (A ∪ B) = contraction k A + contraction k B := by
  refine End_ext_ofFamily k fun n e => ?_
  rw [LinearMap.add_apply, contraction_ofFamily, contraction_ofFamily, contraction_ofFamily,
    pairSum, pairSum, pairSum, ← Finset.sum_union]
  · congr 1
    ext P
    simp only [mem_solvablePairs, Finset.mem_union, isPair_union, or_and_right]
  · rw [Finset.disjoint_left]
    intro P hA hB
    exact (mem_solvablePairs.1 hA).1.not_isPair_of_disjoint hAB (mem_solvablePairs.1 hB).1

/-! ## Proposition 4.6 -/

/-- **Proposition 4.6(1).** Contraction operators commute. -/
theorem contraction_comm (A B : Set Symbol) :
    Commute (contraction k A) (contraction k B) := by
  refine End_ext_ofFamily k fun n e => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, contraction_ofFamily, contraction_ofFamily,
    pairSum, pairSum, map_sum, map_sum,
    Finset.sum_congr rfl fun Q hQ => contraction_residual k (mem_solvablePairs.1 hQ).2 A,
    Finset.sum_congr rfl fun P hP => contraction_residual k (mem_solvablePairs.1 hP).2 B]
  refine (Finset.sum_comm' (fun Q P => ?_)).trans
    (Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by rw [Finset.pair_comm])
  simp only [mem_solvablePairs, mem_extensions, mem_support_singleton, not_or]
  constructor
  · rintro ⟨⟨hQ, -⟩, hP, ⟨hPQ₁, hPQ₂⟩, ⟨hPQ₃, hPQ₄⟩, hsol⟩
    refine ⟨⟨hQ, ⟨fun h => hPQ₁ h.symm, fun h => hPQ₃ h.symm⟩,
      ⟨fun h => hPQ₂ h.symm, fun h => hPQ₄ h.symm⟩, by rwa [Finset.pair_comm]⟩,
      hP, hsol.mono (by simp)⟩
  · rintro ⟨⟨hQ, ⟨hPQ₁, hPQ₂⟩, ⟨hPQ₃, hPQ₄⟩, hsol⟩, hP, -⟩
    refine ⟨⟨hQ, hsol.mono (by simp)⟩, hP, ⟨fun h => hPQ₁ h.symm, fun h => hPQ₃ h.symm⟩,
      ⟨fun h => hPQ₂ h.symm, fun h => hPQ₄ h.symm⟩, by rwa [Finset.pair_comm]⟩

/-- The closure projection as an operator. -/
noncomputable abbrev closureMap (A : Set Symbol) : Module.End k (ConfigurationAlgebra k Symbol) :=
  (closure k A).toLinearMap

theorem isLiteralOn_disjoint {A B : Set Symbol} (hAB : Disjoint A B) {x : Item Symbol}
    (hA : IsLiteralOn A x) (hB : IsLiteralOn B x) : False := by
  cases x with
  | term t => exact hA
  | literal a => exact Set.disjoint_left.1 hAB hA hB

/-- **Proposition 4.6(2).** For disjoint `A` and `B`, the closure projection on `A` commutes with
the contraction operator on `B`. -/
theorem closure_comp_contraction {A B : Set Symbol} (hAB : Disjoint A B) :
    Commute (closureMap k A) (contraction k B) := by
  refine End_ext_ofFamily k fun n e => ?_
  have hfree : ∀ P ∈ solvablePairs B e, (residual e {P}).Free A ↔ (ofFamily e).Free A := by
    intro P hP
    have hP := (mem_solvablePairs.1 hP).1
    rw [free_residual, free_ofFamily]
    refine ⟨fun h i => ?_, fun h i _ => h i⟩
    by_cases hi : i ∈ support {P}
    · rcases mem_support_singleton.1 hi with rfl | rfl
      · exact fun hA => isLiteralOn_disjoint hAB hA hP.isLiteralOn_fst
      · exact fun hA => isLiteralOn_disjoint hAB hA hP.isLiteralOn_snd
    · exact h i hi
  rw [mul_apply_eq_comp, mul_apply_eq_comp, contraction_ofFamily, pairSum, map_sum]
  simp only [closureMap, AlgHom.toLinearMap_apply]
  by_cases hC : (ofFamily e).Free A
  · rw [closure_single_of_free hC, contraction_ofFamily, pairSum]
    exact Finset.sum_congr rfl fun P hP => closure_single_of_free ((hfree P hP).2 hC) 1
  · rw [closure_single_of_not_free hC, map_zero]
    exact Finset.sum_eq_zero fun P hP =>
      closure_single_of_not_free (fun h => hC ((hfree P hP).1 h)) 1

/-- Two configurations have representing families with no variable in common. -/
theorem exists_apart_families (C G : Configuration Symbol) :
    ∃ (n m : ℕ) (e₁ : Fin n → Item Symbol) (e₂ : Fin m → Item Symbol),
      ofFamily e₁ = C ∧ ofFamily e₂ = G ∧ ∀ x, FVarOf x e₁ → ¬ FVarOf x e₂ := by
  induction C using ind with | h L => ?_
  induction G using ind with | h K => ?_
  obtain ⟨K', hK', hapart⟩ := exists_apart K L
  refine ⟨L.length, K'.length, L.get, K'.get, ofFamily_fin L, (ofFamily_fin K').trans hK',
    fun x hx hx' => ?_⟩
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hx'
  exact hapart x ⟨L.get i, List.get_mem L i, hi⟩ ⟨K'.get j, List.get_mem K' j, hj⟩

theorem sumPairs_singleton_empty {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (P : ι × ι) :
    sumPairs {P} (∅ : Finset (κ × κ)) = {(Sum.inl P.1, Sum.inl P.2)} := by
  rw [sumPairs, Finset.map_singleton, Finset.map_empty, Finset.union_empty]
  rfl

/-- `D_A (C G) = D_A(C) G` for configurations `C` and `A`-free `G` (Lemma 2.9). -/
theorem contraction_single_mul_of_free (A : Set Symbol) {C G : Configuration Symbol}
    (hG : G.Free A) :
    contraction k A (single (C * G) 1) = contraction k A (single C 1) * single G 1 := by
  obtain ⟨n, m, e₁, e₂, rfl, rfl, hdisj⟩ := exists_apart_families C G
  rw [← ofFamily_sum_elim hdisj, contraction_ofFamily, contraction_ofFamily, pairSum, pairSum,
    Finset.sum_mul]
  rw [free_ofFamily] at hG
  have hsol : ∀ P : Fin n × Fin n, Solvable (Sum.elim e₁ e₂) {(Sum.inl P.1, Sum.inl P.2)} ↔
      Solvable e₁ {P} := by
    intro P
    rw [← sumPairs_singleton_empty, solvable_sumPairs hdisj]
    exact and_iff_left (solvable_empty e₂)
  symm
  refine Finset.sum_bij (fun P _ => (Sum.inl P.1, Sum.inl P.2)) (fun P hP => ?_)
    (fun P _ Q _ h => ?_) (fun Q hQ => ?_) (fun P hP => ?_)
  · rw [mem_solvablePairs] at hP ⊢
    exact ⟨hP.1, (hsol P).2 hP.2⟩
  · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2
  · rw [mem_solvablePairs] at hQ
    obtain ⟨hQ, hs⟩ := hQ
    obtain ⟨q₁, q₂⟩ := Q
    cases q₁ with
    | inr j => exact absurd hQ.isLiteralOn_fst (hG j)
    | inl i₁ =>
        cases q₂ with
        | inr j => exact absurd hQ.isLiteralOn_snd (hG j)
        | inl i₂ => exact ⟨(i₁, i₂), mem_solvablePairs.2 ⟨hQ, (hsol (i₁, i₂)).1 hs⟩, rfl⟩
  · rw [mem_solvablePairs] at hP
    rw [single_mul_single, one_mul, ← sumPairs_singleton_empty,
      residual_sumPairs_empty hdisj hP.2]

/-- **Proposition 4.6(3).** `D_A (F G) = D_A(F) G` for `A`-free `G`. -/
theorem contraction_mul_of_mem_free {A : Set Symbol} (x : ConfigurationAlgebra k Symbol)
    {g : ConfigurationAlgebra k Symbol} (hg : g ∈ freeSubmodule k A) :
    contraction k A (x * g) = contraction k A x * g := by
  rw [freeSubmodule] at hg
  induction hg using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨G, hG, rfl⟩ := hy
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
      | single C r =>
          rw [show single C r = r • single C (1 : k) by rw [smul_single', mul_one],
            smul_mul_assoc, map_smul, single_mul_single, mul_one,
            contraction_single_mul_of_free k A hG, map_smul, smul_mul_assoc]
  | zero => simp
  | add g g' _ _ hg hg' => rw [mul_add, map_add, hg, hg', mul_add]
  | smul c g _ hg => rw [mul_smul_comm, map_smul, hg, mul_smul_comm]

/-! ## Contraction on `A`-free elements -/

/-- On `A`-free elements, `D_B` acts as `D_{B \ A}`. -/
theorem contraction_apply_eq_of_mem_free {A B : Set Symbol} {x : ConfigurationAlgebra k Symbol}
    (hx : x ∈ freeSubmodule k A) : contraction k B x = contraction k (B \ A) x := by
  rw [freeSubmodule] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨C, hC, rfl⟩ := hy
      have hC' : ∀ i, ¬ IsLiteralOn A (C.family i) := by
        rw [← free_ofFamily, ofFamily_family]
        exact hC
      rw [contraction_single, contraction_single, pairSum, pairSum, solvablePairs_diff_of_free hC']
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- The contraction operator keeps `A`-free elements `A`-free: it creates no literal. -/
theorem contraction_mem_free {A B : Set Symbol} {x : ConfigurationAlgebra k Symbol}
    (hx : x ∈ freeSubmodule k A) : contraction k B x ∈ freeSubmodule k A := by
  rw [freeSubmodule] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨C, hC, rfl⟩ := hy
      have hC' : ∀ i, ¬ IsLiteralOn A (C.family i) := by
        rw [← free_ofFamily, ofFamily_family]
        exact hC
      rw [contraction_single, pairSum]
      exact Submodule.sum_mem _ fun P _ => Submodule.subset_span
        ⟨_, free_residual.2 fun i _ => hC' i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem contraction_pow_apply_eq_of_mem_free {A B : Set Symbol}
    {x : ConfigurationAlgebra k Symbol} (hx : x ∈ freeSubmodule k A) (n : ℕ) :
    (contraction k B ^ n) x = (contraction k (B \ A) ^ n) x ∧
      (contraction k B ^ n) x ∈ freeSubmodule k A := by
  induction n with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih.1]
      exact ⟨contraction_apply_eq_of_mem_free k ih.2, contraction_mem_free k ih.2⟩

/-! ## Proposition 4.7: the matching identity -/

/-- **Proposition 4.7.** `D_Aⁿ C = n! ∑ C/M` over the solvable matchings on `A` with `n` pairs. -/
theorem contraction_pow_ofFamily (A : Set Symbol) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → Item Symbol) (n : ℕ) :
    (contraction k A ^ n) (single (ofFamily e) 1) = (n.factorial : k) • matchingSum k A e n := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one, one_smul,
      matchingSum_zero]
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, matchingSum, map_sum,
        Finset.sum_congr rfl fun M hM => contraction_residual k
          (mem_solvableMatchings.1 (Finset.mem_filter.1 hM).1).2 A]
      have := sum_sum_extensions (A := A) (e := e)
        (fun M => (single (residual e M) 1 : ConfigurationAlgebra k Symbol)) n
      rw [this, ← matchingSum, ← Nat.cast_smul_eq_nsmul k, smul_smul, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]

/-- **`D_A` is locally nilpotent**: `D_Aⁿ C = 0` once `n` exceeds the number of items of `C`. -/
theorem locallyNilpotent_contraction (A : Set Symbol) :
    LocallyNilpotent (contraction k A (Symbol := Symbol)) := by
  intro x
  suffices ∃ n, ∀ m, n ≤ m → (contraction k A ^ m) x = 0 from this.imp fun n h => h n le_rfl
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun m _ => map_zero _⟩
  | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨max a b, fun m hm => by
        rw [map_add, ha m (le_of_max_le_left hm), hb m (le_of_max_le_right hm), add_zero]⟩
  | single C r =>
      refine ⟨C.size + 1, fun m hm => ?_⟩
      rw [show single C r = r • single C (1 : k) by rw [smul_single', mul_one], map_smul,
        ← ofFamily_family C, contraction_pow_ofFamily,
        matchingSum_eq_zero k (by rw [Fintype.card_fin]; omega), smul_zero, smul_zero]

/-- **Proposition 4.7, in total.** `e^{D_A} C = ∑ C/M` over the solvable matchings on `A`. -/
theorem locExp_contraction_ofFamily [CharZero k] (A : Set Symbol) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : ι → Item Symbol) :
    locExp (contraction k A) (single (ofFamily e) 1) =
      ∑ M ∈ solvableMatchings A e, single (residual e M) 1 := by
  have hN : (contraction k A ^ (Fintype.card ι + 1)) (single (ofFamily e) 1) = 0 := by
    rw [contraction_pow_ofFamily, matchingSum_eq_zero k (Nat.lt_succ_self _), smul_zero]
  have hterm : ∀ i, ((i.factorial : k)⁻¹) • (contraction k A ^ i) (single (ofFamily e) 1) =
      matchingSum k A e i := fun i => by
    rw [contraction_pow_ofFamily, inv_smul_smul₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i))]
  rw [locExp_apply (locallyNilpotent_contraction k A) hN, expSum,
    Finset.sum_congr rfl fun i _ => hterm i]
  unfold matchingSum
  exact Finset.sum_fiberwise_of_maps_to (fun M hM => Finset.mem_range.2
    (Nat.lt_succ_of_le (mem_solvableMatchings.1 hM).1.card_le)) _

end Contraction
