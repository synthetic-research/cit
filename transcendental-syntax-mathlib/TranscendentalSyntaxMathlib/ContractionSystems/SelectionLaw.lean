import TranscendentalSyntaxMathlib.Algebra.Selections
import TranscendentalSyntaxMathlib.ContractionSystems.ClassSeries
import TranscendentalSyntaxMathlib.ContractionSystems.ContractionFlow

/-!
# The selection law

Paper II (Algebra) at main 0e8f3800, Section 5.2, in a linear contraction system (Definition 3.1,
ALG-013): Lemma 5.5, *Contractions selected by labels* (ALG-046), on the configuration algebra and
on its series, with (2) for every set of types; Theorem 5.6, *The selection law* (ALG-340); and
Corollary 5.10, *Two requirement sets* (ALG-341).
The operators are read on formal combinations of configurations, on the formal combinations of
their classes, on the configuration algebra `Λ(𝕂)` and, with infinitely many positions, on its
series; the exponentials need a field of characteristic `0`.

A selection `σ = (m, q)` (`Selection` of `Algebra/Selections.lean`, Definition 4.1, ALG-027) has
marks `m` on every set of at most two types, which the operators read only on the complementary
pairs (`IsComplementaryPair`; `MarksOnPairs` says that the marks lie there), and a set `q` of
required types. Its operator is
`E_σ = cp_q e^{D_m}` (`selectionExpectation`, `classSelectionExpectation`,
`algebraSelectionExpectation`), with `cp_q` the requirement projection of `q` (`projectTypes`)
and `D_m` the contraction operator with the marks `m` (`weighted`, `classWeighted`). The
composite `σ · σ' = (m + [no type in q] m', q ∪ q')` makes the selections a monoid
(`Selection.instMonoid`, in the same module).

* Lemma 5.5(2) for every set of types `q`: under (C1), `cp_q D_m = D_m cp_q` if no complementary
  pair with a nonzero mark has a type in `q` (`projectTypes_weighted_comm`), and on `Λ(𝕂)` under
  (C1) and (C2) (`commute_algebraProjectTypes_classWeighted`).
* Lemma 5.5 on the series `Λ(𝕂)[[z]]`, the operators applied coefficientwise: (1) under (C1),
  (C2) and (C4) (`coefficientwise_classWeighted_comm`, from `commute_classWeighted`), which covers
  `D_B`, `D^forced_B` and `D^free_τ` with the marks `1` on the pairs on `B`, `forcedWeight` and
  `freeWeight`; (2) under (C1) and (C2) (`coefficientwise_projectTypes_classWeighted_comm`); and
  the closing sentence, on `Λ(𝕂)` and on the series, with `cp_{B,R} = cp_{R ∩ 𝕋_B}`
  (`classProject_eq_toAlgebraEnd`): `cp_{B,R}` commutes with `D_Φ` when every complementary pair
  in `Φ` is free or has its symbol outside `B` (`commute_classProject_selected`,
  `coefficientwise_classProject_selected_comm`) and with `D^free_τ`
  (`commute_classProject_freeWeight`, `coefficientwise_classProject_freeWeight_comm`).
* Theorem 5.6(1): under (C1), (C2) and (C4), `E_{σ'} E_σ = E_{σ·σ'}` and `E_{(0,∅)} = id`
  (`selectionExpectation_mul`, `classSelectionExpectation_mul`, `algebraSelectionExpectation_mul`,
  `coefficientwise_algebraSelectionExpectation_comp`, and the forms ending in `_one`).
* Theorem 5.6(2): under (C2), the law holds for all selections with marks on the complementary
  pairs exactly when the operators `D_e` of the marks `1` on one complementary pair `e` commute
  with each other and `cp_q D_e = D_e cp_q` whenever no type of `e` lies in `q`
  (`classSelectionExpectation_mul_iff`, `algebraSelectionExpectation_mul_iff`,
  `coefficientwise_algebraSelectionExpectation_comp_iff`), and the same with marks in `ℕ` (the
  forms with `castMarks`). Sufficiency writes `D_m` on the classes as a locally finite sum of the
  `D_e` (`isLocallyFiniteSum_descend_weighted`). Necessity reads the parts of the identities that
  lower the number of positions by `2` and by `4`, since `D_e` removes two positions and `cp_q`
  none (`lowersBy_descend_weighted`, `commute_of_locExp_mul`, `commute_of_locExp_mul_locExp`).
* Theorem 5.6(3): under (C1), `E_σ` maps `Λ_L` into itself and depends there only on the
  restriction `σ|_L` (`restriction`, `algebraSelectionExpectation_mem_typedAlgebra`,
  `algebraSelectionExpectation_eq_of_restriction_eq`); under (C2) and (R), `E_σ = E_{σ'}` on
  `Λ_L` only if `σ|_L = σ'|_L` (`restriction_eq_of_algebraSelectionExpectation_eq`); and the same
  on the series (`coefficientwise_algebraSelectionExpectation_mem`,
  `coefficientwise_algebraSelectionExpectation_eq_of_restriction_eq`,
  `restriction_eq_of_coefficientwise_eq`).
* Corollary 5.10: under (C1), (C2) and (C4), `E_{B,R₂} E_{A,R₁} = E_σ` for
  `σ = (A, R₁) · (B, R₂)` (`selectionOn`, `algebraExpectation_mul_algebraExpectation`,
  `coefficientwise_algebraExpectation_comp_eq_selection`), which marks twice the complementary
  pairs on `A ∩ B` with no type in `R₁` (`marks_selectionOn_mul_selectionOn_of_isFree`); and
  `E_{B,R₂} E_{A,R₁} = E_{A ∪ B,R₂}` on `Λ_L[[z]]` if (a) and (b) hold
  (`coefficientwise_algebraExpectation_comp_eq_of`), under (R) only then
  (`coefficientwise_algebraExpectation_comp_eq_iff`).

The package declarations used are `LocallyNilpotent`, `expSum`, `locExp`, `locExp_apply`,
`locExp_apply_congr` and `locExp_apply_of_apply_eq_zero`
(`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`); `LinearContractionSystem` with
`positions`, `typ`, `Compl`, `sym`, `sym_eq`, `contract`, `positions_smul`, `typ_smul`, `TypesKept`,
`Natural`, `Staged`, `Realised`, `IsPair`, `isMatching_singleton` and `linearMap_apply_eq_sum`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `IsFree`, `Selection`,
`Selection.freeMarks`, `Selection.instMonoid`, `Selection.castMarks` and their lemmas
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `EdgeOn`, `Kept`, `edge`, `edge_mem_iff`,
`edgeSymbol`, `pairs`, `mem_pairs`, `positions_of_mem_support`, `card_positions_of_mem_support`,
`project`, `project_single_of_kept`, `project_single_of_not_kept`, `typesOn`, `typesOn_union`,
`expectation`, `weighted`, `weighted_single`, `weighted_add`, `weighted_zero`, `weighted_comm`,
`locallyNilpotent_weighted`, `freeWeight` and `linearMap_ext_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `Orbits`,
`toOrbits`, `toOrbits_single`, `transport_single`, `Equivariant`, `descend`, `descend_toOrbits`,
`descend_add`, `descend_zero`, `descend_one`, `descend_mul`, `commute_descend`,
`locallyNilpotent_descend`, `descend_locExp`, `equivariant_locExp`, `mem_positions_smul`,
`weighted_equivariant` and `classExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `ClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `Covering`, `IsEdge`,
`TypesIn`, `typesIn_smul_iff`, `edgeOn_iff`, `mem_typesOn_iff`, `expectation_indicator`,
`out_mk_iff`, `pairs_eq_singleton`, `positions_eq_empty_of_two_positions`,
`toOrbits_mem_supported`, `toOrbits_ne_zero`, `locExp_weighted_mem_supported`,
`weighted_pow_eq_of_mem_supported` and `weighted_single_eq_zero`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `coefficientwise`,
`coefficientwise_mul`, `coefficientwise_one`, `locExp_zero` and `mul_locExp_mul_mul_locExp`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`);
`algebraExpectation` (`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`);
`toAlgebraEnd`, `toAlgebraEnd_mul`, `toAlgebraEnd_one`, `toAlgebraEnd_eq_iff`,
`toAlgebraEnd_mem_supportedAlgebra`, `typedAlgebra`, `seriesIn`, `coefficientwise_eq_iff`,
`coefficientwise_mem_seriesIn`, `algebraExpectationAt` and `algebraExpectationAt_indicator`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`);
and `classWeighted`, `commute_classWeighted`, `descend_single`, `toClassAlgebra_surjective`,
`classProject` and `classProject_toClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`).
-/

namespace Contraction

open Finset PowerSeries MultiplicityOperators

/-! ## Grades -/

section Grading

variable {k X : Type*} [Field k]

/-- An operator on the formal combinations of `X` *lowers the grade* `g` by `d`: it sends each
`x` to a combination of elements of grade `g x - d`, and to `0` when `g x < d`. -/
def LowersBy (g : X → ℕ) (T : Module.End k (X →₀ k)) (d : ℕ) : Prop :=
  ∀ x, T (Finsupp.single x 1) ∈ Finsupp.supported k k {y | g y + d = g x}

variable {g : X → ℕ}

theorem eq_zero_of_mem_supported_of_forall_notMem {s : Set X} {w : X →₀ k}
    (hw : w ∈ Finsupp.supported k k s) (hs : ∀ y, y ∉ s) : w = 0 := by
  rwa [Set.eq_empty_iff_forall_notMem.2 hs, Finsupp.supported_empty, Submodule.mem_bot] at hw

theorem LowersBy.mem {T : Module.End k (X →₀ k)} {d : ℕ} (hT : LowersBy g T d) {b n : ℕ}
    {w : X →₀ k} (hw : w ∈ Finsupp.supported k k {y | g y + b = n}) :
    T w ∈ Finsupp.supported k k {y | g y + (d + b) = n} := by
  rw [LinearContractionSystem.linearMap_apply_eq_sum T w, Finsupp.sum]
  refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ ?_
  have hy' : g y + b = n := hw hy
  refine Finsupp.supported_mono (fun z hz => ?_) (hT y)
  have hz' : g z + d = g y := hz
  show g z + (d + b) = n
  omega

theorem LowersBy.one : LowersBy g (1 : Module.End k (X →₀ k)) 0 := fun x =>
  Finsupp.single_mem_supported k 1 (show g x + 0 = g x from rfl)

theorem LowersBy.mul {T T' : Module.End k (X →₀ k)} {d d' : ℕ} (hT : LowersBy g T d)
    (hT' : LowersBy g T' d') : LowersBy g (T' * T) (d' + d) := fun x => by
  rw [mul_apply_eq_comp]
  exact hT'.mem (hT x)

theorem LowersBy.pow {T : Module.End k (X →₀ k)} {d : ℕ} (hT : LowersBy g T d) :
    ∀ i : ℕ, LowersBy g (T ^ i) (d * i)
  | 0 => by rw [pow_zero, Nat.mul_zero]; exact LowersBy.one
  | i + 1 => by rw [pow_succ, Nat.mul_succ]; exact hT.mul (hT.pow i)

/-- A grade-keeping operator commutes with taking the part of a given grade. -/
theorem LowersBy.filter_comm {P : Module.End k (X →₀ k)} (hP : LowersBy g P 0) (a n : ℕ)
    (w : X →₀ k) :
    (P w).filter (fun y => g y + a = n) = P (w.filter (fun y => g y + a = n)) := by
  induction w using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.filter_zero]
  | add v w hv hw => rw [map_add, Finsupp.filter_add, hv, hw, Finsupp.filter_add, map_add]
  | single x c =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.filter_smul, Finsupp.filter_smul, map_smul]
    congr 1
    by_cases hx : g x + a = n
    · rw [Finsupp.filter_single_of_pos (fun y => g y + a = n) hx]
      refine (Finsupp.filter_eq_self_iff _ _).2 fun y hy => ?_
      have h' : g y + 0 = g x := hP x (Finsupp.mem_support_iff.2 hy)
      show g y + a = n
      omega
    · rw [Finsupp.filter_single_of_neg (fun y => g y + a = n) hx, map_zero]
      refine (Finsupp.filter_eq_zero_iff _ _).2 fun y hy => ?_
      by_contra hne
      have h' : g y + 0 = g x := hP x (Finsupp.mem_support_iff.2 hne)
      have hy' : g y + a = n := hy
      omega

/-- For `A` lowering the grade by `2`, the part of grade `n - (2 i + b)` of `e^A w`, for `w` of
grade `n - b`, is `A^i w / i!`. -/
theorem filter_locExp {A : Module.End k (X →₀ k)} (hA : LowersBy g A 2)
    (hA' : LocallyNilpotent A) {b n : ℕ} {w : X →₀ k}
    (hw : w ∈ Finsupp.supported k k {y | g y + b = n}) {a : ℕ} (i : ℕ) (ha : a = 2 * i + b) :
    (locExp A w).filter (fun y => g y + a = n) = ((i.factorial : k)⁻¹) • (A ^ i) w := by
  have hN : (A ^ (n + i + 1)) w = 0 :=
    eq_zero_of_mem_supported_of_forall_notMem ((hA.pow _).mem hw) fun y hy => by
      have hy' : g y + (2 * (n + i + 1) + b) = n := hy
      omega
  rw [locExp_apply hA' hN, expSum, Finsupp.filter_sum, Finset.sum_eq_single i]
  · have hfi : ((A ^ i) w).filter (fun y => g y + a = n) = (A ^ i) w :=
      (Finsupp.filter_eq_self_iff _ _).2 fun y hy => by
        have h' : g y + (2 * i + b) = n := (hA.pow i).mem hw (Finsupp.mem_support_iff.2 hy)
        show g y + a = n
        omega
    rw [Finsupp.filter_smul, hfi]
  · intro j _ hji
    have hfj : ((A ^ j) w).filter (fun y => g y + a = n) = 0 :=
      (Finsupp.filter_eq_zero_iff _ _).2 fun y hy => by
        by_contra hne
        have h' : g y + (2 * j + b) = n := (hA.pow j).mem hw (Finsupp.mem_support_iff.2 hne)
        have hy' : g y + a = n := hy
        omega
    rw [Finsupp.filter_smul, hfj, smul_zero]
  · intro hi
    exact absurd (Finset.mem_range.2 (by omega)) hi

/-- For `A` lowering the grade by `2`, `e^A w` has no part of grade above that of `w`. -/
theorem filter_locExp_of_lt {A : Module.End k (X →₀ k)} (hA : LowersBy g A 2)
    (hA' : LocallyNilpotent A) {b n : ℕ} {w : X →₀ k}
    (hw : w ∈ Finsupp.supported k k {y | g y + b = n}) {a : ℕ} (ha : a < b) :
    (locExp A w).filter (fun y => g y + a = n) = 0 := by
  have hN : (A ^ (n + 1)) w = 0 :=
    eq_zero_of_mem_supported_of_forall_notMem ((hA.pow _).mem hw) fun y hy => by
      have hy' : g y + (2 * (n + 1) + b) = n := hy
      omega
  rw [locExp_apply hA' hN, expSum, Finsupp.filter_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hfj : ((A ^ j) w).filter (fun y => g y + a = n) = 0 :=
    (Finsupp.filter_eq_zero_iff _ _).2 fun y hy => by
      by_contra hne
      have h' : g y + (2 * j + b) = n := (hA.pow j).mem hw (Finsupp.mem_support_iff.2 hne)
      have hy' : g y + a = n := hy
      omega
  rw [Finsupp.filter_smul, hfj, smul_zero]

/-- **First-order part**: if `A` lowers the grade by `2`, `P` keeps it and `e^A P = P e^A`, then
`A` and `P` commute. -/
theorem commute_of_locExp_mul {A P : Module.End k (X →₀ k)} (hA : LowersBy g A 2)
    (hA' : LocallyNilpotent A) (hP : LowersBy g P 0) (h : locExp A * P = P * locExp A) :
    Commute A P := by
  show A * P = P * A
  refine LinearContractionSystem.linearMap_ext_single fun x => ?_
  have hv : Finsupp.single x (1 : k) ∈ Finsupp.supported k k {y | g y + 0 = g x} :=
    Finsupp.single_mem_supported k 1 (show g x + 0 = g x from rfl)
  have hPv : P (Finsupp.single x 1) ∈ Finsupp.supported k k {y | g y + 0 = g x} := hP.mem hv
  have h1 := congrArg (Finsupp.filter (fun y => g y + 2 = g x))
    (LinearMap.congr_fun h (Finsupp.single x 1))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, filter_locExp hA hA' hPv (a := 2) 1 rfl,
    hP.filter_comm, filter_locExp hA hA' hv (a := 2) 1 rfl] at h1
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] at h1
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  exact h1

/-- The part of grade `g x - 4` of `e^A e^B x`, for `A` and `B` lowering the grade by `2`. -/
theorem filter_locExp_locExp {A B : Module.End k (X →₀ k)} (hA : LowersBy g A 2)
    (hA' : LocallyNilpotent A) (hB : LowersBy g B 2) (hB' : LocallyNilpotent B) (x : X) :
    (locExp A (locExp B (Finsupp.single x 1))).filter (fun y => g y + 4 = g x) =
      (2 : k)⁻¹ • (A ^ 2) (Finsupp.single x 1) + A (B (Finsupp.single x 1)) +
        (2 : k)⁻¹ • (B ^ 2) (Finsupp.single x 1) := by
  have hv : Finsupp.single x (1 : k) ∈ Finsupp.supported k k {y | g y + 0 = g x} :=
    Finsupp.single_mem_supported k 1 (show g x + 0 = g x from rfl)
  have hN : (B ^ (3 + g x)) (Finsupp.single x 1) = 0 :=
    eq_zero_of_mem_supported_of_forall_notMem ((hB.pow _).mem hv) fun y hy => by
      have hy' : g y + (2 * (3 + g x) + 0) = g x := hy
      omega
  have htail : ∀ j, (locExp A (((3 + j).factorial : k)⁻¹ •
      (B ^ (3 + j)) (Finsupp.single x 1))).filter (fun y => g y + 4 = g x) = 0 := fun j => by
    rw [map_smul, Finsupp.filter_smul,
      filter_locExp_of_lt hA hA' ((hB.pow (3 + j)).mem hv) (by omega), smul_zero]
  rw [locExp_apply hB' hN, expSum, map_sum, Finsupp.filter_sum, Finset.sum_range_add,
    Finset.sum_eq_zero fun j _ => htail j, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_smul,
    Finsupp.filter_smul]
  rw [filter_locExp hA hA' ((hB.pow 0).mem hv) (a := 4) 2 rfl,
    filter_locExp hA hA' ((hB.pow 1).mem hv) (a := 4) 1 rfl,
    filter_locExp hA hA' ((hB.pow 2).mem hv) (a := 4) 0 rfl]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, one_smul, pow_zero, pow_one, one_apply_eq_self]

/-- **Second-order part**: if `A` and `B` lower the grade by `2` and `e^A e^B = e^B e^A`, then `A`
and `B` commute. -/
theorem commute_of_locExp_mul_locExp {A B : Module.End k (X →₀ k)} (hA : LowersBy g A 2)
    (hA' : LocallyNilpotent A) (hB : LowersBy g B 2) (hB' : LocallyNilpotent B)
    (h : locExp A * locExp B = locExp B * locExp A) : Commute A B := by
  show A * B = B * A
  refine LinearContractionSystem.linearMap_ext_single fun x => ?_
  have h1 := congrArg (Finsupp.filter (fun y => g y + 4 = g x))
    (LinearMap.congr_fun h (Finsupp.single x 1))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, filter_locExp_locExp hA hA' hB hB',
    filter_locExp_locExp hB hB' hA hA'] at h1
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  linear_combination (norm := module) h1

end Grading

/-! ## Locally finite sums of operators -/

section LocallyFinite

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- A family of operators `D c`, indexed by the marks `c : ι → k`, is a **locally finite sum** of
the operators `T e`: on each vector it is a finite sum `∑ c e • T e`. -/
def IsLocallyFiniteSum (D : (ι → k) → Module.End k M) (T : ι → Module.End k M) : Prop :=
  ∀ v, ∃ S : Finset ι, (∀ e ∉ S, T e v = 0) ∧ ∀ c, D c v = ∑ e ∈ S, c e • T e v

theorem IsLocallyFiniteSum.eq_sum_of_subset {D : (ι → k) → Module.End k M}
    {T : ι → Module.End k M} {v : M} {S U : Finset ι} (hS0 : ∀ e ∉ S, T e v = 0)
    (hS : ∀ c, D c v = ∑ e ∈ S, c e • T e v) (hSU : S ⊆ U) (c : ι → k) :
    D c v = ∑ e ∈ U, c e • T e v := by
  rw [hS c]
  exact Finset.sum_subset hSU fun e _ he => by rw [hS0 e he, smul_zero]

/-- If the operators `T e` commute with each other, so do the sums `D c`. -/
theorem IsLocallyFiniteSum.commute {D : (ι → k) → Module.End k M} {T : ι → Module.End k M}
    (h : IsLocallyFiniteSum D T) (hT : ∀ e e', Commute (T e) (T e')) (c c' : ι → k) :
    Commute (D c) (D c') := by
  classical
  show D c * D c' = D c' * D c
  refine LinearMap.ext fun v => ?_
  obtain ⟨S, hS0, hS⟩ := h v
  choose S' hS'0 hS' using fun e => h (T e v)
  have hSU : S ⊆ S ∪ S.biUnion S' := Finset.subset_union_left
  have key : ∀ (b : ι → k) e', e' ∈ S ∪ S.biUnion S' →
      D b (T e' v) = ∑ e ∈ S ∪ S.biUnion S', b e • T e (T e' v) := by
    intro b e' _
    by_cases h' : e' ∈ S
    · exact IsLocallyFiniteSum.eq_sum_of_subset (hS'0 e') (hS' e')
        ((Finset.subset_biUnion_of_mem S' h').trans Finset.subset_union_right) b
    · rw [hS0 e' h', map_zero]
      simp only [map_zero, smul_zero, Finset.sum_const_zero]
  have hL : D c (D c' v) =
      ∑ e' ∈ S ∪ S.biUnion S', ∑ e ∈ S ∪ S.biUnion S', c' e' • c e • T e (T e' v) := by
    rw [IsLocallyFiniteSum.eq_sum_of_subset hS0 hS hSU c', map_sum]
    refine Finset.sum_congr rfl fun e' he' => ?_
    rw [map_smul, key c e' he', Finset.smul_sum]
  have hR : D c' (D c v) =
      ∑ e ∈ S ∪ S.biUnion S', ∑ e' ∈ S ∪ S.biUnion S', c e • c' e' • T e' (T e v) := by
    rw [IsLocallyFiniteSum.eq_sum_of_subset hS0 hS hSU c, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [map_smul, key c' e he, Finset.smul_sum]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_comm, ← mul_apply_eq_comp, ← mul_apply_eq_comp, (hT _ _).eq]

/-- If an operator `P` commutes with the operators `T e` of the nonzero marks of `c`, it commutes
with the sum `D c`. -/
theorem IsLocallyFiniteSum.commute_of {D : (ι → k) → Module.End k M} {T : ι → Module.End k M}
    (h : IsLocallyFiniteSum D T) {P : Module.End k M} (c : ι → k)
    (hP : ∀ e, c e ≠ 0 → Commute P (T e)) : Commute P (D c) := by
  classical
  show P * D c = D c * P
  refine LinearMap.ext fun v => ?_
  obtain ⟨S, hS0, hS⟩ := h v
  obtain ⟨S', hS'0, hS'⟩ := h (P v)
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    IsLocallyFiniteSum.eq_sum_of_subset hS0 hS (show S ⊆ S ∪ S' from Finset.subset_union_left) c,
    IsLocallyFiniteSum.eq_sum_of_subset hS'0 hS' (show S' ⊆ S ∪ S' from Finset.subset_union_right)
      c, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul]
  by_cases hc : c e = 0
  · rw [hc, zero_smul, zero_smul]
  · rw [← mul_apply_eq_comp P, (hP e hc).eq, mul_apply_eq_comp]

end LocallyFinite

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## The requirement projection of a set of types -/

/-- No type of `C` lies in `q`. -/
def TypesOutside (q : Set Ty) (C : Conf) : Prop := ∀ p ∈ K.positions C, K.typ C p ∉ q

open Classical in
/-- The requirement projection `cp_q` of a set of types `q` (Definition 3.7, ALG-015): it keeps
the configurations with no type in `q` and sends the others to `0`. -/
noncomputable def projectTypes (q : Set Ty) : Module.End k (Conf →₀ k) :=
  Finsupp.linearCombination k fun C => if K.TypesOutside q C then Finsupp.single C 1 else 0

open Classical in
theorem projectTypes_single (q : Set Ty) (C : Conf) :
    K.projectTypes q (Finsupp.single C 1) =
      if K.TypesOutside q C then Finsupp.single C 1 else 0 := by
  simp [projectTypes, Finsupp.linearCombination_single]

theorem projectTypes_single_of_outside {q : Set Ty} {C : Conf} (h : K.TypesOutside q C) :
    K.projectTypes q (Finsupp.single C 1) = Finsupp.single C 1 := by
  classical
  rw [projectTypes_single]
  simp [h]

theorem projectTypes_single_of_not_outside {q : Set Ty} {C : Conf} (h : ¬ K.TypesOutside q C) :
    K.projectTypes q (Finsupp.single C 1) = 0 := by
  classical
  rw [projectTypes_single]
  simp [h]

theorem projectTypes_eq_self {q : Set Ty} {w : Conf →₀ k}
    (h : ∀ D ∈ w.support, K.TypesOutside q D) : K.projectTypes q w = w := by
  rw [linearMap_apply_eq_sum]
  conv_rhs => rw [← Finsupp.sum_single w]
  exact Finsupp.sum_congr fun D hD => by
    rw [K.projectTypes_single_of_outside (h D hD), Finsupp.smul_single_one]

theorem projectTypes_eq_zero {q : Set Ty} {w : Conf →₀ k}
    (h : ∀ D ∈ w.support, ¬ K.TypesOutside q D) : K.projectTypes q w = 0 := by
  rw [linearMap_apply_eq_sum]
  exact Finset.sum_eq_zero fun D hD => by
    dsimp only
    rw [K.projectTypes_single_of_not_outside (h D hD), smul_zero]

theorem typesOutside_of_positions_eq_empty {C : Conf} (h : K.positions C = ∅) (q : Set Ty) :
    K.TypesOutside q C := fun p hp => absurd (h ▸ hp) (notMem_empty p)

theorem typesOutside_union_iff {q q' : Set Ty} {C : Conf} :
    K.TypesOutside (q ∪ q') C ↔ K.TypesOutside q C ∧ K.TypesOutside q' C :=
  ⟨fun h => ⟨fun p hp hq => h p hp (Or.inl hq), fun p hp hq => h p hp (Or.inr hq)⟩,
    fun h p hp hq => hq.elim (h.1 p hp) (h.2 p hp)⟩

/-- `cp_{q'} cp_q = cp_{q ∪ q'}`, with no axiom. -/
theorem projectTypes_mul_projectTypes (q q' : Set Ty) :
    K.projectTypes q' * K.projectTypes q = K.projectTypes (q ∪ q') := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp]
  by_cases hq : K.TypesOutside q C
  · rw [K.projectTypes_single_of_outside hq]
    by_cases hq' : K.TypesOutside q' C
    · rw [K.projectTypes_single_of_outside hq',
        K.projectTypes_single_of_outside (K.typesOutside_union_iff.2 ⟨hq, hq'⟩)]
    · rw [K.projectTypes_single_of_not_outside hq',
        K.projectTypes_single_of_not_outside fun h => hq' (K.typesOutside_union_iff.1 h).2]
  · rw [K.projectTypes_single_of_not_outside hq, map_zero,
      K.projectTypes_single_of_not_outside fun h => hq (K.typesOutside_union_iff.1 h).1]

/-- `cp_∅ = id`. -/
theorem projectTypes_empty : K.projectTypes (∅ : Set Ty) = 1 :=
  linearMap_ext_single fun C => by
    rw [K.projectTypes_single_of_outside fun p _ => Set.notMem_empty (K.typ C p)]
    rfl

theorem kept_iff_typesOutside {R : Set Ty} {B : Set Sym} {C : Conf} :
    K.Kept R B C ↔ K.TypesOutside (R ∩ K.typesOn B) C :=
  Iff.rfl

/-- `cp_{B,R} = cp_{R ∩ 𝕋_B}` (Definition 3.7, ALG-015). -/
theorem project_eq_projectTypes (R : Set Ty) (B : Set Sym) :
    K.project R B = K.projectTypes (R ∩ K.typesOn B) := by
  refine linearMap_ext_single fun C => ?_
  by_cases h : K.Kept R B C
  · rw [K.project_single_of_kept h,
      K.projectTypes_single_of_outside (K.kept_iff_typesOutside.1 h)]
  · rw [K.project_single_of_not_kept h,
      K.projectTypes_single_of_not_outside fun h' => h (K.kept_iff_typesOutside.2 h')]

theorem typesOutside_smul_iff {q : Set Ty} (π : Equiv.Perm Pos) (C : Conf) :
    K.TypesOutside q (π • C) ↔ K.TypesOutside q C := by
  constructor
  · intro h p hp hq
    apply h (π p) (K.mem_positions_smul.2 hp)
    rwa [K.typ_smul]
  · intro h p hp hq
    have hp' : π (π.symm p) ∈ K.positions (π • C) := by rwa [Equiv.apply_symm_apply]
    apply h (π.symm p) (K.mem_positions_smul.1 hp')
    rw [← K.typ_smul π C (π.symm p), Equiv.apply_symm_apply]
    exact hq

/-- Every `cp_q` commutes with transport, since transport keeps types. No axiom is used. -/
theorem projectTypes_equivariant (q : Set Ty) :
    Equivariant (Equiv.Perm Pos) (K.projectTypes q) := by
  intro π
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, transport_single]
  by_cases h : K.TypesOutside q C
  · rw [K.projectTypes_single_of_outside ((K.typesOutside_smul_iff π C).2 h),
      K.projectTypes_single_of_outside h, transport_single]
  · rw [K.projectTypes_single_of_not_outside fun h' => h ((K.typesOutside_smul_iff π C).1 h'),
      K.projectTypes_single_of_not_outside h, map_zero]

theorem typesOutside_of_mem_support (h1 : K.TypesKept) {q : Set Ty} {C D : Conf} {P : Sym2 Pos}
    (hP : K.IsPair C P) (hD : D ∈ (K.contract C {P}).support) (hC : K.TypesOutside q C) :
    K.TypesOutside q D := by
  intro p hpD hq
  have hpos := K.positions_of_mem_support hP hD
  have hpC : p ∈ K.positions C := (mem_sdiff.1 (hpos ▸ hpD)).1
  apply hC p hpC
  rw [← h1 (K.isMatching_singleton hP) D hD p hpD]
  exact hq

theorem not_typesOutside_of_mem_support (h1 : K.TypesKept) {q : Set Ty} {C D : Conf}
    {P : Sym2 Pos} (hP : K.IsPair C P) (hD : D ∈ (K.contract C {P}).support) {p : Pos}
    (hp : p ∈ K.positions C) (hpP : p ∉ P) (hq : K.typ C p ∈ q) : ¬ K.TypesOutside q D := by
  have hpD : p ∈ K.positions D := by
    rw [K.positions_of_mem_support hP hD]
    exact mem_sdiff.2 ⟨hp, fun h => hpP (Sym2.mem_toFinset.1 h)⟩
  intro hout
  apply hout p hpD
  rw [h1 (K.isMatching_singleton hP) D hD p hpD]
  exact hq

/-- A *complementary pair* (Definition 3.7, ALG-015): a set `{a, b}` of complementary types,
possibly equal. -/
def IsComplementaryPair (e : Sym2 Ty) : Prop := ∃ a b, K.Compl a b ∧ e = s(a, b)

/-- The pairs of a configuration are complementary pairs of types. -/
theorem isComplementaryPair_edge {C : Conf} {P : Sym2 Pos} (hP : K.IsPair C P) :
    K.IsComplementaryPair (K.edge C P) := by
  induction P using Sym2.ind with
  | mk p q =>
    have hpq : p ≠ q := fun h => hP.1 (Sym2.mk_isDiag_iff.2 h)
    exact ⟨K.typ C p, K.typ C q, hP.2.2 p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q) hpq,
      rfl⟩

/-- **Lemma 5.5(2)** (ALG-046) for every set of types `q`: in a linear contraction system that
satisfies (C1), `cp_q D_m = D_m cp_q` if no complementary pair with a nonzero mark has a type in
`q`. -/
theorem projectTypes_weighted_comm (h1 : K.TypesKept) {q : Set Ty} {c : Sym2 Ty → k}
    (hc : ∀ e, K.IsComplementaryPair e → c e ≠ 0 → IsFree q e) :
    Commute (K.projectTypes q) (K.weighted c) := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hC : K.TypesOutside q C
  · rw [K.projectTypes_single_of_outside hC, weighted_single, map_sum]
    refine sum_congr rfl fun P hP => ?_
    rw [map_smul, K.projectTypes_eq_self fun D hD =>
      K.typesOutside_of_mem_support h1 ((K.mem_pairs).1 hP) hD hC]
  · rw [K.projectTypes_single_of_not_outside hC, map_zero, weighted_single, map_sum]
    refine sum_eq_zero fun P hP => ?_
    have hP' := (K.mem_pairs).1 hP
    by_cases hcP : c (K.edge C P) = 0
    · rw [hcP, zero_smul, map_zero]
    · simp only [TypesOutside, not_forall, not_not] at hC
      obtain ⟨p, hp, hq⟩ := hC
      have hpP : p ∉ P := fun hpP =>
        hc _ (K.isComplementaryPair_edge hP') hcP (K.typ C p) ((K.edge_mem_iff).2 ⟨p, hpP, rfl⟩) hq
      rw [map_smul, K.projectTypes_eq_zero fun D hD =>
        K.not_typesOutside_of_mem_support h1 hP' hD hp hpP hq, smul_zero]

/-- On the image of `cp_q`, `D_{m'} = D_{[no type in q] m'}`: a configuration with no type in `q`
has no pair with a type in `q`. No axiom is used. -/
theorem weighted_mul_projectTypes (q : Set Ty) (c : Sym2 Ty → k) :
    K.weighted c * K.projectTypes q = K.weighted (Selection.freeMarks q c) * K.projectTypes q := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hC : K.TypesOutside q C
  · rw [K.projectTypes_single_of_outside hC, weighted_single, weighted_single]
    refine sum_congr rfl fun P hP => ?_
    have hfree : IsFree q (K.edge C P) := by
      intro a ha haq
      obtain ⟨p, hp, rfl⟩ := (K.edge_mem_iff).1 ha
      exact hC p (((K.mem_pairs).1 hP).2.1 p hp) haq
    rw [Selection.freeMarks_of_isFree hfree]
  · rw [K.projectTypes_single_of_not_outside hC, map_zero, map_zero]

/-! ## The expectation of a selection -/

/-- The expectation `E_σ = cp_q e^{D_m}` of a selection `σ = (m, q)` (Definition 4.1, ALG-027),
on formal combinations of configurations. -/
noncomputable def selectionExpectation (σ : Selection k Ty) : Module.End k (Conf →₀ k) :=
  K.projectTypes σ.required * locExp (K.weighted σ.marks)

/-- **The core of the proof of Theorem 5.6(1)** (ALG-340): if `D_{m̃}` commutes with `D_m` and with
`cp_q`, where `m̃ = [no type in q] m'`, then `E_{σ'} E_σ = E_{σ·σ'}`. -/
theorem selectionExpectation_mul_of [CharZero k] {σ σ' : Selection k Ty}
    (hD : Commute (K.weighted (Selection.freeMarks σ.required σ'.marks)) (K.weighted σ.marks))
    (hp : Commute (K.weighted (Selection.freeMarks σ.required σ'.marks))
      (K.projectTypes σ.required)) :
    K.selectionExpectation σ' * K.selectionExpectation σ = K.selectionExpectation (σ * σ') := by
  rw [selectionExpectation, selectionExpectation, selectionExpectation,
    mul_locExp_mul_mul_locExp (K.locallyNilpotent_weighted _) (K.locallyNilpotent_weighted _)
      (K.locallyNilpotent_weighted _) (K.weighted_mul_projectTypes _ _) hp hD,
    projectTypes_mul_projectTypes, ← weighted_add, add_comm]
  rfl

/-- **Theorem 5.6(1)** (ALG-340) on formal combinations of configurations: under (C1) and (C4),
`E_{σ'} E_σ = E_{σ·σ'}`. -/
theorem selectionExpectation_mul [CharZero k] (h1 : K.TypesKept) (h4 : K.Staged)
    (σ σ' : Selection k Ty) :
    K.selectionExpectation σ' * K.selectionExpectation σ = K.selectionExpectation (σ * σ') :=
  K.selectionExpectation_mul_of (K.weighted_comm h1 h4 _ _)
    (K.projectTypes_weighted_comm h1 fun _ _ he => Selection.isFree_of_freeMarks_ne_zero he).symm

/-- `E_{(0,∅)} = id`, with no axiom. -/
theorem selectionExpectation_one : K.selectionExpectation (1 : Selection k Ty) = 1 := by
  rw [selectionExpectation, Selection.one_marks, Selection.one_required, weighted_zero,
    locExp_zero, projectTypes_empty, one_mul]

/-- Under (C2), every `E_σ` commutes with transport. -/
theorem selectionExpectation_equivariant (h2 : K.Natural) (σ : Selection k Ty) :
    Equivariant (Equiv.Perm Pos) (K.selectionExpectation σ) :=
  (K.projectTypes_equivariant _).mul
    (equivariant_locExp (K.weighted_equivariant h2 _) (K.locallyNilpotent_weighted _))

/-- `E_σ` on the formal combinations of classes of configurations, induced by (C2). -/
noncomputable def classSelectionExpectation (σ : Selection k Ty) :
    Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k) :=
  descend (Equiv.Perm Pos) (K.selectionExpectation σ)

theorem classSelectionExpectation_single_mk (h2 : K.Natural) (σ : Selection k Ty) (C : Conf) :
    K.classSelectionExpectation σ (Finsupp.single (Quotient.mk'' C) 1) =
      toOrbits (K.selectionExpectation σ (Finsupp.single C 1)) := by
  rw [← toOrbits_single, classSelectionExpectation,
    descend_toOrbits (K.selectionExpectation_equivariant h2 σ)]

/-- Under (C2), `E_σ` on the classes is `cp_q e^{D_m}` for the induced operators. -/
theorem classSelectionExpectation_eq (h2 : K.Natural) (σ : Selection k Ty) :
    K.classSelectionExpectation σ = descend (Equiv.Perm Pos) (K.projectTypes σ.required) *
      locExp (descend (Equiv.Perm Pos) (K.weighted σ.marks)) := by
  rw [classSelectionExpectation, selectionExpectation,
    descend_mul (K.projectTypes_equivariant _)
      (equivariant_locExp (K.weighted_equivariant h2 _) (K.locallyNilpotent_weighted _)),
    descend_locExp (K.weighted_equivariant h2 _) (K.locallyNilpotent_weighted _)]

theorem classSelectionExpectation_mul [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (σ σ' : Selection k Ty) :
    K.classSelectionExpectation σ' * K.classSelectionExpectation σ =
      K.classSelectionExpectation (σ * σ') := by
  rw [classSelectionExpectation, classSelectionExpectation, classSelectionExpectation,
    ← descend_mul (K.selectionExpectation_equivariant h2 σ')
      (K.selectionExpectation_equivariant h2 σ), K.selectionExpectation_mul h1 h4]

theorem classSelectionExpectation_one : K.classSelectionExpectation (1 : Selection k Ty) = 1 := by
  rw [classSelectionExpectation, selectionExpectation_one, descend_one]

/-- `E_σ` on the configuration algebra `Λ(𝕂)`. -/
noncomputable def algebraSelectionExpectation (σ : Selection k Ty) :
    Module.End k K.ClassAlgebra :=
  K.toAlgebraEnd (K.classSelectionExpectation σ)

/-- **Theorem 5.6(1)** (ALG-340) on `Λ(𝕂)`: under (C1), (C2) and (C4), `E_{σ'} E_σ = E_{σ·σ'}`. -/
theorem algebraSelectionExpectation_mul [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (σ σ' : Selection k Ty) :
    K.algebraSelectionExpectation σ' * K.algebraSelectionExpectation σ =
      K.algebraSelectionExpectation (σ * σ') := by
  rw [algebraSelectionExpectation, algebraSelectionExpectation, algebraSelectionExpectation,
    ← toAlgebraEnd_mul, K.classSelectionExpectation_mul h1 h2 h4]

/-- **Theorem 5.6(1)** (ALG-340) on `Λ(𝕂)`: `E_{(0,∅)} = id`, with no axiom. -/
theorem algebraSelectionExpectation_one :
    K.algebraSelectionExpectation (1 : Selection k Ty) = 1 := by
  rw [algebraSelectionExpectation, classSelectionExpectation_one, toAlgebraEnd_one]

/-! ## Restriction to a set of types -/

open Classical in
/-- The restriction `σ|_L` of a selection to a set of types `L` (Definition 5.4, ALG-045): it keeps
the marks of the complementary pairs with both types in `L`, and the required types in `L`. The
marks of the other pairs are `0`. -/
noncomputable def restriction (L : Set Ty) (σ : Selection k Ty) : Selection k Ty where
  marks e := if K.IsComplementaryPair e ∧ ∀ a ∈ e, a ∈ L then σ.marks e else 0
  required := σ.required ∩ L

theorem restriction_marks_mk {L : Set Ty} (σ : Selection k Ty) {a b : Ty} (hab : K.Compl a b)
    (ha : a ∈ L) (hb : b ∈ L) : (K.restriction L σ).marks s(a, b) = σ.marks s(a, b) :=
  ite_eq_left ⟨⟨a, b, hab, rfl⟩, fun x hx => by
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption⟩

theorem restriction_marks_of_not {L : Set Ty} (σ : Selection k Ty) {e : Sym2 Ty}
    (he : ¬ (K.IsComplementaryPair e ∧ ∀ a ∈ e, a ∈ L)) : (K.restriction L σ).marks e = 0 :=
  ite_eq_right he

theorem restriction_required (L : Set Ty) (σ : Selection k Ty) :
    (K.restriction L σ).required = σ.required ∩ L :=
  rfl

/-- `σ|_L = σ'|_L` exactly when the marks agree on the complementary pairs with both types in `L`
and the required types agree in `L`. -/
theorem restriction_eq_restriction_iff {L : Set Ty} {σ σ' : Selection k Ty} :
    K.restriction L σ = K.restriction L σ' ↔
      (∀ ⦃a b : Ty⦄, a ∈ L → b ∈ L → K.Compl a b → σ.marks s(a, b) = σ'.marks s(a, b)) ∧
        ∀ a ∈ L, (a ∈ σ.required ↔ a ∈ σ'.required) := by
  constructor
  · intro h
    refine ⟨fun a b ha hb hab => ?_, fun a ha => ?_⟩
    · rw [← K.restriction_marks_mk σ hab ha hb, ← K.restriction_marks_mk σ' hab ha hb, h]
    · have hr := Set.ext_iff.1 (congrArg Selection.required h) a
      rw [restriction_required, restriction_required] at hr
      exact ⟨fun hσ => (hr.1 ⟨hσ, ha⟩).1, fun hσ => (hr.2 ⟨hσ, ha⟩).1⟩
  · rintro ⟨hm, hr⟩
    refine Selection.ext (funext fun e => ?_) (Set.ext fun a => ?_)
    · by_cases he : K.IsComplementaryPair e ∧ ∀ a ∈ e, a ∈ L
      · obtain ⟨⟨a, b, hab, rfl⟩, hL⟩ := he
        have ha := hL a (Sym2.mem_mk_left a b)
        have hb := hL b (Sym2.mem_mk_right a b)
        rw [K.restriction_marks_mk σ hab ha hb, K.restriction_marks_mk σ' hab ha hb]
        exact hm ha hb hab
      · rw [K.restriction_marks_of_not σ he, K.restriction_marks_of_not σ' he]
    · rw [restriction_required, restriction_required, Set.mem_inter_iff, Set.mem_inter_iff]
      exact ⟨fun h => ⟨(hr a h.2).1 h.1, h.2⟩, fun h => ⟨(hr a h.2).2 h.1, h.2⟩⟩

/-! ## Theorem 5.6(3): restriction -/

theorem projectTypes_mem_supported_of {S : Conf → Prop} (q : Set Ty) {w : Conf →₀ k}
    (hw : w ∈ Finsupp.supported k k {D | S D}) :
    K.projectTypes q w ∈ Finsupp.supported k k {D | S D} := by
  rw [linearMap_apply_eq_sum, Finsupp.sum]
  refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_
  by_cases h : K.TypesOutside q D
  · rw [K.projectTypes_single_of_outside h]
    exact Finsupp.single_mem_supported k 1 (hw hD)
  · rw [K.projectTypes_single_of_not_outside h]
    exact Submodule.zero_mem _

/-- Under (C1), `E_σ` maps the combinations of configurations with types in `L` into themselves. -/
theorem selectionExpectation_mem_supported_typesIn (h1 : K.TypesKept) (σ : Selection k Ty)
    {L : Set Ty} {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    K.selectionExpectation σ w ∈ Finsupp.supported k k {D | K.TypesIn L D} := by
  rw [selectionExpectation, mul_apply_eq_comp]
  exact K.projectTypes_mem_supported_of _ (K.locExp_weighted_mem_supported h1 _ hw)

theorem classSelectionExpectation_mem_supported_typesIn (h1 : K.TypesKept) (σ : Selection k Ty)
    {L : Set Ty} {g : Orbits (Equiv.Perm Pos) Conf →₀ k}
    (hg : g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) :
    K.classSelectionExpectation σ g ∈
      Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out} := by
  rw [classSelectionExpectation, descend, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ ?_
  exact toOrbits_mem_supported (fun π C => K.typesIn_smul_iff π C)
    (K.selectionExpectation_mem_supported_typesIn h1 σ (Finsupp.single_mem_supported k 1 (hg hc)))

/-- **Theorem 5.6(3)** (ALG-340) on `Λ(𝕂)`, first claim: under (C1), `E_σ` maps `Λ_L` into
itself. -/
theorem algebraSelectionExpectation_mem_typedAlgebra (h1 : K.TypesKept) (σ : Selection k Ty)
    {L : Set Ty} {x : K.ClassAlgebra} (hx : x ∈ K.typedAlgebra L) :
    K.algebraSelectionExpectation σ x ∈ K.typedAlgebra L :=
  K.toAlgebraEnd_mem_supportedAlgebra
    (fun _ hg => K.classSelectionExpectation_mem_supported_typesIn h1 σ hg) hx

theorem marks_edge_eq_of_restriction_eq {L : Set Ty} {σ σ' : Selection k Ty}
    (h : K.restriction L σ = K.restriction L σ') {C : Conf} (hC : K.TypesIn L C) {P : Sym2 Pos}
    (hP : P ∈ K.pairs C) : σ.marks (K.edge C P) = σ'.marks (K.edge C P) := by
  have hP' := (K.mem_pairs).1 hP
  induction P using Sym2.ind with
  | mk p q =>
    have hpq : p ≠ q := fun h' => hP'.1 (by rw [h', Sym2.mk_isDiag_iff])
    have hc := hP'.2.2 p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q) hpq
    exact (K.restriction_eq_restriction_iff.1 h).1 (hC p (hP'.2.1 p (Sym2.mem_mk_left p q)))
      (hC q (hP'.2.1 q (Sym2.mem_mk_right p q))) hc

theorem projectTypes_eq_of_mem_supported {L q q' : Set Ty} (h : ∀ a ∈ L, (a ∈ q ↔ a ∈ q'))
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    K.projectTypes q w = K.projectTypes q' w := by
  rw [linearMap_apply_eq_sum (K.projectTypes q), linearMap_apply_eq_sum (K.projectTypes q')]
  refine Finsupp.sum_congr fun D hD => ?_
  have hL : K.TypesIn L D := hw hD
  have hiff : K.TypesOutside q D ↔ K.TypesOutside q' D :=
    ⟨fun h' p hp hq => h' p hp ((h _ (hL p hp)).2 hq),
      fun h' p hp hq => h' p hp ((h _ (hL p hp)).1 hq)⟩
  by_cases hk : K.TypesOutside q D
  · rw [K.projectTypes_single_of_outside hk, K.projectTypes_single_of_outside (hiff.1 hk)]
  · rw [K.projectTypes_single_of_not_outside hk,
      K.projectTypes_single_of_not_outside fun h' => hk (hiff.2 h')]

/-- Under (C1), `E_σ` depends on the combinations of configurations with types in `L` only on
`σ|_L`. -/
theorem selectionExpectation_eq_of_restriction_eq (h1 : K.TypesKept) {L : Set Ty}
    {σ σ' : Selection k Ty} (h : K.restriction L σ = K.restriction L σ') {w : Conf →₀ k}
    (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    K.selectionExpectation σ w = K.selectionExpectation σ' w := by
  rw [selectionExpectation, selectionExpectation, mul_apply_eq_comp, mul_apply_eq_comp,
    locExp_apply_congr (K.locallyNilpotent_weighted _) (K.locallyNilpotent_weighted _)
      fun n => K.weighted_pow_eq_of_mem_supported h1
        (fun C hC P hP => K.marks_edge_eq_of_restriction_eq h hC hP) n hw]
  exact K.projectTypes_eq_of_mem_supported (K.restriction_eq_restriction_iff.1 h).2
    (K.locExp_weighted_mem_supported h1 _ hw)

theorem classSelectionExpectation_eq_of_restriction_eq (h1 : K.TypesKept) {L : Set Ty}
    {σ σ' : Selection k Ty} (h : K.restriction L σ = K.restriction L σ')
    {g : Orbits (Equiv.Perm Pos) Conf →₀ k}
    (hg : g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) :
    K.classSelectionExpectation σ g = K.classSelectionExpectation σ' g := by
  rw [classSelectionExpectation, classSelectionExpectation, descend, descend,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun c hc => ?_
  rw [K.selectionExpectation_eq_of_restriction_eq h1 h (Finsupp.single_mem_supported k 1 (hg hc))]

/-- **Theorem 5.6(3)** (ALG-340) on `Λ(𝕂)`, second claim: under (C1), `E_σ` depends on `Λ_L` only
on `σ|_L`. -/
theorem algebraSelectionExpectation_eq_of_restriction_eq (h1 : K.TypesKept) {L : Set Ty}
    {σ σ' : Selection k Ty} (h : K.restriction L σ = K.restriction L σ') {x : K.ClassAlgebra}
    (hx : x ∈ K.typedAlgebra L) :
    K.algebraSelectionExpectation σ x = K.algebraSelectionExpectation σ' x :=
  K.toAlgebraEnd_eq_iff.2 (fun _ hg => K.classSelectionExpectation_eq_of_restriction_eq h1 h hg)
    x hx

/-- On a configuration on at most one position, `E_σ` is `cp_q`. -/
theorem selectionExpectation_single_of_card_le_one {C : Conf} (h : (K.positions C).card ≤ 1)
    (σ : Selection k Ty) :
    K.selectionExpectation σ (Finsupp.single C 1) =
      K.projectTypes σ.required (Finsupp.single C 1) := by
  rw [selectionExpectation, mul_apply_eq_comp,
    locExp_apply_of_apply_eq_zero (K.locallyNilpotent_weighted _) (K.weighted_single_eq_zero h _)]

/-- On a configuration `C` on two positions `p` and `q` of complementary types,
`E_σ C = cp_q C + m{typ p, typ q} C/{p,q}`: a configuration on no position has no type to
require. -/
theorem selectionExpectation_single_of_pair {C : Conf} {p q : Pos} (hpq : p ≠ q)
    (hC : K.positions C = {p, q}) (hc : K.Compl (K.typ C p) (K.typ C q)) (σ : Selection k Ty) :
    K.selectionExpectation σ (Finsupp.single C 1) =
      K.projectTypes σ.required (Finsupp.single C 1) +
        σ.marks s(K.typ C p, K.typ C q) • K.contract C {s(p, q)} := by
  have hpairs := K.pairs_eq_singleton hpq hC hc
  have hD : ∀ D ∈ (K.contract C {s(p, q)}).support, K.positions D = ∅ := fun D hD =>
    K.positions_eq_empty_of_two_positions hpq hC hc hD
  have h1st : K.weighted σ.marks (Finsupp.single C 1) =
      σ.marks s(K.typ C p, K.typ C q) • K.contract C {s(p, q)} := by
    rw [weighted_single, hpairs, sum_singleton]
    rfl
  have h2nd : K.weighted σ.marks (K.contract C {s(p, q)}) = 0 := by
    rw [linearMap_apply_eq_sum]
    refine sum_eq_zero fun D hD' => ?_
    dsimp only
    rw [K.weighted_single_eq_zero (by rw [hD D hD', card_empty]; omega), smul_zero]
  have hsq : (K.weighted σ.marks ^ 2) (Finsupp.single C 1) = 0 := by
    rw [pow_two, mul_apply_eq_comp, h1st, map_smul, h2nd, smul_zero]
  rw [selectionExpectation, mul_apply_eq_comp, locExp_apply (K.locallyNilpotent_weighted _) hsq]
  simp only [expSum, sum_range_succ, sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, one_apply_eq_self]
  rw [h1st, map_add, map_smul, K.projectTypes_eq_self fun D hD' =>
    K.typesOutside_of_positions_eq_empty (hD D hD') _]

/-- **Theorem 5.6(3), necessity** (ALG-340), on the classes: in a linear contraction system that
satisfies (C2) and (R), if `E_σ = E_{σ'}` on `Λ_L`, then `σ|_L = σ'|_L`. Configurations on one
position give the required types in `L`, and configurations on two positions with a nonzero
contraction give the marks. -/
theorem restriction_eq_of_classSelectionExpectation_eq (h2 : K.Natural) (hR : K.Realised)
    {L : Set Ty} {σ σ' : Selection k Ty}
    (h : ∀ g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out},
      K.classSelectionExpectation σ g = K.classSelectionExpectation σ' g) :
    K.restriction L σ = K.restriction L σ' := by
  classical
  have hreq : ∀ a ∈ L, (a ∈ σ.required ↔ a ∈ σ'.required) := by
    intro a ha
    obtain ⟨C, p, hC, rfl⟩ := hR.1 a
    have htypes : K.TypesIn L C := by
      intro x hx
      rw [hC, mem_singleton] at hx
      rw [hx]
      exact ha
    have hmem := Finsupp.single_mem_supported k (1 : k)
      (s := {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) (a := Quotient.mk'' C)
      ((out_mk_iff (fun π C => K.typesIn_smul_iff π C) C).2 htypes)
    have hcard : (K.positions C).card ≤ 1 := by rw [hC, card_singleton]
    have hout : ∀ q : Set Ty, K.TypesOutside q C ↔ K.typ C p ∉ q := by
      intro q
      constructor
      · intro h'
        exact h' p (by rw [hC]; exact mem_singleton_self p)
      · intro h' x hx
        rw [hC, mem_singleton] at hx
        rw [hx]
        exact h'
    have hval : ∀ τ : Selection k Ty, K.classSelectionExpectation τ
        (Finsupp.single (Quotient.mk'' C) 1) =
          if K.typ C p ∈ τ.required then 0 else Finsupp.single (Quotient.mk'' C) 1 := by
      intro τ
      rw [K.classSelectionExpectation_single_mk h2,
        K.selectionExpectation_single_of_card_le_one hcard]
      by_cases hτ : K.typ C p ∈ τ.required
      · rw [ite_eq_left hτ, K.projectTypes_single_of_not_outside fun h' => (hout _).1 h' hτ,
          map_zero]
      · rw [ite_eq_right hτ, K.projectTypes_single_of_outside ((hout _).2 hτ), toOrbits_single]
    have heq := h _ hmem
    rw [hval, hval] at heq
    have hne : Finsupp.single (Quotient.mk'' C : Orbits (Equiv.Perm Pos) Conf) (1 : k) ≠ 0 :=
      Finsupp.single_ne_zero.2 one_ne_zero
    by_cases hm : K.typ C p ∈ σ.required <;> by_cases hm' : K.typ C p ∈ σ'.required
    · exact iff_of_true hm hm'
    · rw [ite_eq_left hm, ite_eq_right hm'] at heq
      exact absurd heq.symm hne
    · rw [ite_eq_right hm, ite_eq_left hm'] at heq
      exact absurd heq hne
    · exact iff_of_false hm hm'
  refine K.restriction_eq_restriction_iff.2 ⟨fun a b ha hb hab => ?_, hreq⟩
  obtain ⟨C, p, q, hpq, hC, rfl, rfl, hne⟩ := hR.2 hab
  have htypes : K.TypesIn L C := by
    intro x hx
    rw [hC, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hmem := Finsupp.single_mem_supported k (1 : k)
    (s := {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) (a := Quotient.mk'' C)
    ((out_mk_iff (fun π C => K.typesIn_smul_iff π C) C).2 htypes)
  have heq := h _ hmem
  rw [K.classSelectionExpectation_single_mk h2, K.classSelectionExpectation_single_mk h2,
    K.selectionExpectation_single_of_pair hpq hC hab,
    K.selectionExpectation_single_of_pair hpq hC hab,
    K.projectTypes_eq_of_mem_supported hreq (Finsupp.single_mem_supported k 1 htypes),
    map_add, map_add, map_smul, map_smul, add_right_inj, ← sub_eq_zero, ← sub_smul,
    smul_eq_zero] at heq
  rcases heq with heq | heq
  · exact sub_eq_zero.1 heq
  · exact absurd heq
      (K.toOrbits_ne_zero hne fun D hD => K.positions_eq_empty_of_two_positions hpq hC hab hD)

/-! ## The selections of sets of symbols -/

/-- The selection `(B, R)` of a set of symbols `B` relative to a requirement set `R`
(Definition 4.1, ALG-027): the mark `1` on the sets of at most two types whose symbol lies in `B`,
among them the complementary pairs on `B`, the only marks that the operators read, and `0` on the
others; and the required types `R ∩ 𝕋_B`. -/
noncomputable def selectionOn (B : Set Sym) (R : Set Ty) : Selection k Ty :=
  ⟨{e | K.EdgeOn B e}.indicator 1, R ∩ K.typesOn B⟩

theorem selectionOn_marks (B : Set Sym) (R : Set Ty) :
    (K.selectionOn B R).marks = {e | K.EdgeOn B e}.indicator 1 :=
  rfl

theorem selectionOn_required (B : Set Sym) (R : Set Ty) :
    (K.selectionOn B R).required = R ∩ K.typesOn B :=
  rfl

/-- `E_{B,R} = E_{(B,R)}` on formal combinations of configurations (Definition 4.1, ALG-027). -/
theorem expectation_indicator_eq_selectionExpectation (R : Set Ty) (B : Set Sym) :
    K.expectation R (B.indicator 1) B = K.selectionExpectation (K.selectionOn B R) := by
  rw [expectation_indicator, project_eq_projectTypes]
  rfl

/-- `E_{B,R} = E_{(B,R)}` on `Λ(𝕂)` (Definition 4.1, ALG-027). -/
theorem algebraExpectation_eq_algebraSelectionExpectation (R : Set Ty) (B : Set Sym) :
    K.algebraExpectation R B = K.algebraSelectionExpectation (K.selectionOn B R) := by
  rw [← algebraExpectationAt_indicator, algebraExpectationAt, classExpectation,
    expectation_indicator_eq_selectionExpectation]
  rfl

/-- **Theorem 5.6(3), necessity** (ALG-340), on `Λ(𝕂)`: in a linear contraction system that
satisfies (C2) and (R), if `E_σ = E_{σ'}` on `Λ_L`, then `σ|_L = σ'|_L`. -/
theorem restriction_eq_of_algebraSelectionExpectation_eq (h2 : K.Natural) (hR : K.Realised)
    {L : Set Ty} {σ σ' : Selection k Ty}
    (h : ∀ x ∈ K.typedAlgebra L,
      K.algebraSelectionExpectation σ x = K.algebraSelectionExpectation σ' x) :
    K.restriction L σ = K.restriction L σ' :=
  K.restriction_eq_of_classSelectionExpectation_eq h2 hR (K.toAlgebraEnd_eq_iff.1 h)

/-- **Theorem 5.6(3)** (ALG-340) on `Λ(𝕂)`: under (C1), (C2) and (R), `E_σ = E_{σ'}` on `Λ_L`
exactly when `σ|_L = σ'|_L`. -/
theorem algebraSelectionExpectation_eq_iff (h1 : K.TypesKept) (h2 : K.Natural) (hR : K.Realised)
    {L : Set Ty} {σ σ' : Selection k Ty} :
    (∀ x ∈ K.typedAlgebra L,
      K.algebraSelectionExpectation σ x = K.algebraSelectionExpectation σ' x) ↔
      K.restriction L σ = K.restriction L σ' :=
  ⟨K.restriction_eq_of_algebraSelectionExpectation_eq h2 hR,
    fun h _ hx => K.algebraSelectionExpectation_eq_of_restriction_eq h1 h hx⟩

/-! ## Corollary 5.10: two requirement sets -/

/-- The symbol of a complementary pair is that of either of its types. -/
theorem edgeSymbol_mk {a b : Ty} (hab : K.Compl a b) : K.edgeSymbol s(a, b) = K.sym a := by
  classical
  simp [edgeSymbol, Sym2.lift_mk, K.sym_eq hab]

open Classical in
theorem indicator_edgeOn_eq {e : Sym2 Ty} {f : Sym} (h : K.edgeSymbol e = some f) (X : Set Sym) :
    {e | K.EdgeOn X e}.indicator (1 : Sym2 Ty → k) e = if f ∈ X then 1 else 0 := by
  by_cases hX : f ∈ X
  · rw [Set.indicator_of_mem ((K.edgeOn_iff h X).2 hX), ite_eq_left hX, Pi.one_apply]
  · rw [Set.indicator_of_notMem (fun h' => hX ((K.edgeOn_iff h X).1 h')), ite_eq_right hX]

theorem mem_typesOn_diff_iff {A B : Set Sym} {a : Ty} :
    a ∈ K.typesOn (A \ B) ↔ a ∈ K.typesOn A ∧ a ∉ K.typesOn B := by
  constructor
  · rintro ⟨f, ⟨hA, hB⟩, hf⟩
    refine ⟨⟨f, hA, hf⟩, fun ⟨g, hg, hg'⟩ => hB ?_⟩
    rwa [Option.some_injective _ (hf.symm.trans hg')]
  · rintro ⟨⟨f, hA, hf⟩, hB⟩
    exact ⟨f, ⟨hA, fun hfB => hB ⟨f, hfB, hf⟩⟩, hf⟩

/-- On a complementary pair `{a, b}`, the composite `(A, R₁) · (B, R₂)` and the selection
`(A ∪ B, R₂)` have one mark exactly when the pair has a type in `R₁` if it lies on `A ∩ B`. -/
theorem marks_mul_selectionOn_eq_iff {A B : Set Sym} {R₁ R₂ : Set Ty} {a b : Ty}
    (hab : K.Compl a b) :
    (K.selectionOn A R₁ * K.selectionOn B R₂).marks s(a, b) =
        (K.selectionOn (A ∪ B) R₂).marks s(a, b) ↔
      (K.IsEdge (A ∩ B) a b → a ∈ R₁ ∨ b ∈ R₁) := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (K.isSome_sym hab)
  have hfb : K.sym b = some f := (K.sym_eq hab).symm.trans hf
  have hsym : K.edgeSymbol s(a, b) = some f := (K.edgeSymbol_mk hab).trans hf
  have hedge : K.IsEdge (A ∩ B) a b ↔ f ∈ A ∧ f ∈ B := by
    constructor
    · rintro ⟨-, g, hg, hga⟩
      rw [hf, Option.some_inj] at hga
      rw [hga]
      exact hg
    · intro h
      exact ⟨hab, f, h, hf⟩
  have hfree : IsFree (R₁ ∩ K.typesOn A) s(a, b) ↔ ¬ (f ∈ A ∧ (a ∈ R₁ ∨ b ∈ R₁)) := by
    constructor
    · rintro h ⟨hA, hR | hR⟩
      · exact h a (Sym2.mem_mk_left a b) ⟨hR, (K.mem_typesOn_iff hf A).2 hA⟩
      · exact h b (Sym2.mem_mk_right a b) ⟨hR, (K.mem_typesOn_iff hfb A).2 hA⟩
    · intro h x hx hxq
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact h ⟨(K.mem_typesOn_iff hf A).1 hxq.2, Or.inl hxq.1⟩
      · exact h ⟨(K.mem_typesOn_iff hfb A).1 hxq.2, Or.inr hxq.1⟩
  rw [Selection.mul_marks, Pi.add_apply, selectionOn_required, selectionOn_marks,
    selectionOn_marks, selectionOn_marks, K.indicator_edgeOn_eq hsym, K.indicator_edgeOn_eq hsym,
    hedge]
  by_cases hF : IsFree (R₁ ∩ K.typesOn A) s(a, b)
  · rw [Selection.freeMarks_of_isFree hF, K.indicator_edgeOn_eq hsym]
    by_cases hA : f ∈ A
    · have hR : ¬ (a ∈ R₁ ∨ b ∈ R₁) := fun hR => hfree.1 hF ⟨hA, hR⟩
      by_cases hB : f ∈ B
      · simp [hA, hB, hR]
      · simp [hA, hB]
    · by_cases hB : f ∈ B <;> simp [hA, hB]
  · rw [Selection.freeMarks_of_not_isFree hF]
    have hR : f ∈ A ∧ (a ∈ R₁ ∨ b ∈ R₁) := not_not.1 (mt hfree.2 hF)
    simp [hR.1, hR.2]

/-- The composite `(A, R₁) · (B, R₂)` and the selection `(A ∪ B, R₂)` require the same types in
`L` exactly when `R₁ ∩ 𝕋_A ∩ L ⊆ R₂` and `R₂ ∩ 𝕋_{A∖B} ∩ L ⊆ R₁`. -/
theorem required_mul_selectionOn_iff {A B : Set Sym} {R₁ R₂ L : Set Ty} :
    (∀ a ∈ L, (a ∈ (K.selectionOn A R₁ * K.selectionOn B R₂).required ↔
        a ∈ (K.selectionOn (A ∪ B) R₂).required)) ↔
      R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁ := by
  simp only [Selection.mul_required, selectionOn_required, K.typesOn_union, Set.mem_union,
    Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun a ha => ((h a ha.2).1 (Or.inl ha.1)).1, fun a ha => ?_⟩
    obtain ⟨⟨haR, haAB⟩, haL⟩ := ha
    obtain ⟨haA, haB⟩ := K.mem_typesOn_diff_iff.1 haAB
    rcases (h a haL).2 ⟨haR, Or.inl haA⟩ with h' | h'
    · exact h'.1
    · exact absurd h'.2 haB
  · rintro ⟨h₁, h₂⟩ a haL
    constructor
    · rintro (⟨haR, haA⟩ | ⟨haR, haB⟩)
      · exact ⟨h₁ ⟨⟨haR, haA⟩, haL⟩, Or.inl haA⟩
      · exact ⟨haR, Or.inr haB⟩
    · rintro ⟨haR, haA | haB⟩
      · by_cases haB : a ∈ K.typesOn B
        · exact Or.inr ⟨haR, haB⟩
        · exact Or.inl ⟨h₂ ⟨⟨haR, K.mem_typesOn_diff_iff.2 ⟨haA, haB⟩⟩, haL⟩, haA⟩
      · exact Or.inr ⟨haR, haB⟩

/-- **Corollary 5.10, the comparison of selections** (ALG-341): the composite `(A, R₁) · (B, R₂)`
and `(A ∪ B, R₂)` restrict to `L` alike exactly when (a) `R₁ ∩ 𝕋_A ∩ L ⊆ R₂` and
`R₂ ∩ 𝕋_{A∖B} ∩ L ⊆ R₁`, and (b) `L` is in the covering regime for `A ∩ B` and `R₁`. -/
theorem restriction_selectionOn_mul_eq_iff {A B : Set Sym} {R₁ R₂ L : Set Ty} :
    K.restriction L (K.selectionOn A R₁ * K.selectionOn B R₂) =
        K.restriction L (K.selectionOn (A ∪ B) R₂) ↔
      (R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁) ∧
        K.Covering L (A ∩ B) R₁ :=
  K.restriction_eq_restriction_iff.trans (and_comm.trans (and_congr K.required_mul_selectionOn_iff
    ⟨fun h _ _ ha hb hedge => (K.marks_mul_selectionOn_eq_iff hedge.1).1 (h ha hb hedge.1) hedge,
      fun h _ _ ha hb hab => (K.marks_mul_selectionOn_eq_iff hab).2 (h ha hb)⟩))

/-- **Corollary 5.10** (ALG-341): the composite `(A, R₁) · (B, R₂)` marks twice the pairs on
`A ∩ B` with no type in `R₁`. -/
theorem marks_selectionOn_mul_selectionOn_of_isFree {A B : Set Sym} {R₁ R₂ : Set Ty}
    {e : Sym2 Ty} (hA : K.EdgeOn A e) (hB : K.EdgeOn B e) (he : IsFree R₁ e) :
    (K.selectionOn A R₁ * K.selectionOn B R₂).marks e = 2 := by
  rw [Selection.mul_marks, Pi.add_apply, selectionOn_required,
    Selection.freeMarks_of_isFree (q := R₁ ∩ K.typesOn A) fun a ha haq => he a ha haq.1,
    selectionOn_marks, selectionOn_marks,
    Set.indicator_of_mem (show e ∈ {e | K.EdgeOn A e} from hA),
    Set.indicator_of_mem (show e ∈ {e | K.EdgeOn B e} from hB), Pi.one_apply, one_add_one_eq_two]

/-- **Corollary 5.10, the composite** (ALG-341) on `Λ(𝕂)`: under (C1), (C2) and (C4),
`E_{B,R₂} E_{A,R₁} = E_σ` for `σ := (A, R₁) · (B, R₂)`. -/
theorem algebraExpectation_mul_algebraExpectation [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (A B : Set Sym) (R₁ R₂ : Set Ty) :
    K.algebraExpectation R₂ B * K.algebraExpectation R₁ A =
      K.algebraSelectionExpectation (K.selectionOn A R₁ * K.selectionOn B R₂) := by
  rw [algebraExpectation_eq_algebraSelectionExpectation,
    algebraExpectation_eq_algebraSelectionExpectation, K.algebraSelectionExpectation_mul h1 h2 h4]

/-! ## Theorem 5.6(2): when the selection law holds -/

/-- The marks of `σ` lie on the complementary pairs, as in the selections of Definition 4.1. -/
def MarksOnPairs {M : Type*} [Zero M] (σ : Selection M Ty) : Prop :=
  ∀ e, σ.marks e ≠ 0 → K.IsComplementaryPair e

theorem marksOnPairs_indicator_mk {M : Type*} [Zero M] [One M] {e : Sym2 Ty}
    (he : K.IsComplementaryPair e) (q : Set Ty) :
    K.MarksOnPairs (⟨Set.indicator {e} 1, q⟩ : Selection M Ty) := fun e' h => by
  by_cases h' : e' ∈ ({e} : Set (Sym2 Ty))
  · rwa [Set.mem_singleton_iff.1 h']
  · exact absurd (Set.indicator_of_notMem h' _) h

theorem marksOnPairs_zero_mk {M : Type*} [Zero M] (q : Set Ty) :
    K.MarksOnPairs (⟨0, q⟩ : Selection M Ty) := fun _ h => (h rfl).elim

/-- The number of positions of the configurations of a class. -/
noncomputable def classGrade (c : Orbits (Equiv.Perm Pos) Conf) : ℕ := (K.positions c.out).card

theorem card_positions_smul (π : Equiv.Perm Pos) (C : Conf) :
    (K.positions (π • C)).card = (K.positions C).card := by
  rw [K.positions_smul, Finset.card_map]

/-- Every contraction of one pair removes two positions. -/
theorem weighted_single_mem_supported (c : Sym2 Ty → k) (C : Conf) :
    K.weighted c (Finsupp.single C 1) ∈
      Finsupp.supported k k {D | (K.positions D).card + 2 = (K.positions C).card} := by
  rw [weighted_single]
  refine Submodule.sum_mem _ fun P hP => Submodule.smul_mem _ _ fun D hD => ?_
  exact K.card_positions_of_mem_support ((K.mem_pairs).1 hP) hD

/-- On the classes, `D_c` lowers the number of positions by `2`. -/
theorem lowersBy_descend_weighted (c : Sym2 Ty → k) :
    LowersBy K.classGrade (descend (Equiv.Perm Pos) (K.weighted c)) 2 := fun x => by
  rw [descend_single, one_smul]
  exact toOrbits_mem_supported (P := fun D => (K.positions D).card + 2 = (K.positions x.out).card)
    (fun π C => by simp only [K.card_positions_smul]) (K.weighted_single_mem_supported c x.out)

/-- On the classes, `cp_q` keeps the number of positions. -/
theorem lowersBy_descend_projectTypes (q : Set Ty) :
    LowersBy K.classGrade (descend (Equiv.Perm Pos) (K.projectTypes q)) 0 := fun x => by
  rw [descend_single, one_smul]
  by_cases h : K.TypesOutside q x.out
  · rw [K.projectTypes_single_of_outside h, toOrbits_single, Quotient.out_eq']
    exact Finsupp.single_mem_supported k 1 (show K.classGrade x + 0 = K.classGrade x from rfl)
  · rw [K.projectTypes_single_of_not_outside h, map_zero]
    exact Submodule.zero_mem _

theorem locallyNilpotent_descend_weighted (h2 : K.Natural) (c : Sym2 Ty → k) :
    LocallyNilpotent (descend (Equiv.Perm Pos) (K.weighted c)) :=
  locallyNilpotent_descend (K.weighted_equivariant h2 c) (K.locallyNilpotent_weighted c)

theorem weighted_indicator_single_eq_zero {C : Conf} {e : Sym2 Ty}
    (he : ∀ P ∈ K.pairs C, K.edge C P ≠ e) :
    K.weighted (Set.indicator {e} (1 : Sym2 Ty → k)) (Finsupp.single C 1) = 0 := by
  rw [weighted_single]
  exact Finset.sum_eq_zero fun P hP => by
    rw [Set.indicator_of_notMem (fun h => he P hP h), zero_smul]

/-- `D_e = 0` when `e` is not a complementary pair. -/
theorem weighted_indicator_eq_zero {e : Sym2 Ty} (he : ¬ K.IsComplementaryPair e) :
    K.weighted (Set.indicator {e} (1 : Sym2 Ty → k)) = 0 :=
  linearMap_ext_single fun C => by
    rw [LinearMap.zero_apply]
    exact K.weighted_indicator_single_eq_zero fun P hP h => he (by
      rw [← h]
      exact K.isComplementaryPair_edge ((K.mem_pairs).1 hP))

/-- On a configuration, `D_c` is the finite sum of the operators `D_e` of its pairs, with the
factors `c e`. -/
theorem weighted_single_eq_sum (c : Sym2 Ty → k) (C : Conf) {S : Finset (Sym2 Ty)}
    (hS : ∀ P ∈ K.pairs C, K.edge C P ∈ S) :
    K.weighted c (Finsupp.single C 1) =
      ∑ e ∈ S, c e • K.weighted (Set.indicator {e} 1) (Finsupp.single C 1) := by
  simp only [weighted_single, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_eq_single_of_mem (K.edge C P) (hS P hP) fun e _ he => by
      rw [Set.indicator_of_notMem (fun h => he (Set.mem_singleton_iff.1 h).symm), mul_zero],
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]

/-- On the classes, the operators `D_c` are a locally finite sum of the operators `D_e`. -/
theorem isLocallyFiniteSum_descend_weighted :
    IsLocallyFiniteSum (fun c : Sym2 Ty → k => descend (Equiv.Perm Pos) (K.weighted c))
      (fun e => descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e} 1))) := by
  classical
  intro v
  have hmem : ∀ x ∈ v.support, ∀ P ∈ K.pairs x.out,
      K.edge x.out P ∈ v.support.biUnion fun x => (K.pairs x.out).image (K.edge x.out) :=
    fun x hx P hP => Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨P, hP, rfl⟩⟩
  refine ⟨v.support.biUnion fun x => (K.pairs x.out).image (K.edge x.out), fun e he => ?_,
    fun c => ?_⟩
  · dsimp only
    rw [descend, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [K.weighted_indicator_single_eq_zero (C := x.out) (e := e) fun P hP h => he (by
      rw [← h]
      exact hmem x hx P hP), map_zero, smul_zero]
  · dsimp only
    simp only [descend, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [K.weighted_single_eq_sum c x.out (hmem x hx), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_comm]

theorem classSelectionExpectation_mk_empty (h2 : K.Natural) (m : Sym2 Ty → k) :
    K.classSelectionExpectation ⟨m, ∅⟩ = locExp (descend (Equiv.Perm Pos) (K.weighted m)) := by
  rw [K.classSelectionExpectation_eq h2]
  dsimp only
  rw [projectTypes_empty, descend_one, one_mul]

theorem classSelectionExpectation_zero_mk (h2 : K.Natural) (q : Set Ty) :
    K.classSelectionExpectation ⟨0, q⟩ = descend (Equiv.Perm Pos) (K.projectTypes q) := by
  rw [K.classSelectionExpectation_eq h2]
  dsimp only
  rw [weighted_zero, descend_zero, locExp_zero, mul_one]

/-- **Theorem 5.6(2), sufficiency** (ALG-340), on the classes: in a linear contraction system
that satisfies (C2), if the operators `D_e` of the complementary pairs commute with each other,
and `cp_q D_e = D_e cp_q` whenever no type of `e` lies in `q`, then `E_{σ'} E_σ = E_{σ·σ'}` for
all selections. -/
theorem classSelectionExpectation_mul_of_commute [CharZero k] (h2 : K.Natural)
    (hD : ∀ e e', K.IsComplementaryPair e → K.IsComplementaryPair e' →
      Commute (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e} 1)))
        (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e'} 1))))
    (hp : ∀ (q : Set Ty) (e : Sym2 Ty), K.IsComplementaryPair e → IsFree q e →
      Commute (descend (Equiv.Perm Pos) (K.projectTypes q))
        (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e} 1))))
    (σ σ' : Selection k Ty) :
    K.classSelectionExpectation σ' * K.classSelectionExpectation σ =
      K.classSelectionExpectation (σ * σ') := by
  have hT : ∀ e e' : Sym2 Ty,
      Commute (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e} 1)))
        (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e'} (1 : Sym2 Ty → k)))) := by
    intro e e'
    by_cases he : K.IsComplementaryPair e
    · by_cases he' : K.IsComplementaryPair e'
      · exact hD e e' he he'
      · rw [K.weighted_indicator_eq_zero he', descend_zero]
        exact Commute.zero_right _
    · rw [K.weighted_indicator_eq_zero he, descend_zero]
      exact Commute.zero_left _
  have hDD : Commute
      (descend (Equiv.Perm Pos) (K.weighted (Selection.freeMarks σ.required σ'.marks)))
      (descend (Equiv.Perm Pos) (K.weighted σ.marks)) :=
    K.isLocallyFiniteSum_descend_weighted.commute hT _ _
  have hpD : Commute
      (descend (Equiv.Perm Pos) (K.weighted (Selection.freeMarks σ.required σ'.marks)))
      (descend (Equiv.Perm Pos) (K.projectTypes σ.required)) := by
    refine (K.isLocallyFiniteSum_descend_weighted.commute_of _ fun e he => ?_).symm
    by_cases hc : K.IsComplementaryPair e
    · exact hp _ e hc (Selection.isFree_of_freeMarks_ne_zero he)
    · rw [K.weighted_indicator_eq_zero hc, descend_zero]
      exact Commute.zero_right _
  have hXp : descend (Equiv.Perm Pos) (K.weighted σ'.marks) *
      descend (Equiv.Perm Pos) (K.projectTypes σ.required) =
        descend (Equiv.Perm Pos) (K.weighted (Selection.freeMarks σ.required σ'.marks)) *
          descend (Equiv.Perm Pos) (K.projectTypes σ.required) := by
    rw [← descend_mul (K.weighted_equivariant h2 _) (K.projectTypes_equivariant _),
      ← descend_mul (K.weighted_equivariant h2 _) (K.projectTypes_equivariant _),
      K.weighted_mul_projectTypes σ.required σ'.marks]
  rw [K.classSelectionExpectation_eq h2, K.classSelectionExpectation_eq h2,
    K.classSelectionExpectation_eq h2, Selection.mul_marks, Selection.mul_required,
    mul_locExp_mul_mul_locExp (K.locallyNilpotent_descend_weighted h2 _)
      (K.locallyNilpotent_descend_weighted h2 _) (K.locallyNilpotent_descend_weighted h2 _)
      hXp hpD hDD,
    ← descend_mul (K.projectTypes_equivariant _) (K.projectTypes_equivariant _),
    projectTypes_mul_projectTypes, ← descend_add, ← weighted_add,
    add_comm (Selection.freeMarks σ.required σ'.marks)]

/-- **Theorem 5.6(2), necessity, first part** (ALG-340), on the classes: if the law holds for
`(1_e, ∅)` and `(1_{e'}, ∅)` in both orders, then `D_e` and `D_{e'}` commute. The proof reads the
part of `e^{D_{e'}} e^{D_e} = e^{D_e} e^{D_{e'}}` that lowers the number of positions by `4`. -/
theorem commute_weighted_of_classSelectionExpectation_mul (h2 : K.Natural) (e e' : Sym2 Ty)
    (h : K.classSelectionExpectation ⟨Set.indicator {e'} 1, ∅⟩ *
          K.classSelectionExpectation ⟨Set.indicator {e} (1 : Sym2 Ty → k), ∅⟩ =
        K.classSelectionExpectation
          ((⟨Set.indicator {e} 1, ∅⟩ : Selection k Ty) * ⟨Set.indicator {e'} 1, ∅⟩))
    (h' : K.classSelectionExpectation ⟨Set.indicator {e} 1, ∅⟩ *
          K.classSelectionExpectation ⟨Set.indicator {e'} (1 : Sym2 Ty → k), ∅⟩ =
        K.classSelectionExpectation
          ((⟨Set.indicator {e'} 1, ∅⟩ : Selection k Ty) * ⟨Set.indicator {e} 1, ∅⟩)) :
    Commute (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e} 1)))
      (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e'} (1 : Sym2 Ty → k)))) := by
  rw [Selection.indicator_mk_mul_indicator_mk, K.classSelectionExpectation_mk_empty h2,
    K.classSelectionExpectation_mk_empty h2, K.classSelectionExpectation_mk_empty h2] at h h'
  rw [add_comm (Set.indicator {e'} (1 : Sym2 Ty → k)), ← h] at h'
  exact commute_of_locExp_mul_locExp (K.lowersBy_descend_weighted _)
    (K.locallyNilpotent_descend_weighted h2 _) (K.lowersBy_descend_weighted _)
    (K.locallyNilpotent_descend_weighted h2 _) h'

/-- **Theorem 5.6(2), necessity, second part** (ALG-340), on the classes: if the law holds for
`(0, q)` and `(1_e, ∅)`, with no type of `e` in `q`, then `cp_q D_e = D_e cp_q`. The proof reads
the part of `e^{D_e} cp_q = cp_q e^{D_e}` that lowers the number of positions by `2`. -/
theorem commute_projectTypes_of_classSelectionExpectation_mul (h2 : K.Natural) {q : Set Ty}
    {e : Sym2 Ty} (he : IsFree q e)
    (h : K.classSelectionExpectation ⟨Set.indicator {e} 1, ∅⟩ *
          K.classSelectionExpectation ⟨(0 : Sym2 Ty → k), q⟩ =
        K.classSelectionExpectation ((⟨0, q⟩ : Selection k Ty) * ⟨Set.indicator {e} 1, ∅⟩)) :
    Commute (descend (Equiv.Perm Pos) (K.projectTypes q))
      (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e} (1 : Sym2 Ty → k)))) := by
  rw [Selection.zero_mk_mul_indicator_mk he, K.classSelectionExpectation_mk_empty h2,
    K.classSelectionExpectation_zero_mk h2, K.classSelectionExpectation_eq h2] at h
  exact (commute_of_locExp_mul (K.lowersBy_descend_weighted _)
    (K.locallyNilpotent_descend_weighted h2 _) (K.lowersBy_descend_projectTypes q) h).symm

/-- **Theorem 5.6(2)** (ALG-340) on the classes: in a linear contraction system that satisfies
(C2), `E_{σ'} E_σ = E_{σ·σ'}` holds for all selections, with marks in `k` on the complementary
pairs, exactly when the operators `D_e` of the marks `1` on one complementary pair `e` commute with
each other, and `cp_q D_e = D_e cp_q` for every set of types `q` and every complementary pair `e`
with no type in `q`. -/
theorem classSelectionExpectation_mul_iff [CharZero k] (h2 : K.Natural) :
    (∀ σ σ' : Selection k Ty, K.MarksOnPairs σ → K.MarksOnPairs σ' →
        K.classSelectionExpectation σ' * K.classSelectionExpectation σ =
          K.classSelectionExpectation (σ * σ')) ↔
      (∀ e e', K.IsComplementaryPair e → K.IsComplementaryPair e' →
          Commute (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e} 1)))
            (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e'} 1)))) ∧
        ∀ (q : Set Ty) (e : Sym2 Ty), K.IsComplementaryPair e → IsFree q e →
          Commute (descend (Equiv.Perm Pos) (K.projectTypes q))
            (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e} 1))) := by
  refine ⟨fun h => ⟨fun e e' he he' => ?_, fun q e he hq => ?_⟩,
    fun h σ σ' _ _ => K.classSelectionExpectation_mul_of_commute h2 h.1 h.2 σ σ'⟩
  · exact K.commute_weighted_of_classSelectionExpectation_mul h2 e e'
      (h _ _ (K.marksOnPairs_indicator_mk he ∅) (K.marksOnPairs_indicator_mk he' ∅))
      (h _ _ (K.marksOnPairs_indicator_mk he' ∅) (K.marksOnPairs_indicator_mk he ∅))
  · exact K.commute_projectTypes_of_classSelectionExpectation_mul h2 hq
      (h _ _ (K.marksOnPairs_zero_mk q) (K.marksOnPairs_indicator_mk he ∅))

/-- **Theorem 5.6(2) with marks in `ℕ`** (ALG-340), on the classes. -/
theorem classSelectionExpectation_castMarks_mul_iff [CharZero k] (h2 : K.Natural) :
    (∀ σ σ' : Selection ℕ Ty, K.MarksOnPairs σ → K.MarksOnPairs σ' →
        K.classSelectionExpectation (Selection.castMarks k σ') *
          K.classSelectionExpectation (Selection.castMarks k σ) =
            K.classSelectionExpectation (Selection.castMarks k (σ * σ'))) ↔
      (∀ e e', K.IsComplementaryPair e → K.IsComplementaryPair e' →
          Commute (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e} 1)))
            (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e'} (1 : Sym2 Ty → k))))) ∧
        ∀ (q : Set Ty) (e : Sym2 Ty), K.IsComplementaryPair e → IsFree q e →
          Commute (descend (Equiv.Perm Pos) (K.projectTypes q))
            (descend (Equiv.Perm Pos) (K.weighted (Set.indicator {e} (1 : Sym2 Ty → k)))) := by
  refine ⟨fun h => ⟨fun e e' he he' => ?_, fun q e he hq => ?_⟩, fun h σ σ' _ _ => by
    rw [Selection.castMarks_mul, K.classSelectionExpectation_mul_of_commute h2 h.1 h.2]⟩
  · have h1 := h _ _ (K.marksOnPairs_indicator_mk he ∅) (K.marksOnPairs_indicator_mk he' ∅)
    have h1' := h _ _ (K.marksOnPairs_indicator_mk he' ∅) (K.marksOnPairs_indicator_mk he ∅)
    rw [Selection.castMarks_mul, Selection.castMarks_indicator_mk,
      Selection.castMarks_indicator_mk] at h1 h1'
    exact K.commute_weighted_of_classSelectionExpectation_mul h2 e e' h1 h1'
  · have h1 := h _ _ (K.marksOnPairs_zero_mk q) (K.marksOnPairs_indicator_mk he ∅)
    rw [Selection.castMarks_mul, Selection.castMarks_indicator_mk,
      Selection.castMarks_zero_mk] at h1
    exact K.commute_projectTypes_of_classSelectionExpectation_mul h2 hq h1

/-- An operator on the formal combinations of classes is determined by its operator on `Λ(𝕂)`:
`toAlgebraEnd_eq_iff` on all classes. -/
theorem toAlgebraEnd_injective : Function.Injective K.toAlgebraEnd := fun T T' h =>
  LinearMap.ext fun g => (K.toAlgebraEnd_eq_iff (s := Set.univ)).1
    (fun x _ => LinearMap.congr_fun h x) g (by rw [Finsupp.supported_univ]; exact Submodule.mem_top)

theorem commute_toAlgebraEnd_iff {T T' : Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k)} :
    Commute (K.toAlgebraEnd T) (K.toAlgebraEnd T') ↔ Commute T T' := by
  show K.toAlgebraEnd T * K.toAlgebraEnd T' = K.toAlgebraEnd T' * K.toAlgebraEnd T ↔
    T * T' = T' * T
  rw [← toAlgebraEnd_mul, ← toAlgebraEnd_mul, K.toAlgebraEnd_injective.eq_iff]

/-- **Lemma 5.5(2)** (ALG-046) on `Λ(𝕂)`, for every set of types `q`: in a linear contraction
system that satisfies (C1) and (C2), `cp_q D_m = D_m cp_q` if no complementary pair with a nonzero
mark has a type in `q`. -/
theorem commute_algebraProjectTypes_classWeighted (h1 : K.TypesKept) (h2 : K.Natural)
    {q : Set Ty} {c : Sym2 Ty → k} (hc : ∀ e, K.IsComplementaryPair e → c e ≠ 0 → IsFree q e) :
    Commute (K.toAlgebraEnd (descend (Equiv.Perm Pos) (K.projectTypes q))) (K.classWeighted c) :=
  K.commute_toAlgebraEnd_iff.2 (commute_descend (K.projectTypes_equivariant q)
    (K.weighted_equivariant h2 c) (K.projectTypes_weighted_comm h1 hc))

theorem algebraSelectionExpectation_mul_eq_iff (σ σ' σ'' : Selection k Ty) :
    K.algebraSelectionExpectation σ' * K.algebraSelectionExpectation σ =
        K.algebraSelectionExpectation σ'' ↔
      K.classSelectionExpectation σ' * K.classSelectionExpectation σ =
        K.classSelectionExpectation σ'' := by
  rw [algebraSelectionExpectation, algebraSelectionExpectation, algebraSelectionExpectation,
    ← toAlgebraEnd_mul, K.toAlgebraEnd_injective.eq_iff]

/-- **Theorem 5.6(2)** (ALG-340) on `Λ(𝕂)`: in a linear contraction system that satisfies (C2),
`E_{σ'} E_σ = E_{σ·σ'}` holds for all selections, with marks in `k` on the complementary pairs,
exactly when the operators `D_e` on `Λ(𝕂)` of the complementary pairs commute with each other,
and `cp_q D_e = D_e cp_q` on `Λ(𝕂)` for every set of types `q` and every complementary pair `e`
with no type in `q`. -/
theorem algebraSelectionExpectation_mul_iff [CharZero k] (h2 : K.Natural) :
    (∀ σ σ' : Selection k Ty, K.MarksOnPairs σ → K.MarksOnPairs σ' →
        K.algebraSelectionExpectation σ' * K.algebraSelectionExpectation σ =
          K.algebraSelectionExpectation (σ * σ')) ↔
      (∀ e e', K.IsComplementaryPair e → K.IsComplementaryPair e' →
          Commute (K.classWeighted (Set.indicator {e} 1))
            (K.classWeighted (Set.indicator {e'} 1))) ∧
        ∀ (q : Set Ty) (e : Sym2 Ty), K.IsComplementaryPair e → IsFree q e →
          Commute (K.toAlgebraEnd (descend (Equiv.Perm Pos) (K.projectTypes q)))
            (K.classWeighted (Set.indicator {e} 1)) := by
  simp only [K.algebraSelectionExpectation_mul_eq_iff]
  exact (K.classSelectionExpectation_mul_iff h2).trans
    (and_congr (forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
      imp_congr_right fun _ => K.commute_toAlgebraEnd_iff.symm)
      (forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
        imp_congr_right fun _ => K.commute_toAlgebraEnd_iff.symm))

/-- **Theorem 5.6(2) with marks in `ℕ`** (ALG-340) on `Λ(𝕂)`. -/
theorem algebraSelectionExpectation_castMarks_mul_iff [CharZero k] (h2 : K.Natural) :
    (∀ σ σ' : Selection ℕ Ty, K.MarksOnPairs σ → K.MarksOnPairs σ' →
        K.algebraSelectionExpectation (Selection.castMarks k σ') *
          K.algebraSelectionExpectation (Selection.castMarks k σ) =
            K.algebraSelectionExpectation (Selection.castMarks k (σ * σ'))) ↔
      (∀ e e', K.IsComplementaryPair e → K.IsComplementaryPair e' →
          Commute (K.classWeighted (Set.indicator {e} 1))
            (K.classWeighted (Set.indicator {e'} 1))) ∧
        ∀ (q : Set Ty) (e : Sym2 Ty), K.IsComplementaryPair e → IsFree q e →
          Commute (K.toAlgebraEnd (descend (Equiv.Perm Pos) (K.projectTypes q)))
            (K.classWeighted (Set.indicator {e} 1)) := by
  simp only [K.algebraSelectionExpectation_mul_eq_iff]
  exact (K.classSelectionExpectation_castMarks_mul_iff h2).trans
    (and_congr (forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
      imp_congr_right fun _ => K.commute_toAlgebraEnd_iff.symm)
      (forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
        imp_congr_right fun _ => K.commute_toAlgebraEnd_iff.symm))

/-! ## On the series -/

section Series

variable [Infinite Pos]

/-- **Theorem 5.6(1)** (ALG-340) on the series `Λ(𝕂)[[z]]`: under (C1), (C2) and (C4),
`E_{σ'} E_σ = E_{σ·σ'}`, the operators applied coefficientwise. -/
theorem coefficientwise_algebraSelectionExpectation_comp [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (σ σ' : Selection k Ty) (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraSelectionExpectation σ')
        (coefficientwise (K.algebraSelectionExpectation σ) F) =
      coefficientwise (K.algebraSelectionExpectation (σ * σ')) F := by
  rw [← coefficientwise_mul, K.algebraSelectionExpectation_mul h1 h2 h4]

/-- **Theorem 5.6(1)** (ALG-340) on the series `Λ(𝕂)[[z]]`: `E_{(0,∅)}` is the identity. -/
theorem coefficientwise_algebraSelectionExpectation_one (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraSelectionExpectation (1 : Selection k Ty)) F = F := by
  rw [algebraSelectionExpectation_one, coefficientwise_one]

/-- **Theorem 5.6(3)** (ALG-340) on the series: under (C1), `E_σ` maps `Λ_L[[z]]` into itself. -/
theorem coefficientwise_algebraSelectionExpectation_mem (h1 : K.TypesKept) (σ : Selection k Ty)
    {L : Set Ty} {F : PowerSeries K.ClassAlgebra} (hF : F ∈ seriesIn (K.typedAlgebra L)) :
    coefficientwise (K.algebraSelectionExpectation σ) F ∈ seriesIn (K.typedAlgebra L) :=
  coefficientwise_mem_seriesIn
    (fun _ hx => K.algebraSelectionExpectation_mem_typedAlgebra h1 σ hx) hF

/-- **Theorem 5.6(3)** (ALG-340) on the series: under (C1), `E_σ` depends on `Λ_L[[z]]` only on
`σ|_L`. -/
theorem coefficientwise_algebraSelectionExpectation_eq_of_restriction_eq (h1 : K.TypesKept)
    {L : Set Ty} {σ σ' : Selection k Ty} (h : K.restriction L σ = K.restriction L σ')
    {F : PowerSeries K.ClassAlgebra} (hF : F ∈ seriesIn (K.typedAlgebra L)) :
    coefficientwise (K.algebraSelectionExpectation σ) F =
      coefficientwise (K.algebraSelectionExpectation σ') F :=
  coefficientwise_eq_iff.2 (fun _ hx => K.algebraSelectionExpectation_eq_of_restriction_eq h1 h hx)
    F hF

/-- **Theorem 5.6(3), necessity** (ALG-340) on the series: under (C2) and (R), `E_σ = E_{σ'}` on
`Λ_L[[z]]` only if `σ|_L = σ'|_L`. -/
theorem restriction_eq_of_coefficientwise_eq (h2 : K.Natural) (hR : K.Realised) {L : Set Ty}
    {σ σ' : Selection k Ty}
    (h : ∀ F ∈ seriesIn (K.typedAlgebra L), coefficientwise (K.algebraSelectionExpectation σ) F =
      coefficientwise (K.algebraSelectionExpectation σ') F) :
    K.restriction L σ = K.restriction L σ' :=
  K.restriction_eq_of_algebraSelectionExpectation_eq h2 hR (coefficientwise_eq_iff.1 h)

/-- **Theorem 5.6(3)** (ALG-340) on the series: under (C1), (C2) and (R), `E_σ = E_{σ'}` on
`Λ_L[[z]]` exactly when `σ|_L = σ'|_L`. -/
theorem coefficientwise_algebraSelectionExpectation_eq_iff (h1 : K.TypesKept) (h2 : K.Natural)
    (hR : K.Realised) {L : Set Ty} {σ σ' : Selection k Ty} :
    (∀ F ∈ seriesIn (K.typedAlgebra L), coefficientwise (K.algebraSelectionExpectation σ) F =
        coefficientwise (K.algebraSelectionExpectation σ') F) ↔
      K.restriction L σ = K.restriction L σ' :=
  ⟨K.restriction_eq_of_coefficientwise_eq h2 hR,
    fun h _ hF => K.coefficientwise_algebraSelectionExpectation_eq_of_restriction_eq h1 h hF⟩

/-- **Corollary 5.10, the composite** (ALG-341) on the series: under (C1), (C2) and (C4),
`E_{B,R₂} E_{A,R₁} = E_σ` for `σ := (A, R₁) · (B, R₂)`, coefficientwise. -/
theorem coefficientwise_algebraExpectation_comp_eq_selection [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (A B : Set Sym) (R₁ R₂ : Set Ty)
    (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraExpectation R₂ B) (coefficientwise (K.algebraExpectation R₁ A) F) =
      coefficientwise (K.algebraSelectionExpectation (K.selectionOn A R₁ * K.selectionOn B R₂))
        F := by
  rw [← coefficientwise_mul, K.algebraExpectation_mul_algebraExpectation h1 h2 h4]

/-- **Corollary 5.10** (ALG-341) on the series: under (C1), (C2) and (C4),
`E_{B,R₂} E_{A,R₁} = E_{A ∪ B,R₂}` on `Λ_L[[z]]` if (a) `R₁ ∩ 𝕋_A ∩ L ⊆ R₂` and
`R₂ ∩ 𝕋_{A∖B} ∩ L ⊆ R₁`, and (b) `L` is in the covering regime for `A ∩ B` and `R₁`. -/
theorem coefficientwise_algebraExpectation_comp_eq_of [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) {A B : Set Sym} {R₁ R₂ L : Set Ty}
    (ha : R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁)
    (hb : K.Covering L (A ∩ B) R₁) {F : PowerSeries K.ClassAlgebra}
    (hF : F ∈ seriesIn (K.typedAlgebra L)) :
    coefficientwise (K.algebraExpectation R₂ B) (coefficientwise (K.algebraExpectation R₁ A) F) =
      coefficientwise (K.algebraExpectation R₂ (A ∪ B)) F := by
  rw [K.coefficientwise_algebraExpectation_comp_eq_selection h1 h2 h4,
    algebraExpectation_eq_algebraSelectionExpectation]
  exact K.coefficientwise_algebraSelectionExpectation_eq_of_restriction_eq h1
    (K.restriction_selectionOn_mul_eq_iff.2 ⟨ha, hb⟩) hF

/-- **Corollary 5.10** (ALG-341) on the series, both directions: in a linear contraction system
that satisfies (C1), (C2), (C4) and (R), `E_{B,R₂} E_{A,R₁} = E_{A ∪ B,R₂}` on `Λ_L[[z]]` exactly
when (a) and (b) hold. -/
theorem coefficientwise_algebraExpectation_comp_eq_iff [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (hR : K.Realised) {A B : Set Sym} {R₁ R₂ L : Set Ty} :
    (∀ F ∈ seriesIn (K.typedAlgebra L),
      coefficientwise (K.algebraExpectation R₂ B) (coefficientwise (K.algebraExpectation R₁ A) F) =
        coefficientwise (K.algebraExpectation R₂ (A ∪ B)) F) ↔
      (R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁) ∧
        K.Covering L (A ∩ B) R₁ := by
  refine ⟨fun h => K.restriction_selectionOn_mul_eq_iff.1
    (K.restriction_eq_of_coefficientwise_eq h2 hR fun F hF => ?_),
    fun h _ hF => K.coefficientwise_algebraExpectation_comp_eq_of h1 h2 h4 h.1 h.2 hF⟩
  rw [← K.coefficientwise_algebraExpectation_comp_eq_selection h1 h2 h4,
    ← algebraExpectation_eq_algebraSelectionExpectation]
  exact h F hF

/-- An operator on `Λ(𝕂)` is determined by its action, coefficientwise, on the series:
`coefficientwise_eq_iff` on all of `Λ(𝕂)`. -/
theorem coefficientwise_injective {T T' : Module.End k K.ClassAlgebra}
    (h : ∀ F : PowerSeries K.ClassAlgebra, coefficientwise T F = coefficientwise T' F) :
    T = T' :=
  LinearMap.ext fun x => (coefficientwise_eq_iff (V := ⊤)).1 (fun F _ => h F) x Submodule.mem_top

/-- **Theorem 5.6(2)** (ALG-340) on the series `Λ(𝕂)[[z]]`, the operators applied
coefficientwise. -/
theorem coefficientwise_algebraSelectionExpectation_comp_iff [CharZero k] (h2 : K.Natural) :
    (∀ σ σ' : Selection k Ty, K.MarksOnPairs σ → K.MarksOnPairs σ' →
      ∀ F : PowerSeries K.ClassAlgebra,
        coefficientwise (K.algebraSelectionExpectation σ')
            (coefficientwise (K.algebraSelectionExpectation σ) F) =
          coefficientwise (K.algebraSelectionExpectation (σ * σ')) F) ↔
      (∀ e e', K.IsComplementaryPair e → K.IsComplementaryPair e' →
          Commute (K.classWeighted (Set.indicator {e} 1))
            (K.classWeighted (Set.indicator {e'} 1))) ∧
        ∀ (q : Set Ty) (e : Sym2 Ty), K.IsComplementaryPair e → IsFree q e →
          Commute (K.toAlgebraEnd (descend (Equiv.Perm Pos) (K.projectTypes q)))
            (K.classWeighted (Set.indicator {e} 1)) := by
  rw [← K.algebraSelectionExpectation_mul_iff h2]
  exact ⟨fun h σ σ' hσ hσ' => K.coefficientwise_injective fun F => by
      rw [coefficientwise_mul]
      exact h σ σ' hσ hσ' F,
    fun h σ σ' hσ hσ' F => by rw [← coefficientwise_mul, h σ σ' hσ hσ']⟩

/-- **Theorem 5.6(2) with marks in `ℕ`** (ALG-340) on the series `Λ(𝕂)[[z]]`. -/
theorem coefficientwise_algebraSelectionExpectation_castMarks_comp_iff [CharZero k]
    (h2 : K.Natural) :
    (∀ σ σ' : Selection ℕ Ty, K.MarksOnPairs σ → K.MarksOnPairs σ' →
      ∀ F : PowerSeries K.ClassAlgebra,
        coefficientwise (K.algebraSelectionExpectation (Selection.castMarks k σ'))
            (coefficientwise (K.algebraSelectionExpectation (Selection.castMarks k σ)) F) =
          coefficientwise (K.algebraSelectionExpectation (Selection.castMarks k (σ * σ'))) F) ↔
      (∀ e e', K.IsComplementaryPair e → K.IsComplementaryPair e' →
          Commute (K.classWeighted (Set.indicator {e} 1))
            (K.classWeighted (Set.indicator {e'} 1))) ∧
        ∀ (q : Set Ty) (e : Sym2 Ty), K.IsComplementaryPair e → IsFree q e →
          Commute (K.toAlgebraEnd (descend (Equiv.Perm Pos) (K.projectTypes q)))
            (K.classWeighted (Set.indicator {e} 1)) := by
  rw [← K.algebraSelectionExpectation_castMarks_mul_iff h2]
  exact ⟨fun h σ σ' hσ hσ' => K.coefficientwise_injective fun F => by
      rw [coefficientwise_mul]
      exact h σ σ' hσ hσ' F,
    fun h σ σ' hσ hσ' F => by rw [← coefficientwise_mul, h σ σ' hσ hσ']⟩

/-! ### Lemma 5.5 on the configuration algebra and on its series -/

/-- Two operators that commute on `Λ(𝕂)` commute coefficientwise on its series. -/
theorem coefficientwise_comm_of_commute {T T' : Module.End k K.ClassAlgebra} (h : Commute T T')
    (F : PowerSeries K.ClassAlgebra) :
    coefficientwise T (coefficientwise T' F) = coefficientwise T' (coefficientwise T F) := by
  rw [← coefficientwise_mul, ← coefficientwise_mul, h.eq]

/-- **Lemma 5.5(1)** (ALG-046) on the series `Λ(𝕂)[[z]]`: in a linear contraction system that
satisfies (C1), (C2) and (C4), `D_m D_{m'} = D_{m'} D_m` for marks `m` and `m'` in the field, the
operators applied coefficientwise. `D_B`, `D^forced_B` and `D^free_τ` are such operators, with
the marks `1` on the pairs on `B` (`classContraction_eq_classWeighted`), the marks
`forcedWeight R B` and the marks `freeWeight R τ` (`forced`, `free`), so any two of them
commute. -/
theorem coefficientwise_classWeighted_comm (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (c c' : Sym2 Ty → k) (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.classWeighted c) (coefficientwise (K.classWeighted c') F) =
      coefficientwise (K.classWeighted c') (coefficientwise (K.classWeighted c) F) :=
  K.coefficientwise_comm_of_commute (K.commute_classWeighted h1 h2 h4 c c') F

/-- **Lemma 5.5(2)** (ALG-046) on the series `Λ(𝕂)[[z]]`: in a linear contraction system that
satisfies (C1) and (C2), `cp_q D_m = D_m cp_q` for a set of types `q` if no complementary pair with
a nonzero mark has a type in `q`, the operators applied coefficientwise. -/
theorem coefficientwise_projectTypes_classWeighted_comm (h1 : K.TypesKept) (h2 : K.Natural)
    {q : Set Ty} {c : Sym2 Ty → k} (hc : ∀ e, K.IsComplementaryPair e → c e ≠ 0 → IsFree q e)
    (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.toAlgebraEnd (descend (Equiv.Perm Pos) (K.projectTypes q)))
        (coefficientwise (K.classWeighted c) F) =
      coefficientwise (K.classWeighted c)
        (coefficientwise (K.toAlgebraEnd (descend (Equiv.Perm Pos) (K.projectTypes q))) F) :=
  K.coefficientwise_comm_of_commute (K.commute_algebraProjectTypes_classWeighted h1 h2 hc) F

/-- `cp_{B,R} = cp_{R ∩ 𝕋_B}` on `Λ(𝕂)` (Definition 3.7, ALG-015): `classProject R B` is the
projection of the set of types `R ∩ 𝕋_B`, read in classes. No axiom is used. -/
theorem classProject_eq_toAlgebraEnd (R : Set Ty) (B : Set Sym) :
    (K.classProject R B).toLinearMap =
      K.toAlgebraEnd (descend (Equiv.Perm Pos) (K.projectTypes (R ∩ K.typesOn B))) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨w, rfl⟩ := K.toClassAlgebra_surjective x
  rw [AlgHom.toLinearMap_apply, classProject_toClassAlgebra, project_eq_projectTypes]
  change MonoidAlgebra.ofCoeff (M := K.Classes)
      (toOrbits (G := Equiv.Perm Pos) (K.projectTypes (R ∩ K.typesOn B) w)) =
    MonoidAlgebra.ofCoeff (M := K.Classes)
      (descend (Equiv.Perm Pos) (K.projectTypes (R ∩ K.typesOn B)) (toOrbits w))
  rw [descend_toOrbits (K.projectTypes_equivariant _)]

omit [Infinite Pos] in
/-- A complementary pair whose symbol lies outside `B` has no type in `R ∩ 𝕋_B`. -/
theorem isFree_inter_typesOn_of_not_edgeOn {e : Sym2 Ty} (he : K.IsComplementaryPair e)
    {B : Set Sym} (hB : ¬ K.EdgeOn B e) (R : Set Ty) : IsFree (R ∩ K.typesOn B) e := by
  obtain ⟨a, b, hab, rfl⟩ := he
  rintro x hx ⟨-, f, hf, hxf⟩
  refine hB ⟨f, hf, ?_⟩
  rw [K.edgeSymbol_mk hab]
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact hxf
  · rw [K.sym_eq hab]
    exact hxf

/-- **Lemma 5.5, the closing sentence** (ALG-046) on `Λ(𝕂)`, for `D_Φ`: in a linear contraction
system that satisfies (C1) and (C2), `cp_{B,R}` commutes with `D_Φ` if every complementary pair in
`Φ` is free or has its symbol outside `B`. -/
theorem commute_classProject_selected (h1 : K.TypesKept) (h2 : K.Natural) {R : Set Ty}
    {B : Set Sym} {Φ : Set (Sym2 Ty)}
    (hΦ : ∀ e ∈ Φ, K.IsComplementaryPair e → IsFree R e ∨ ¬ K.EdgeOn B e) :
    Commute (K.classProject R B).toLinearMap (K.classWeighted (Φ.indicator 1)) := by
  rw [classProject_eq_toAlgebraEnd]
  refine K.commute_algebraProjectTypes_classWeighted h1 h2 fun e he hc => ?_
  have heΦ : e ∈ Φ := by
    by_contra h
    exact hc (Set.indicator_of_notMem h _)
  rcases hΦ e heΦ he with hfree | hB
  · exact fun a ha haq => hfree a ha haq.1
  · exact K.isFree_inter_typesOn_of_not_edgeOn he hB R

/-- **Lemma 5.5, the closing sentence** (ALG-046) on `Λ(𝕂)`, for `D^free_τ`: in a linear
contraction system that satisfies (C1) and (C2), `cp_{B,R}` commutes with `D^free_τ`, also on the
symbols of `B`, since a free pair has no type in `R`. -/
theorem commute_classProject_freeWeight (h1 : K.TypesKept) (h2 : K.Natural) (R : Set Ty)
    (B : Set Sym) (τ : Sym → k) :
    Commute (K.classProject R B).toLinearMap (K.classWeighted (K.freeWeight R τ)) := by
  classical
  rw [classProject_eq_toAlgebraEnd]
  refine K.commute_algebraProjectTypes_classWeighted h1 h2 fun e _ hc => ?_
  have hfree : IsFree R e := by
    by_contra h
    exact hc (by rw [freeWeight, ite_eq_right h])
  exact fun a ha haq => hfree a ha haq.1

/-- **Lemma 5.5, the closing sentence** (ALG-046) on the series `Λ(𝕂)[[z]]`, for `D_Φ`: under
(C1) and (C2), `cp_{B,R}` commutes coefficientwise with `D_Φ` if every complementary pair in `Φ` is
free or has its symbol outside `B`. -/
theorem coefficientwise_classProject_selected_comm (h1 : K.TypesKept) (h2 : K.Natural)
    {R : Set Ty} {B : Set Sym} {Φ : Set (Sym2 Ty)}
    (hΦ : ∀ e ∈ Φ, K.IsComplementaryPair e → IsFree R e ∨ ¬ K.EdgeOn B e)
    (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.classProject R B).toLinearMap
        (coefficientwise (K.classWeighted (Φ.indicator 1)) F) =
      coefficientwise (K.classWeighted (Φ.indicator 1))
        (coefficientwise (K.classProject R B).toLinearMap F) :=
  K.coefficientwise_comm_of_commute (K.commute_classProject_selected h1 h2 hΦ) F

/-- **Lemma 5.5, the closing sentence** (ALG-046) on the series `Λ(𝕂)[[z]]`, for `D^free_τ`: under
(C1) and (C2), `cp_{B,R}` commutes coefficientwise with `D^free_τ`, also on the symbols of `B`. -/
theorem coefficientwise_classProject_freeWeight_comm (h1 : K.TypesKept) (h2 : K.Natural)
    (R : Set Ty) (B : Set Sym) (τ : Sym → k) (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.classProject R B).toLinearMap
        (coefficientwise (K.classWeighted (K.freeWeight R τ)) F) =
      coefficientwise (K.classWeighted (K.freeWeight R τ))
        (coefficientwise (K.classProject R B).toLinearMap F) :=
  K.coefficientwise_comm_of_commute (K.commute_classProject_freeWeight h1 h2 R B τ) F

end Series

end LinearContractionSystem

end Contraction
