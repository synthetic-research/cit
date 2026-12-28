import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import TranscendentalSyntaxMathlib.ContractionSystems.ContractionFlow

/-!
# Part (1) of the contraction flow holds exactly when the operators `D_{{f}}` commute

Paper II (Algebra) at main c21fa109, Theorem 4.18 (ALG-038), part (1), and the paragraph after it:
part (1) uses that the operators `D_{{f}}` commute, which they do "under (C1) and (C4)"
(Proposition 3.13(1), ALG-020), and part (1) for all vectors makes them commute. The parameter
vectors `τ` take values in the field, and `D_τ` is `paramContraction τ`.

* `flowAt_smul_flowAt_smul_iff`: for locally nilpotent operators `T`, `T'` and `T + T'` that send
  `1` to `0`, on a commutative algebra over a field of characteristic zero,
  `Φ_{sT}(Φ_{sT'}(S)) = Φ_{sT+sT'}(S)` for all scalars `s` and all `S` without constant term exactly
  when `T` and `T'` commute. The converse reads the coefficient of `z` at `S = z x`, which is
  `e^{sT} e^{sT'} x = e^{s(T+T')} x` (`coeff_one_flowAt`), and then the coefficient of `s²` of
  this identity between polynomials in `s`, which is `(T T' - T' T) x / 2`
  (`commute_of_locExp_smul_mul_locExp_smul`, `eq_zero_of_forall_sum_pow_smul_eq_zero`).
* `exists_finset_paramContraction_congr`: `D_τ x` reads `τ` on finitely many symbols, which makes
  "a finite sum on each configuration" (the paragraph before Theorem 4.18) precise; and
  `commute_paramContraction_iff`: the `D_τ` commute exactly when the `D_{{f}}` commute pairwise.
  No axiom is used.
* `paramFlow_paramFlow_iff`: in a linear contraction system that satisfies (C2), Theorem 4.18(1),
  `Φ_τ(Φ_{τ'}(S)) = Φ_{τ+τ'}(S)` for all parameter vectors `τ` and `τ'`, holds exactly when the
  `D_{{f}}` commute pairwise. With one symbol it holds under (C2) alone
  (`paramFlow_paramFlow_of_subsingleton`).
* `PairContractionsCommute`: contractions along two disjoint pairs *exchange*,
  `(C/P)/Q = (C/Q)/P`. (C4) implies it (`pairContractionsCommute_of_staged`), and with (C1) it is
  all that Lemma 5.5(1) (ALG-046) and Proposition 3.13(1) (ALG-020) use
  (`weighted_comm_of_pairContractionsCommute`, `commute_classWeighted_of_pairContractionsCommute`).
  So Theorem 4.18(1) holds under (C1), (C2) and exchange
  (`paramFlow_paramFlow_of_pairContractionsCommute`). A system with (C1)–(C3) and exchange but not
  (C4) is in `TranscendentalSyntaxMathlib/ContractionSystems/SignedSets.lean`.

The package declarations used are `LocallyNilpotent`, `pow_apply_eq_zero_of_le`, `expSum`,
`locExp` and `locExp_apply` (`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`);
`seriesExp`, `seriesLog`, `coeff_seriesExp`, `coeff_seriesLog` and `constantCoeff_seriesExp`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`); `coefficientwise` and
`coeff_coefficientwise` (`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`);
`flowAt`, `flowAt_flowAt`, `constantCoeff_flowAt`, `constantCoeff_coefficientwise_locExp`,
`LocallyNilpotent.smul` and `commute_conj`
(`TranscendentalSyntaxMathlib/ContractionSystems/FlowOperators.lean`); `LinearContractionSystem`,
`IsPair`, `IsMatching`, `TypesKept`, `Natural`, `Staged`, `contractLinear`,
`contractLinear_single` and `linearMap_apply_eq_sum`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `pairs`, `mem_pairs`,
`edge`, `edgeSymbol`, `pairs_of_mem_support`, `edge_of_mem_support`, `weighted`,
`weighted_single` and `linearMap_ext_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `commute_descend`
and `weighted_equivariant` (`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`);
`ClassAlgebra` and `rep` (`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`);
`classContraction` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`);
and `classWeighted`, `classWeighted_single`, `paramWeight`, `paramWeight_of_edgeSymbol_eq_some`,
`paramContraction` with `paramContraction_indicator`, `paramContraction_add`,
`paramContraction_smul`, `paramContraction_zero` and `paramContraction_one`,
`locallyNilpotent_paramContraction` and `paramFlow`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`). No core declaration is
used.
-/

namespace Contraction

open Finset PowerSeries MultiplicityOperators

section Regroup

variable {M : Type*} [AddCommMonoid M]

/-- A double sum over `i < a` and `j < b` regrouped by `i + j`, for terms that vanish when `i ≥ a`
or `j ≥ b`. -/
theorem sum_range_sum_antidiagonal_eq (g : ℕ → ℕ → M) {a b : ℕ}
    (hga : ∀ i j, a ≤ i → g i j = 0) (hgb : ∀ i j, b ≤ j → g i j = 0) :
    ∑ n ∈ range (a + b), ∑ m ∈ antidiagonal n, g m.1 m.2 =
      ∑ i ∈ range a, ∑ j ∈ range b, g i j := by
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g i j)]
  rw [sum_range_diag_flip (a + b) g, ← sum_range_add_sum_Ico _ (Nat.le_add_right a b)]
  rw [sum_eq_zero (s := Ico a (a + b)) fun i hi => sum_eq_zero fun j _ =>
    hga i j (mem_Ico.1 hi).1, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← sum_range_add_sum_Ico _ (by omega : b ≤ a + b - i),
    sum_eq_zero (s := Ico b (a + b - i)) fun j hj => hgb i j (mem_Ico.1 hj).1, add_zero]

end Regroup

section Vanishing

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- A polynomial in one scalar with coefficients in a vector space, zero at every value of the
scalar in an infinite field, has zero coefficients. -/
theorem eq_zero_of_forall_sum_pow_smul_eq_zero [Infinite k] {v : ℕ → V} {d : ℕ}
    (h : ∀ s : k, ∑ n ∈ range d, s ^ n • v n = 0) {n : ℕ} (hn : n < d) : v n = 0 := by
  classical
  refine (Module.forall_dual_apply_eq_zero_iff k (v n)).1 fun φ => ?_
  let p : Polynomial k := ∑ m ∈ range d, Polynomial.C (φ (v m)) * Polynomial.X ^ m
  have hp : p = 0 := Polynomial.funext fun s => by
    have hs := congrArg φ (h s)
    rw [map_sum, map_zero] at hs
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    rw [← hs]
    refine sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hc := congrArg (fun q : Polynomial k => q.coeff n) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rwa [sum_ite_eq, ite_eq_left (mem_range.2 hn)] at hc

end Vanishing

section Commutation

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- `e^{s T} x` as a polynomial in `s`, up to any degree `n` with `Tⁿ x = 0`. -/
theorem locExp_smul_apply {T : Module.End k V} (hT : LocallyNilpotent T) (s : k) {x : V} {n : ℕ}
    (h : (T ^ n) x = 0) :
    locExp (s • T) x = ∑ i ∈ range n, s ^ i • ((i.factorial : k)⁻¹ • (T ^ i) x) := by
  rw [locExp_apply (hT.smul s) (n := n) (by rw [smul_pow, LinearMap.smul_apply, h, smul_zero]),
    expSum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_pow, LinearMap.smul_apply, smul_comm]

/-- **Commutation from the exponential law along one line.** If `e^{s T} e^{s T'} = e^{s (T + T')}`
for every scalar `s`, then `T` and `T'` commute: the coefficient of `s²` of the two sides, both
polynomials in `s`, is `T² / 2 + T T' + T'² / 2` and `(T + T')² / 2`. -/
theorem commute_of_locExp_smul_mul_locExp_smul [CharZero k] {T T' : Module.End k V}
    (hT : LocallyNilpotent T) (hT' : LocallyNilpotent T') (hTT' : LocallyNilpotent (T + T'))
    (h : ∀ s : k, ∀ x, locExp (s • T) (locExp (s • T') x) = locExp (s • (T + T')) x) :
    Commute T T' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨N₀, hN₀⟩ := hT' x
  choose Mf hMf using fun j => hT ((T' ^ j) x)
  obtain ⟨L₀, hL₀⟩ := hTT' x
  set N := N₀ + 3
  set M := ∑ j ∈ range N, Mf j + 3
  set L := L₀ + 3
  have hN : (T' ^ N) x = 0 := pow_apply_eq_zero_of_le hN₀ (by omega)
  have hL : ((T + T') ^ (M + N + L)) x = 0 := pow_apply_eq_zero_of_le hL₀ (by omega)
  let g : ℕ → ℕ → V := fun i j => ((i.factorial : k)⁻¹ * (j.factorial : k)⁻¹) • (T ^ i) ((T' ^ j) x)
  have hgb : ∀ i j, N ≤ j → g i j = 0 := fun i j hj => by
    simp only [g, pow_apply_eq_zero_of_le hN hj, map_zero, smul_zero]
  have hga : ∀ i j, M ≤ i → g i j = 0 := fun i j hi => by
    rcases le_or_gt N j with hj | hj
    · exact hgb i j hj
    · have hle : Mf j ≤ M :=
        le_trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hj)) (Nat.le_add_right _ _)
      simp only [g, pow_apply_eq_zero_of_le (hMf j) (le_trans hle hi), smul_zero]
  let c : ℕ → V := fun n => ∑ m ∈ antidiagonal n, g m.1 m.2 -
    ((n.factorial : k)⁻¹ • ((T + T') ^ n) x)
  have hc : ∀ s : k, ∑ n ∈ range (M + N + L), s ^ n • c n = 0 := fun s => by
    have h1 : locExp (s • T) (locExp (s • T') x) =
        ∑ n ∈ range (M + N + L), s ^ n • ∑ m ∈ antidiagonal n, g m.1 m.2 := by
      rw [locExp_smul_apply hT' s hN, map_sum]
      have h2 : ∀ j ∈ range N, locExp (s • T) (s ^ j • ((j.factorial : k)⁻¹ • (T' ^ j) x)) =
          ∑ i ∈ range M, s ^ (i + j) • g i j := fun j hj => by
        have hMj : (T ^ M) ((T' ^ j) x) = 0 := pow_apply_eq_zero_of_le (hMf j)
          (le_trans (single_le_sum (fun _ _ => Nat.zero_le _) hj) (Nat.le_add_right _ _))
        rw [map_smul, map_smul, locExp_smul_apply hT s hMj, smul_sum, smul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [g, smul_smul, pow_add]
        congr 1
        ring
      rw [sum_congr rfl h2, sum_comm]
      have h3 := sum_range_sum_antidiagonal_eq (a := M) (b := N) (fun i j => s ^ (i + j) • g i j)
        (fun i j hi => by simp only [hga i j hi, smul_zero])
        (fun i j hj => by simp only [hgb i j hj, smul_zero])
      rw [← h3, ← sum_range_add_sum_Ico _ (Nat.le_add_right (M + N) L)]
      rw [sum_eq_zero (s := Ico (M + N) (M + N + L)) fun n hn => ?_, add_zero]
      · refine sum_congr rfl fun n _ => ?_
        rw [smul_sum]
        refine sum_congr rfl fun m hm => ?_
        rw [mem_antidiagonal.1 hm]
      · refine smul_eq_zero_of_right _ (sum_eq_zero fun m hm => ?_)
        have hmn := mem_antidiagonal.1 hm
        have := (mem_Ico.1 hn).1
        rcases le_or_gt M m.1 with h' | h'
        · exact hga _ _ h'
        · exact hgb m.1 m.2 (by omega)
    have h4 : locExp (s • (T + T')) x =
        ∑ n ∈ range (M + N + L), s ^ n • ((n.factorial : k)⁻¹ • ((T + T') ^ n) x) :=
      locExp_smul_apply hTT' s hL
    rw [← sub_eq_zero.2 ((h s x).trans h4), h1, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [smul_sub]
  have h2 : c 2 = 0 := eq_zero_of_forall_sum_pow_smul_eq_zero hc (by omega)
  simp only [c, g, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    ((i.factorial : k)⁻¹ * (j.factorial : k)⁻¹) • (T ^ i) ((T' ^ j) x)), sum_range_succ,
    sum_range_zero] at h2
  simp only [mul_apply_eq_comp]
  have h22 : ((T + T') ^ 2) x = (T ^ 2) x + T (T' x) + T' (T x) + (T' ^ 2) x := by
    rw [sq, sq, sq, add_mul, mul_add, mul_add]
    simp only [LinearMap.add_apply, mul_apply_eq_comp]
    abel
  rw [h22] at h2
  simp only [Nat.factorial, pow_zero, pow_one, one_apply_eq_self] at h2
  have h2' : (2 : k)⁻¹ • (T (T' x) - T' (T x)) = 0 := by
    rw [← h2]
    norm_num
    module
  rw [smul_eq_zero, sub_eq_zero] at h2'
  exact h2'.resolve_left (by norm_num)

end Commutation

section FlowAt

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Module k A] [Algebra ℚ A]
  {T T' : Module.End k A}

omit [Module k A] in
/-- In degree `1`, `e^F` is `F`. -/
theorem coeff_one_seriesExp {F : PowerSeries A} (hF : constantCoeff F = 0) :
    coeff 1 (seriesExp F) = coeff 1 F := by
  rw [coeff_seriesExp hF, sum_range_succ, sum_range_one]
  simp

omit [Module k A] in
/-- In degree `1`, `log H` is `H`. -/
theorem coeff_one_seriesLog {H : PowerSeries A} (hH : constantCoeff H = 1) :
    coeff 1 (seriesLog H) = coeff 1 H := by
  rw [coeff_seriesLog hH, sum_range_succ, sum_range_one]
  simp

/-- In degree `1`, the flow is `e^T` applied to the coefficient of `S`: `Φ_T(S)₁ = e^T S₁`. -/
theorem coeff_one_flowAt (hT : LocallyNilpotent T) (h1 : T 1 = 0) {S : PowerSeries A}
    (hS : constantCoeff S = 0) : coeff 1 (flowAt T S) = locExp T (coeff 1 S) := by
  rw [flowAt, coeff_one_seriesLog (constantCoeff_coefficientwise_locExp hT h1
    (constantCoeff_seriesExp hS)), coeff_coefficientwise, coeff_one_seriesExp hS]

omit [Algebra ℚ A] in
theorem smul_apply_one_eq_zero (h1 : T 1 = 0) (s : k) : (s • T) 1 = 0 := by
  rw [LinearMap.smul_apply, h1, smul_zero]

/-- **Converse of Theorem 4.18(1)**, for operators: if `Φ_{s T}(Φ_{s T'}(S)) = Φ_{s T + s T'}(S)`
for every scalar `s` and every `S` without constant term, then `T` and `T'` commute. Read in degree
`1` at `S = z x`, the hypothesis is `e^{s T} e^{s T'} x = e^{s (T + T')} x`. -/
theorem commute_of_flowAt_smul_flowAt_smul [CharZero k] (hT : LocallyNilpotent T)
    (hT' : LocallyNilpotent T') (hTT' : LocallyNilpotent (T + T')) (h1 : T 1 = 0)
    (h1' : T' 1 = 0)
    (h : ∀ (s : k) (S : PowerSeries A), constantCoeff S = 0 →
      flowAt (s • T) (flowAt (s • T') S) = flowAt (s • T + s • T') S) :
    Commute T T' := by
  refine commute_of_locExp_smul_mul_locExp_smul hT hT' hTT' fun s x => ?_
  have hS : constantCoeff (PowerSeries.monomial 1 x) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right_iff.2 (by omega)]
  have e := congrArg (coeff 1) (h s _ hS)
  rw [coeff_one_flowAt (hT.smul s) (smul_apply_one_eq_zero h1 s)
      (constantCoeff_flowAt (hT'.smul s) (smul_apply_one_eq_zero h1' s) hS),
    coeff_one_flowAt (hT'.smul s) (smul_apply_one_eq_zero h1' s) hS, ← smul_add,
    coeff_one_flowAt (hTT'.smul s) (by rw [LinearMap.smul_apply, LinearMap.add_apply, h1, h1',
      add_zero, smul_zero]) hS, coeff_monomial_same] at e
  exact e

/-- **Theorem 4.18(1) holds exactly for commuting operators**: for locally nilpotent `T`, `T'` and
`T + T'` that send `1` to `0`, `Φ_{s T}(Φ_{s T'}(S)) = Φ_{s T + s T'}(S)` for all scalars `s` and
all `S` without constant term exactly when `T` and `T'` commute. -/
theorem flowAt_smul_flowAt_smul_iff [CharZero k] (hT : LocallyNilpotent T)
    (hT' : LocallyNilpotent T') (hTT' : LocallyNilpotent (T + T')) (h1 : T 1 = 0)
    (h1' : T' 1 = 0) :
    (∀ (s : k) (S : PowerSeries A), constantCoeff S = 0 →
      flowAt (s • T) (flowAt (s • T') S) = flowAt (s • T + s • T') S) ↔ Commute T T' :=
  ⟨commute_of_flowAt_smul_flowAt_smul hT hT' hTT' h1 h1', fun hc s _ hS =>
    flowAt_flowAt (hT.smul s) (hT'.smul s) (smul_apply_one_eq_zero h1' s)
      ((hc.smul_left s).smul_right s) hS⟩

end FlowAt

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## `D_τ` reads finitely many entries of `τ` -/

/-- On one configuration, `D_τ` reads `τ` only at the symbols of its pairs. No axiom is used. -/
theorem weighted_paramWeight_single_congr {τ τ' : Sym → k} {C : Conf}
    (h : ∀ P ∈ K.pairs C, ∀ f, K.edgeSymbol (K.edge C P) = some f → τ f = τ' f) :
    K.weighted (K.paramWeight τ) (Finsupp.single C 1) =
      K.weighted (K.paramWeight τ') (Finsupp.single C 1) := by
  rw [weighted_single, weighted_single]
  refine sum_congr rfl fun P hP => ?_
  congr 1
  cases he : K.edgeSymbol (K.edge C P) with
  | none => simp [paramWeight, he]
  | some f =>
    rw [K.paramWeight_of_edgeSymbol_eq_some he, K.paramWeight_of_edgeSymbol_eq_some he,
      h P hP f he]

/-- **`D_τ x` reads `τ` on finitely many symbols** (the paragraph before Theorem 4.18, Paper II
(Algebra) at main c21fa109, ALG-038, "a finite sum on each configuration"): for each `x` in
`Λ(𝕂)` there is a finite set `F` of symbols such that `D_τ x = D_{τ'} x` whenever `τ` and `τ'`
agree on `F`. No axiom is used. -/
theorem exists_finset_paramContraction_congr (x : K.ClassAlgebra) :
    ∃ F : Finset Sym, ∀ τ τ' : Sym → k, (∀ f ∈ F, τ f = τ' f) →
      K.paramContraction τ x = K.paramContraction τ' x := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨∅, fun τ τ' _ => by rw [map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨G, hG⟩ := hy
    refine ⟨F ∪ G, fun τ τ' h => ?_⟩
    rw [map_add, map_add, hF τ τ' fun f hf => h f (mem_union_left _ hf),
      hG τ τ' fun f hf => h f (mem_union_right _ hf)]
  | single c a =>
    refine ⟨(K.pairs (K.rep c)).biUnion fun P => (K.edgeSymbol (K.edge (K.rep c) P)).toFinset,
      fun τ τ' h => ?_⟩
    rw [paramContraction, paramContraction, classWeighted_single, classWeighted_single,
      K.weighted_paramWeight_single_congr fun P hP f hf =>
        h f (mem_biUnion.2 ⟨P, hP, Option.mem_toFinset.2 hf⟩)]

/-- `D_τ` for `τ` restricted to a finite set `H` of symbols is the finite sum
`∑_{f ∈ H} τ_f D_{{f}}`. No axiom is used. -/
theorem paramContraction_finset_indicator (H : Finset Sym) (τ : Sym → k) :
    K.paramContraction ((H : Set Sym).indicator τ) = ∑ f ∈ H, τ f • K.classContraction {f} := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.indicator_empty, Finset.sum_empty]
    exact K.paramContraction_zero
  | insert a H ha ih =>
    have e : ((insert a H : Finset Sym) : Set Sym).indicator τ =
        τ a • ({a} : Set Sym).indicator 1 + (H : Set Sym).indicator τ := by
      funext f
      by_cases hf : f = a
      · subst hf
        simp [ha]
      · by_cases hfH : f ∈ H <;> simp [hf, hfH]
    rw [e, paramContraction_add, paramContraction_smul, paramContraction_indicator, ih,
      sum_insert ha]

/-- **The operators `D_τ` commute exactly when the `D_{{f}}` commute pairwise.** No axiom is
used: on each `x`, `D_τ` and `D_{τ'}` agree with finite sums `∑_{f ∈ H} τ_f D_{{f}}`
(`exists_finset_paramContraction_congr`, `paramContraction_finset_indicator`). -/
theorem commute_paramContraction_of_commute
    (hc : ∀ f g : Sym, Commute (K.classContraction {f}) (K.classContraction {g}))
    (τ τ' : Sym → k) : Commute (K.paramContraction τ) (K.paramContraction τ') := by
  classical
  refine LinearMap.ext fun x => ?_
  obtain ⟨F, hF⟩ := K.exists_finset_paramContraction_congr x
  obtain ⟨G, hG⟩ := K.exists_finset_paramContraction_congr (K.paramContraction τ' x)
  obtain ⟨G', hG'⟩ := K.exists_finset_paramContraction_congr (K.paramContraction τ x)
  set H := F ∪ G ∪ G'
  have hr : ∀ (σ : Sym → k) (E : Finset Sym), E ⊆ H →
      ∀ f ∈ E, σ f = (H : Set Sym).indicator σ f := fun σ E hE f hf =>
    (Set.indicator_of_mem (Finset.mem_coe.2 (hE hf)) σ).symm
  have hFH : F ⊆ H := subset_union_left.trans subset_union_left
  have hGH : G ⊆ H := subset_union_right.trans subset_union_left
  have hG'H : G' ⊆ H := subset_union_right
  have hcH : Commute (K.paramContraction ((H : Set Sym).indicator τ))
      (K.paramContraction ((H : Set Sym).indicator τ')) := by
    rw [paramContraction_finset_indicator, paramContraction_finset_indicator]
    exact Commute.sum_left _ _ _ fun f _ => Commute.sum_right _ _ _ fun g _ =>
      ((hc f g).smul_left _).smul_right _
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hG τ _ (hr τ G hGH), hF τ' _ (hr τ' F hFH),
    hG' τ' _ (hr τ' G' hG'H), hF τ _ (hr τ F hFH)]
  exact LinearMap.congr_fun hcH.eq x

theorem commute_paramContraction_iff :
    (∀ τ τ' : Sym → k, Commute (K.paramContraction τ) (K.paramContraction τ')) ↔
      ∀ f g : Sym, Commute (K.classContraction {f}) (K.classContraction {g}) := by
  refine ⟨fun h f g => ?_, K.commute_paramContraction_of_commute⟩
  have e := h (({f} : Set Sym).indicator 1) (({g} : Set Sym).indicator 1)
  rwa [paramContraction_indicator, paramContraction_indicator] at e

/-! ## Commutation from exchange, without (C4) -/

/-- Contractions along two disjoint pairs of a configuration *exchange*: `(C/P)/Q = (C/Q)/P`. -/
def PairContractionsCommute : Prop :=
  ∀ ⦃C : Conf⦄ ⦃P Q : Sym2 Pos⦄, K.IsPair C P → K.IsPair C Q → Disjoint P.toFinset Q.toFinset →
    K.contractLinear {Q} (K.contract C {P}) = K.contractLinear {P} (K.contract C {Q})

/-- Two disjoint pairs of a configuration form a matching. -/
theorem isMatching_pair_union {C : Conf} {P Q : Sym2 Pos} (hP : K.IsPair C P) (hQ : K.IsPair C Q)
    (hd : Disjoint P.toFinset Q.toFinset) : K.IsMatching C ({P} ∪ {Q}) := by
  refine ⟨fun R hR => ?_, fun R hR R' hR' hRR' => ?_⟩
  · rcases mem_union.1 hR with h | h <;> rw [mem_singleton.1 h]
    · exact hP
    · exact hQ
  · rcases mem_union.1 hR with h | h <;> rcases mem_union.1 hR' with h' | h' <;>
      rw [mem_singleton.1 h, mem_singleton.1 h'] at hRR' ⊢
    · exact absurd rfl hRR'
    · exact hd
    · exact hd.symm
    · exact absurd rfl hRR'

omit [MulAction (Equiv.Perm Pos) Conf] in
theorem ne_of_disjoint_toFinset {P Q : Sym2 Pos} (hd : Disjoint P.toFinset Q.toFinset) : P ≠ Q := by
  rintro rfl
  exact disjoint_left.1 hd (Sym2.mem_toFinset.2 (Sym2.out_fst_mem P))
    (Sym2.mem_toFinset.2 (Sym2.out_fst_mem P))

/-- (C4) makes contractions along disjoint pairs exchange: both orders give `C/{P, Q}`. -/
theorem pairContractionsCommute_of_staged (h4 : K.Staged) : K.PairContractionsCommute := by
  intro C P Q hP hQ hd
  have hPQ := ne_of_disjoint_toFinset hd
  rw [linearMap_apply_eq_sum, linearMap_apply_eq_sum]
  simp only [contractLinear_single]
  rw [← h4.2 (disjoint_singleton.2 hPQ) (K.isMatching_pair_union hP hQ hd),
    ← h4.2 (disjoint_singleton.2 hPQ.symm) (K.isMatching_pair_union hQ hP hd.symm), union_comm]

/-- The value of `D_c` on a contraction along one pair, under (C1): the pairs `Q` of `C` disjoint
from `P`, each contracted after `P`. -/
theorem weighted_contract_pair_of_typesKept (h1 : K.TypesKept) {C : Conf} {P : Sym2 Pos}
    (hP : K.IsPair C P) (c : Sym2 Ty → k) :
    K.weighted c (K.contract C {P}) =
      ∑ Q ∈ K.pairs C, if Disjoint Q.toFinset P.toFinset then
        c (K.edge C Q) • K.contractLinear {Q} (K.contract C {P}) else 0 := by
  rw [linearMap_apply_eq_sum, Finsupp.sum]
  have h : ∀ D ∈ (K.contract C {P}).support,
      (K.contract C {P}) D • K.weighted c (Finsupp.single D 1) =
        ∑ Q ∈ K.pairs C, if Disjoint Q.toFinset P.toFinset then
          c (K.edge C Q) • ((K.contract C {P}) D • K.contract D {Q}) else 0 := by
    intro D hD
    rw [weighted_single, K.pairs_of_mem_support h1 hP hD, sum_filter, smul_sum]
    refine sum_congr rfl fun Q hQ => ?_
    split_ifs with hdisj
    · have hQD : Q ∈ K.pairs D := by
        rw [K.pairs_of_mem_support h1 hP hD, mem_filter]
        exact ⟨hQ, hdisj⟩
      rw [K.edge_of_mem_support h1 hP hD hQD, smul_comm]
    · exact smul_zero _
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  split_ifs with hdisj
  · rw [← smul_sum, linearMap_apply_eq_sum (K.contractLinear {Q}), Finsupp.sum]
    simp only [contractLinear_single]
  · exact sum_const_zero

/-- `D_c D_{c'}` on a configuration, under (C1): the ordered pairs of disjoint pairs, contracted
one after the other. -/
theorem weighted_weighted_single_of_typesKept (h1 : K.TypesKept) (c c' : Sym2 Ty → k)
    (C : Conf) :
    K.weighted c (K.weighted c' (Finsupp.single C 1)) =
      ∑ P ∈ K.pairs C, ∑ Q ∈ K.pairs C, if Disjoint Q.toFinset P.toFinset then
        c' (K.edge C P) • c (K.edge C Q) • K.contractLinear {Q} (K.contract C {P}) else 0 := by
  rw [weighted_single, map_sum]
  refine sum_congr rfl fun P hP => ?_
  rw [map_smul, K.weighted_contract_pair_of_typesKept h1 ((K.mem_pairs).1 hP), smul_sum]
  refine sum_congr rfl fun Q _ => ?_
  split_ifs <;> simp

/-- **Lemma 5.5(1) with exchange in place of (C4)** (Paper II (Algebra) at main c21fa109,
ALG-046): in a linear contraction system that satisfies (C1), if contractions along disjoint pairs
exchange, `(C/P)/Q = (C/Q)/P`, then `D_c D_{c'} = D_{c'} D_c` for all weights, or marks, `c` and
`c'` on the edges. (C4) gives the exchange (`pairContractionsCommute_of_staged`). -/
theorem weighted_comm_of_pairContractionsCommute (h1 : K.TypesKept)
    (hx : K.PairContractionsCommute) (c c' : Sym2 Ty → k) :
    Commute (K.weighted c) (K.weighted c') := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, K.weighted_weighted_single_of_typesKept h1,
    K.weighted_weighted_single_of_typesKept h1, sum_comm]
  refine sum_congr rfl fun P hP => sum_congr rfl fun Q hQ => ?_
  by_cases hd : Disjoint P.toFinset Q.toFinset
  · have hd' : Disjoint Q.toFinset P.toFinset := hd.symm
    simp only [hd, hd', ↓reduceIte]
    rw [smul_comm, hx ((K.mem_pairs).1 hQ) ((K.mem_pairs).1 hP) hd']
  · have hd' : ¬ Disjoint Q.toFinset P.toFinset := fun h => hd h.symm
    simp only [hd, hd', ↓reduceIte]

/-- Under (C2), operators `D_c` and `D_{c'}` that commute on formal combinations of configurations
commute on `Λ(𝕂)`. -/
theorem commute_classWeighted_of_commute (h2 : K.Natural) {c c' : Sym2 Ty → k}
    (h : Commute (K.weighted c) (K.weighted c')) :
    Commute (K.classWeighted c) (K.classWeighted c') :=
  commute_conj (commute_descend (K.weighted_equivariant h2 c) (K.weighted_equivariant h2 c') h) _

/-- **Proposition 3.13(1) with exchange in place of (C4)** (Paper II (Algebra) at main c21fa109,
ALG-020): under (C1) and (C2), if contractions along disjoint pairs exchange, the operators `D_c`
commute on `Λ(𝕂)`. -/
theorem commute_classWeighted_of_pairContractionsCommute (h1 : K.TypesKept) (h2 : K.Natural)
    (hx : K.PairContractionsCommute) (c c' : Sym2 Ty → k) :
    Commute (K.classWeighted c) (K.classWeighted c') :=
  K.commute_classWeighted_of_commute h2 (K.weighted_comm_of_pairContractionsCommute h1 hx c c')

/-! ## Theorem 4.18(1) holds exactly when the `D_{{f}}` commute -/

variable [Infinite Pos] [CharZero k]

/-- Theorem 4.18(1) along the vectors `s 1_{{f}}` and `s 1_{{g}}` for every scalar `s` makes
`D_{{f}}` and `D_{{g}}` commute, under (C2). -/
theorem commute_classContraction_of_paramFlow (h2 : K.Natural) (f g : Sym)
    (h : ∀ (s : k) (S : PowerSeries K.ClassAlgebra), constantCoeff S = 0 →
      K.paramFlow (s • ({f} : Set Sym).indicator 1)
          (K.paramFlow (s • ({g} : Set Sym).indicator 1) S) =
        K.paramFlow (s • ({f} : Set Sym).indicator 1 + s • ({g} : Set Sym).indicator 1) S) :
    Commute (K.classContraction {f}) (K.classContraction {g}) := by
  rw [← paramContraction_indicator, ← paramContraction_indicator]
  refine commute_of_flowAt_smul_flowAt_smul (K.locallyNilpotent_paramContraction h2 _)
    (K.locallyNilpotent_paramContraction h2 _)
    (by rw [← paramContraction_add]; exact K.locallyNilpotent_paramContraction h2 _)
    (K.paramContraction_one _) (K.paramContraction_one _) fun s S hS => ?_
  have e := h s S hS
  simpa only [paramFlow, paramContraction_add, paramContraction_smul] using e

/-- **Theorem 4.18(1) holds exactly when the operators `D_{{f}}` commute** (Paper II (Algebra) at
main c21fa109, ALG-038, and the paragraph after it): in a linear contraction system that satisfies
(C2), `Φ_τ(Φ_{τ'}(S)) = Φ_{τ+τ'}(S)` for all parameter vectors `τ` and `τ'` with values in the
field and all `S` without constant term exactly when `D_{{f}} D_{{g}} = D_{{g}} D_{{f}}` for all
symbols `f` and `g`. Neither (C1), (C3) nor (C4) is assumed. -/
theorem paramFlow_paramFlow_iff (h2 : K.Natural) :
    (∀ (τ τ' : Sym → k) (S : PowerSeries K.ClassAlgebra), constantCoeff S = 0 →
      K.paramFlow τ (K.paramFlow τ' S) = K.paramFlow (τ + τ') S) ↔
      ∀ f g : Sym, Commute (K.classContraction {f}) (K.classContraction {g}) := by
  refine ⟨fun h f g => K.commute_classContraction_of_paramFlow h2 f g fun s S hS =>
    h _ _ S hS, fun hc τ τ' S hS => ?_⟩
  rw [paramFlow, paramFlow, flowAt_flowAt (K.locallyNilpotent_paramContraction h2 τ)
    (K.locallyNilpotent_paramContraction h2 τ') (K.paramContraction_one τ')
    (K.commute_paramContraction_of_commute hc τ τ') hS, paramFlow, paramContraction_add]

/-- With a single symbol, Theorem 4.18(1) holds for all parameter vectors under (C2) alone: the
`D_{{f}}` are one operator. -/
theorem paramFlow_paramFlow_of_subsingleton [Subsingleton Sym] (h2 : K.Natural)
    (τ τ' : Sym → k) {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    K.paramFlow τ (K.paramFlow τ' S) = K.paramFlow (τ + τ') S :=
  (K.paramFlow_paramFlow_iff h2).2 (fun f g => Subsingleton.elim f g ▸ Commute.refl _) τ τ' S hS

/-- **Theorem 4.18(1) with exchange in place of (C4)** (Paper II (Algebra) at main c21fa109,
ALG-038): under (C1) and (C2), if contractions along disjoint pairs exchange, then
`Φ_τ(Φ_{τ'}(S)) = Φ_{τ+τ'}(S)` for all parameter vectors `τ` and `τ'` with values in the field. -/
theorem paramFlow_paramFlow_of_pairContractionsCommute (h1 : K.TypesKept) (h2 : K.Natural)
    (hx : K.PairContractionsCommute) (τ τ' : Sym → k) {S : PowerSeries K.ClassAlgebra}
    (hS : constantCoeff S = 0) : K.paramFlow τ (K.paramFlow τ' S) = K.paramFlow (τ + τ') S :=
  (K.paramFlow_paramFlow_iff h2).2 (fun _ _ =>
    K.commute_classWeighted_of_pairContractionsCommute h1 h2 hx _ _) τ τ' S hS

end LinearContractionSystem

end Contraction
