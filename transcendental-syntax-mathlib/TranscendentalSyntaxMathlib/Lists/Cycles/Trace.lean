import TranscendentalSyntaxMathlib.Algebra.Matrix.IndexedTrace
import TranscendentalSyntaxMathlib.Algebra.Matrix.ProductTrace
import TranscendentalSyntaxMathlib.Algebra.Matrix.HarmonicTrace
import TranscendentalSyntaxMathlib.Lists.Cycles.Execution
import TranscendentalSyntaxMathlib.Lists.Cycles.Multiplicity

/-!
# Specialisation of indexed traces to ground terms

A finite tuple of source indices represents the original list obtained
by List.ofFn. Transporting finite positions along its length equality
identifies the generic trace witness with the existing PathWitness.

The weighted mass of the solvable words of length `n + 1` bounds `trace(Ω^(n+1))` from below,
and `|X|` times it bounds it from above, for any relations on a finite set `X` that are partial
maps and whose closed walks detect the solvable words (`trace_bounds_of_witness`): the display of
Theorem 5.5 and of Lemma "Supports" (Section 6) of Paper IV. The ground terms of bounded height
over a finite list of symbols are a case (`tupleMass_trace_bounds`).
-/

namespace Contraction
namespace CyclicWord

open TranscendentalSyntax
open TranscendentalSyntax.CyclicWord.Truncation

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- Generic trace witnesses and the original bounded ground paths
are the same finite state assignments up to the length equality. -/
def traceWitnessEquiv (R : ι → Term Symbol × Term Symbol)
    (S : Symbol → Prop) (H n : Nat) (w : Fin (n + 1) → ι) :
    Trace.Witness (Step R S H) w ≃ PathWitness R S H (List.ofFn w) where
  toFun q := ⟨fun j => q.val (Fin.cast List.length_ofFn j), by
    intro j i hi
    have hj : j.val < n + 1 := by simpa using j.isLt
    rw [List.getElem?_ofFn, dite_eq_left hj] at hi
    have he : w ⟨j.val, hj⟩ = i := Option.some.inj hi
    subst i
    have hs := q.property (Fin.cast List.length_ofFn j)
    have hk : Fin.cast List.length_ofFn
        ⟨(j.val + 1) % (List.ofFn w).length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ =
        Trace.next (Fin.cast List.length_ofFn j) := by
      apply Fin.ext
      simp [Trace.next, List.length_ofFn]
    change Step R S H (w ⟨j.val, hj⟩) (q.val (Fin.cast List.length_ofFn j))
      (q.val (Fin.cast List.length_ofFn _))
    rw [hk]
    exact hs⟩
  invFun q := ⟨fun j => q.val (Fin.cast List.length_ofFn.symm j), by
    intro j
    let a : Fin (List.ofFn w).length := Fin.cast List.length_ofFn.symm j
    have hi : (List.ofFn w)[a.val]? = some (w j) := by
      change (List.ofFn w)[j.val]? = some (w j)
      rw [List.getElem?_ofFn, dite_eq_left j.isLt]
    have hs := q.property a (w j) hi
    have hk : (⟨(a.val + 1) % (List.ofFn w).length,
        Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin (List.ofFn w).length) =
        Fin.cast List.length_ofFn.symm (Trace.next j) := by
      apply Fin.ext
      simp [a, Trace.next, List.length_ofFn]
    rw [hk] at hs
    exact hs⟩
  left_inv q := by
    apply Subtype.ext
    funext j
    have hlen : (List.ofFn w).length = n + 1 := List.length_ofFn
    change q.val (Fin.cast hlen (Fin.cast hlen.symm j)) = q.val j
    exact congrArg q.val (Fin.ext rfl)
  right_inv q := by
    apply Subtype.ext
    funext j
    have hlen : (List.ofFn w).length = n + 1 := List.length_ofFn
    change q.val (Fin.cast hlen.symm (Fin.cast hlen j)) = q.val j
    exact congrArg q.val (Fin.ext rfl)

theorem card_traceWitness (R : ι → Term Symbol × Term Symbol)
    (S : Symbol → Prop) (H n : Nat) (w : Fin (n + 1) → ι) :
    Nat.card (Trace.Witness (Step R S H) w) =
      Nat.card (PathWitness R S H (List.ofFn w)) :=
  Nat.card_congr (traceWitnessEquiv R S H n w)

/-- The generic matrix trace expansion uses precisely the existing
bounded ground-path multiplicities of the original indexed words. -/
theorem trace_groundPaths [Fintype ι] {k : Type*} [CommSemiring k]
    (R : ι → Term Symbol × Term Symbol) (alphabet : List Symbol)
    (H : Nat) (weight : ι → k) (n : Nat)
    [Fintype (State (· ∈ alphabet) H)] [DecidableEq (State (· ∈ alphabet) H)] :
    Matrix.trace (Trace.adjacency (Step R (· ∈ alphabet) H) weight ^ (n + 1)) =
      ∑ w : Fin (n + 1) → ι,
        (Nat.card (PathWitness R (· ∈ alphabet) H (List.ofFn w)) : k) *
          ∏ j, weight (w j) := by
  rw [Trace.trace_indexed_card]
  simp only [card_traceWitness]

/-- Weighted mass of the solvable indexed tuples, counted once per
word, not once per bounded ground-state realization. -/
noncomputable def tupleMass [Fintype ι] {K : Type*} [CommSemiring K]
    (R : ι → Term Symbol × Term Symbol) (weight : ι → K) (n : Nat) : K := by
  classical
  exact ∑ w : Fin (n + 1) → ι,
    (if ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ
      then 1 else 0 : K) * ∏ j, weight (w j)

/-- The display of Theorem 5.5 (RES-048) and of Lemma "Supports" (Section 6) of Paper IV, for
any relations `E i` on a finite set `X` that are partial maps and whose closed walks detect the
solvable words: with weights in `[0, ∞)`, the weighted mass of the solvable words of length
`n + 1` is at most `trace(Ω^(n+1))`, which is at most `|X|` times it. -/
theorem trace_bounds_of_witness [Fintype ι] {X : Type*} [Fintype X] [DecidableEq X]
    (R : ι → Term Symbol × Term Symbol) (E : ι → X → X → Prop) (weight : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (n : Nat) (hf : ∀ i g g₁ g₂, E i g g₁ → E i g g₂ → g₁ = g₂)
    (hK : ∀ w : Fin (n + 1) → ι, Nonempty (Trace.Witness E w) ↔
      ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ) :
    tupleMass R weight n ≤ Matrix.trace (Trace.adjacency E weight ^ (n + 1)) ∧
      Matrix.trace (Trace.adjacency E weight ^ (n + 1)) ≤
        (Nat.card X : ℝ) * tupleMass R weight n := by
  classical
  rw [Trace.trace_indexed_card]
  unfold tupleMass
  rw [Finset.mul_sum]
  have hbounds : ∀ w : Fin (n + 1) → ι,
      let a : ℝ := if ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ
        then 1 else 0
      a ≤ (Nat.card (Trace.Witness E w) : ℝ) ∧
        (Nat.card (Trace.Witness E w) : ℝ) ≤ (Nat.card X : ℝ) * a := by
    intro w
    dsimp only
    have hle := Trace.card_witness_le E hf w
    have hpos : 0 < Nat.card (Trace.Witness E w) ↔
        ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ := by
      rw [Nat.card_pos_iff, ← hK w]
      exact ⟨fun h => h.1, fun h => ⟨h, inferInstance⟩⟩
    by_cases hs : ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ
    · simp only [ite_eq_left hs, mul_one]
      exact ⟨by exact_mod_cast hpos.mpr hs, by exact_mod_cast hle⟩
    · simp only [ite_eq_right hs, mul_zero]
      have hz : Nat.card (Trace.Witness E w) = 0 := by
        have h := mt hpos.mp hs
        omega
      simp [hz]
  constructor
  · refine Finset.sum_le_sum fun w _ => ?_
    exact mul_le_mul_of_nonneg_right (hbounds w).1
      (Finset.prod_nonneg fun j _ => hw (w j))
  · refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbounds w).2
      (Finset.prod_nonneg fun j _ => hw (w j))

/-- The uniform bounded-multiplicity estimate transfers to the
weighted trace at each positive length. No spectral assertion is used. It is the case of
`trace_bounds_of_witness` for the steps between the ground terms of bounded height. -/
theorem tupleMass_trace_bounds [Fintype ι]
    (R : ι → Term Symbol × Term Symbol) (alphabet : List Symbol)
    (H : Nat) (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) (n : Nat)
    (f : Symbol → Symbol) (c : Symbol) (hc : c ∈ alphabet)
    (hf : ∀ a, f a ∈ alphabet) (b : ι → Nat → Nat)
    (hfit : ∀ i, Fits f (b i) H (R i).1 ∧ Fits f (b i) H (R i).2)
    (hr : ∀ i, ∀ x ∈ (R i).2.vars, x ∈ (R i).1.vars)
    [Fintype (State (· ∈ alphabet) H)] [DecidableEq (State (· ∈ alphabet) H)] :
    tupleMass R weight n ≤
      Matrix.trace (Trace.adjacency (Step R (· ∈ alphabet) H) weight ^ (n + 1)) ∧
    Matrix.trace (Trace.adjacency (Step R (· ∈ alphabet) H) weight ^ (n + 1)) ≤
      (Nat.card (State (· ∈ alphabet) H) : ℝ) * tupleMass R weight n :=
  trace_bounds_of_witness R (Step R (· ∈ alphabet) H) weight hw n
    (fun i _ _ _ h₁ h₂ => step_functional R _ H i (hr i) h₁ h₂) fun w => by
      rw [← card_pathWitness_pos_iff R alphabet H (List.ofFn w) f c hc hf b hfit,
        ← card_traceWitness, Nat.card_pos_iff]
      exact ⟨fun h => ⟨h, inferInstance⟩, fun h => h.1⟩

open scoped Classical in
/-- The tuple mass is exactly the existing accepted rooted-list mass.
No ground state assignments or substitution witnesses are counted. -/
theorem tupleMass_eq_wordSum [Fintype ι] {K : Type*} [CommSemiring K]
    (p : Symbol) (R : ι → Term Symbol × Term Symbol)
    (A : Symbol → Prop) (hp : A p) (weight : ι → K) (n : Nat) :
    tupleMass R weight n =
      ∑ w ∈ wordsOfLength (TranscendentalSyntax.CyclicWord.programme p R) A (n + 1),
        (w.val.map weight).prod := by
  classical
  let good : (Fin (n + 1) → ι) → Prop := fun w =>
    ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ
  let s := Finset.univ.filter good
  let P := TranscendentalSyntax.CyclicWord.programme p R
  let toWord (w : Fin (n + 1) → ι) (hw : w ∈ s) : AcceptedWord P A :=
    ⟨List.ofFn w, (TranscendentalSyntax.CyclicWord.accepted_iff_local p R _ A hp).mpr
      ⟨by simp, (Finset.mem_filter.mp hw).2⟩⟩
  have hmass : tupleMass R weight n = ∑ w ∈ s, ∏ j, weight (w j) := by
    unfold tupleMass
    simp only [ite_mul, one_mul, zero_mul]
    exact (Finset.sum_filter _ _).symm
  rw [hmass]
  change (∑ w ∈ s, ∏ j, weight (w j)) =
    ∑ w ∈ wordsOfLength P A (n + 1), (w.val.map weight).prod
  refine Finset.sum_bij toWord ?_ ?_ ?_ ?_
  · intro w hw
    exact (mem_wordsOfLength P A _ _).mpr (by simp [toWord])
  · intro w hw z hz h
    have he : List.ofFn w = List.ofFn z := congrArg Subtype.val h
    funext j
    have hj := congrArg (fun l : List ι => l[j.val]?) he
    simp only [List.getElem?_ofFn, dite_eq_left j.isLt] at hj
    exact Option.some.inj hj
  · intro z hz
    have hlen : z.val.length = n + 1 := (mem_wordsOfLength P A _ z).mp hz
    obtain ⟨w, he⟩ : ∃ w : Fin (n + 1) → ι, List.ofFn w = z.val := by
      rw [← hlen]
      exact ⟨z.val.get, List.ofFn_get z.val⟩
    have hw : w ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ
      rw [he]
      exact ((TranscendentalSyntax.CyclicWord.accepted_iff_local p R _ A hp).mp z.property).2⟩
    exact ⟨w, hw, Subtype.ext he⟩
  · intro w hw
    change (∏ j, weight (w j)) = ((List.ofFn w).map weight).prod
    rw [List.map_ofFn]
    exact List.prod_ofFn.symm

/-- Uniform finite multiplicity preserves harmonic-series finiteness.
The degree-zero terms are zero because real division is totalized.
Only positive degrees require the two-sided bounds. -/
theorem harmonic_finite_iff_of_bounds (a b : Nat → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hlo : ∀ n, 0 < n → a n ≤ b n)
    (hhi : ∀ n, 0 < n → b n ≤ C * a n) :
    (∑' n : Nat, ENNReal.ofReal (a n / (n : ℝ))) < ⊤ ↔
      (∑' n : Nat, ENNReal.ofReal (b n / (n : ℝ))) < ⊤ := by
  have hl : (∑' n : Nat, ENNReal.ofReal (a n / (n : ℝ))) ≤
      ∑' n : Nat, ENNReal.ofReal (b n / (n : ℝ)) := by
    apply tsum_le_tsum
    intro n
    cases n with
    | zero => simp
    | succ n =>
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (hlo _ (Nat.succ_pos n)) (Nat.cast_nonneg _))
  have hh : (∑' n : Nat, ENNReal.ofReal (b n / (n : ℝ))) ≤
      ENNReal.ofReal C * (∑' n : Nat, ENNReal.ofReal (a n / (n : ℝ))) := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro n
    cases n with
    | zero => simp
    | succ n =>
      beta_reduce
      rw [← ENNReal.ofReal_mul hC, ← mul_div_assoc]
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (hhi _ (Nat.succ_pos n)) (Nat.cast_nonneg _))
  exact ⟨fun h => lt_of_le_of_lt hh (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h),
    fun h => lt_of_le_of_lt hl h⟩

/-- Finiteness of the existing execution scalar is equivalent to
finiteness of the harmonic ground-state trace sum. Not equality of
their values; spectral analysis is deliberately separate. -/
theorem valueAtOne_hide_finite_iff_trace [Fintype ι]
    (P : Family ℝ Symbol ι) (A : Set Symbol) (p : Symbol)
    (R : ι → Term Symbol × Term Symbol) (hp : p ∈ A)
    (hP : P.clause = TranscendentalSyntax.CyclicWord.programme p R)
    (hd : ∀ i, P.degree i = 1) (hw : ∀ i, 0 ≤ P.weight i)
    (alphabet : List Symbol) (H : Nat)
    (f : Symbol → Symbol) (c : Symbol) (hc : c ∈ alphabet)
    (hf : ∀ a, f a ∈ alphabet) (b : ι → Nat → Nat)
    (hfit : ∀ i, Fits f (b i) H (R i).1 ∧ Fits f (b i) H (R i).2)
    (hr : ∀ i, ∀ x ∈ (R i).2.vars, x ∈ (R i).1.vars)
    [Fintype (State (· ∈ alphabet) H)] [DecidableEq (State (· ∈ alphabet) H)] :
    valueAtOne (seriesAugmentation (hide ℝ A P.programme)) < ⊤ ↔
      (∑' n : Nat, ENNReal.ofReal
        (Matrix.trace (Trace.adjacency (Step R (· ∈ alphabet) H) P.weight ^ n) /
          (n : ℝ))) < ⊤ := by
  classical
  rw [valueAtOne_hide_wordSum P A p R hp hP hd]
  let C : ℝ := Nat.card (State (· ∈ alphabet) H)
  have hbounds (n : Nat) :
      (∑ w ∈ wordsOfLength P.clause (· ∈ A) (n + 1), (w.val.map P.weight).prod) ≤
        Matrix.trace (Trace.adjacency (Step R (· ∈ alphabet) H) P.weight ^ (n + 1)) ∧
      Matrix.trace (Trace.adjacency (Step R (· ∈ alphabet) H) P.weight ^ (n + 1)) ≤
        C * (∑ w ∈ wordsOfLength P.clause (· ∈ A) (n + 1), (w.val.map P.weight).prod) := by
    rw [hP, ← tupleMass_eq_wordSum p R (· ∈ A) hp P.weight n]
    exact tupleMass_trace_bounds R alphabet H P.weight hw n f c hc hf b hfit hr
  apply harmonic_finite_iff_of_bounds _ _ C (Nat.cast_nonneg _)
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact (hbounds n).1
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact (hbounds n).2

/-- Spectral finiteness criterion for the existing harmonic execution
scalar, under exactly the finite-state and range-restriction hypotheses
of valueAtOne_hide_finite_iff_trace. The finite adjacency matrix is
complexified before taking its spectral radius. This is finiteness
equivalence, not equality of the execution and trace series values. -/
theorem valueAtOne_hide_finite_iff_spectralRadius [Fintype ι]
    (P : Family ℝ Symbol ι) (A : Set Symbol) (p : Symbol)
    (R : ι → Term Symbol × Term Symbol) (hp : p ∈ A)
    (hP : P.clause = TranscendentalSyntax.CyclicWord.programme p R)
    (hd : ∀ i, P.degree i = 1) (hw : ∀ i, 0 ≤ P.weight i)
    (alphabet : List Symbol) (H : Nat)
    (f : Symbol → Symbol) (c : Symbol) (hc : c ∈ alphabet)
    (hf : ∀ a, f a ∈ alphabet) (b : ι → Nat → Nat)
    (hfit : ∀ i, Fits f (b i) H (R i).1 ∧ Fits f (b i) H (R i).2)
    (hr : ∀ i, ∀ x ∈ (R i).2.vars, x ∈ (R i).1.vars)
    [Fintype (State (· ∈ alphabet) H)] :
    valueAtOne (seriesAugmentation (hide ℝ A P.programme)) < ⊤ ↔
      spectralRadius ℂ
        ((Trace.adjacency (Step R (· ∈ alphabet) H) P.weight).map Complex.ofRealHom) < 1 := by
  classical
  refine (valueAtOne_hide_finite_iff_trace P A p R hp hP hd hw alphabet H
    f c hc hf b hfit hr).trans ?_
  apply Spectral.real_harmonic_trace_finite_iff_spectralRadius
  intro s t
  unfold Trace.adjacency
  exact Finset.sum_nonneg fun i _ => by split <;> first | exact hw i | exact le_rfl

end CyclicWord
end Contraction
