import TranscendentalSyntaxMathlib.Algebra.Matrix.IndexedTrace
import TranscendentalSyntaxMathlib.Algebra.Matrix.ProductTrace
import TranscendentalSyntaxMathlib.Algebra.Matrix.HarmonicTrace
import TranscendentalSyntaxMathlib.Lists.Cycles.Execution

/-!
# The trace bounds and the finiteness criterion

The weighted mass of the solvable words of length `n + 1` bounds `trace(Ω^(n+1))` from below,
and `|X|` times it bounds it from above, for any relations on a finite set `X` that are partial
maps and whose closed walks detect the solvable words (`trace_bounds_of_witness`): the display of
Theorem 5.5 and of Lemma "Supports" (Section 6) of Paper IV. For the same relations, when they
detect the solvable words at every length, `m(1) < ∞` exactly when the harmonic trace sum is
finite (`valueAtOne_hide_finite_iff_trace_of_witness`), that is, exactly when `ρ(Ω) < 1`
(`valueAtOne_hide_finite_iff_spectralRadius_of_witness`): the criterion of Lemma "Supports" and
the equivalence of Theorem 5.6.
-/

namespace Contraction
namespace CyclicWord

open TranscendentalSyntax

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- The weighted mass of the solvable words of length `n + 1`, each word counted once, however
many closed walks it has. -/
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

open scoped Classical in
/-- The tuple mass is exactly the existing accepted rooted-list mass. Each word is counted once;
no closed walks or substitutions are counted. -/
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

/-- Finiteness of the execution scalar `m(1)` is equivalent to finiteness of the harmonic trace
sum, for any relations `E i` on a finite set `X` that are partial maps and whose closed walks
detect the solvable words at every length: by `trace_bounds_of_witness`, with `C = |X|`. Not
equality of their values; the spectral analysis is separate. -/
theorem valueAtOne_hide_finite_iff_trace_of_witness [Fintype ι]
    (P : Family ℝ Symbol ι) (A : Set Symbol) (p : Symbol)
    (R : ι → Term Symbol × Term Symbol) (hp : p ∈ A)
    (hP : P.clause = TranscendentalSyntax.CyclicWord.programme p R)
    (hd : ∀ i, P.degree i = 1) (hw : ∀ i, 0 ≤ P.weight i)
    {X : Type*} [Fintype X] [DecidableEq X] (E : ι → X → X → Prop)
    (hf : ∀ i g g₁ g₂, E i g g₁ → E i g g₂ → g₁ = g₂)
    (hK : ∀ n, ∀ w : Fin (n + 1) → ι, Nonempty (Trace.Witness E w) ↔
      ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ) :
    valueAtOne (seriesAugmentation (hide ℝ A P.programme)) < ⊤ ↔
      (∑' n : Nat, ENNReal.ofReal
        (Matrix.trace (Trace.adjacency E P.weight ^ n) / (n : ℝ))) < ⊤ := by
  classical
  rw [valueAtOne_hide_wordSum P A p R hp hP hd]
  have hbounds (n : Nat) :
      (∑ w ∈ wordsOfLength P.clause (· ∈ A) (n + 1), (w.val.map P.weight).prod) ≤
        Matrix.trace (Trace.adjacency E P.weight ^ (n + 1)) ∧
      Matrix.trace (Trace.adjacency E P.weight ^ (n + 1)) ≤ (Nat.card X : ℝ) *
        (∑ w ∈ wordsOfLength P.clause (· ∈ A) (n + 1), (w.val.map P.weight).prod) := by
    rw [hP, ← tupleMass_eq_wordSum p R (· ∈ A) hp P.weight n]
    exact trace_bounds_of_witness R E P.weight hw n hf (hK n)
  apply harmonic_finite_iff_of_bounds _ _ (Nat.card X : ℝ) (Nat.cast_nonneg _)
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact (hbounds n).1
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact (hbounds n).2

/-- The spectral criterion, the criterion of Lemma "Supports" (Section 6) of Paper IV and the
equivalence of its Theorem 5.6: for any relations `E i` on a finite set that are partial maps
and whose closed walks detect the solvable words at every length, `m(1) < ∞` exactly when the
spectral radius of `Ω`, the adjacency matrix taken complex, is less than `1`. -/
theorem valueAtOne_hide_finite_iff_spectralRadius_of_witness [Fintype ι]
    (P : Family ℝ Symbol ι) (A : Set Symbol) (p : Symbol)
    (R : ι → Term Symbol × Term Symbol) (hp : p ∈ A)
    (hP : P.clause = TranscendentalSyntax.CyclicWord.programme p R)
    (hd : ∀ i, P.degree i = 1) (hw : ∀ i, 0 ≤ P.weight i)
    {X : Type*} [Fintype X] (E : ι → X → X → Prop)
    (hf : ∀ i g g₁ g₂, E i g g₁ → E i g g₂ → g₁ = g₂)
    (hK : ∀ n, ∀ w : Fin (n + 1) → ι, Nonempty (Trace.Witness E w) ↔
      ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ) :
    valueAtOne (seriesAugmentation (hide ℝ A P.programme)) < ⊤ ↔
      spectralRadius ℂ ((Trace.adjacency E P.weight).map Complex.ofRealHom) < 1 := by
  classical
  refine (valueAtOne_hide_finite_iff_trace_of_witness P A p R hp hP hd hw E hf hK).trans ?_
  apply Spectral.real_harmonic_trace_finite_iff_spectralRadius
  intro s t
  unfold Trace.adjacency
  exact Finset.sum_nonneg fun i _ => by split <;> first | exact hw i | exact le_rfl

end CyclicWord
end Contraction
