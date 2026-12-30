import TranscendentalSyntaxMathlib.Algebra.Matrix.IndexedTrace
import TranscendentalSyntaxMathlib.Algebra.Matrix.FormalLogDet
import Mathlib.Data.List.Cycle
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.Set.Finite.List
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Closed walks and the harmonic trace of a weight matrix of edges

Paper II (Algebra) at main 2edd31c72, Section 7.3, for Theorem 7.14 (*Graph execution and
measurement*, ALG-106), whose proof expands `-log det(1 - Ω_AA)` over the closed walks through a
cut. For a finite family of edges, the edge `e` going from `tail e` to `head e` with the weight
`weight e`, the weight matrix of the edges (`CyclicWord.Trace.weightMatrix`) has at `(s, t)` the
sum of the weights of the edges from `s` to `t` (`CyclicWord.Trace.weightMatrix_apply`).
- A closed walk of `m` edges is a word of `m` edges in which each edge ends where the next one
  begins, the last edge and the first included: a chain of `fun e e' => head e = tail e'` around
  the cycle of the word (`CyclicWord.Trace.forall_next_iff_chain`). The trace of the power `m` of
  the weight matrix of the edges, for `m > 0`, is the sum over the closed walks of `m` edges of
  the products of the weights of their edges (`CyclicWord.Trace.trace_weightMatrix_pow_succ` and
  `CyclicWord.Trace.trace_weightMatrix_pow_succ_eq_finsum`). This specialises
  `CyclicWord.Trace.trace_indexed_card` to edges with one tail and one head, for which a closed
  walk has exactly one closed assignment of states
  (`CyclicWord.Trace.natCard_witness_tail_head`).
- In degree `N`, the harmonic trace `∑_{m ≥ 1} tr(Aᵐ)/m`, which is `-log det(1 - A)` for entries
  without constant term (`MatrixSeries.harmonic_eq_negLogDet`), is the finite sum
  `∑_{1 ≤ m ≤ N} coeff_N tr(Aᵐ)/m` (`MatrixSeries.coeff_harmonic`). So it depends only on the
  coefficients of the entries up to degree `N` (`MatrixSeries.coeff_pow_apply_congr` and
  `MatrixSeries.coeff_harmonic_congr`). For a single series without the matrix, `-log(1 - a)` is
  in degree `N` the finite sum `∑_{1 ≤ k ≤ N} coeff_N aᵏ/k`
  (`MatrixSeries.coeff_negLogOneSub_eq_sum_range`).
- For edges weighted by formal power series, the coefficient of degree `N` of the harmonic trace
  of their weight matrix is the sum over the closed walks of `m ≤ N` edges of the coefficients of
  degree `N` of the products of their weights, divided by `m`
  (`MatrixSeries.coeff_harmonic_weightMatrix`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/Matrix/`:
`CyclicWord.Trace.next`, `CyclicWord.Trace.adjacency`, `CyclicWord.Trace.Witness` and
`CyclicWord.Trace.trace_indexed_card` (`IndexedTrace.lean`), `FormalSeries.localSum`
(`FormalGeometric.lean`), `MatrixSeries.reciprocal`, `MatrixSeries.harmonicTerm` and
`MatrixSeries.harmonic` (`FormalHarmonic.lean`), and `MatrixSeries.negLogOneSub` and
`MatrixSeries.coeff_negLogOneSub` (`FormalLogDet.lean`). No declaration of the core is used.
-/

namespace Contraction

namespace CyclicWord
namespace Trace

universe u v
variable {X : Type u} {I : Type v} {k : Type*}

open Matrix

/-- The weight matrix of a finite family of weighted edges, the edge `e` going from `tail e` to
`head e`: the adjacency matrix of the edge relation `tail e = s ∧ head e = t`. -/
noncomputable def weightMatrix [Fintype I] [CommSemiring k] (tail head : I → X) (weight : I → k) :
    Matrix X X k :=
  adjacency (fun e s t => tail e = s ∧ head e = t) weight

/-- The entry of the weight matrix of the edges at `(s, t)` is the sum of the weights of the edges
from `s` to `t`. -/
theorem weightMatrix_apply [Fintype I] [CommSemiring k] [DecidableEq X] (tail head : I → X)
    (weight : I → k) (s t : X) :
    weightMatrix tail head weight s t =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = s ∧ head e = t), weight e := by
  rw [Finset.sum_filter]
  simp only [weightMatrix, adjacency]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr

/-- For edges with one tail and one head, a word of edges has a closed assignment of states, and
then exactly one, when each edge ends where the next one begins, the last and the first
included. -/
theorem natCard_witness_tail_head [DecidableEq X] (tail head : I → X) {n : ℕ}
    (w : Fin (n + 1) → I) :
    Nat.card (Witness (fun e s t => tail e = s ∧ head e = t) w) =
      if ∀ j, head (w j) = tail (w (next j)) then 1 else 0 := by
  split_ifs with h
  · have : Unique (Witness (fun e s t => tail e = s ∧ head e = t) w) :=
      { default := ⟨fun j => tail (w j), fun j => ⟨rfl, h j⟩⟩
        uniq := fun q => Subtype.ext (funext fun j => ((q.2 j).1).symm) }
    exact Nat.card_unique
  · have : IsEmpty (Witness (fun e s t => tail e = s ∧ head e = t) w) :=
      ⟨fun q => h fun j => (q.2 j).2.trans (q.2 (next j)).1.symm⟩
    exact Nat.card_of_isEmpty

/-- **Traces of powers**: the trace of the power `n + 1` of the weight matrix of the edges is the
sum, over the words `w` of `n + 1` edges that form closed walks, of the products of the weights of
their edges. -/
theorem trace_weightMatrix_pow_succ [Fintype X] [DecidableEq X] [Fintype I] [CommSemiring k]
    (tail head : I → X) (weight : I → k) (n : ℕ) :
    (weightMatrix tail head weight ^ (n + 1)).trace =
      ∑ w : Fin (n + 1) → I,
        if ∀ j, head (w j) = tail (w (next j)) then ∏ j, weight (w j) else 0 := by
  rw [weightMatrix, trace_indexed_card]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [natCard_witness_tail_head]
  split_ifs <;> simp

/-- A word of `n + 1` letters, read as a function on positions, relates each letter to the next by
`R`, the last letter to the first included, exactly when it is a chain of `R` around its
cycle. -/
theorem forall_next_iff_chain {n : ℕ} (R : I → I → Prop) (w : Fin (n + 1) → I) :
    (∀ j, R (w j) (w (next j))) ↔ Cycle.Chain R (List.ofFn w : Cycle I) := by
  have hne : List.ofFn w ≠ [] := by simp
  have hlast : (List.ofFn w).getLast hne = w (Fin.last n) := by
    rw [List.getLast_eq_getElem, List.getElem_ofFn]
    congr 1
    ext
    simp only [List.length_ofFn, Fin.val_last, Nat.add_sub_cancel]
  have hhead : (List.ofFn w).head? = some (w 0) := by
    simp [List.ofFn_succ]
  have hnext : ∀ i (hi : i + 1 < n + 1), next (⟨i, by omega⟩ : Fin (n + 1)) = ⟨i + 1, hi⟩ :=
    fun i hi => Fin.ext (Nat.mod_eq_of_lt hi)
  have hnext_last : next (Fin.last n) = 0 := Fin.ext (by simp [next])
  rw [Cycle.chain_ne_nil R hne, hlast, List.isChain_cons, List.isChain_ofFn, hhead]
  simp only [Option.mem_def, Option.some.injEq, forall_eq']
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · simpa [hnext_last] using h (Fin.last n)
    · simpa [hnext i hi] using h ⟨i, by omega⟩
  · rintro ⟨h0, h⟩ j
    by_cases hj : j.1 + 1 < n + 1
    · have hj' := h j.1 hj
      rwa [← hnext j.1 hj] at hj'
    · have hjl : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hjl, hnext_last]
      exact h0

/-- The words of `n + 1` letters of `I` that are closed chains of `R` are finitely many. -/
theorem finite_closedWords [Finite I] (R : I → I → Prop) (n : ℕ) :
    Finite {l : List I // Cycle.Chain R (l : Cycle I) ∧ l.length = n + 1} := by
  have hs : ({l : List I | Cycle.Chain R (l : Cycle I) ∧ l.length = n + 1} : Set (List I)).Finite :=
    (List.finite_length_eq I (n + 1)).subset fun _ hl => hl.2
  exact hs.to_subtype

/-- **Closed walks**: the trace of the power `n + 1` of the weight matrix of the edges is the sum,
over the closed walks of `n + 1` edges, taken as the words of edges that are chains of
`fun e e' => head e = tail e'` around their cycles, of the products of the weights of their
edges. -/
theorem trace_weightMatrix_pow_succ_eq_finsum [Fintype X] [DecidableEq X] [Fintype I]
    [CommSemiring k] (tail head : I → X) (weight : I → k) (n : ℕ) :
    (weightMatrix tail head weight ^ (n + 1)).trace =
      ∑ᶠ l : {l : List I // Cycle.Chain (fun e e' => head e = tail e') (l : Cycle I) ∧
          l.length = n + 1}, (l.1.map weight).prod := by
  classical
  set R : I → I → Prop := fun e e' => head e = tail e' with hR
  let g : {w : Fin (n + 1) → I // Cycle.Chain R (List.ofFn w : Cycle I)} →
      {l : List I // Cycle.Chain R (l : Cycle I) ∧ l.length = n + 1} :=
    fun w => ⟨List.ofFn w.1, w.2, List.length_ofFn⟩
  have hofFn : ∀ l : List I, ∀ hl : l.length = n + 1,
      List.ofFn (fun j : Fin (n + 1) => l[j.1]'(by omega)) = l := fun l hl =>
    List.ext_getElem (by rw [List.length_ofFn, hl]) fun i _ _ => by rw [List.getElem_ofFn]
  have hg : Function.Bijective g := by
    constructor
    · intro w w' h
      exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
    · rintro ⟨l, hch, hl⟩
      refine ⟨⟨fun j => l[j.1]'(by omega), by rw [hofFn l hl]; exact hch⟩, Subtype.ext ?_⟩
      exact hofFn l hl
  have h1 : ∑ᶠ w : {w : Fin (n + 1) → I // Cycle.Chain R (List.ofFn w : Cycle I)},
      ((List.ofFn w.1).map weight).prod =
        ∑ᶠ l : {l : List I // Cycle.Chain R (l : Cycle I) ∧ l.length = n + 1},
          (l.1.map weight).prod :=
    finsum_eq_of_bijective g hg fun _ => rfl
  rw [← h1, finsum_eq_sum_of_fintype,
    ← Finset.sum_subtype (p := fun w : Fin (n + 1) → I => Cycle.Chain R (List.ofFn w : Cycle I))
      (Finset.univ.filter fun w : Fin (n + 1) → I => Cycle.Chain R (List.ofFn w : Cycle I))
      (fun w => by simp) (fun w => ((List.ofFn w).map weight).prod),
    Finset.sum_filter, trace_weightMatrix_pow_succ]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [List.map_ofFn, List.prod_ofFn]
  by_cases h : ∀ j, head (w j) = tail (w (next j))
  · have h' : Cycle.Chain R (List.ofFn w : Cycle I) := (forall_next_iff_chain R w).mp h
    rw [ite_eq_left h, ite_eq_left h']
    rfl
  · have h' : ¬Cycle.Chain R (List.ofFn w : Cycle I) :=
      fun hc => h ((forall_next_iff_chain R w).mpr hc)
    rw [ite_eq_right h, ite_eq_right h']

end Trace
end CyclicWord

namespace MatrixSeries

open PowerSeries

section Congr

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommSemiring R]

/-- The coefficients up to degree `N` of the entries of the powers of `A` depend only on those
of the entries of `A`. -/
theorem coeff_pow_apply_congr {A B : Matrix n n (PowerSeries R)} {N : ℕ}
    (h : ∀ i j, ∀ m ≤ N, coeff m (A i j) = coeff m (B i j)) (k : ℕ) (i j : n) {m : ℕ}
    (hm : m ≤ N) : coeff m ((A ^ k) i j) = coeff m ((B ^ k) i j) := by
  induction k generalizing i j m with
  | zero => simp only [pow_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.1 hp
    rw [ih i l (by omega), h l j p.2 (by omega)]

end Congr

section Harmonic

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] [Algebra ℚ R]

/-- In degree `N`, the harmonic trace is the finite sum `∑_{1 ≤ m ≤ N} coeff_N tr(Aᵐ)/m`. -/
theorem coeff_harmonic (A : Matrix n n (PowerSeries R)) (N : ℕ) :
    coeff N (harmonic A) =
      ∑ m ∈ Finset.range N, algebraMap ℚ R ((m : ℚ) + 1)⁻¹ * coeff N ((A ^ (m + 1)).trace) := by
  have h0 : coeff N (harmonicTerm A 0) = 0 := by
    rw [harmonicTerm, ite_eq_left rfl, map_zero]
  rw [harmonic, FormalSeries.localSum, coeff_mk, Finset.sum_range_succ', h0, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [harmonicTerm, ite_eq_right (Nat.succ_ne_zero m), reciprocal, coeff_C_mul, Nat.cast_succ]

/-- In degree `N`, the series `-log(1 - a)` is the finite sum `∑_{1 ≤ k ≤ N} coeff_N aᵏ/k`. -/
theorem coeff_negLogOneSub_eq_sum_range (a : PowerSeries R) (N : ℕ) :
    coeff N (negLogOneSub a) =
      ∑ k ∈ Finset.range N, algebraMap ℚ R ((k : ℚ) + 1)⁻¹ * coeff N (a ^ (k + 1)) := by
  rw [coeff_negLogOneSub, Finset.sum_range_succ', ite_eq_left rfl, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ite_eq_right (Nat.succ_ne_zero k), Nat.cast_succ]

/-- **Truncation**: if the entries of `A` and `B` agree up to degree `N`, so do their harmonic
traces in degree `N`. -/
theorem coeff_harmonic_congr {A B : Matrix n n (PowerSeries R)} {N : ℕ}
    (h : ∀ i j, ∀ m ≤ N, coeff m (A i j) = coeff m (B i j)) :
    coeff N (harmonic A) = coeff N (harmonic B) := by
  rw [coeff_harmonic, coeff_harmonic]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => coeff_pow_apply_congr h (m + 1) i i le_rfl

/-- **Harmonic trace of a weight matrix of edges**: for edges weighted by formal power series, the
coefficient of degree `N` of the harmonic trace of the weight matrix of the edges is the sum, over
the closed walks of `m + 1 ≤ N` edges, of the coefficients of degree `N` of the products of their
weights, divided by `m + 1`. -/
theorem coeff_harmonic_weightMatrix {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    (tail head : I → X) (weight : I → PowerSeries R) (N : ℕ) :
    coeff N (harmonic (CyclicWord.Trace.weightMatrix tail head weight)) =
      ∑ m ∈ Finset.range N, algebraMap ℚ R ((m : ℚ) + 1)⁻¹ *
        ∑ᶠ l : {l : List I // Cycle.Chain (fun e e' => head e = tail e') (l : Cycle I) ∧
            l.length = m + 1},
          coeff N (l.1.map weight).prod := by
  rw [coeff_harmonic]
  refine Finset.sum_congr rfl fun m _ => ?_
  have := CyclicWord.Trace.finite_closedWords (fun e e' => head e = tail e') m
  rw [CyclicWord.Trace.trace_weightMatrix_pow_succ_eq_finsum, map_finsum _ (Set.toFinite _)]

end Harmonic

end MatrixSeries

end Contraction
