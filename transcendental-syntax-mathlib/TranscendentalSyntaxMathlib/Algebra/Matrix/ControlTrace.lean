import TranscendentalSyntaxMathlib.Algebra.Matrix.IndexedTrace
import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# Indexed control traces with additive charges

Each indexed edge has specified source and target states. Unlike a
ground-term trace, the compatible control-state assignment of a rooted
word is unique. Additive monoid algebra coefficients record the sum
of edge charges, independently of the number of edges.
-/

namespace Contraction
namespace CyclicWord
namespace Trace

universe u v
variable {X : Type u} {I : Type v} {K L : Type*}

open scoped BigOperators

/-- The actual source and destination of an indexed control edge. -/
def controlEdge (src dst : I → X) (i : I) (s t : X) : Prop :=
  s = src i ∧ t = dst i

/-- A cyclic indexed word with compatible consecutive control tags. -/
def controlCloses {n : Nat} (src dst : I → X) (w : Fin (n + 1) → I) : Prop :=
  ∀ j, dst (w j) = src (w (next j))

open scoped Classical in
/-- A control-compatible indexed word contributes its weight once,
with no ground-state witness multiplicity. -/
theorem trace_control [Fintype X] [DecidableEq X] [Fintype I] [CommSemiring K]
    (src dst : I → X) (weight : I → K) (n : Nat) :
    Matrix.trace (adjacency (controlEdge src dst) weight ^ (n + 1)) =
      ∑ w : Fin (n + 1) → I,
        if controlCloses src dst w then ∏ j, weight (w j) else 0 := by
  classical
  rw [trace_indexed]
  apply Finset.sum_congr rfl
  intro w _
  let q₀ : Fin (n + 1) → X := fun j => src (w j)
  let f (q : Fin (n + 1) → X) : K :=
    ∏ j : Fin (n + 1),
      if controlEdge src dst (w j) (q j) (q (next j)) then weight (w j) else 0
  change (∑ q, f q) = _
  have hz : ∀ q : Fin (n + 1) → X, q ≠ q₀ → f q = 0 := by
    intro q hq
    have hn : ¬ ∀ j, q j = q₀ j := fun h => hq (funext h)
    obtain ⟨j, hj⟩ := not_forall.mp hn
    unfold f
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact ite_eq_right (fun h => hj h.1)
  calc
    (∑ q, f q) = f q₀ :=
      Finset.sum_eq_single q₀ (fun q _ hq => hz q hq)
        (fun h => (h (Finset.mem_univ q₀)).elim)
    _ = _ := by
      by_cases hc : controlCloses src dst w
      · rw [ite_eq_left hc]
        unfold f
        apply Finset.prod_congr rfl
        intro j _
        exact ite_eq_left ⟨rfl, (hc j).symm⟩
      · rw [ite_eq_right hc]
        have hn : ¬ ∀ j, dst (w j) = src (w (next j)) := hc
        obtain ⟨j, hj⟩ := not_forall.mp hn
        unfold f
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        exact ite_eq_right (fun h => hj h.2.symm)

/-- Each edge contributes a monomial in the additive monoid algebra.
For L = Fin d → Int this is the Laurent algebra in d variables.
L = Nat × (Fin d → Int) additionally records total degree. -/
noncomputable def chargeAdjacency [Fintype I] [CommSemiring K] [AddCommMonoid L]
    (src dst : I → X) (weight : I → K) (charge : I → L) :
    Matrix X X (AddMonoidAlgebra K L) :=
  adjacency (controlEdge src dst) (fun i => AddMonoidAlgebra.single (charge i) (weight i))

open scoped Classical in
/-- A coefficient of the trace selects exactly the compatible indexed
words of the indicated total charge. Signed weights are allowed. -/
theorem trace_charge_coeff [Fintype X] [DecidableEq X] [Fintype I]
    [CommSemiring K] [AddCommMonoid L]
    (src dst : I → X) (weight : I → K) (charge : I → L) (n : Nat) (b : L) :
    (Matrix.trace (chargeAdjacency src dst weight charge ^ (n + 1))).coeff b =
      ∑ w : Fin (n + 1) → I,
        if controlCloses src dst w ∧ (∑ j, charge (w j)) = b
        then ∏ j, weight (w j) else 0 := by
  classical
  unfold chargeAdjacency
  rw [trace_control]
  simp only [AddMonoidAlgebra.coeff_sum, sum_apply]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hc : controlCloses src dst w
  · simp only [hc, true_and, AddMonoidAlgebra.prod_single]
    change (Finsupp.single (∑ j, charge (w j)) (∏ j, weight (w j))) b = _
    simp only [Finsupp.single_apply, @eq_comm _ b]
  · simp [hc]

end Trace
end CyclicWord
end Contraction
