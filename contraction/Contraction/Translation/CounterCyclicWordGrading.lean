import Contraction.Translation.CounterCyclicWordTrace
import Contraction.Translation.CyclicWordGrading

/-!
# Joint degree and displacement realization

Mark edge weights by their degree in an additive monoid algebra.
The existing semiring-generic rooted-word theorem then yields all
degree slices without a second accepted-word enumeration.
-/

namespace Contraction
namespace CyclicWord

open TranscendentalSyntax
universe u v
variable {ι : Type u} {Symbol : Type v} {X : Type*} {K : Type*}
open scoped BigOperators

/-- Record both the grading and the integer displacement. -/
def gradedCounterCharge (degree : ι → Nat) (d : Nat)
    (r : ι → Nat → UnaryCounter.Rule) (i : ι) : Nat × (Fin d → Int) :=
  (degree i, counterCharge d r i)

private theorem sum_pairs {α B C : Type*} [AddCommMonoid B] [AddCommMonoid C]
    (s : Finset α) (f : α → B) (g : α → C) :
    (∑ i ∈ s, (f i, g i)) = (∑ i ∈ s, f i, ∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih] <;> rfl

private theorem list_prod_marked [CommSemiring K] (degree : ι → Nat)
    (weight : ι → K) (w : List ι) :
    (w.map (fun i => AddMonoidAlgebra.single (degree i) (weight i))).prod =
      AddMonoidAlgebra.single (w.map degree).sum (w.map weight).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih,
      AddMonoidAlgebra.single_mul_single]

/-- The joint coefficient equals a degree slice of the accepted
rooted-word mass. No new word bijection or witness count is needed. -/
theorem trace_counter_degree_wordSum [Fintype X] [DecidableEq X] [Fintype ι]
    [CommSemiring K] (p c nil base : Symbol) (d : Nat)
    (tag : X → Symbol) (ht : Function.Injective tag) (src dst : ι → X)
    (r : ι → Nat → UnaryCounter.Rule) (A : Symbol → Prop) (hp : A p)
    (weight : ι → K) (degree : ι → Nat) (n m : Nat) :
    (Matrix.trace (Trace.chargeAdjacency src dst weight (gradedCounterCharge degree d r) ^
      (n + 1))).coeff (m, 0) =
      ∑ w ∈ (wordsOfLength (TranscendentalSyntax.CyclicWord.programme p
        (CounterTuple.patterns c nil d (tag ∘ src) (tag ∘ dst) r)) A (n + 1)).filter
          (fun w => (w.val.map degree).sum = m), (w.val.map weight).prod := by
  classical
  let marked : ι → AddMonoidAlgebra K Nat :=
    fun i => AddMonoidAlgebra.single (degree i) (weight i)
  have hword := trace_counter_wordSum p c nil base d tag ht src dst r A hp marked n
  have htrace :
      (Matrix.trace (Trace.chargeAdjacency src dst weight (gradedCounterCharge degree d r) ^
        (n + 1))).coeff (m, 0) =
      ((Matrix.trace (Trace.chargeAdjacency src dst marked (counterCharge d r) ^
        (n + 1))).coeff 0).coeff m := by
    rw [Trace.trace_charge_coeff, Trace.trace_charge_coeff]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro w _
    have hj :
        (Trace.controlCloses src dst w ∧ (∑ j, gradedCounterCharge degree d r (w j)) = (m, 0)) ↔
        (Trace.controlCloses src dst w ∧ (∑ j, counterCharge d r (w j)) = 0) ∧
          (∑ j, degree (w j)) = m := by
      simp only [gradedCounterCharge, sum_pairs, Prod.mk.injEq]
      tauto
    by_cases h : Trace.controlCloses src dst w ∧ (∑ j, counterCharge d r (w j)) = 0
    · rw [ite_eq_left h]
      by_cases hd : (∑ j, degree (w j)) = m
      · rw [ite_eq_left (hj.mpr ⟨h, hd⟩)]
        simp [marked, AddMonoidAlgebra.coeff_single_apply, hd]
      · rw [ite_eq_right (fun hz => hd (hj.mp hz).2)]
        simp [marked, AddMonoidAlgebra.coeff_single_apply, hd]
    · rw [ite_eq_right h, ite_eq_right (fun hz => h (hj.mp hz).1)]
      rfl
  rw [htrace, hword]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  change ((w.val.map (fun i => AddMonoidAlgebra.single (degree i) (weight i))).prod).coeff m = _
  rw [list_prod_marked]
  exact AddMonoidAlgebra.coeff_single_apply

/-- Exact coefficient of the repository's augmented execution for
positive, not necessarily unit, source degrees. The zero-length term
is zero because division by zero is totalized. -/
theorem coeff_augmented_gradedCounterTrace [Fintype X] [DecidableEq X] [Fintype ι]
    [DecidableEq ι] [Field K] [CharZero K]
    (P : Family K Symbol ι) (A : Set Symbol) (p c nil base : Symbol) (d : Nat)
    (tag : X → Symbol) (ht : Function.Injective tag) (src dst : ι → X)
    (r : ι → Nat → UnaryCounter.Rule) (hp : p ∈ A)
    (hP : P.clause = TranscendentalSyntax.CyclicWord.programme p
      (CounterTuple.patterns c nil d (tag ∘ src) (tag ∘ dst) r))
    (hd : ∀ i, 0 < P.degree i) (m : Nat) :
    PowerSeries.coeff m (seriesAugmentation (P.weightedExecution A)) =
      ∑ n ∈ Finset.range (m + 1),
        (Matrix.trace (Trace.chargeAdjacency src dst P.weight
          (gradedCounterCharge P.degree d r) ^ n)).coeff (m, 0) / (n : K) := by
  classical
  rw [coeff_augmented_wordSum_positive P A p _ hp hP hd, hP]
  apply Finset.sum_congr rfl
  intro n _
  cases n with
  | zero => simp
  | succ n =>
    rw [trace_counter_degree_wordSum p c nil base d tag ht src dst r (· ∈ A)
      hp P.weight P.degree n m]

end CyclicWord
end Contraction
