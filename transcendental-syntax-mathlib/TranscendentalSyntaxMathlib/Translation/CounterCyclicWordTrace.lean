import TranscendentalSyntaxMathlib.Matrix.ControlTrace
import TranscendentalSyntaxMathlib.Translation.CyclicWordTrace
import TranscendentalSyntax.Cycles.Counters.Tuple

/-!
# Weighted Laurent realization of accepted counter words

The graph states are finite control states, represented by injective
rigid symbol tags. They are not ground term assignments. The Laurent
coefficient at zero charge counts accepted indexed words exactly once.
The existing rooted-word bijection and harmonic execution identity
supply the weights of execution classes.
-/

namespace Contraction
namespace CyclicWord

open TranscendentalSyntax

universe u v
variable {ι : Type u} {Symbol : Type v} {X : Type*} {K : Type*}

open scoped BigOperators

/-- The displacement of an indexed rule as a vector in the charge group. -/
def counterCharge (d : Nat) (r : ι → Nat → UnaryCounter.Rule) (i : ι) :
    Fin d → Int :=
  fun k => (r i k.val).displacement

/-- Finite cyclic control equations coincide with the source word's
indexed control equations. Injective tags need not exhaust the alphabet. -/
theorem controlCloses_iff_compatible (tag : X → Symbol) (ht : Function.Injective tag)
    (src dst : ι → X) (n : Nat) (w : Fin (n + 1) → ι) :
    Trace.controlCloses src dst w ↔
      CounterTuple.ControlCompatible (tag ∘ src) (tag ∘ dst) (List.ofFn w) := by
  constructor
  · intro h j hj i l hi hl
    have hj' : j < n + 1 := by simpa using hj
    have hk : (j + 1) % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
    rw [List.getElem?_ofFn, dite_eq_left hj'] at hi
    rw [List.length_ofFn, List.getElem?_ofFn, dite_eq_left hk] at hl
    have he : w ⟨j, hj'⟩ = i := Option.some.inj hi
    have hf : w ⟨(j + 1) % (n + 1), hk⟩ = l := Option.some.inj hl
    subst i
    subst l
    exact congrArg tag (h ⟨j, hj'⟩)
  · intro h j
    have hj : j.val < (List.ofFn w).length := by simpa using j.isLt
    have hi : (List.ofFn w)[j.val]? = some (w j) := by
      rw [List.getElem?_ofFn, dite_eq_left j.isLt]
    have hl : (List.ofFn w)[(j.val + 1) % (List.ofFn w).length]? =
        some (w (Trace.next j)) := by
      rw [List.length_ofFn, List.getElem?_ofFn,
        dite_eq_left (Nat.mod_lt _ (Nat.succ_pos n))]
      rfl
    exact ht (h j.val hj (w j) (w (Trace.next j)) hi hl)

/-- The list recursion for signed charge is the sum of edge displacements. -/
theorem charge_eq_sum_map (w : List UnaryCounter.Rule) :
    UnaryCounter.charge w = (w.map UnaryCounter.Rule.displacement).sum := by
  induction w with
  | nil => rfl
  | cons e w ih => simp [UnaryCounter.charge, ih]

/-- Total charge in the additive group is zero exactly when every
source coordinate has zero signed displacement. -/
theorem sum_charge_iff (d : Nat) (r : ι → Nat → UnaryCounter.Rule)
    (n : Nat) (w : Fin (n + 1) → ι) :
    (∑ j, counterCharge d r (w j)) = 0 ↔
      ∀ k < d, UnaryCounter.charge ((List.ofFn w).map fun i => r i k) = 0 := by
  have hcoord (k : Fin d) :
      UnaryCounter.charge ((List.ofFn w).map fun i => r i k.val) =
        (∑ j, counterCharge d r (w j)) k := by
    rw [charge_eq_sum_map, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    simp only [Finset.sum_apply, counterCharge, Function.comp_def]
  constructor
  · intro h k hk
    rw [hcoord ⟨k, hk⟩, h]
    rfl
  · intro h
    funext k
    rw [← hcoord k, h k.val k.isLt]
    rfl

/-- The arithmetic condition in the Laurent coefficient is precisely
local solvability of the original nonempty indexed word. -/
theorem control_charge_iff_local (c nil base : Symbol) (d : Nat)
    (tag : X → Symbol) (ht : Function.Injective tag) (src dst : ι → X)
    (r : ι → Nat → UnaryCounter.Rule) (n : Nat) (w : Fin (n + 1) → ι) :
    (Trace.controlCloses src dst w ∧ (∑ j, counterCharge d r (w j)) = 0) ↔
      ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves
        (CounterTuple.patterns c nil d (tag ∘ src) (tag ∘ dst) r) (List.ofFn w) σ := by
  rw [controlCloses_iff_compatible tag ht src dst n w, sum_charge_iff d r n w]
  exact (CounterTuple.indexed_local_iff_control_and_charge c nil base d
    (tag ∘ src) (tag ∘ dst) r (List.ofFn w) (by simp)).symm

/-- No ground substitutions enter this exact equality. -/
theorem trace_counter_tupleMass [Fintype X] [DecidableEq X] [Fintype ι]
    [CommSemiring K] (c nil base : Symbol) (d : Nat)
    (tag : X → Symbol) (ht : Function.Injective tag) (src dst : ι → X)
    (r : ι → Nat → UnaryCounter.Rule) (weight : ι → K) (n : Nat) :
    (Matrix.trace (Trace.chargeAdjacency src dst weight (counterCharge d r) ^
      (n + 1))).coeff 0 =
      tupleMass (CounterTuple.patterns c nil d (tag ∘ src) (tag ∘ dst) r) weight n := by
  classical
  rw [Trace.trace_charge_coeff]
  unfold tupleMass
  apply Finset.sum_congr rfl
  intro w _
  have he := control_charge_iff_local c nil base d tag ht src dst r n w
  by_cases h : Trace.controlCloses src dst w ∧ (∑ j, counterCharge d r (w j)) = 0
  · rw [ite_eq_left h, ite_eq_left (he.mp h), one_mul]
  · rw [ite_eq_right h, ite_eq_right (fun hs => h (he.mpr hs)), zero_mul]

/-- The constant Laurent coefficient is the original accepted rooted
word sum, for arbitrary semiring weights. -/
theorem trace_counter_wordSum [Fintype X] [DecidableEq X] [Fintype ι]
    [CommSemiring K] (p c nil base : Symbol) (d : Nat)
    (tag : X → Symbol) (ht : Function.Injective tag) (src dst : ι → X)
    (r : ι → Nat → UnaryCounter.Rule) (A : Symbol → Prop) (hp : A p)
    (weight : ι → K) (n : Nat) :
    (Matrix.trace (Trace.chargeAdjacency src dst weight (counterCharge d r) ^
      (n + 1))).coeff 0 =
      ∑ w ∈ wordsOfLength (TranscendentalSyntax.CyclicWord.programme p
        (CounterTuple.patterns c nil d (tag ∘ src) (tag ∘ dst) r)) A (n + 1),
        (w.val.map weight).prod := by
  rw [trace_counter_tupleMass c nil base d tag ht src dst r weight n,
    tupleMass_eq_wordSum p _ A hp]

/-- In the unit-degree fragment the original augmented weighted
execution has exactly the harmonic Laurent trace coefficients.
The denominator counts occurrences, not witnesses. -/
theorem coeff_augmented_counterTrace [Fintype X] [DecidableEq X] [Fintype ι]
    [DecidableEq ι] [Field K] [CharZero K]
    (P : Family K Symbol ι) (A : Set Symbol) (p c nil base : Symbol) (d : Nat)
    (tag : X → Symbol) (ht : Function.Injective tag) (src dst : ι → X)
    (r : ι → Nat → UnaryCounter.Rule) (hp : p ∈ A)
    (hP : P.clause = TranscendentalSyntax.CyclicWord.programme p
      (CounterTuple.patterns c nil d (tag ∘ src) (tag ∘ dst) r))
    (hd : ∀ i, P.degree i = 1) (n : Nat) :
    PowerSeries.coeff (n + 1) (seriesAugmentation (P.weightedExecution A)) =
      (Matrix.trace (Trace.chargeAdjacency src dst P.weight (counterCharge d r) ^
        (n + 1))).coeff 0 / ((n + 1 : Nat) : K) := by
  rw [coeff_augmented_wordSum P A p _ hp hP hd, hP,
    ← trace_counter_wordSum p c nil base d tag ht src dst r (· ∈ A) hp P.weight n]

end CyclicWord
end Contraction
