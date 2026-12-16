import TranscendentalSyntaxMathlib.Lists.Cycles.Counters.LogDet
import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.EdgeProbe
import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.ChargeProbe

/-!
# Indexed source contexts

Realize a single probe by one independent-counter rule, and preserve
addition under disjoint union of indexed source rules. The rule index
is never identified with its pattern or its control endpoints.
-/

namespace Contraction
namespace CyclicWord

open TranscendentalSyntax
universe u v w
variable {ι : Type u} {κ : Type v} {X : Type w} {K : Type*}

/-- A unary rule with the prescribed signed displacement. -/
def ruleOfCharge (s : Int) : UnaryCounter.Rule :=
  ⟨(-s).toNat, s.toNat⟩

@[simp] theorem displacement_ruleOfCharge (s : Int) :
    (ruleOfCharge s).displacement = s := by
  change (s.toNat : Int) - ((-s).toNat : Int) = s
  omega

/-- A single rule realizes any prescribed vector of displacements.
Coordinates outside the actual tuple have no effect. -/
def rulesOfCharge (d : Nat) (b : Fin d → Int) : Unit → Nat → UnaryCounter.Rule :=
  fun _ k => if h : k < d then ruleOfCharge (b ⟨k, h⟩) else ruleOfCharge 0

theorem counterCharge_rulesOfCharge (d : Nat) (b : Fin d → Int) (e : Unit) :
    counterCharge d (rulesOfCharge d b) e = b := by
  funext k
  simp [counterCharge, rulesOfCharge, k.isLt]

/-- Indexed disjoint union of two source rule families corresponds
exactly to addition of the Laurent-valued adjacency matrices. -/
theorem counterSeriesAdjacency_sum [Fintype ι] [Fintype κ] [CommSemiring K]
    (s₁ t₁ : ι → X) (w₁ : ι → K) (l₁ : ι → Nat)
    (s₂ t₂ : κ → X) (w₂ : κ → K) (l₂ : κ → Nat)
    (d : Nat) (r₁ : ι → Nat → UnaryCounter.Rule) (r₂ : κ → Nat → UnaryCounter.Rule) :
    counterSeriesAdjacency (Sum.elim s₁ s₂) (Sum.elim t₁ t₂)
      (Sum.elim w₁ w₂) (Sum.elim l₁ l₂) d (Sum.elim r₁ r₂) =
      counterSeriesAdjacency s₁ t₁ w₁ l₁ d r₁ +
        counterSeriesAdjacency s₂ t₂ w₂ l₂ d r₂ := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply, counterSeriesAdjacency_apply,
    counterSeriesAdjacency_apply, counterSeriesAdjacency_apply, Fintype.sum_sum_type]
  rfl

/-- The opposite-charge unit probe is the adjacency of an actual
singleton independent-counter rule family. -/
theorem counterSeriesAdjacency_probe [Field K] [DecidableEq X]
    (d : Nat) (b : Fin d → Int) (j i : X) :
    counterSeriesAdjacency (fun _ : Unit => j) (fun _ => i)
      (fun _ => (1 : K)) (fun _ => 1) d (rulesOfCharge d (-b)) =
      MatrixSeries.edgeProbe j i (DegreeCharge.probeScalar b) := by
  classical
  have hm : PowerSeries.monomial 1 (AddMonoidAlgebra.single (-b) (1 : K)) =
      DegreeCharge.probeScalar b := by
    unfold DegreeCharge.probeScalar
    apply PowerSeries.ext
    intro m
    rw [PowerSeries.coeff_monomial, PowerSeries.coeff_mul_C, PowerSeries.coeff_X]
    split <;> simp_all
  apply Matrix.ext
  intro x y
  rw [counterSeriesAdjacency_apply]
  simp only [Fintype.sum_unique, counterCharge_rulesOfCharge, hm,
    MatrixSeries.edgeProbe, Trace.controlEdge]

end CyclicWord
end Contraction
