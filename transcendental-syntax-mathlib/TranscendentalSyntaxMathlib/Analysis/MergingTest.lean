import TranscendentalSyntaxMathlib.Analysis.BanachMeasurements
import TranscendentalSyntaxMathlib.Analysis.ForcedDeterminant
import TranscendentalSyntaxMathlib.Analysis.InteractionGraphs

/-!
# The merging test on interaction graphs

Paper II (Algebra) at main c21fa109, the test of Proposition 7.19 (*The determinant is forced*,
ALG-111) on the interaction graphs of Definition 7.10 (ALG-102): `F` has one edge, of weight `1`,
from a vertex `v'` to a vertex `v`, and `G` has `k` edges from `v` to `v'` (`Words.testF` and
`Words.testG`, with `v = 0` and `v' = 1` in `Fin 2`), for every `k ≥ 2` and all weights
`w₁, …, w_k` in `(0, 1)` with a sum `S` less than `1`.

- Proposition 7.19 supposes that merging does not change `⟦F, G⟧_m`, for `m` with values in
  `[0, ∞]` (`Words.MergingUnchanged`, for values in any commutative topological monoid). By the
  circuits of the test (`Words.graphMeasurement_testG`, `Words.graphMeasurement_merged_testG`),
  this is the identity `m(S) = ∑_c m(w_c)` over the primitive words up to rotation, as the proof
  of the proposition reads it (`Words.mergingUnchanged_iff`), which is the hypothesis of
  `Words.determinant_forced` of `ForcedDeterminant`. So `m = ∞` on `(0, 1)`, or
  `m(x) = -c log(1 - x)` there for some `c ≥ 0`
  (`Words.determinant_forced_of_mergingUnchanged`). With values in `[0, ∞]`, where every sum
  converges, to `∞` if need be, `Words.MergingUnchanged` is the hypothesis of the proposition.
  With real values a divergent sum counts as `0` in it; the test for real values is
  `Words.PassesTest`, below.
- The paragraph *Any sign* after the proof: a real function `m` passes the test
  (`Words.PassesTest`) when the sum that defines `⟦F, G⟧_m` converges absolutely and merging does
  not change it. This is the identity with absolute convergence, `Words.MergingKeeps` of
  `MeasurementWords`, on which the results of Section 7 are proved
  (`Words.passesTest_iff_mergingKeeps`). With values in a normed group and the norm, as Remark
  7.31 (ALG-187) reads the test in a real Banach space, the test (`Words.PassesTestIn`) is
  `Words.MergingKeepsIn` of `BanachMeasurements` (`Words.passesTestIn_iff_mergingKeepsIn`).

The measurements of the test do not depend on the vertices: `Words.graphMeasurement_eq_tsum` and
`Words.graphMeasurement_merged_parallel` of `InteractionGraphs` hold for any `v` and `v'`.

Uses `Words.WeightedGraph`, `Words.WeightedGraph.src`, `Words.WeightedGraph.tgt`,
`Words.WeightedGraph.oneEdge`, `Words.WeightedGraph.parallel`, `Words.WeightedGraph.merged`,
`Words.Circuit`, `Words.circuitWeight`, `Words.graphMeasurement`, `Words.graphMeasurement_eq_tsum`,
`Words.graphMeasurement_merged_parallel` and `Words.summable_circuit_iff` of `InteractionGraphs`,
`Words.MergingKeeps` of `MeasurementWords`, `Words.MergingKeepsIn` of `BanachMeasurements`,
`Words.determinant_forced` of `ForcedDeterminant`, and `Words.PrimitiveCycle` and `Words.weight`
of `PrimitiveWords`. No declaration of the core is used.
-/

namespace Contraction
namespace Words

open scoped ENNReal

/-- The graph `F` of the test: one edge, of weight `1`, from the vertex `1` to the vertex `0` of
`Fin 2`. -/
abbrev testF : WeightedGraph (Fin 2) Unit ℝ := WeightedGraph.oneEdge 1 0

/-- The graph `G` of the test: `k` edges, from the vertex `0` to the vertex `1`, of weights
`w`. -/
abbrev testG {k : ℕ} (w : Fin k → ℝ) : WeightedGraph (Fin 2) (Fin k) ℝ :=
  WeightedGraph.parallel 0 1 w

/-- The edge of `F` goes from `1` to `0`. -/
theorem testF_src_tgt : testF.src () = 1 ∧ testF.tgt () = 0 := ⟨rfl, rfl⟩

/-- The edges of `G` go from `0` to `1`. -/
theorem testG_src_tgt {k : ℕ} (w : Fin k → ℝ) (i : Fin k) :
    (testG w).src i = 0 ∧ (testG w).tgt i = 1 := ⟨rfl, rfl⟩

section Monoid

variable {M : Type*} [AddCommMonoid M] [TopologicalSpace M]

/-- Before merging, `⟦F, G⟧_m` is the sum of `m` over the primitive words up to rotation, at
their weights. -/
theorem graphMeasurement_testG (m : ℝ → M) {k : ℕ} (w : Fin k → ℝ) :
    graphMeasurement m testF (testG w) = ∑' c : PrimitiveCycle (Fin k), m (weight w c.1) :=
  graphMeasurement_eq_tsum m testF_src_tgt (testG_src_tgt w) rfl

/-- After merging, `⟦F, Ĝ⟧_m = m(w₁ + ⋯ + w_k)`. -/
theorem graphMeasurement_merged_testG (m : ℝ → M) {k : ℕ} (hk : 0 < k) (w : Fin k → ℝ) :
    graphMeasurement m testF (testG w).merged = m (∑ i, w i) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact (graphMeasurement_merged_parallel m testF_src_tgt rfl w).trans
    (congrArg m (tsum_fintype w))

/-- **Merging does not change the measurement** of the test (Paper II (Algebra) at main
c21fa109, Proposition 7.19, ALG-111): for every `k ≥ 2` and all weights in `(0, 1)` with a sum
less than `1`, `⟦F, G⟧_m = ⟦F, Ĝ⟧_m`. With values in `[0, ∞]`, where every sum converges, this is
the hypothesis of the proposition. With real values a divergent sum counts as `0` here; the test
for real values is `PassesTest`. -/
def MergingUnchanged (m : ℝ → M) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
    graphMeasurement m testF (testG w) = graphMeasurement m testF (testG w).merged

/-- Merging does not change the measurement exactly when `m(S) = ∑_c m(w_c)` over the primitive
words up to rotation, as the proof of Proposition 7.19 reads the hypothesis. -/
theorem mergingUnchanged_iff {m : ℝ → M} :
    MergingUnchanged m ↔ ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) →
      ∑ i, w i < 1 → ∑' c : PrimitiveCycle (Fin k), m (weight w c.1) = m (∑ i, w i) := by
  unfold MergingUnchanged
  refine forall_congr' fun k => forall_congr' fun hk => forall_congr' fun w =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [graphMeasurement_testG, graphMeasurement_merged_testG m (by omega) w]

end Monoid

/-- **Proposition 7.19** (*The determinant is forced*, Paper II (Algebra) at main c21fa109,
ALG-111), with its hypothesis: if merging does not change `⟦F, G⟧_m` in the test, for `m` with
values in `[0, ∞]`, then `m(x) = ∞` for every `x ∈ (0, 1)`, or `m(x) = -c log(1 - x)` on
`(0, 1)` for some `c ≥ 0`. -/
theorem determinant_forced_of_mergingUnchanged (m : ℝ → ℝ≥0∞) (h : MergingUnchanged m) :
    (∀ x, 0 < x → x < 1 → m x = ⊤) ∨
      ∃ c : ℝ, 0 ≤ c ∧ ∀ x, 0 < x → x < 1 → m x = ENNReal.ofReal (-c * Real.log (1 - x)) :=
  determinant_forced m fun k hk w hw hS => (mergingUnchanged_iff.mp h k hk w hw hS).symm

/-- **Passes the test** (Paper II (Algebra) at main c21fa109, the paragraph *Any sign* after
Proposition 7.19, ALG-111): for every `k ≥ 2` and all weights `w₁, …, w_k` in `(0, 1)` with a
sum less than `1`, the sum that defines `⟦F, G⟧_m` converges absolutely and merging does not
change it. -/
def PassesTest (m : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
    Summable (fun ξ : Circuit testF (testG w) => |m (circuitWeight ξ)|) ∧
      graphMeasurement m testF (testG w) = graphMeasurement m testF (testG w).merged

/-- A real function passes the test exactly when it satisfies `MergingKeeps`, the identity on the
primitive words up to rotation with absolute convergence, as the paragraph reads it. -/
theorem passesTest_iff_mergingKeeps {m : ℝ → ℝ} : PassesTest m ↔ MergingKeeps m := by
  unfold PassesTest MergingKeeps
  refine forall_congr' fun k => forall_congr' fun hk => forall_congr' fun w =>
    forall_congr' fun _ => forall_congr' fun _ => and_congr ?_ ?_
  · exact summable_circuit_iff (fun x => |m x|) testF_src_tgt (testG_src_tgt w) rfl
  · rw [graphMeasurement_testG, graphMeasurement_merged_testG m (by omega) w]

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- **Passes the test** with values in a normed group, with the norm, as Paper II (Algebra) at
main c21fa109, Remark 7.31 (ALG-187), reads it in a real Banach space: for every `k ≥ 2` and all
weights in `(0, 1)` with a sum less than `1`, the sum that defines `⟦F, G⟧_m` converges
absolutely, in norm, and merging does not change it. No completeness is assumed: in a group that
is not complete, a family that is summable in norm may have no sum, and its `tsum` is then `0`, as
in `MergingKeepsIn`, with which the test agrees in every normed group. -/
def PassesTestIn (m : ℝ → E) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
    Summable (fun ξ : Circuit testF (testG w) => ‖m (circuitWeight ξ)‖) ∧
      graphMeasurement m testF (testG w) = graphMeasurement m testF (testG w).merged

/-- With values in a normed group, the test is `MergingKeepsIn`. -/
theorem passesTestIn_iff_mergingKeepsIn {m : ℝ → E} : PassesTestIn m ↔ MergingKeepsIn m := by
  unfold PassesTestIn MergingKeepsIn
  refine forall_congr' fun k => forall_congr' fun hk => forall_congr' fun w =>
    forall_congr' fun _ => forall_congr' fun _ => and_congr ?_ ?_
  · exact summable_circuit_iff (fun x => ‖m x‖) testF_src_tgt (testG_src_tgt w) rfl
  · rw [graphMeasurement_testG, graphMeasurement_merged_testG m (by omega) w]

end Normed

end Words
end Contraction
