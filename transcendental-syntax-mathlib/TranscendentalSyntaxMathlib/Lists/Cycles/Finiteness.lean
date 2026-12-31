import TranscendentalSyntaxMathlib.Algebra.Matrix.NonnegativeMatrices
import TranscendentalSyntaxMathlib.Lists.Cycles.Bridge

/-!
# Finiteness: the log-determinant bounds, the test and the rational decision
Theorem 5.6 (RES-049), "Finiteness", of Paper IV (Resources) at main e351704d, for a
family of rules of degree `1` with weights in `[0, ∞)` and a finite set `K` as in the bridge
(Theorem 5.5): every rule has at most one step from each element of `K` into `K`, and every
solvable word has a closed walk in `K`. As in `bridge_finite_iff_spectralRadius`, the elements
of `K` are the terms `e g`, for `g` in a finite type `X`, `|K|` is `|X|` for the paper's `K`
(`X` its subtype, `e` the inclusion), and `Ω` is `Trace.adjacency (StepIn R e) w`. The
equivalence of the theorem, `m < ∞` exactly when `ρ(Ω) < 1`, is
`bridge_finite_iff_spectralRadius`. Here:
* `bridge_logDet_bounds`, the display: when `ρ(Ω) < 1`, `det(1 - Ω) > 0` and
  `m ≤ -log det(1 - Ω) ≤ |K| m`. Dividing the bridge (`bridge_trace_bounds`) by `n` and summing
  gives `m ≤ c(Ω) ≤ |K| m` (`valueAtOne_hide_wordSum`, `tupleMass_eq_wordSum`), and
  `c(Ω) = -log det(1 - Ω)` (`Spectral.hasSum_trace_pow_div`);
* `adjacency_spectralRadius_lt_one_iff`, the test, for any relations and weights in `[0, ∞)`:
  `ρ(Ω) < 1` exactly when `1 - Ω` is invertible and `(1 - Ω)⁻¹ 𝟏` has positive entries
  (`Spectral.spectralRadius_lt_one_iff_inverse`);
* `adjacency_finitenessTest_iff`, with rational weights `q` in `[0, ∞)`: `ρ(Ω) < 1` exactly when
  the computable test `Spectral.finitenessTest` holds of the rational matrix
  `Trace.adjacency E q` (`Spectral.finitenessTest_iff`). The test computes a determinant and an
  adjugate over `ℚ`, not Gaussian elimination;
* `bridge_finite_iff_finitenessTest`: so, with rational weights, the test decides `m < ∞`.
Uses, from the core: `Term`, `CyclicWord.programme`, `CyclicWord.interaction`,
`Interaction.Solvable`. From this package: `Family` with `clause`, `degree`, `weight` and
`programme`, `hide`, `seriesAugmentation`, `valueAtOne`, `wordsOfLength`,
`valueAtOne_hide_wordSum`, `tupleMass_eq_wordSum`, `Trace.adjacency`, `Trace.Witness`, `StepIn`,
`bridge_trace_bounds`, `bridge_finite_iff_spectralRadius`, `Spectral.hasSum_trace_pow_div`,
`Spectral.real_pow_nonneg`, `Spectral.spectralRadius_lt_one_iff_inverse`,
`Spectral.finitenessTest`, `Spectral.finitenessTest_iff`.
-/

namespace Contraction
namespace CyclicWord
open TranscendentalSyntax
open Matrix

universe u v w
variable {ι : Type u} {Symbol : Type v} {X : Type w}

/-- **Theorem 5.6 (RES-049)**, the display: for a family of rules of degree `1` with weights in
`[0, ∞)`, when every rule has at most one step from each element of `K` into `K`, every solvable
word has a closed walk in `K`, and the spectral radius of `Ω`, taken complex, is less than `1`,
`det(1 - Ω) > 0` and `m(1) ≤ -log det(1 - Ω) ≤ |K| m(1)`. -/
theorem bridge_logDet_bounds [Fintype ι] [Fintype X] [DecidableEq X]
    (P : Family ℝ Symbol ι) (A : Set Symbol) (p : Symbol) (R : ι → Term Symbol × Term Symbol)
    (hp : p ∈ A) (hP : P.clause = TranscendentalSyntax.CyclicWord.programme p R)
    (hd : ∀ i, P.degree i = 1) (hw : ∀ i, 0 ≤ P.weight i) (e : X → Term Symbol)
    (hf : ∀ i g g₁ g₂, StepIn R e i g g₁ → StepIn R e i g g₂ → g₁ = g₂)
    (hK : ∀ n, ∀ w : Fin (n + 1) → ι,
      (TranscendentalSyntax.CyclicWord.interaction (List.ofFn w)).Solvable
          (TranscendentalSyntax.CyclicWord.programme p R) →
        Nonempty (Trace.Witness (StepIn R e) w))
    (hρ : spectralRadius ℂ ((Trace.adjacency (StepIn R e) P.weight).map Complex.ofRealHom) < 1) :
    0 < (1 - Trace.adjacency (StepIn R e) P.weight).det ∧
      valueAtOne (seriesAugmentation (hide ℝ A P.programme)) ≤
        ENNReal.ofReal (-Real.log (1 - Trace.adjacency (StepIn R e) P.weight).det) ∧
      ENNReal.ofReal (-Real.log (1 - Trace.adjacency (StepIn R e) P.weight).det) ≤
        Nat.card X * valueAtOne (seriesAugmentation (hide ℝ A P.programme)) := by
  obtain ⟨hpos, hsum⟩ := Spectral.hasSum_trace_pow_div _ hρ
  have hΩ (s t : X) : 0 ≤ Trace.adjacency (StepIn R e) P.weight s t := by
    unfold Trace.adjacency
    exact Finset.sum_nonneg fun i _ => by split <;> first | exact hw i | exact le_rfl
  have hnn (n : ℕ) : 0 ≤ (Trace.adjacency (StepIn R e) P.weight ^ n).trace / n :=
    div_nonneg (Finset.sum_nonneg fun g _ => Spectral.real_pow_nonneg _ hΩ n g g)
      (Nat.cast_nonneg _)
  have hbounds (n : ℕ) :
      (∑ w ∈ wordsOfLength P.clause (· ∈ A) (n + 1), (w.val.map P.weight).prod) ≤
        (Trace.adjacency (StepIn R e) P.weight ^ (n + 1)).trace ∧
      (Trace.adjacency (StepIn R e) P.weight ^ (n + 1)).trace ≤ (Nat.card X : ℝ) *
        (∑ w ∈ wordsOfLength P.clause (· ∈ A) (n + 1), (w.val.map P.weight).prod) := by
    rw [hP, ← tupleMass_eq_wordSum p R (· ∈ A) hp P.weight n]
    exact bridge_trace_bounds p R e P.weight hw n hf (hK n)
  rw [valueAtOne_hide_wordSum P A p R hp hP hd, ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable]
  refine ⟨hpos, tsum_le_tsum fun n => ?_, ?_⟩
  · cases n with
    | zero => simp
    | succ n =>
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (hbounds n).1 (Nat.cast_nonneg _))
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_div_assoc]
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (hbounds n).2 (Nat.cast_nonneg _))

/-- **Theorem 5.6 (RES-049)**, the test: for any relations `E i` on a finite set and weights in
`[0, ∞)`, the spectral radius of `Ω = Σ_i w_i T_i`, taken complex, is less than `1` exactly
when `1 - Ω` is invertible and the vector `(1 - Ω)⁻¹ 𝟏` has positive entries. -/
theorem adjacency_spectralRadius_lt_one_iff [Fintype ι] [Fintype X] [DecidableEq X]
    (E : ι → X → X → Prop) (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    spectralRadius ℂ ((Trace.adjacency E weight).map Complex.ofRealHom) < 1 ↔
      IsUnit (1 - Trace.adjacency E weight) ∧ ∀ g, 0 < ((1 - Trace.adjacency E weight)⁻¹ *ᵥ 1) g :=
  Spectral.spectralRadius_lt_one_iff_inverse _ fun s t => by
    unfold Trace.adjacency
    exact Finset.sum_nonneg fun i _ => by split <;> first | exact hw i | exact le_rfl

/-- **Theorem 5.6 (RES-049)**, with rational weights: for weights `q i` in `[0, ∞) ∩ ℚ`, the
spectral radius of `Ω = Σ_i q_i T_i`, taken complex, is less than `1` exactly when the
computable test `Spectral.finitenessTest` holds of `Ω` as a rational matrix. -/
theorem adjacency_finitenessTest_iff [Fintype ι] [Fintype X] [DecidableEq X]
    (E : ι → X → X → Prop) (q : ι → ℚ) (hq : ∀ i, 0 ≤ q i) :
    Spectral.finitenessTest (Trace.adjacency E q) = true ↔
      spectralRadius ℂ ((Trace.adjacency E fun i => (q i : ℝ)).map Complex.ofRealHom) < 1 := by
  have hmap : (Trace.adjacency E q).map (Rat.cast : ℚ → ℝ) =
      Trace.adjacency E fun i => (q i : ℝ) := by
    ext s t
    simp only [Trace.adjacency, Matrix.map_apply, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ),
      Rat.cast_zero]
  rw [Spectral.finitenessTest_iff _ fun s t => ?_, hmap]
  unfold Trace.adjacency
  exact Finset.sum_nonneg fun i _ => by split <;> first | exact hq i | exact le_rfl

/-- **Theorem 5.6 (RES-049)**, with rational weights, for the family: when every rule has at
most one step from each element of `K` into `K`, every solvable word has a closed walk in `K`,
and the weights are the rationals `q i` in `[0, ∞)`, `m(1) < ∞` exactly when the computable
test `Spectral.finitenessTest` holds of the rational matrix `Ω`. -/
theorem bridge_finite_iff_finitenessTest [Fintype ι] [Fintype X] [DecidableEq X]
    (P : Family ℝ Symbol ι) (A : Set Symbol) (p : Symbol) (R : ι → Term Symbol × Term Symbol)
    (hp : p ∈ A) (hP : P.clause = TranscendentalSyntax.CyclicWord.programme p R)
    (hd : ∀ i, P.degree i = 1) (q : ι → ℚ) (hq : ∀ i, 0 ≤ q i)
    (hqw : ∀ i, P.weight i = q i) (e : X → Term Symbol)
    (hf : ∀ i g g₁ g₂, StepIn R e i g g₁ → StepIn R e i g g₂ → g₁ = g₂)
    (hK : ∀ n, ∀ w : Fin (n + 1) → ι,
      (TranscendentalSyntax.CyclicWord.interaction (List.ofFn w)).Solvable
          (TranscendentalSyntax.CyclicWord.programme p R) →
        Nonempty (Trace.Witness (StepIn R e) w)) :
    valueAtOne (seriesAugmentation (hide ℝ A P.programme)) < ⊤ ↔
      Spectral.finitenessTest (Trace.adjacency (StepIn R e) q) = true := by
  have hw : P.weight = fun i => (q i : ℝ) := funext hqw
  rw [bridge_finite_iff_spectralRadius P A p R hp hP hd (fun i => hw ▸ Rat.cast_nonneg.mpr (hq i))
    e hf hK, adjacency_finitenessTest_iff _ q hq, hw]

end CyclicWord
end Contraction
