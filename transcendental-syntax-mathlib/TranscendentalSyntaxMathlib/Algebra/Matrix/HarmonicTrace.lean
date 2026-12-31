import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TranscendentalSyntaxMathlib.Algebra.Matrix.NilpotentDeterminant

/-!
# Analytic lemmas for harmonic trace convergence

The scalar analytic problem is independent of the interaction calculus.
The geometric mean detects repeated eigenvalues without assuming
aperiodicity, and the geometric majorant handles convergence. One
finite family of eigenvalues, with multiplicities, gives the power
traces, the spectrum and `det(1 - M)` of a complex square matrix
(`exists_matrix_powerTrace_spectrum_family`).
-/

namespace Contraction
namespace CyclicWord
namespace Spectral

open Filter

universe u
variable {J : Type u}
open scoped Topology ENNReal

/-- A geometric average of a complex number in the closed unit disk
other than one vanishes, including unit-modulus roots of unity. -/
theorem geometric_average_tendsto_zero (q : ℂ) (hq : ‖q‖ ≤ 1) (hne : q ≠ 1) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, q ^ i) / (N : ℂ))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖q - 1‖))
  intro N
  rw [norm_div, Complex.norm_natCast, geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖q ^ N - 1‖ ≤ ‖q ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖q‖ ^ N + 1 := by rw [norm_pow, norm_one]
    _ ≤ 2 := by
      have hpow : ‖q‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
      linarith

/-- A finite family of eigenvalues strictly inside the unit disk
has an absolutely finite harmonic power sum. Multiplicities are
represented by the finite index type rather than by a set of values. -/
theorem harmonic_powerSum_finite [Fintype J] (lam : J → ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : ∀ j, ‖lam j‖ ≤ r) :
    (∑' n : ℕ, ENNReal.ofReal (‖∑ j, lam j ^ n‖ / (n : ℝ))) < ⊤ := by
  classical
  have hgeom : Summable (fun n : ℕ => (Fintype.card J : ℝ) * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine lt_of_le_of_lt (tsum_le_tsum ?_) hgeom.tsum_ofReal_lt_top
  intro n
  apply ENNReal.ofReal_le_ofReal
  cases n with
  | zero => simp
  | succ n =>
    have hnorm : ‖∑ j, lam j ^ (n + 1)‖ ≤ (Fintype.card J : ℝ) * r ^ (n + 1) := by
      calc
        ‖∑ j, lam j ^ (n + 1)‖ ≤ ∑ j, ‖lam j ^ (n + 1)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _j : J, r ^ (n + 1) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hr j) _
        _ = _ := by simp [nsmul_eq_mul]
    have hpos : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact (div_le_self (norm_nonneg _) hpos).trans hnorm

/-- Finite nonnegative extended harmonic mass gives real summability
of the harmonic coefficients. Degree zero is totalized division. -/
theorem harmonic_summable_of_finite (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (h : (∑' n : ℕ, ENNReal.ofReal (a n / (n : ℝ))) < ⊤) :
    Summable (fun n : ℕ => a n / (n : ℝ)) := by
  have hs := (ENNReal.hasSum_toReal h.ne).summable
  simpa only [ENNReal.toReal_ofReal (div_nonneg (ha _) (Nat.cast_nonneg _))] using hs

/-- Nonnegative harmonic summability forces the ordinary arithmetic
averages to vanish. A fixed finite prefix contributes O(1/N); the
remaining average is bounded by a tail of the harmonic series.
No monotonicity or pointwise convergence of a itself is assumed. -/
theorem average_tendsto_zero_of_harmonic_summable (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hs : Summable (fun n : ℕ => a n / (n : ℝ))) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, a i) / (N : ℝ))
      atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun n => a n / (n : ℝ)
  have hg (n : ℕ) : 0 ≤ g n := div_nonneg (ha n) (Nat.cast_nonneg n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht : Tendsto (fun k : ℕ => ∑' i : ℕ, g (i + k)) atTop (𝓝 0) :=
    tendsto_sum_nat_add g
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp ht) (ε / 2) (by linarith)
  let K := k + 1
  have hK : 0 < K := Nat.succ_pos k
  have htail : (∑' i : ℕ, g (i + K)) < ε / 2 := by
    have hh := hk K (Nat.le_succ k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun i => hg (i + K))] at hh
    exact hh
  let C : ℝ := ∑ i ∈ Finset.range K, a i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => ha i
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp
    (tendsto_const_div_atTop_nhds_zero_nat C)) (ε / 2) (by linarith)
  refine ⟨max K L, fun N hN => ?_⟩
  have hKN : K ≤ N := le_trans (le_max_left _ _) hN
  have hLN : L ≤ N := le_trans (le_max_right _ _) hN
  have hprefix : C / (N : ℝ) < ε / 2 := by
    have hh := hL N hLN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC (Nat.cast_nonneg N))] at hh
    exact hh
  have hsplit : (∑ i ∈ Finset.range N, a i) =
      C + ∑ i ∈ Finset.range (N - K), a (K + i) := by
    calc
      _ = ∑ i ∈ Finset.range (K + (N - K)), a i := by rw [Nat.add_sub_of_le hKN]
      _ = _ := Finset.sum_range_add a K (N - K)
  have hshift : Summable (fun i : ℕ => g (i + K)) :=
    (summable_nat_add_iff K).2 hs
  have hrest : (∑ i ∈ Finset.range (N - K), a (K + i)) / (N : ℝ) ≤
      ∑' i : ℕ, g (i + K) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    simp only [← div_eq_mul_inv]
    calc
      _ ≤ ∑ i ∈ Finset.range (N - K), g (i + K) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiN : i + K ≤ N := by
          have hi' := Finset.mem_range.mp hi
          omega
        have hip : 0 < i + K := by omega
        change a (K + i) / (N : ℝ) ≤ a (i + K) / (↑(i + K) : ℝ)
        rw [Nat.add_comm K i]
        exact div_le_div_of_nonneg_left (ha _) (by exact_mod_cast hip) (by exact_mod_cast hiN)
      _ ≤ _ := hshift.sum_le_tsum _ (fun i _ => hg (i + K))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => ha i) (Nat.cast_nonneg N))]
  rw [hsplit, add_div]
  linarith

/-- Normalize a finite complex power sum by a maximal-modulus member.
Its averages converge to the multiplicity of that member, including
when other members have the same modulus. -/
theorem normalized_powerSum_average [Fintype J] (lam : J → ℂ) (j₀ : J)
    (hne : lam j₀ ≠ 0) (hmax : ∀ j, ‖lam j‖ ≤ ‖lam j₀‖) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ∑ j, (lam j / lam j₀) ^ n) / (N : ℂ))
      atTop (𝓝 (∑ j, if lam j = lam j₀ then (1 : ℂ) else 0)) := by
  classical
  have hterm (j : J) :
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, (lam j / lam j₀) ^ n) / (N : ℂ))
        atTop (𝓝 (if lam j = lam j₀ then (1 : ℂ) else 0)) := by
    by_cases hj : lam j = lam j₀
    · rw [ite_eq_left hj, hj, div_self hne]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      simp [Nat.ne_of_gt hN, nsmul_eq_mul]
    · rw [ite_eq_right hj]
      apply geometric_average_tendsto_zero
      · rw [norm_div]
        exact (div_le_iff₀ (norm_pos_iff.mpr hne)).2 (by simpa using hmax j)
      · intro he
        apply hj
        have hh := (div_eq_iff hne).mp he
        simpa using hh
  have ht := tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  refine ht.congr fun N => ?_
  rw [Finset.sum_comm (s := Finset.range N) (t := Finset.univ)]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- The converse to harmonic_powerSum_finite, with a maximal member
supplied explicitly. Absolute summability rules out modulus ≥ 1
without using positivity of the complex power sums themselves. -/
theorem maximal_norm_lt_one_of_harmonic_finite [Fintype J] (lam : J → ℂ) (j₀ : J)
    (hmax : ∀ j, ‖lam j‖ ≤ ‖lam j₀‖)
    (h : (∑' n : ℕ, ENNReal.ofReal (‖∑ j, lam j ^ n‖ / (n : ℝ))) < ⊤) :
    ‖lam j₀‖ < 1 := by
  classical
  by_contra! hbig
  have hne : lam j₀ ≠ 0 := by
    intro he
    rw [he, norm_zero] at hbig
    norm_num at hbig
  let a : ℕ → ℝ := fun n => ‖∑ j, lam j ^ n‖
  have ha (n : ℕ) : 0 ≤ a n := norm_nonneg _
  have havg := average_tendsto_zero_of_harmonic_summable a ha
    (harmonic_summable_of_finite a ha h)
  let B : ℕ → ℂ := fun N =>
    (∑ n ∈ Finset.range N, ∑ j, (lam j / lam j₀) ^ n) / (N : ℂ)
  have hnorm (n : ℕ) : ‖∑ j, (lam j / lam j₀) ^ n‖ ≤ a n := by
    have he : (∑ j, (lam j / lam j₀) ^ n) =
        (∑ j, lam j ^ n) / lam j₀ ^ n := by
      simp_rw [div_pow]
      rw [div_eq_mul_inv, Finset.sum_mul]
      simp only [div_eq_mul_inv]
    rw [he, norm_div, norm_pow]
    exact div_le_self (ha n) (one_le_pow₀ hbig)
  have hzero : Tendsto B atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ havg
    intro N
    dsimp [B]
    rw [norm_div, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    calc
      _ ≤ ∑ n ∈ Finset.range N, ‖∑ j, (lam j / lam j₀) ^ n‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun n _ => hnorm n
  have hlim : Tendsto B atTop (𝓝 (∑ j, if lam j = lam j₀ then (1 : ℂ) else 0)) :=
    normalized_powerSum_average lam j₀ hne hmax
  have hz := tendsto_nhds_unique hlim hzero
  let s := Finset.univ.filter fun j => lam j = lam j₀
  have hcard : 0 < s.card := Finset.card_pos.mpr
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have he : (∑ j, if lam j = lam j₀ then (1 : ℂ) else 0) = (s.card : ℂ) := by
    rw [← Finset.sum_filter]
    simp [s]
  rw [he] at hz
  exact (Nat.ne_of_gt hcard) (by exact_mod_cast hz)

/-- A finite indexed complex power sum has finite absolute harmonic
mass exactly when every member lies in the open unit disk. The
empty family is included and repeated values retain multiplicity. -/
theorem harmonic_powerSum_finite_iff [Fintype J] (lam : J → ℂ) :
    (∑' n : ℕ, ENNReal.ofReal (‖∑ j, lam j ^ n‖ / (n : ℝ))) < ⊤ ↔
      ∀ j, ‖lam j‖ < 1 := by
  classical
  by_cases hJ : Nonempty J
  · let : Nonempty J := hJ
    obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset J)
      (fun j => ‖lam j‖) Finset.univ_nonempty
    have hm : ∀ j, ‖lam j‖ ≤ ‖lam j₀‖ :=
      fun j => hmax j (Finset.mem_univ j)
    exact ⟨fun h j => lt_of_le_of_lt (hm j)
      (maximal_norm_lt_one_of_harmonic_finite lam j₀ hm h),
      fun h => harmonic_powerSum_finite lam ‖lam j₀‖ (norm_nonneg _) (h j₀) hm⟩
  · let : IsEmpty J := not_nonempty_iff.mp hJ
    simp

/-- On an upper-triangular matrix, the diagonal of every power is
the corresponding power of the diagonal. No diagonalizability is used. -/
theorem upperTriangular_pow_diag {X : Type*} [Fintype X] [LinearOrder X]
    (T : Matrix X X ℂ) (hT : T.IsUpperTriangular) (n : ℕ) (i : X) :
    (T ^ n) i i = (T i i) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc
      (∑ k, (T ^ n) i k * T k i) = (T ^ n) i i * T i i := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro k _ hk
          rcases lt_or_gt_of_ne hk with hki | hik
          · have hz : (T ^ n) i k = 0 := (hT.pow n) hki
            rw [hz, zero_mul]
          · have hz : T k i = 0 := hT hik
            rw [hz, mul_zero]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      _ = _ := by rw [ih, ← pow_succ]

/-- The trace-of-powers identity in a triangular basis, with one
index for each diagonal position, hence with multiplicities. -/
theorem upperTriangular_trace_pow {X : Type*} [Fintype X] [LinearOrder X]
    (T : Matrix X X ℂ) (hT : T.IsUpperTriangular) (n : ℕ) :
    Matrix.trace (T ^ n) = ∑ i, T i i ^ n := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  exact upperTriangular_pow_diag T hT n i

/-- Commuting elements differing by a nilpotent have nilpotent
differences of powers. The geometric factor commutes with the
nilpotent difference, even in a noncommutative ring. -/
theorem nilpotent_pow_sub_of_commute {R : Type*} [Ring R]
    (A B : R) (h : Commute A B) (hnil : IsNilpotent (A - B)) (n : ℕ) :
    IsNilpotent (A ^ n - B ^ n) := by
  rw [← h.mul_geom_sum₂ n]
  have hc : Commute (A - B) (∑ i ∈ Finset.range n, A ^ i * B ^ (n - 1 - i)) := by
    apply Commute.sum_right
    intro i _
    exact (((Commute.refl A).sub_left h.symm).pow_right i).mul_right
      ((h.sub_left (Commute.refl B)).pow_right (n - 1 - i))
  exact hc.isNilpotent_mul_right hnil

/-- A commuting nilpotent perturbation preserves all power traces.
This is the trace part of a Jordan–Chevalley reduction; it makes
no diagonalizability assumption on the original matrix. -/
theorem trace_pow_eq_of_commute_nilpotent_sub {X : Type*} [Fintype X] [DecidableEq X]
    (A B : Matrix X X ℂ) (h : Commute A B) (hnil : IsNilpotent (A - B)) (n : ℕ) :
    Matrix.trace (A ^ n) = Matrix.trace (B ^ n) := by
  have ht := Matrix.isNilpotent_trace_of_isNilpotent
    (nilpotent_pow_sub_of_commute A B h hnil n)
  rw [Matrix.trace_sub] at ht
  apply sub_eq_zero.mp
  obtain ⟨k, hk⟩ := ht
  by_contra hn
  exact (pow_ne_zero k hn) hk

/-- A commuting nilpotent difference preserves the spectrum:
invertibility of each scalar shift survives adding the difference
in either direction. This applies in arbitrary unital algebras. -/
theorem spectrum_eq_of_commute_nilpotent_sub {K R : Type*}
    [Field K] [Ring R] [Algebra K R]
    (A B : R) (h : Commute A B) (hnil : IsNilpotent (A - B)) :
    spectrum K A = spectrum K B := by
  ext z
  rw [spectrum.mem_iff, spectrum.mem_iff]
  have hA : Commute (A - B) (algebraMap K R z - A) :=
    (Algebra.commute_algebraMap_right z (A - B)).sub_right
      ((Commute.refl A).sub_left h.symm)
  have hB : Commute (A - B) (algebraMap K R z - B) :=
    (Algebra.commute_algebraMap_right z (A - B)).sub_right
      (h.sub_left (Commute.refl B))
  have hu : IsUnit (algebraMap K R z - A) ↔ IsUnit (algebraMap K R z - B) := by
    constructor
    · intro ha
      have hh := hnil.isUnit_add_left_of_commute ha hA
      convert hh using 1
      abel
    · intro hb
      have hh := hnil.neg.isUnit_add_left_of_commute hb hB.neg_left
      convert hh using 1
      abel
  exact not_congr hu

/-- A semisimple endomorphism over the complex numbers admits an
eigenbasis: the union of its eigenspaces spans, so extract a basis
from this set of vectors. No general triangularization is needed. -/
theorem exists_semisimple_eigenbasis {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) (hf : f.IsSemisimple) :
    ∃ (s : Set V) (b : Module.Basis s ℂ V) (lam : s → ℂ),
      ∀ j, f (b j) = lam j • b j := by
  classical
  let t : Set V := {v | ∃ μ : ℂ, f v = μ • v}
  have ht : ⊤ ≤ Submodule.span ℂ t := by
    rw [← hf.iSup_eigenspace_eq_top]
    refine iSup_le fun μ => ?_
    intro v hv
    exact Submodule.subset_span (show v ∈ t from
      ⟨μ, Module.End.mem_eigenspace_iff.mp hv⟩)
  let b := Module.Basis.ofSpan ht
  have he (j : _) : ∃ μ : ℂ, f (b j) = μ • b j :=
    Module.Basis.ofSpan_subset ht (Set.mem_range_self j)
  choose lam hlam using he
  exact ⟨_, b, lam, hlam⟩

/-- In an eigenbasis, the representing matrix is diagonal with one
entry per basis vector, not one per distinct eigenvalue. -/
theorem toMatrix_eq_diagonal_of_eigenbasis {V X : Type*}
    [AddCommGroup V] [Module ℂ V] [Fintype X] [DecidableEq X]
    (f : Module.End ℂ V) (b : Module.Basis X ℂ V) (lam : X → ℂ)
    (h : ∀ j, f (b j) = lam j • b j) :
    LinearMap.toMatrix b b f = Matrix.diagonal lam := by
  ext i j
  rw [LinearMap.toMatrix_apply, h j, map_smul]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

/-- The spectrum of a diagonal complex matrix is the range of its
diagonal, including the empty matrix case. -/
theorem spectrum_diagonal_eq_range {X : Type*} [Fintype X] [DecidableEq X]
    (lam : X → ℂ) : spectrum ℂ (Matrix.diagonal lam) = Set.range lam := by
  classical
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_diagonal]
  change Polynomial.eval z (∏ i : X, (Polynomial.X - Polynomial.C (lam i))) = 0 ↔
    z ∈ Set.range lam
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩

/-- Jordan–Chevalley reduction followed by extraction of a basis
from the semisimple eigenspaces. The same finite indexed family
gives every power trace and the spectrum of the original operator,
and `det(1 - f)` as the product of the `1 - lam j`
(`det_one_sub_eq_of_commute_nilpotent`). -/
theorem exists_powerTrace_spectrum_family {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) :
    ∃ (d : ℕ) (lam : Fin d → ℂ),
      (∀ n : ℕ, LinearMap.trace ℂ V (f ^ n) = ∑ j, lam j ^ n) ∧
      spectrum ℂ f = Set.range lam ∧ LinearMap.det (1 - f) = ∏ j, (1 - lam j) := by
  classical
  obtain ⟨N, hNmem, S, hSmem, hN, hS, he⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := f)
  have hc : Commute f S :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hSmem (Commute.refl f)
  have hnil : IsNilpotent (f - S) := by
    rw [he, add_sub_cancel_right]
    exact hN
  obtain ⟨s, b, lam, hlam⟩ := exists_semisimple_eigenbasis S hS
  have : Finite s := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℂ V)
  let : Fintype s := Fintype.ofFinite s
  let e := Fintype.equivFin s
  let b' := b.reindex e
  let lam' : Fin (Fintype.card s) → ℂ := fun j => lam (e.symm j)
  have hb' (j : Fin (Fintype.card s)) : S (b' j) = lam' j • b' j := by
    simp only [b', lam', Module.Basis.reindex_apply]
    exact hlam _
  have hdiag := toMatrix_eq_diagonal_of_eigenbasis S b' lam' hb'
  refine ⟨Fintype.card s, lam', ?_, ?_, ?_⟩
  · intro n
    have htr := LinearMap.isNilpotent_trace_of_isNilpotent
      (nilpotent_pow_sub_of_commute f S hc hnil n)
    rw [map_sub] at htr
    have htrace : LinearMap.trace ℂ V (f ^ n) = LinearMap.trace ℂ V (S ^ n) := by
      apply sub_eq_zero.mp
      obtain ⟨k, hk⟩ := htr
      by_contra hn
      exact (pow_ne_zero k hn) hk
    rw [htrace, LinearMap.trace_eq_matrix_trace ℂ b', ← LinearMap.toMatrix_pow, hdiag]
    have htri : (Matrix.diagonal lam').IsUpperTriangular := by
      intro i j hij
      exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)
    simpa using upperTriangular_trace_pow (Matrix.diagonal lam') htri n
  · rw [spectrum_eq_of_commute_nilpotent_sub f S hc hnil]
    have hsp := AlgEquiv.spectrum_eq (LinearMap.toMatrixAlgEquiv b') S
    change spectrum ℂ (LinearMap.toMatrix b' b' S) = spectrum ℂ S at hsp
    rw [← hsp, hdiag, spectrum_diagonal_eq_range]
  · rw [det_one_sub_eq_of_commute_nilpotent hc hnil, ← LinearMap.det_toMatrix b', map_sub,
      LinearMap.toMatrix_one, hdiag, ← Matrix.diagonal_one, Matrix.diagonal_sub,
      Matrix.det_diagonal]

/-- Transfer the indexed trace-spectrum family from endomorphisms
to arbitrary finite complex matrices through the coordinate basis,
with `det(1 - M)` the product of the `1 - lam j`. -/
theorem exists_matrix_powerTrace_spectrum_family {X : Type*}
    [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) :
    ∃ (d : ℕ) (lam : Fin d → ℂ),
      (∀ n : ℕ, Matrix.trace (M ^ n) = ∑ j, lam j ^ n) ∧
      spectrum ℂ M = Set.range lam ∧ (1 - M).det = ∏ j, (1 - lam j) := by
  classical
  let b := Pi.basisFun ℂ X
  let f := Matrix.toLinAlgEquiv b M
  obtain ⟨d, lam, htr, hsp, hdet⟩ := exists_powerTrace_spectrum_family f
  refine ⟨d, lam, ?_, ?_, ?_⟩
  · intro n
    have hmat : LinearMap.toMatrix b b (f ^ n) = M ^ n := by
      change LinearMap.toMatrixAlgEquiv b (f ^ n) = M ^ n
      rw [map_pow]
      simp [f]
    rw [← hmat, ← LinearMap.trace_eq_matrix_trace ℂ b]
    exact htr n
  · calc
      spectrum ℂ M = spectrum ℂ f :=
        (AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv b) M).symm
      _ = _ := hsp
  · rw [← hdet, ← LinearMap.det_toLin b (1 - M), map_sub, Matrix.toLin_one]
    rfl

/-- The spectral radius is below one exactly when every member of
a finite family enumerating the spectrum has norm below one.
This proof uses the finite maximum, not a matrix norm or a
nonempty-spectrum assumption. -/
theorem spectralRadius_lt_one_iff_of_range {R X : Type*} [Ring R] [Algebra ℂ R]
    [Fintype X] (A : R) (lam : X → ℂ) (hs : spectrum ℂ A = Set.range lam) :
    spectralRadius ℂ A < 1 ↔ ∀ j, ‖lam j‖ < 1 := by
  classical
  rw [spectralRadius_eq_of_unital, hs]
  constructor
  · intro h j
    have hb : (‖lam j‖₊ : ℝ≥0∞) ≤
        ⨆ z ∈ Set.range lam, (‖z‖₊ : ℝ≥0∞) :=
      le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ Set.range lam) => (‖z‖₊ : ℝ≥0∞))
        (lam j) (Set.mem_range_self j)
    have hh := lt_of_le_of_lt hb h
    exact_mod_cast hh
  · intro h
    by_cases hX : Nonempty X
    · let : Nonempty X := hX
      obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset X)
        (fun j => ‖lam j‖₊) Finset.univ_nonempty
      have hb : (⨆ z ∈ Set.range lam, (‖z‖₊ : ℝ≥0∞)) ≤
          (‖lam j₀‖₊ : ℝ≥0∞) := by
        refine iSup₂_le fun z hz => ?_
        obtain ⟨j, rfl⟩ := hz
        exact_mod_cast hmax j (Finset.mem_univ j)
      have hh : (‖lam j₀‖₊ : ℝ≥0∞) < 1 := by
        exact_mod_cast h j₀
      exact lt_of_le_of_lt hb hh
    · let : IsEmpty X := not_nonempty_iff.mp hX
      simp

/-- Absolute harmonic trace convergence for arbitrary complex
matrices is equivalent to strict spectral radius less than one. -/
theorem harmonic_trace_finite_iff_spectralRadius {X : Type*}
    [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) :
    (∑' n : ℕ, ENNReal.ofReal (‖Matrix.trace (M ^ n)‖ / (n : ℝ))) < ⊤ ↔
      spectralRadius ℂ M < 1 := by
  obtain ⟨d, lam, ht, hs, -⟩ := exists_matrix_powerTrace_spectrum_family M
  simp_rw [ht]
  exact (harmonic_powerSum_finite_iff lam).trans
    (spectralRadius_lt_one_iff_of_range M lam hs).symm

/-- Nonnegative real matrices have nonnegative powers entrywise. -/
theorem real_pow_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℝ) (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) (i j : X) :
    0 ≤ (M ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hM k j)

/-- Complexification preserves the trace of powers, and the norm
of the resulting trace equals the original trace by nonnegativity. -/
theorem norm_complex_trace_pow_eq_real {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℝ) (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) :
    ‖Matrix.trace ((M.map Complex.ofRealHom) ^ n)‖ = Matrix.trace (M ^ n) := by
  rw [← M.map_pow Complex.ofRealHom n, ← AddMonoidHom.map_trace Complex.ofRealHom]
  change ‖(↑(Matrix.trace (M ^ n)) : ℂ)‖ = Matrix.trace (M ^ n)
  apply Complex.norm_of_nonneg
  unfold Matrix.trace
  exact Finset.sum_nonneg fun i _ => real_pow_nonneg M hM n i i

/-- Harmonic trace convergence of nonnegative real matrices. The
radius is taken after complexification, not over real roots only. -/
theorem real_harmonic_trace_finite_iff_spectralRadius {X : Type*}
    [Fintype X] [DecidableEq X] (M : Matrix X X ℝ) (hM : ∀ i j, 0 ≤ M i j) :
    (∑' n : ℕ, ENNReal.ofReal (Matrix.trace (M ^ n) / (n : ℝ))) < ⊤ ↔
      spectralRadius ℂ (M.map Complex.ofRealHom) < 1 := by
  have h := harmonic_trace_finite_iff_spectralRadius (M.map Complex.ofRealHom)
  simp_rw [norm_complex_trace_pow_eq_real M hM] at h
  exact h

end Spectral
end CyclicWord
end Contraction
