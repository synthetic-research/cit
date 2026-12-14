import Contraction.Configuration
import Contraction.WeightedHiding.Weights

/-!
# Series at one

The coefficient space and canonical execution of Part III, using the
existing permutation-and-renaming configuration quotient and native
closed execution. Arbitrary source sets and extended nonnegative
weights are allowed. Presentation invariance, identity and staging
are separate theorems, not assumptions of these definitions.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal BigOperators

universe u v

/-- All series at one, without a support or finiteness restriction. -/
abbrev SeriesAtOne (Symbol : Type v) := Configuration Symbol → ℝ≥0∞

namespace SeriesAtOne

/-- Aggregate an indexed presentation at the exact configuration quotient. -/
noncomputable def present {ι : Type u} {Symbol : Type v}
    (P : ι → Clause Symbol) (w : ι → ℝ≥0∞) : SeriesAtOne Symbol :=
  fun C => ∑' i : {i : ι // Configuration.mk (P i) = C}, w i.1

/-- Choose a list representative of each configuration once. -/
noncomputable def representative {Symbol : Type v}
    (C : Configuration Symbol) : Clause Symbol :=
  Classical.choose (Configuration.mk_surjective C)

theorem mk_representative {Symbol : Type v} (C : Configuration Symbol) :
    Configuration.mk (representative C) = C :=
  Classical.choose_spec (Configuration.mk_surjective C)

/-- Indexed execution with native full closure, evaluated at one.
The residual is read in the paper's actual configuration quotient,
rather than the core's mutual-instance relation. -/
noncomputable def executeIndexed {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (P : ι → Clause Symbol) (w : ι → ℝ≥0∞)
    (A : Symbol → Prop) : SeriesAtOne Symbol :=
  fun C => ∑' κ : {κ : Execution P A .closed //
      Configuration.mk (Execution.resolvent P A .closed κ) = C},
    groupoidWeight w (Execution.rep P A .closed κ.1)

/-- Canonical execution uses one index per configuration. Zero-weight
indices are permitted, but contribute zero to every class using them. -/
noncomputable def execute {Symbol : Type v} [DecidableEq Symbol]
    (S : SeriesAtOne Symbol) (A : Symbol → Prop) : SeriesAtOne Symbol :=
  executeIndexed representative S A

private theorem product_mono {ι : Type u} (w z : ι → ℝ≥0∞)
    (h : ∀ i, w i ≤ z i) (L : List ι) :
    (L.map w).prod ≤ (L.map z).prod := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih =>
    simpa only [List.map_cons, List.prod_cons] using mul_le_mul' (h i) ih

/-- Indexed execution is monotone in all source weights. -/
theorem executeIndexed_mono {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (P : ι → Clause Symbol) (A : Symbol → Prop)
    {w z : ι → ℝ≥0∞} (h : ∀ i, w i ≤ z i) :
    executeIndexed P w A ≤ executeIndexed P z A := by
  intro C
  unfold executeIndexed
  apply ENNReal.tsum_le_tsum
  intro κ
  unfold groupoidWeight interactionWeight
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (product_mono w z h _) le_rfl

/-- Canonical at-one execution is monotone. -/
theorem execute_mono {Symbol : Type v} [DecidableEq Symbol]
    (A : Symbol → Prop) {S T : SeriesAtOne Symbol} (h : S ≤ T) :
    execute S A ≤ execute T A :=
  executeIndexed_mono representative A h

/-- Finite independent choices factor over arbitrary index sets.
The weights can be zero or infinity. The choice space is not required
to be finite, and no restriction on the number of nonzero weights is
made. Fibre restrictions may be encoded by zero weights. -/
theorem tsum_fin_product {ι : Type u} (n : ℕ) (w : Fin n → ι → ℝ≥0∞) :
    (∑' f : Fin n → ι, ∏ j, w j (f j)) =
      ∏ j, ∑' i, w j i := by
  classical
  induction n with
  | zero =>
    let e : (Fin 0 → ι) ≃ PUnit :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ j => Fin.elim0 j
        left_inv := fun f => funext fun j => Fin.elim0 j
        right_inv := fun p => by cases p; rfl }
    calc
      _ = ∑' p : PUnit, ∏ j : Fin 0, w j (e.symm p j) :=
        (e.symm.tsum_eq (fun f : Fin 0 → ι => ∏ j, w j (f j))).symm
      _ = _ := by simp
  | succ n ih =>
    let e : (Fin (n + 1) → ι) ≃ (Σ _ : ι, Fin n → ι) :=
      { toFun := fun f => ⟨f 0, fun j => f j.succ⟩
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · rfl
          · rfl
        right_inv := fun p => by
          rcases p with ⟨i, f⟩
          rfl }
    calc
      _ = ∑' p : (Σ _ : ι, Fin n → ι),
          ∏ j : Fin (n + 1), w j (Fin.cons p.1 p.2 j) :=
        (e.symm.tsum_eq (fun f : Fin (n + 1) → ι => ∏ j, w j (f j))).symm
      _ = _ := by
        rw [ENNReal.tsum_sigma']
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        simp_rw [ENNReal.tsum_mul_left, ih]
        rw [ENNReal.tsum_mul_right]


/-- The arithmetic part of weighted orbit-stabilizer, expressed for a
map whose fibres are finite. The domain and quotient may be infinite.
The geometric application must separately identify each fibre with an
orbit, and its stabilizer with the refined automorphism group. -/
theorem tsum_weighted_fibres {X : Type u} {Y : Type v}
    (q : X → Y) [∀ y : Y, Fintype {x : X // q x = y}]
    (w : Y → ℝ≥0∞) (a : Y → ℕ) (g : ℕ)
    (hn : ∀ y, Fintype.card {x : X // q x = y} ≠ 0)
    (hcard : ∀ y, Fintype.card {x : X // q x = y} * a y = g) :
    (∑' y, w y / (a y : ℝ≥0∞)) =
      (∑' x, w (q x)) / (g : ℝ≥0∞) := by
  have hsum : (∑' x, w (q x)) =
      ∑' y, (Fintype.card {x : X // q x = y} : ℝ≥0∞) * w y := by
    rw [← (Equiv.sigmaFiberEquiv q).tsum_eq (fun x => w (q x)),
      ENNReal.tsum_sigma']
    refine tsum_congr fun y => ?_
    rw [tsum_fintype]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  let n := Fintype.card {x : X // q x = y}
  have hn' : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (hn y)
  have he : n * a y = g := hcard y
  change w y / (a y : ℝ≥0∞) = ((n : ℝ≥0∞) * w y) * (g : ℝ≥0∞)⁻¹
  rw [← he, Nat.cast_mul, ENNReal.mul_inv (Or.inl hn')
    (Or.inl (ENNReal.natCast_ne_top _)), div_eq_mul_inv]
  calc
    w y * (a y : ℝ≥0∞)⁻¹ =
        ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) * (w y * (a y : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hn' (ENNReal.natCast_ne_top _), one_mul]
    _ = _ := by ac_rfl

end SeriesAtOne

end Contraction
