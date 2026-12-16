import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!
# The exponential of a locally nilpotent operator

The contraction paper at a38b294d uses `e^{D_A} = ∑ D_Aⁱ / i!` for the contraction operator
`D_A`, which is locally nilpotent (Section 4, after Definition 4.1), and
`e^{D_B} e^{D_A} = e^{D_A + D_B}` for commuting ones (the proof of Theorem 5.3(3)). This module
gives these facts for any locally nilpotent linear operator on a vector space.

* `LocallyNilpotent D`: some power of `D` kills each vector.
* `locExp D`: the operator `x ↦ ∑_{i < n} Dⁱ x / i!` for any `n` with `Dⁿ x = 0`
  (`locExp_apply`).
* `locExp_add_of_commute`: `e^{D + D'} = e^D e^{D'}` for commuting locally nilpotent `D`, `D'`, over
  a field of characteristic `0`.
* `locExp_comm`: an operator commuting with `D` commutes with `e^D`.
-/

namespace Contraction

open Finset

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- A linear operator is *locally nilpotent* when some power of it kills each vector. -/
def LocallyNilpotent (D : Module.End k V) : Prop := ∀ x, ∃ n, (D ^ n) x = 0

theorem pow_apply_eq_zero_of_le {D : Module.End k V} {x : V} {n m : ℕ} (h : (D ^ n) x = 0)
    (hnm : n ≤ m) : (D ^ m) x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [add_comm, pow_add, Module.End.mul_apply, h, map_zero]

/-- The exponential series of `D` at `x`, up to degree `N`. -/
noncomputable def expSum (D : Module.End k V) (N : ℕ) (x : V) : V :=
  ∑ i ∈ range N, ((i.factorial : k)⁻¹) • (D ^ i) x

theorem expSum_eq_of_le {D : Module.End k V} {x : V} {n N : ℕ} (h : (D ^ n) x = 0) (hN : n ≤ N) :
    expSum D N x = expSum D n x := by
  rw [expSum, expSum, ← sum_range_add_sum_Ico _ hN, add_eq_left]
  exact sum_eq_zero fun i hi => by
    rw [pow_apply_eq_zero_of_le h (mem_Ico.1 hi).1, smul_zero]

theorem expSum_add (D : Module.End k V) (N : ℕ) (x y : V) :
    expSum D N (x + y) = expSum D N x + expSum D N y := by
  simp only [expSum, map_add, smul_add, sum_add_distrib]

theorem expSum_smul (D : Module.End k V) (N : ℕ) (c : k) (x : V) :
    expSum D N (c • x) = c • expSum D N x := by
  simp only [expSum, map_smul, Finset.smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

open Classical in
/-- The exponential `e^D` of a locally nilpotent operator: `e^D x = ∑ Dⁱ x / i!`, a finite sum. It
is `0` when `D` is not locally nilpotent. -/
noncomputable def locExp (D : Module.End k V) : Module.End k V :=
  if hD : LocallyNilpotent D then
    { toFun := fun x => expSum D (hD x).choose x
      map_add' := fun x y => by
        have hx := (hD x).choose_spec
        have hy := (hD y).choose_spec
        have hxy := (hD (x + y)).choose_spec
        rw [← expSum_eq_of_le hxy (Nat.le_add_left _ ((hD x).choose + (hD y).choose)),
          ← expSum_eq_of_le hx (by omega : (hD x).choose ≤ (hD x).choose + (hD y).choose +
            (hD (x + y)).choose),
          ← expSum_eq_of_le hy (by omega : (hD y).choose ≤ (hD x).choose + (hD y).choose +
            (hD (x + y)).choose), expSum_add]
      map_smul' := fun c x => by
        have hx := (hD x).choose_spec
        have hcx := (hD (c • x)).choose_spec
        rw [← expSum_eq_of_le hcx (Nat.le_add_left _ (hD x).choose),
          ← expSum_eq_of_le hx (Nat.le_add_right _ (hD (c • x)).choose), expSum_smul]
        rfl }
  else 0

/-- `e^D x` is the exponential series of `D` at `x` up to any degree `n` with `Dⁿ x = 0`. -/
theorem locExp_apply {D : Module.End k V} (hD : LocallyNilpotent D) {x : V} {n : ℕ}
    (h : (D ^ n) x = 0) : locExp D x = expSum D n x := by
  simp only [locExp, hD, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← expSum_eq_of_le (hD x).choose_spec (Nat.le_add_right _ n),
    expSum_eq_of_le h (Nat.le_add_left n _)]

/-- `e^D x = x` when `D x = 0`. -/
theorem locExp_apply_of_apply_eq_zero {D : Module.End k V} (hD : LocallyNilpotent D) {x : V}
    (h : D x = 0) : locExp D x = x := by
  rw [locExp_apply hD (n := 1) (by rwa [pow_one])]
  simp [expSum]

/-- Two operators whose powers agree at `x` have the same exponential at `x`. -/
theorem locExp_apply_congr {D D' : Module.End k V} (hD : LocallyNilpotent D)
    (hD' : LocallyNilpotent D') {x : V} (h : ∀ n, (D ^ n) x = (D' ^ n) x) :
    locExp D x = locExp D' x := by
  obtain ⟨n, hn⟩ := hD x
  rw [locExp_apply hD hn, locExp_apply hD' (by rw [← h]; exact hn)]
  exact sum_congr rfl fun i _ => by rw [h]

theorem commute_pow_apply {D D' : Module.End k V} (h : Commute D D') (i j : ℕ) (x : V) :
    (D ^ i) ((D' ^ j) x) = (D' ^ j) ((D ^ i) x) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, (h.pow_pow i j).eq]

theorem commute_apply_pow {D T : Module.End k V} (h : Commute T D) (i : ℕ) (x : V) :
    (D ^ i) (T x) = T ((D ^ i) x) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, (h.symm.pow_left i).eq]

/-- An operator commuting with `D` commutes with `e^D`. -/
theorem locExp_comm {D : Module.End k V} (hD : LocallyNilpotent D) {T : Module.End k V}
    (hT : Commute T D) : T * locExp D = locExp D * T := by
  ext x
  obtain ⟨n, hn⟩ := hD x
  have hn' : (D ^ n) (T x) = 0 := by
    rw [commute_apply_pow hT, hn, map_zero]
  rw [Module.End.mul_apply, Module.End.mul_apply, locExp_apply hD hn, locExp_apply hD hn',
    expSum, expSum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, commute_apply_pow hT]

/-- The sum of commuting locally nilpotent operators is locally nilpotent. -/
theorem LocallyNilpotent.add {D D' : Module.End k V} (hD : LocallyNilpotent D)
    (hD' : LocallyNilpotent D') (h : Commute D D') : LocallyNilpotent (D + D') := by
  intro x
  obtain ⟨a, ha⟩ := hD x
  obtain ⟨b, hb⟩ := hD' x
  refine ⟨a + b, ?_⟩
  rw [h.add_pow', LinearMap.sum_apply]
  refine sum_eq_zero fun m hm => ?_
  rw [mem_antidiagonal] at hm
  rw [LinearMap.smul_apply, Module.End.mul_apply]
  rcases le_or_gt b m.2 with hm2 | hm2
  · rw [pow_apply_eq_zero_of_le hb hm2, map_zero, smul_zero]
  · rw [commute_pow_apply h, pow_apply_eq_zero_of_le ha (by omega : a ≤ m.1), map_zero, smul_zero]

/-- The exponential series of a sum of commuting operators is the product of their exponential
series. -/
theorem expSum_add_of_commute [CharZero k] {D D' : Module.End k V} (h : Commute D D') {a b : ℕ}
    {x : V} (ha : (D ^ a) x = 0) (hb : (D' ^ b) x = 0) :
    expSum (D + D') (a + b) x = expSum D a (expSum D' b x) := by
  let g : ℕ → ℕ → V := fun i j =>
    ((i.factorial : k)⁻¹ * (j.factorial : k)⁻¹) • (D ^ i) ((D' ^ j) x)
  have hga : ∀ i j, a ≤ i → g i j = 0 := fun i j hi => by
    simp only [g, commute_pow_apply h, pow_apply_eq_zero_of_le ha hi, map_zero, smul_zero]
  have hgb : ∀ i j, b ≤ j → g i j = 0 := fun i j hj => by
    simp only [g, pow_apply_eq_zero_of_le hb hj, map_zero, smul_zero]
  have hR : expSum D a (expSum D' b x) = ∑ i ∈ range a, ∑ j ∈ range b, g i j := by
    simp only [expSum, map_sum, map_smul, Finset.smul_sum, smul_smul, g]
  have hL : expSum (D + D') (a + b) x =
      ∑ n ∈ range (a + b), ∑ m ∈ antidiagonal n, g m.1 m.2 := by
    refine sum_congr rfl fun n _ => ?_
    rw [h.add_pow', LinearMap.sum_apply, Finset.smul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_antidiagonal] at hm
    have hc : ((n.choose m.1 : ℕ) : k) * (m.1.factorial : k) * (m.2.factorial : k) =
        (n.factorial : k) := by
      have := Nat.choose_mul_factorial_mul_factorial (n := n) (k := m.1) (by omega)
      rw [show n - m.1 = m.2 by omega] at this
      exact_mod_cast this
    have h₁ : (m.1.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h₂ : (m.2.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h₃ : ((n.choose m.1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    simp only [g, LinearMap.smul_apply, Module.End.mul_apply]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul]
    congr 1
    rw [← hc]
    field_simp
  rw [hL, hR]
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g i j)]
  rw [sum_range_diag_flip (a + b) g, ← sum_range_add_sum_Ico _ (Nat.le_add_right a b)]
  rw [sum_eq_zero (s := Ico a (a + b)) fun i hi => sum_eq_zero fun j _ =>
    hga i j (mem_Ico.1 hi).1, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← sum_range_add_sum_Ico _ (by omega : b ≤ a + b - i),
    sum_eq_zero (s := Ico b (a + b - i)) fun j hj => hgb i j (mem_Ico.1 hj).1, add_zero]

/-- **`e^{D + D'} = e^D e^{D'}`** for commuting locally nilpotent operators. -/
theorem locExp_add_of_commute [CharZero k] {D D' : Module.End k V} (hD : LocallyNilpotent D)
    (hD' : LocallyNilpotent D') (h : Commute D D') : locExp (D + D') = locExp D * locExp D' := by
  ext x
  obtain ⟨a, ha⟩ := hD x
  obtain ⟨b, hb⟩ := hD' x
  have hab : ((D + D') ^ (a + b)) x = 0 := by
    rw [h.add_pow', LinearMap.sum_apply]
    refine sum_eq_zero fun m hm => ?_
    rw [mem_antidiagonal] at hm
    rw [LinearMap.smul_apply, Module.End.mul_apply]
    rcases le_or_gt b m.2 with hm2 | hm2
    · rw [pow_apply_eq_zero_of_le hb hm2, map_zero, smul_zero]
    · rw [commute_pow_apply h, pow_apply_eq_zero_of_le ha (by omega : a ≤ m.1), map_zero,
        smul_zero]
  have ha' : (D ^ a) (expSum D' b x) = 0 := by
    simp only [expSum, map_sum, map_smul, commute_pow_apply h, ha, map_zero, smul_zero,
      sum_const_zero]
  rw [Module.End.mul_apply, locExp_apply (hD.add hD' h) hab, locExp_apply hD' hb,
    locExp_apply hD ha', expSum_add_of_commute h ha hb]

end Contraction
