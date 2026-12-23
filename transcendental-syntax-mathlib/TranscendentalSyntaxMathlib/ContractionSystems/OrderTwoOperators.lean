import Mathlib.Algebra.Module.LinearMap.Rat
import TranscendentalSyntaxMathlib.Algebra.PowerSeries
import TranscendentalSyntaxMathlib.ContractionSystems.MultiplicityOperators

/-!
# Operators of order at most two

Paper II (Algebra) at main 1bc4e5e9: the algebra behind Proposition 3.7, *Contraction is of order
two* (ALG-019), behind the derivative of an exponential, the identity (lem:exp-derivative) in the
proof of Theorem 4.12, *Contraction flow* (ALG-038), and behind Theorem 4.12(2), for any linear
operator on a commutative algebra. `ContractionOrderTwo.lean` applies it to the contraction
operator of a linear contraction system.

* `fusionBracket D x y`: the fusion bracket `{x, y} = D(x y) - D(x) y - x D(y)` of an operator `D`
  (Definition 3.5, ALG-017), symmetric (`fusionBracket_comm`).
* `OrderAtMostTwo D`: the bracket is a derivation in its second argument; it is then one in each
  argument (`OrderAtMostTwo.fusionBracket_mul_left`), and `D(1) = 0` follows
  (`OrderAtMostTwo.map_one`). The three-factor identity of Proposition 3.7(1) holds for all
  elements and characterises these operators (`orderAtMostTwo_iff_apply_mul_mul`). With
  `D(1) = 0` they are Grothendieck's differential operators of order at most two: the second
  commutators `[[D, a], b]` are multiplications (`orderAtMostTwo_iff_secondCommutator`).
* `orderAtMostTwo_coefficientwise`: an operator of order at most two, applied coefficientwise, is
  of order at most two on the series, the passage to series in Proposition 3.7(2).
* `OrderAtMostTwo.apply_pow_add_two`: `D(xⁿ⁺²) = (n + 2) xⁿ⁺¹ D(x) + C(n + 2, 2) xⁿ {x, x}`, the
  step of the proof of (lem:exp-derivative).
* `OrderAtMostTwo.coefficientwise_seriesExp`: **the derivative of an exponential**,
  `D(e^F) = e^F (D(F) + ½ {F, F})` for a series `F` without constant term. With a derivation, whose
  bracket is `0`, it is the chain rule (`coefficientwise_seriesExp_of_leibniz`).
* `OrderAtMostTwo.stationary_iff`: the stationary points of the Remark "Order two without square
  zero", being placed in Paper II Section 3 (ALG-144): `D(F) + ½ {F, F} = 0` exactly when
  `D(e^F) = 0`, since `e^F` is invertible.
* `heatFlow T G`, `flow T S` and `OrderAtMostTwo.flow_equation`: **Theorem 4.12(2)** for an
  operator of order at most two, with a formal parameter `τ`: `Φ_τ(S) = log(e^{τ T} e^S)`, whose
  coefficients are series in `τ`, satisfies `∂Φ_τ(S)/∂τ = T Φ_τ(S) + ½ {Φ_τ(S), Φ_τ(S)}`. Local
  nilpotence of `T`, which makes the coefficients polynomials in `τ`, is not needed.

The package declarations used are `MultiplicityOperators.coefficientwise` with
`coeff_coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`), and `seriesExp`,
`seriesLog`, `coeff_seriesExp`, `coeff_pow_eq_zero_of_lt`, `constantCoeff_seriesExp`,
`constantCoeff_seriesLog` and `seriesExp_seriesLog`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`). No core declaration is used.
-/

namespace Contraction

open Finset PowerSeries MultiplicityOperators

/-! ## The fusion bracket -/

section Bracket

variable {A : Type*} [CommRing A]

/-- The fusion bracket of an operator `D` on a commutative ring (Definition 3.5, ALG-017):
`{x, y} = D(x y) - D(x) y - x D(y)`. -/
def fusionBracket (D : A → A) (x y : A) : A := D (x * y) - D x * y - x * D y

/-- The fusion bracket is symmetric (Proposition 3.7(2), ALG-019). -/
theorem fusionBracket_comm (D : A → A) (x y : A) : fusionBracket D x y = fusionBracket D y x := by
  rw [fusionBracket, fusionBracket, mul_comm x y]
  ring

/-- `D(x y) = D(x) y + x D(y) + {x, y}`: the bracket measures how far `D` is from a derivation. -/
theorem apply_mul_eq (D : A → A) (x y : A) :
    D (x * y) = D x * y + x * D y + fusionBracket D x y := by
  rw [fusionBracket]
  ring

/-- The bracket of a derivation is `0`. -/
theorem fusionBracket_eq_zero_of_leibniz {D : A → A} (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (x y : A) : fusionBracket D x y = 0 := by
  rw [fusionBracket, hD]
  ring

/-- An operator is *of order at most two* when its fusion bracket is a derivation in its second
argument; it is then one in each argument, since the bracket is symmetric
(`OrderAtMostTwo.fusionBracket_mul_left`). -/
def OrderAtMostTwo (D : A → A) : Prop :=
  ∀ x y z, fusionBracket D x (y * z) = fusionBracket D x y * z + y * fusionBracket D x z

/-- A derivation is of order at most two. -/
theorem orderAtMostTwo_of_leibniz {D : A → A} (hD : ∀ x y, D (x * y) = D x * y + x * D y) :
    OrderAtMostTwo D := fun x y z => by
  simp only [fusionBracket_eq_zero_of_leibniz hD, mul_zero, zero_mul, add_zero]

variable {D : A → A}

/-- An operator of order at most two sends `1` to `0`: the condition `D(1) = 0` of Proposition 3.7
follows from the bracket being a derivation. -/
theorem OrderAtMostTwo.map_one (h : OrderAtMostTwo D) : D 1 = 0 := by
  have h1 := h 1 1 1
  simp only [fusionBracket, mul_one, one_mul] at h1
  linear_combination h1

/-- The fusion bracket of an operator of order at most two is a derivation in its first argument
(Proposition 3.7(2), ALG-019). -/
theorem OrderAtMostTwo.fusionBracket_mul_left (h : OrderAtMostTwo D) (x y z : A) :
    fusionBracket D (x * y) z = fusionBracket D x z * y + x * fusionBracket D y z := by
  rw [fusionBracket_comm, h, fusionBracket_comm D z x, fusionBracket_comm D z y]

/-- **The three-factor identity** (Proposition 3.7(1), ALG-019): `D(x y z)` is the sum of the three
terms with `D` on one factor and of the three brackets of two factors times the third. -/
theorem OrderAtMostTwo.apply_mul_mul (h : OrderAtMostTwo D) (x y z : A) :
    D (x * y * z) = D x * y * z + x * D y * z + x * y * D z +
      fusionBracket D x y * z + fusionBracket D x z * y + fusionBracket D y z * x := by
  rw [mul_assoc, apply_mul_eq D x (y * z), apply_mul_eq D y z, h]
  ring

/-- The three-factor identity characterises the operators of order at most two: at given `x`, `y`
and `z` it is the derivation rule `{x, y z} = {x, y} z + y {x, z}`. -/
theorem orderAtMostTwo_iff_apply_mul_mul :
    OrderAtMostTwo D ↔ ∀ x y z, D (x * y * z) = D x * y * z + x * D y * z + x * y * D z +
      fusionBracket D x y * z + fusionBracket D x z * y + fusionBracket D y z * x := by
  refine ⟨fun h => h.apply_mul_mul, fun h x y z => ?_⟩
  have h1 := apply_mul_eq D x (y * z)
  have h2 := apply_mul_eq D y z
  have h3 := h x y z
  rw [mul_assoc] at h3
  linear_combination -h1 + h3 - x * h2

/-- The second commutator `[[D, a], b]` of `D` with the multiplications by `a` and `b`:
`c ↦ D(a b c) - a D(b c) - b D(a c) + a b D(c)`. -/
def secondCommutator (D : A → A) (a b c : A) : A :=
  D (a * b * c) - a * D (b * c) - b * D (a * c) + a * b * D c

theorem secondCommutator_eq (D : A → A) (a b c : A) :
    secondCommutator D a b c = fusionBracket D a (b * c) - b * fusionBracket D a c := by
  rw [secondCommutator, fusionBracket, fusionBracket, mul_assoc a b c]
  ring

/-- **Grothendieck's differential operators of order at most two** (the paragraph before
Proposition 3.7): an operator is of order at most two exactly when it sends `1` to `0` and its
second commutators `[[D, a], b]` are linear over the ring, that is, multiplications. -/
theorem orderAtMostTwo_iff_secondCommutator :
    OrderAtMostTwo D ↔
      D 1 = 0 ∧ ∀ a b c d, secondCommutator D a b (d * c) = d * secondCommutator D a b c := by
  constructor
  · intro h
    refine ⟨h.map_one, fun a b c d => ?_⟩
    rw [secondCommutator_eq, secondCommutator_eq, h, h, h]
    ring
  · rintro ⟨h1, h⟩ a b c
    have hc := h a b 1 c
    have ha1 : fusionBracket D a 1 = 0 := by
      rw [fusionBracket, mul_one, mul_one, h1, mul_zero, sub_self, sub_zero]
    rw [secondCommutator_eq, secondCommutator_eq] at hc
    simp only [mul_one, ha1, mul_zero, sub_zero] at hc
    linear_combination hc

/-- `{x, yⁿ⁺¹} = (n + 1) yⁿ {x, y}`. -/
theorem OrderAtMostTwo.fusionBracket_pow (h : OrderAtMostTwo D) (x y : A) (n : ℕ) :
    fusionBracket D x (y ^ (n + 1)) = ((n + 1 : ℕ) : A) * (y ^ n * fusionBracket D x y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' y (n + 1), h, ih]
    push_cast
    ring

/-- The powers: `D(xⁿ⁺²) = (n + 2) xⁿ⁺¹ D(x) + C(n + 2, 2) xⁿ {x, x}`, the step of the proof of
(lem:exp-derivative). -/
theorem OrderAtMostTwo.apply_pow_add_two (h : OrderAtMostTwo D) (x : A) (n : ℕ) :
    D (x ^ (n + 2)) = ((n + 2 : ℕ) : A) * (x ^ (n + 1) * D x) +
      ((n + 2).choose 2 : A) * (x ^ n * fusionBracket D x x) := by
  induction n with
  | zero =>
    rw [zero_add, pow_two, apply_mul_eq D]
    norm_num
    ring
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, pow_succ' x (n + 2), apply_mul_eq D, ih,
      show n + 2 = n + 1 + 1 by omega, h.fusionBracket_pow, Nat.choose_succ_succ' (n + 1 + 1) 1,
      Nat.choose_one_right]
    push_cast
    ring

end Bracket

/-! ## Linear operators -/

section Linear

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Module k A]

theorem fusionBracket_add_left (T : Module.End k A) (x x' y : A) :
    fusionBracket T (x + x') y = fusionBracket T x y + fusionBracket T x' y := by
  simp only [fusionBracket, add_mul, map_add]
  ring

theorem fusionBracket_add_right (T : Module.End k A) (x y y' : A) :
    fusionBracket T x (y + y') = fusionBracket T x y + fusionBracket T x y' := by
  simp only [fusionBracket, mul_add, map_add]
  ring

theorem fusionBracket_zero_left (T : Module.End k A) (y : A) : fusionBracket T 0 y = 0 := by
  simp [fusionBracket]

theorem fusionBracket_zero_right (T : Module.End k A) (x : A) : fusionBracket T x 0 = 0 := by
  simp [fusionBracket]

theorem fusionBracket_sum_right (T : Module.End k A) (x : A) {ι : Type*} (s : Finset ι)
    (f : ι → A) : fusionBracket T x (∑ i ∈ s, f i) = ∑ i ∈ s, fusionBracket T x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, fusionBracket_zero_right]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, fusionBracket_add_right, ih]

end Linear

section Algebra

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

theorem fusionBracket_smul_left (T : Module.End k A) (c : k) (x y : A) :
    fusionBracket T (c • x) y = c • fusionBracket T x y := by
  rw [fusionBracket, fusionBracket, smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, smul_sub,
    smul_sub, smul_mul_assoc]

theorem fusionBracket_smul_right (T : Module.End k A) (c : k) (x y : A) :
    fusionBracket T x (c • y) = c • fusionBracket T x y := by
  rw [fusionBracket, fusionBracket, mul_smul_comm, map_smul, map_smul, mul_smul_comm, smul_sub,
    smul_sub, mul_smul_comm]

end Algebra

/-! ## Series -/

section Series

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Module k A]

theorem coefficientwise_add (T : Module.End k A) (F G : PowerSeries A) :
    coefficientwise T (F + G) = coefficientwise T F + coefficientwise T G := by
  ext n
  simp

theorem coefficientwise_X_mul (T : Module.End k A) (F : PowerSeries A) :
    coefficientwise T (X * F) = X * coefficientwise T F := by
  ext n
  rcases n with _ | n
  · simp
  · rw [coeff_coefficientwise, coeff_succ_X_mul, coeff_succ_X_mul, coeff_coefficientwise]

theorem coefficientwise_C (T : Module.End k A) (a : A) :
    coefficientwise T (C a) = C (T a) := by
  ext n
  rw [coeff_coefficientwise, coeff_C, coeff_C]
  split_ifs <;> simp

theorem fusionBracket_coefficientwise_add_left (T : Module.End k A) (F F' G : PowerSeries A) :
    fusionBracket (coefficientwise T) (F + F') G =
      fusionBracket (coefficientwise T) F G + fusionBracket (coefficientwise T) F' G := by
  simp only [fusionBracket, add_mul, coefficientwise_add]
  ring

theorem fusionBracket_coefficientwise_X_mul (T : Module.End k A) (F G : PowerSeries A) :
    fusionBracket (coefficientwise T) (X * F) G = X * fusionBracket (coefficientwise T) F G := by
  simp only [fusionBracket, mul_assoc, coefficientwise_X_mul]
  ring

theorem coeff_fusionBracket_coefficientwise_C (T : Module.End k A) (a : A) (G : PowerSeries A)
    (n : ℕ) :
    coeff n (fusionBracket (coefficientwise T) (C a) G) = fusionBracket T a (coeff n G) := by
  simp only [fusionBracket, map_sub, coeff_coefficientwise, coeff_C_mul, coefficientwise_C]

theorem coeff_fusionBracket_coefficientwise_C_mul {T : Module.End k A} (h : OrderAtMostTwo T)
    (a : A) (G H : PowerSeries A) (n : ℕ) :
    coeff n (fusionBracket (coefficientwise T) (C a) (G * H)) =
      coeff n (fusionBracket (coefficientwise T) (C a) G * H +
        G * fusionBracket (coefficientwise T) (C a) H) := by
  rw [coeff_fusionBracket_coefficientwise_C, map_add, coeff_mul, coeff_mul, coeff_mul,
    fusionBracket_sum_right, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [coeff_fusionBracket_coefficientwise_C, coeff_fusionBracket_coefficientwise_C, h]

/-- **An operator of order at most two, applied coefficientwise, is of order at most two on the
series** (the passage to series in Proposition 3.7(2), ALG-019): both sides of the derivation
rule are additive in the first argument, and a series is `X F' + C a`. -/
theorem orderAtMostTwo_coefficientwise {T : Module.End k A} (h : OrderAtMostTwo T) :
    OrderAtMostTwo (coefficientwise T) := by
  intro F G H
  suffices hc : ∀ n F, coeff n (fusionBracket (coefficientwise T) F (G * H)) =
      coeff n (fusionBracket (coefficientwise T) F G * H +
        G * fusionBracket (coefficientwise T) F H) from PowerSeries.ext fun n => hc n F
  have split : ∀ F' a, fusionBracket (coefficientwise T) (X * F' + C a) G * H +
      G * fusionBracket (coefficientwise T) (X * F' + C a) H =
      X * (fusionBracket (coefficientwise T) F' G * H +
        G * fusionBracket (coefficientwise T) F' H) +
      (fusionBracket (coefficientwise T) (C a) G * H +
        G * fusionBracket (coefficientwise T) (C a) H) := fun F' a => by
    simp only [fusionBracket_coefficientwise_add_left, fusionBracket_coefficientwise_X_mul]
    ring
  intro n
  induction n with
  | zero =>
    intro F
    rw [eq_X_mul_shift_add_const F, split, fusionBracket_coefficientwise_add_left,
      fusionBracket_coefficientwise_X_mul, map_add, map_add, coeff_zero_X_mul, coeff_zero_X_mul,
      coeff_fusionBracket_coefficientwise_C_mul h]
  | succ n ih =>
    intro F
    rw [eq_X_mul_shift_add_const F, split, fusionBracket_coefficientwise_add_left,
      fusionBracket_coefficientwise_X_mul, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul,
      ih, coeff_fusionBracket_coefficientwise_C_mul h]

/-- `T` applied coefficientwise, as a linear map of the series. -/
noncomputable def coefficientwiseLinear (T : Module.End k A) : Module.End k (PowerSeries A) where
  toFun := coefficientwise T
  map_add' := coefficientwise_add T
  map_smul' c F := by
    ext n
    simp

theorem coe_coefficientwiseLinear (T : Module.End k A) :
    ⇑(coefficientwiseLinear T) = coefficientwise T :=
  rfl

/-! ## The derivative of an exponential -/

variable [Algebra ℚ A]

theorem map_algebraMap_rat_mul (T : Module.End k A) (q : ℚ) (y : A) :
    T (algebraMap ℚ A q * y) = algebraMap ℚ A q * T y := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, map_rat_smul]

/-- In degree `n`, `e^F G = ∑_{d < N} Fᵈ G / d!` for every `N > n`. -/
theorem coeff_seriesExp_mul {F : PowerSeries A} (hF : constantCoeff F = 0) (G : PowerSeries A)
    {n N : ℕ} (hN : n < N) :
    coeff n (seriesExp F * G) =
      ∑ d ∈ range N, algebraMap ℚ A (1 / d.factorial) * coeff n (F ^ d * G) := by
  rw [coeff_mul]
  have h1 : ∀ p ∈ antidiagonal n, coeff p.1 (seriesExp F) =
      ∑ d ∈ range N, algebraMap ℚ A (1 / d.factorial) * coeff p.1 (F ^ d) := by
    intro p hp
    rw [coeff_seriesExp hF]
    have hp1 : p.1 ≤ n := by
      rw [mem_antidiagonal] at hp
      omega
    refine sum_subset (range_subset_range.2 (by omega)) fun d _ hd' => ?_
    rw [mem_range] at hd'
    rw [coeff_pow_eq_zero_of_lt hF (by omega), mul_zero]
  rw [sum_congr rfl fun p hp => by rw [h1 p hp]]
  simp only [sum_mul, coeff_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun p _ => by ring

/-- In degree `n`, `T(e^F) = ∑_{d < N} T(Fᵈ) / d!` for every `N > n`, for `T` applied
coefficientwise. -/
theorem coeff_coefficientwise_seriesExp (T : Module.End k A) {F : PowerSeries A}
    (hF : constantCoeff F = 0) {n N : ℕ} (hN : n < N) :
    coeff n (coefficientwise T (seriesExp F)) =
      ∑ d ∈ range N, algebraMap ℚ A (1 / d.factorial) * coeff n (coefficientwise T (F ^ d)) := by
  rw [coeff_coefficientwise, coeff_seriesExp hF, map_sum]
  simp only [map_algebraMap_rat_mul, coeff_coefficientwise]
  refine sum_subset (range_subset_range.2 (by omega)) fun d _ hd' => ?_
  rw [mem_range] at hd'
  rw [coeff_pow_eq_zero_of_lt hF (by omega), map_zero, mul_zero]

theorem algebraMap_factorial_add_two_mul (d : ℕ) :
    algebraMap ℚ A (1 / (d + 2).factorial) * ((d + 2 : ℕ) : A) =
      algebraMap ℚ A (1 / (d + 1).factorial) := by
  rw [← map_natCast (algebraMap ℚ A), ← map_mul]
  congr 1
  have hd : ((d + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.factorial_succ (d + 1)]
  push_cast
  field_simp
  ring

theorem algebraMap_factorial_add_two_mul_choose (d : ℕ) :
    algebraMap ℚ A (1 / (d + 2).factorial) * (((d + 2).choose 2 : ℕ) : A) =
      algebraMap ℚ A (1 / 2) * algebraMap ℚ A (1 / d.factorial) := by
  rw [← map_natCast (algebraMap ℚ A), ← map_mul, ← map_mul]
  congr 1
  have h := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ d + 2 by omega)
  rw [Nat.add_sub_cancel, Nat.factorial_two] at h
  have hc : ((d + 2).choose 2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hd : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
  rw [← h]
  push_cast
  field_simp

/-- **The derivative of an exponential** (the identity (lem:exp-derivative) in the proof of
Theorem 4.12, ALG-038): for an operator `T` of order at most two applied coefficientwise and a
series `F` without constant term, `T(e^F) = e^F (T(F) + ½ {F, F})`. In degree `n`,
`T(Fᵈ⁺²) = (d + 2) Fᵈ⁺¹ T(F) + C(d + 2, 2) Fᵈ {F, F}` (`OrderAtMostTwo.apply_pow_add_two`),
divided by `(d + 2)!`, gives the terms of `e^F T(F)` and of `½ e^F {F, F}`. -/
theorem OrderAtMostTwo.coefficientwise_seriesExp {T : Module.End k A} (h : OrderAtMostTwo T)
    {F : PowerSeries A} (hF : constantCoeff F = 0) :
    coefficientwise T (seriesExp F) = seriesExp F *
      (coefficientwise T F + (1 / 2 : ℚ) • fusionBracket (coefficientwise T) F F) := by
  have h' := orderAtMostTwo_coefficientwise h
  ext n
  have key : ∀ d, algebraMap ℚ A (1 / (d + 1 + 1).factorial) *
        coeff n (coefficientwise T (F ^ (d + 1 + 1))) =
      algebraMap ℚ A (1 / (d + 1).factorial) * coeff n (F ^ (d + 1) * coefficientwise T F) +
        (1 / 2 : ℚ) • (algebraMap ℚ A (1 / d.factorial) *
          coeff n (F ^ d * fusionBracket (coefficientwise T) F F)) := by
    intro d
    rw [show d + 1 + 1 = d + 2 by omega, h'.apply_pow_add_two, map_add, coeff_natCast_mul,
      coeff_natCast_mul, Algebra.smul_def]
    linear_combination coeff n (F ^ (d + 1) * coefficientwise T F) *
        algebraMap_factorial_add_two_mul (A := A) d +
      coeff n (F ^ d * fusionBracket (coefficientwise T) F F) *
        algebraMap_factorial_add_two_mul_choose (A := A) d
  have hL := coeff_coefficientwise_seriesExp T hF (show n < n + 1 + 1 + 1 by omega)
  rw [sum_range_succ', sum_range_succ'] at hL
  have h1 := coeff_seriesExp_mul hF (coefficientwise T F) (show n < n + 1 + 1 by omega)
  rw [sum_range_succ'] at h1
  have h2 := coeff_seriesExp_mul hF (fusionBracket (coefficientwise T) F F)
    (show n < n + 1 by omega)
  rw [hL, mul_add, map_add, h1, mul_smul_comm, coeff_smul, h2, smul_sum]
  simp only [key, sum_add_distrib, zero_add, pow_zero, pow_one, one_mul, h'.map_one, map_zero,
    mul_zero, add_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
  abel

/-- **The chain rule**, the case of a derivation: `δ(e^F) = e^F δ(F)`. -/
theorem coefficientwise_seriesExp_of_leibniz {δ : Module.End k A}
    (hδ : ∀ x y, δ (x * y) = δ x * y + x * δ y) {F : PowerSeries A} (hF : constantCoeff F = 0) :
    coefficientwise δ (seriesExp F) = seriesExp F * coefficientwise δ F := by
  have hδ' : ∀ G H : PowerSeries A, coefficientwise δ (G * H) =
      coefficientwise δ G * H + G * coefficientwise δ H := fun G H => by
    ext n
    simp only [coeff_coefficientwise, coeff_mul, map_add, map_sum, hδ, sum_add_distrib]
  rw [(orderAtMostTwo_of_leibniz hδ).coefficientwise_seriesExp hF,
    fusionBracket_eq_zero_of_leibniz hδ', smul_zero, add_zero]

/-- **The stationary points** (the Remark "Order two without square zero", being placed in Paper II
Section 3, ALG-144): for an operator of order at most two and a series `F` without constant term,
`T(F) + ½ {F, F} = 0` exactly when `T(e^F) = 0`, since `e^F` is invertible. -/
theorem OrderAtMostTwo.stationary_iff {T : Module.End k A} (h : OrderAtMostTwo T)
    {F : PowerSeries A} (hF : constantCoeff F = 0) :
    coefficientwise T F + (1 / 2 : ℚ) • fusionBracket (coefficientwise T) F F = 0 ↔
      coefficientwise T (seriesExp F) = 0 := by
  have hu : IsUnit (seriesExp F) := isUnit_iff_constantCoeff.2 (by
    rw [constantCoeff_seriesExp hF]
    exact isUnit_one)
  rw [h.coefficientwise_seriesExp hF, hu.mul_right_eq_zero]

/-! ## The flow -/

/-- The derivative in the formal parameter `τ`, on the series `A[[τ]]`. -/
noncomputable def paramDerivative : Module.End ℚ (PowerSeries A) :=
  (d⁄dX : Derivation A A⟦X⟧ A⟦X⟧).toLinearMap.toAddMonoidHom.toRatLinearMap

theorem paramDerivative_apply (F : PowerSeries A) : paramDerivative F = d⁄dX F :=
  rfl

theorem paramDerivative_mul (F G : PowerSeries A) :
    paramDerivative (F * G) = paramDerivative F * G + F * paramDerivative G := by
  rw [paramDerivative_apply, paramDerivative_apply, paramDerivative_apply, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul]
  ring

/-- `e^{τ T} G` for a formal parameter `τ`, applied coefficientwise: the series whose coefficient of
`zⁿ` is the series in `τ` with the coefficients `Tʲ(Gₙ) / j!`. -/
noncomputable def heatFlow (T : Module.End k A) (G : PowerSeries A) :
    PowerSeries (PowerSeries A) :=
  PowerSeries.mk fun n => PowerSeries.mk fun j => (1 / j.factorial : ℚ) • (T ^ j) (coeff n G)

/-- The heat equation `∂_τ (e^{τ T} G) = T e^{τ T} G`. -/
theorem coefficientwise_paramDerivative_heatFlow (T : Module.End k A) (G : PowerSeries A) :
    coefficientwise paramDerivative (heatFlow T G) =
      coefficientwise (coefficientwiseLinear T) (heatFlow T G) := by
  ext n j
  rw [coeff_coefficientwise, coeff_coefficientwise, heatFlow, coeff_mk, paramDerivative_apply,
    coeff_derivative, coe_coefficientwiseLinear, coeff_coefficientwise, coeff_mk, coeff_mk,
    map_rat_smul, pow_succ', mul_apply_eq_comp, Algebra.smul_def, Algebra.smul_def,
    mul_comm, ← mul_assoc]
  congr 1
  rw [← map_natCast (algebraMap ℚ A) j, ← map_one (algebraMap ℚ A), ← map_add, ← map_mul]
  congr 1
  have hd : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem constantCoeff_heatFlow {T : Module.End k A} (h1 : T 1 = 0) {G : PowerSeries A}
    (hG : constantCoeff G = 1) : constantCoeff (heatFlow T G) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, heatFlow, coeff_mk]
  ext j
  rw [coeff_mk, coeff_zero_eq_constantCoeff_apply, hG]
  rcases j with _ | j
  · simp
  · rw [pow_succ, mul_apply_eq_comp, h1, map_zero, smul_zero, coeff_one, ite_eq_right_iff.2]
    intro h
    omega

/-- The flow `Φ_τ(S) = log(e^{τ T} e^S)` (Theorem 4.12, ALG-038), for a formal parameter `τ`. -/
noncomputable def flow (T : Module.End k A) (S : PowerSeries A) : PowerSeries (PowerSeries A) :=
  seriesLog (heatFlow T (seriesExp S))

/-- **The flow equation** (Theorem 4.12(2), ALG-038), for an operator of order at most two: for a
series `S` without constant term, `∂Φ_τ(S)/∂τ = T Φ_τ(S) + ½ {Φ_τ(S), Φ_τ(S)}`, with `T` applied
to the coefficients in `τ`. Differentiate `e^{Φ_τ(S)} = e^{τ T} e^S`: the heat equation, the
derivative of an exponential for `T` and the chain rule for `∂_τ` give
`e^Φ ∂_τ Φ = e^Φ (T Φ + ½ {Φ, Φ})`, and `e^Φ` is invertible. -/
theorem OrderAtMostTwo.flow_equation {T : Module.End k A} (h : OrderAtMostTwo T) {S : PowerSeries A}
    (hS : constantCoeff S = 0) :
    coefficientwise paramDerivative (flow T S) =
      coefficientwise (coefficientwiseLinear T) (flow T S) +
        (1 / 2 : ℚ) • fusionBracket (coefficientwise (coefficientwiseLinear T)) (flow T S)
          (flow T S) := by
  have hU : constantCoeff (heatFlow T (seriesExp S)) = 1 :=
    constantCoeff_heatFlow h.map_one (constantCoeff_seriesExp hS)
  have hΦ : constantCoeff (flow T S) = 0 := constantCoeff_seriesLog hU
  have hexp : seriesExp (flow T S) = heatFlow T (seriesExp S) := seriesExp_seriesLog hU
  have h' : OrderAtMostTwo (coefficientwiseLinear T) := by
    rw [coe_coefficientwiseLinear]
    exact orderAtMostTwo_coefficientwise h
  have e1 := h'.coefficientwise_seriesExp hΦ
  have e2 := coefficientwise_seriesExp_of_leibniz paramDerivative_mul hΦ
  rw [hexp, ← coefficientwise_paramDerivative_heatFlow] at e1
  rw [hexp] at e2
  rw [e2] at e1
  have hu : IsUnit (heatFlow T (seriesExp S)) := isUnit_iff_constantCoeff.2 (by
    rw [hU]
    exact isUnit_one)
  exact hu.mul_left_cancel e1

end Series

end Contraction
