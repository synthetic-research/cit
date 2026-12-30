import Mathlib.Algebra.Group.Indicator
import TranscendentalSyntaxMathlib.Algebra.Exponential
import TranscendentalSyntaxMathlib.Algebra.PowerSeries

/-!
# Staging adds multiplicities: the operator form

Paper II (Algebra) at main 2318641a, Section 5.2: Theorem 5.7, *Staging adds multiplicities*
(ALG-047), and Corollary 5.8, *Execution is an action of multiplicities* (ALG-048), proved from
the operator facts of the proof of Theorem 5.6 at main 1bc4e5e9, its number there; at
2318641a the proof goes through Theorem 5.6(1), the selection law (ALG-340). The linear contraction
systems of Definition 3.1 (ALG-013) that satisfy (C1) and (C4) satisfy these facts by Lemma 5.5
(ALG-046):
`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean` derives them there
(`multiplicityOperators`).

Paper II at main 2318641a states Definition 5.4 and Lemma 5.5 for selections, with marks on the
complementary pairs. This module reads the case `(τ, B), R`, which the paper states as the
selection `σ_R(τ, B)`: it requires `R ∩ 𝕋_B` and marks a forced complementary pair on `f` with
`[f ∈ B]` and a free one with `τ_f`, so that
`E_{(τ,B),R} = E_{σ_R(τ,B)} = cp_{B,R} e^{D_{(τ,B),R}}` with `D_{(τ,B),R} = D^forced_B + D^free_τ`.

* `mul_locExp_mul_mul_locExp`: the core of the proof of Theorem 5.6 at main 1bc4e5e9. If an
  operator `X` acts as `D'` on the image of `p`, and `D'` commutes with `p` and with `D`, then
  `(p' e^X) (p e^D) = (p' p) e^{D' + D}`.
* `MultiplicityOperators`: the forced part `D^forced_B`, the free part `D^free_τ` (additive in the
  parameter `τ`) and the requirement projection `cp_{B,R}` of Definition 5.4 (ALG-045), with the
  facts that this proof uses: Lemma 5.5(1) and (2) for the operators it meets, that
  forced pairs on `B` vanish on the image of `cp_{B,R}`, and `cp_{B',R} cp_{B,R} = cp_{B ∪ B',R}`.
  The parameters lie in any additive monoid `M`; the paper's are the parameter vectors `k^Sym`.
* `MultiplicityOperators.expectation_mul_expectation` (**Theorem 5.7**):
  `E_{(τ',B'),R} E_{(τ,B),R} = E_{(τ + τ', B ∪ B'),R}`, and `expectation_zero_empty`:
  `E_{(0,∅),R} = id`.
* `MultiplicityOperators.multiplicityExpectation_add` (**Theorem 5.7, in particular**):
  `E_{m',R} E_{m,R} = E_{m + m',R}` for multiplicities `m, m' : Sym → ℕ`, and `E_{0,R} = id`.
* `MultiplicityOperators.execution_execution` (**Corollary 5.8(1)**): `(S_m)_{m'} = S_{m + m'}` and
  `S_0 = S`, for the execution `S_m = log E_{m,R}[e^S]` of a series `S` with constant coefficient
  `0` over a commutative algebra on which the operators fix `1`; `execution_stages`
  (**Corollary 5.8(2)**): executing in stages on `A₁, …, Aₙ` is executing with
  `m = 1_{A₁} + ⋯ + 1_{Aₙ}`, so staging commutes (`execution_comm`);
  `execution_execution_indicator` (**Corollary 5.8(3)**):
  `(S_A)_B = log cp_{A ∪ B,R} e^{D_{A ∪ B} + D^free_{A ∩ B}} e^S`.
* `MultiplicityOperators.coefficientwise`, an operator applied coefficientwise to series, and its
  calculus: it commutes with sums (`coefficientwise_add`, `coefficientwise_sum`), constants
  (`coefficientwise_C`), the derivative in `z` (`coefficientwise_derivative`) and the
  multiplication by a series of scalars (`coefficientwise_map_mul`); it is additive in the
  operator (`coefficientwise_add_left`, `coefficientwise_zero_left`); the multiplication by `p`
  becomes the multiplication by the constant series `p` (`coefficientwise_mulLeft`); and a linear
  map `δ` with the Leibniz rule stays one (`coefficientwise_mul_of_leibniz`), with **the chain
  rule** `δ(e^S) = δ(S) e^S` for a series `S` without constant term (`coefficientwise_seriesExp`),
  which Proposition 4.20(2) (ALG-152) uses. A derivation satisfies the Leibniz rule
  (`leibniz_of_derivation`), and for it the two lemmas read `coefficientwise_derivation_mul` and
  `coefficientwise_derivation_seriesExp`. The lemmas of the chain rule and of derivations,
  `coefficientwise_add` and `coefficientwise_C` are in the namespace `Contraction`. These are also
  tools for a Lean proof of Theorem 7.6 (ALG-099) on the ground algebra, other than the paper's
  proof through Lemma 7.7.

The package declarations used are `LocallyNilpotent`, `locExp`, `locExp_apply_of_apply_eq_zero`,
`locExp_apply_congr`, `locExp_comm` and `locExp_add_of_commute`
(`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`), and `seriesExp`, `seriesLog`,
`constantCoeff_seriesExp`, `constantCoeff_seriesLog`, `derivative_seriesExp`, `seriesExp_add`,
`seriesExp_zero`, `seriesExp_seriesLog` and `seriesLog_seriesExp`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`). No core declaration is used.
-/

namespace Contraction

open PowerSeries

/-! ## Exponentials on the image of a projection -/

section Exponential

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem locallyNilpotent_zero : LocallyNilpotent (0 : Module.End k V) :=
  fun _ => ⟨1, by simp⟩

/-- `e^0 = 1`. -/
theorem locExp_zero : locExp (0 : Module.End k V) = 1 := by
  ext x
  rw [one_apply_eq_self]
  exact locExp_apply_of_apply_eq_zero locallyNilpotent_zero (LinearMap.zero_apply x)

/-- If `X` acts as `D` on the image of `p`, and `D` commutes with `p`, then so do their powers. -/
theorem pow_mul_eq_of_mul_eq {X D p : Module.End k V} (h : X * p = D * p) (hc : Commute D p)
    (n : ℕ) : X ^ n * p = D ^ n * p := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc X ^ (n + 1) * p = X * (X ^ n * p) := by rw [pow_succ', mul_assoc]
      _ = X * p * D ^ n := by rw [ih, (hc.pow_left n).eq, mul_assoc]
      _ = D ^ (n + 1) * p := by
        rw [h, mul_assoc, ← (hc.pow_left n).eq, ← mul_assoc, ← pow_succ']

/-- If `X` acts as `D` on the image of `p`, and `D` commutes with `p`, then `e^X` acts as `e^D`
there. -/
theorem locExp_mul_eq_of_mul_eq {X D p : Module.End k V} (hX : LocallyNilpotent X)
    (hD : LocallyNilpotent D) (h : X * p = D * p) (hc : Commute D p) :
    locExp X * p = locExp D * p := by
  ext x
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  refine locExp_apply_congr hX hD fun n => ?_
  rw [← mul_apply_eq_comp, pow_mul_eq_of_mul_eq h hc n, mul_apply_eq_comp]

/-- **The core of the proof of Theorem 5.7** (ALG-047), steps 3 and 4 of the proof of Theorem 5.6
at main 1bc4e5e9, *The second stage on V* and *Moving the projection*. Let `X` act as `D'` on
the image of `p`, where `D'` commutes with `p` and with `D`. Then
`(p' e^X) (p e^D) = (p' p) e^{D' + D}`: on the image of the first projection the second stage acts
as `D'`, which moves past the first projection and adds to the first contraction operator. -/
theorem mul_locExp_mul_mul_locExp [CharZero k] {X D D' p p' : Module.End k V}
    (hX : LocallyNilpotent X) (hD : LocallyNilpotent D) (hD' : LocallyNilpotent D')
    (hXp : X * p = D' * p) (hpD' : Commute D' p) (hDD' : Commute D' D) :
    p' * locExp X * (p * locExp D) = p' * p * locExp (D' + D) := by
  rw [locExp_add_of_commute hD' hD hDD']
  calc p' * locExp X * (p * locExp D) = p' * (locExp X * p) * locExp D := by
        simp only [mul_assoc]
    _ = p' * (locExp D' * p) * locExp D := by rw [locExp_mul_eq_of_mul_eq hX hD' hXp hpD']
    _ = p' * (p * locExp D') * locExp D := by rw [locExp_comm hD' hpD'.symm]
    _ = p' * p * (locExp D' * locExp D) := by simp only [mul_assoc]

end Exponential

/-! ## The operators of multiplicities -/

/-- **The operators of multiplicities** (Paper II at main 2318641a, Definition 5.4 (ALG-045) and the
facts of Lemma 5.5 (ALG-046) that the proof of Theorem 5.6 (ALG-047) at main 1bc4e5e9 uses, in
the case `(τ, B), R`, which the paper states as the selection `σ_R(τ, B)`), on a vector space `V`
over `k`, for a fixed requirement set `R`:

* `forced B` is `D^forced_B`, which contracts the forced pairs on the symbols of `B`;
* `free τ` is `D^free_τ`, which contracts each free pair with the parameter of its symbol; it is
  additive in the parameter `τ ∈ M` (in the paper `M = k^Sym` and `D^free_τ = ∑_f τ_f D^free_{f}`);
* `project B` is the requirement projection `cp_{B,R}`.

The fields are the facts that this proof uses: `D^forced` is additive on disjoint
sets of symbols; a forced pair on a symbol of `B` has an end required on `B`, so `D^forced_{B'}`
vanishes on the image of `cp_{B,R}` for `B' ⊆ B`; `cp_{B',R} cp_{B,R} = cp_{B ∪ B',R}` and
`cp_{∅,R} = id`; the contraction operators commute (Lemma 5.5(1)); `cp_{B,R}` commutes with the
operators whose pairs are free or off `B` (Lemma 5.5(2)); and every `D^forced_B + D^free_τ` is
locally nilpotent. -/
structure MultiplicityOperators (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    (Sym : Type*) (M : Type*) [AddMonoid M] where
  /-- `D^forced_B`: contraction of the forced pairs on `B`. -/
  forced : Set Sym → Module.End k V
  /-- `D^free_τ`: contraction of the free pairs, each with the parameter of its symbol. -/
  free : M →+ Module.End k V
  /-- `cp_{B,R}`: the requirement projection on `B`. -/
  project : Set Sym → Module.End k V
  forced_union {B B' : Set Sym} : Disjoint B B' → forced (B ∪ B') = forced B + forced B'
  forced_mul_project {B B' : Set Sym} : B' ⊆ B → forced B' * project B = 0
  project_mul_project (B B' : Set Sym) : project B' * project B = project (B ∪ B')
  project_empty : project ∅ = 1
  commute_forced (B B' : Set Sym) : Commute (forced B) (forced B')
  commute_forced_free (B : Set Sym) (τ : M) : Commute (forced B) (free τ)
  commute_free (τ τ' : M) : Commute (free τ) (free τ')
  commute_project_forced {B B' : Set Sym} : Disjoint B B' → Commute (project B) (forced B')
  commute_project_free (B : Set Sym) (τ : M) : Commute (project B) (free τ)
  locallyNilpotent (B : Set Sym) (τ : M) : LocallyNilpotent (forced B + free τ)

namespace MultiplicityOperators

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {Sym M : Type*}
  [AddMonoid M] (O : MultiplicityOperators k V Sym M)

/-- `D_{(τ,B),R} = D^forced_B + D^free_τ`: contraction with the forced support `B` and the
parameter `τ` (Definition 5.4(4), ALG-045). -/
def operator (τ : M) (B : Set Sym) : Module.End k V := O.forced B + O.free τ

/-- `E_{(τ,B),R} = cp_{B,R} e^{D_{(τ,B),R}}` (Definition 5.4(4), ALG-045). -/
noncomputable def expectation (τ : M) (B : Set Sym) : Module.End k V :=
  O.project B * locExp (O.operator τ B)

theorem locallyNilpotent_operator (τ : M) (B : Set Sym) : LocallyNilpotent (O.operator τ B) :=
  O.locallyNilpotent B τ

theorem forced_empty : O.forced ∅ = 0 := by
  have h := O.forced_union (Set.disjoint_empty (∅ : Set Sym))
  rw [Set.union_empty] at h
  simpa using h

/-- **Theorem 5.7** (Paper II at main 2318641a, ALG-047), the identity: `E_{(0,∅),R} = id`. -/
theorem expectation_zero_empty : O.expectation 0 ∅ = 1 := by
  rw [expectation, operator, O.forced_empty, map_zero, add_zero, locExp_zero, O.project_empty,
    one_mul]

/-- **Theorem 5.7** (Paper II at main 2318641a, ALG-047), *Staging adds multiplicities*, by the
proof of Theorem 5.6 at main 1bc4e5e9: `E_{(τ',B'),R} E_{(τ,B),R} = E_{(τ + τ', B ∪ B'),R}`; on
the image of `cp_{B,R}` the second stage acts as `D' = D^forced_{B' ∖ B} + D^free_{τ'}`, which
commutes with `cp_{B,R}` and with `D_{(τ,B),R}`, and `D' + D_{(τ,B),R} = D_{(τ + τ', B ∪ B'),R}`. -/
theorem expectation_mul_expectation [CharZero k] (τ τ' : M) (B B' : Set Sym) :
    O.expectation τ' B' * O.expectation τ B = O.expectation (τ + τ') (B ∪ B') := by
  have hB' : O.forced B' = O.forced (B' ∩ B) + O.forced (B' \ B) := by
    rw [← O.forced_union (Set.disjoint_sdiff_inter.symm), Set.inter_union_sdiff]
  have hXp : O.operator τ' B' * O.project B = O.operator τ' (B' \ B) * O.project B := by
    rw [operator, operator, hB', add_mul, add_mul, add_mul,
      O.forced_mul_project Set.inter_subset_right, zero_add]
  have hpD' : Commute (O.operator τ' (B' \ B)) (O.project B) :=
    ((O.commute_project_forced Set.disjoint_sdiff_right).symm).add_left
      (O.commute_project_free B τ').symm
  have hDD' : Commute (O.operator τ' (B' \ B)) (O.operator τ B) :=
    ((O.commute_forced _ _).add_right (O.commute_forced_free _ _)).add_left
      ((O.commute_forced_free B τ').symm.add_right (O.commute_free τ' τ))
  have hsum : O.operator τ' (B' \ B) + O.operator τ B = O.operator (τ + τ') (B ∪ B') := by
    rw [operator, operator, operator, map_add, ← Set.union_sdiff_self,
      O.forced_union Set.disjoint_sdiff_right]
    abel
  rw [expectation, expectation, expectation, ← O.project_mul_project B B', ← hsum]
  exact mul_locExp_mul_mul_locExp (O.locallyNilpotent_operator _ _)
    (O.locallyNilpotent_operator _ _) (O.locallyNilpotent_operator _ _) hXp hpD' hDD'

/-- **Theorem 5.7** (ALG-047): the expectations commute. -/
theorem expectation_commute [CharZero k] {M' : Type*} [AddCommMonoid M']
    (O : MultiplicityOperators k V Sym M') (τ τ' : M') (B B' : Set Sym) :
    Commute (O.expectation τ B) (O.expectation τ' B') := by
  rw [Commute, SemiconjBy, O.expectation_mul_expectation, O.expectation_mul_expectation, add_comm,
    Set.union_comm]

/-! ## Multiplicities -/

section Multiplicities

variable (O : MultiplicityOperators k V Sym (Sym → k))

/-- The support of a sum of multiplicities is the union of their supports, since natural numbers
do not cancel (the end of the proof of Theorem 5.7, ALG-047). -/
theorem support_add_nat (m m' : Sym → ℕ) :
    Function.support (m + m') = Function.support m ∪ Function.support m' := by
  ext f
  simp only [Function.mem_support, Pi.add_apply, Set.mem_union, ne_eq, Nat.add_eq_zero_iff,
    not_and_or]

/-- `E_{m,R} = E_{(m,|m|),R}` for a multiplicity `m : Sym → ℕ` (Definition 5.4(4), ALG-045): the
parameter vector is `m` read in `k`, and the forced support is the support `|m|`. -/
noncomputable def multiplicityExpectation (m : Sym → ℕ) : Module.End k V :=
  O.expectation (fun f => (m f : k)) (Function.support m)

/-- **Theorem 5.7, in particular** (Paper II at main 2318641a, ALG-047):
`E_{m',R} E_{m,R} = E_{m + m',R}` for all multiplicities `m` and `m'`. -/
theorem multiplicityExpectation_add [CharZero k] (m m' : Sym → ℕ) :
    O.multiplicityExpectation m' * O.multiplicityExpectation m =
      O.multiplicityExpectation (m + m') := by
  rw [multiplicityExpectation, multiplicityExpectation, O.expectation_mul_expectation,
    multiplicityExpectation, support_add_nat]
  congr 1
  ext f
  simp

/-- **Theorem 5.7, in particular** (ALG-047): `E_{0,R}` is the identity. -/
theorem multiplicityExpectation_zero : O.multiplicityExpectation 0 = 1 := by
  have h : (fun f => (((0 : Sym → ℕ) f : ℕ) : k)) = 0 := by
    ext f
    simp
  rw [multiplicityExpectation, h, Function.support_zero, O.expectation_zero_empty]

/-- The multiplicity `1_B` of a set of symbols `B`: `1` on `B` and `0` elsewhere (Definition
5.4(3), ALG-045). -/
noncomputable def indicator (B : Set Sym) : Sym → ℕ := B.indicator 1

theorem support_indicator (B : Set Sym) : Function.support (indicator B) = B := by
  ext f
  by_cases hf : f ∈ B <;> simp [indicator, hf]

theorem cast_indicator (B : Set Sym) :
    (fun f => ((indicator B f : ℕ) : k)) = B.indicator 1 := by
  ext f
  by_cases hf : f ∈ B <;> simp [indicator, hf]

/-- `E_{1_B,R} = cp_{B,R} e^{D^forced_B + D^free_{1_B}}`: a set of symbols is the multiplicity
`1_B` (the paragraph after Definition 5.4, ALG-045). -/
theorem multiplicityExpectation_indicator (B : Set Sym) :
    O.multiplicityExpectation (indicator B) = O.expectation (B.indicator 1) B := by
  rw [multiplicityExpectation, cast_indicator, support_indicator]

end Multiplicities

/-! ## Execution on series -/

section Series

variable {A : Type*} [CommRing A] [Module k A]

/-- A linear operator applied coefficientwise to series. -/
noncomputable def coefficientwise (T : Module.End k A) (F : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => T (coeff n F)

@[simp] theorem coeff_coefficientwise (T : Module.End k A) (F : PowerSeries A) (n : ℕ) :
    coeff n (coefficientwise T F) = T (coeff n F) := by
  simp [coefficientwise]

theorem constantCoeff_coefficientwise (T : Module.End k A) (F : PowerSeries A) :
    constantCoeff (coefficientwise T F) = T (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coefficientwise,
    coeff_zero_eq_constantCoeff_apply]

theorem coefficientwise_mul (T T' : Module.End k A) (F : PowerSeries A) :
    coefficientwise (T' * T) F = coefficientwise T' (coefficientwise T F) := by
  ext n
  simp

theorem coefficientwise_one (F : PowerSeries A) : coefficientwise (1 : Module.End k A) F = F := by
  ext n
  simp

/-- Two operators that commute commute coefficientwise on series. -/
theorem coefficientwise_comm_of_commute {T T' : Module.End k A} (h : Commute T T')
    (F : PowerSeries A) :
    coefficientwise T (coefficientwise T' F) = coefficientwise T' (coefficientwise T F) := by
  rw [← coefficientwise_mul, ← coefficientwise_mul, h.eq]

/-- An operator applied coefficientwise commutes with finite sums of series. -/
theorem coefficientwise_sum {ι : Type*} (T : Module.End k A) (s : Finset ι)
    (F : ι → PowerSeries A) :
    coefficientwise T (∑ i ∈ s, F i) = ∑ i ∈ s, coefficientwise T (F i) := by
  ext n
  simp [map_sum]

/-- Applying a sum of operators coefficientwise is the sum of their coefficientwise
applications. -/
theorem coefficientwise_add_left (S T : Module.End k A) (F : PowerSeries A) :
    coefficientwise (S + T) F = coefficientwise S F + coefficientwise T F := by
  ext n
  simp

/-- The zero operator applied coefficientwise gives the zero series. -/
theorem coefficientwise_zero_left (F : PowerSeries A) :
    coefficientwise (0 : Module.End k A) F = 0 := by
  ext n
  simp

variable (O : MultiplicityOperators k A Sym (Sym → k))

/-- The expectations fix `1` when the contraction operators kill it and the projections keep it,
as in a configuration algebra, where `1` is the configuration on no position. -/
theorem expectation_apply_one (hforced : ∀ B, O.forced B 1 = 0) (hfree : ∀ τ, O.free τ 1 = 0)
    (hproject : ∀ B, O.project B 1 = 1) (τ : Sym → k) (B : Set Sym) :
    O.expectation τ B 1 = 1 := by
  have h : O.operator τ B 1 = 0 := by
    rw [operator, LinearMap.add_apply, hforced, hfree, add_zero]
  rw [expectation, mul_apply_eq_comp,
    locExp_apply_of_apply_eq_zero (O.locallyNilpotent_operator τ B) h, hproject]

variable [Algebra ℚ A]

/-- The execution `S_m = log E_{m,R}[e^S]` of a series `S` with the multiplicity `m`
(Definition 5.4(4), ALG-045). -/
noncomputable def execution (m : Sym → ℕ) (S : PowerSeries A) : PowerSeries A :=
  seriesLog (coefficientwise (O.multiplicityExpectation m) (seriesExp S))

theorem constantCoeff_execution (m : Sym → ℕ) {S : PowerSeries A} (hS : constantCoeff S = 0)
    (hone : O.multiplicityExpectation m 1 = 1) : constantCoeff (O.execution m S) = 0 := by
  rw [execution, constantCoeff_seriesLog]
  rw [constantCoeff_coefficientwise, constantCoeff_seriesExp hS, hone]

/-- **Corollary 5.8(1)** (ALG-048): `S_0 = S` for a series `S` of positive degree. -/
theorem execution_zero {S : PowerSeries A} (hS : constantCoeff S = 0) : O.execution 0 S = S := by
  rw [execution, O.multiplicityExpectation_zero, coefficientwise_one, seriesLog_seriesExp hS]

variable [CharZero k]

/-- **Corollary 5.8(1)** (Paper II at main 2318641a, ALG-048), *Execution is an action of
multiplicities*: `(S_m)_{m'} = S_{m + m'}` for a series `S` of positive degree, when the
expectations fix `1`. -/
theorem execution_execution (hone : ∀ m, O.multiplicityExpectation m 1 = 1) (m m' : Sym → ℕ)
    {S : PowerSeries A} (hS : constantCoeff S = 0) :
    O.execution m' (O.execution m S) = O.execution (m + m') S := by
  have h : constantCoeff (coefficientwise (O.multiplicityExpectation m) (seriesExp S)) = 1 := by
    rw [constantCoeff_coefficientwise, constantCoeff_seriesExp hS, hone]
  rw [execution, execution, seriesExp_seriesLog h, ← coefficientwise_mul,
    O.multiplicityExpectation_add, execution]

/-- **Corollary 5.8(2)** (Paper II at main 2318641a, ALG-048): executing in stages on `A₁, …, Aₙ`,
after a first execution with the multiplicity `m`, is executing with
`m + 1_{A₁} + ⋯ + 1_{Aₙ}`. -/
theorem foldl_execution (hone : ∀ m, O.multiplicityExpectation m 1 = 1) (As : List (Set Sym))
    (m : Sym → ℕ) {S : PowerSeries A} (hS : constantCoeff S = 0) :
    As.foldl (fun T B => O.execution (indicator B) T) (O.execution m S) =
      O.execution (m + (As.map indicator).sum) S := by
  induction As generalizing m with
  | nil => simp
  | cons B As ih =>
    rw [List.foldl_cons, O.execution_execution hone m _ hS, ih, List.map_cons, List.sum_cons,
      add_assoc]

/-- **Corollary 5.8(2)** (Paper II at main 2318641a, ALG-048): executing in stages on `A₁, …, Aₙ` is
executing with the number of stages on each symbol, `m = 1_{A₁} + ⋯ + 1_{Aₙ}`. -/
theorem execution_stages (hone : ∀ m, O.multiplicityExpectation m 1 = 1) (As : List (Set Sym))
    {S : PowerSeries A} (hS : constantCoeff S = 0) :
    As.foldl (fun T B => O.execution (indicator B) T) S = O.execution (As.map indicator).sum S := by
  have h := O.foldl_execution hone As 0 hS
  rwa [O.execution_zero hS, zero_add] at h

/-- **Corollary 5.8(2), in particular** (ALG-048): staging commutes, in every regime:
`(S_A)_B = (S_B)_A`. -/
theorem execution_comm (hone : ∀ m, O.multiplicityExpectation m 1 = 1) (B B' : Set Sym)
    {S : PowerSeries A} (hS : constantCoeff S = 0) :
    O.execution (indicator B') (O.execution (indicator B) S) =
      O.execution (indicator B) (O.execution (indicator B') S) := by
  rw [O.execution_execution hone _ _ hS, O.execution_execution hone _ _ hS, add_comm]

/-- **Corollary 5.8(3)** (Paper II at main 2318641a, ALG-048):
`(S_A)_B = log cp_{A ∪ B,R} e^{D_{A ∪ B} + D^free_{A ∩ B}} e^S`, where
`D_{A ∪ B} = D^forced_{A ∪ B} + D^free_{1_{A ∪ B}}`. -/
theorem execution_execution_indicator (hone : ∀ m, O.multiplicityExpectation m 1 = 1)
    (B B' : Set Sym) {S : PowerSeries A} (hS : constantCoeff S = 0) :
    O.execution (indicator B') (O.execution (indicator B) S) =
      seriesLog (coefficientwise (O.project (B ∪ B') *
        locExp (O.operator ((B ∪ B').indicator 1) (B ∪ B') + O.free ((B ∩ B').indicator 1)))
        (seriesExp S)) := by
  have hτ : (fun f => (((indicator B + indicator B') f : ℕ) : k)) =
      (B ∪ B').indicator 1 + (B ∩ B').indicator 1 := by
    rw [Set.indicator_union_add_inter]
    ext f
    by_cases hB : f ∈ B <;> by_cases hB' : f ∈ B' <;>
      simp [indicator, hB, hB', one_add_one_eq_two]
  rw [O.execution_execution hone _ _ hS, execution, multiplicityExpectation, support_add_nat,
    support_indicator, support_indicator, expectation, operator, operator, hτ, map_add, add_assoc]

end Series

/-! ## Calculus of coefficientwise operators -/

section SeriesCalculus

variable {A : Type*} [CommRing A] [Algebra k A]

/-- An operator applied coefficientwise is linear over the series of scalars. -/
theorem coefficientwise_map_mul (T : Module.End k A) (a : PowerSeries k) (F : PowerSeries A) :
    coefficientwise T (map (algebraMap k A) a * F) =
      map (algebraMap k A) a * coefficientwise T F := by
  ext n
  simp only [coeff_coefficientwise, coeff_mul, coeff_map, ← Algebra.smul_def, map_sum, map_smul]

/-- The multiplication by `p`, applied coefficientwise, is the multiplication by the constant
series `p`. -/
theorem coefficientwise_mulLeft (p : A) (F : PowerSeries A) :
    coefficientwise (LinearMap.mulLeft k p) F = C p * F := by
  ext n
  rw [coeff_coefficientwise, coeff_C_mul, LinearMap.mulLeft_apply]

end SeriesCalculus

end MultiplicityOperators

/-! ## The chain rule

These lemmas are in the namespace `Contraction`, where the status of Proposition 4.20 (ALG-152)
cites `coefficientwise_seriesExp`. -/

section ChainRule

open MultiplicityOperators

variable {k A : Type*} [Field k] [CommRing A] [Module k A]

/-- An operator applied coefficientwise is additive in the series. -/
theorem coefficientwise_add (T : Module.End k A) (F G : PowerSeries A) :
    coefficientwise T (F + G) = coefficientwise T F + coefficientwise T G := by
  ext n
  simp

/-- An operator applied coefficientwise sends the constant series `a` to the constant series
`T a`. -/
theorem coefficientwise_C (T : Module.End k A) (a : A) :
    coefficientwise T (C a) = C (T a) := by
  ext n
  rw [coeff_coefficientwise, coeff_C, coeff_C]
  split_ifs <;> simp

/-- A derivation applied coefficientwise is a derivation of the series. -/
theorem coefficientwise_mul_of_leibniz {δ : Module.End k A}
    (hδ : ∀ x y, δ (x * y) = δ x * y + x * δ y) (F G : PowerSeries A) :
    coefficientwise δ (F * G) = coefficientwise δ F * G + F * coefficientwise δ G := by
  ext n
  simp only [coeff_coefficientwise, coeff_mul, map_add, map_sum, hδ, Finset.sum_add_distrib]

/-- A linear map applied coefficientwise commutes with the derivative in `z`. -/
theorem coefficientwise_derivative (δ : Module.End k A) (F : PowerSeries A) :
    coefficientwise δ (d⁄dX F) = d⁄dX (coefficientwise δ F) := by
  ext n
  rw [coeff_coefficientwise, coeff_derivative, coeff_derivative, coeff_coefficientwise, mul_comm,
    ← Nat.cast_succ, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]

/-- **The chain rule**: a derivation `δ` of a commutative `ℚ`-algebra, applied coefficientwise,
sends `e^S` to `δ(S) e^S`, for a series `S` without constant term. -/
theorem coefficientwise_seriesExp [Algebra ℚ A] {δ : Module.End k A}
    (hδ : ∀ x y, δ (x * y) = δ x * y + x * δ y) {S : PowerSeries A} (hS : constantCoeff S = 0) :
    coefficientwise δ (seriesExp S) = coefficientwise δ S * seriesExp S := by
  have : HasUniqueDiv A := .of_module_rat A
  have hδ1 : δ 1 = 0 := by
    have h := hδ 1 1
    rw [one_mul, mul_one, one_mul] at h
    simpa using h
  set W := coefficientwise δ (seriesExp S) - coefficientwise δ S * seriesExp S with hW
  have h1 : d⁄dX (coefficientwise δ (seriesExp S)) =
      coefficientwise δ (seriesExp S) * d⁄dX S + seriesExp S * coefficientwise δ (d⁄dX S) := by
    rw [← coefficientwise_derivative, derivative_seriesExp hS, coefficientwise_mul_of_leibniz hδ]
  have h2 : d⁄dX (coefficientwise δ S * seriesExp S) =
      coefficientwise δ S * (seriesExp S * d⁄dX S) + seriesExp S * coefficientwise δ (d⁄dX S) := by
    rw [Derivation.leibniz, derivative_seriesExp hS, ← coefficientwise_derivative, smul_eq_mul,
      smul_eq_mul]
  have hW' : d⁄dX W = W * d⁄dX S := by
    rw [hW, map_sub, h1, h2]
    ring
  have hW0 : constantCoeff W = 0 := by
    rw [hW, map_sub, map_mul, constantCoeff_coefficientwise, constantCoeff_coefficientwise,
      constantCoeff_seriesExp hS, hS, hδ1, map_zero, zero_mul, sub_zero]
  have hneg : constantCoeff (-S) = 0 := by rw [map_neg, hS, neg_zero]
  have hY : W * seriesExp (-S) = 0 := by
    refine derivative.ext ?_ ?_
    · rw [Derivation.leibniz, derivative_seriesExp hneg, hW', map_neg, map_zero, smul_eq_mul,
        smul_eq_mul]
      ring
    · rw [map_mul, hW0, zero_mul, map_zero]
  have hexp : seriesExp (-S) * seriesExp S = 1 := by
    rw [← seriesExp_add hneg hS, neg_add_cancel, seriesExp_zero]
  have hW00 : W = 0 := by
    calc W = W * (seriesExp (-S) * seriesExp S) := by rw [hexp, mul_one]
      _ = W * seriesExp (-S) * seriesExp S := by rw [mul_assoc]
      _ = 0 := by rw [hY, zero_mul]
  exact sub_eq_zero.1 hW00

end ChainRule

/-! ## Derivations applied coefficientwise -/

section Derivations

open MultiplicityOperators

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A derivation, as a linear map, satisfies the Leibniz rule of `coefficientwise_seriesExp`. -/
theorem leibniz_of_derivation (D : Derivation k A A) (x y : A) :
    (D : Module.End k A) (x * y) = (D : Module.End k A) x * y + x * (D : Module.End k A) y := by
  simp only [Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  ring

/-- The case of `coefficientwise_mul_of_leibniz` for a derivation `D`. -/
theorem coefficientwise_derivation_mul (D : Derivation k A A) (F G : PowerSeries A) :
    coefficientwise (D : Module.End k A) (F * G) =
      coefficientwise (D : Module.End k A) F * G + F * coefficientwise (D : Module.End k A) G :=
  coefficientwise_mul_of_leibniz (leibniz_of_derivation D) F G

/-- The chain rule for a derivation: it takes `e^Q` to `D(Q) e^Q`, for a series `Q` without
constant term. -/
theorem coefficientwise_derivation_seriesExp [Algebra ℚ A] (D : Derivation k A A)
    {Q : PowerSeries A} (hQ : constantCoeff Q = 0) :
    coefficientwise (D : Module.End k A) (seriesExp Q) =
      coefficientwise (D : Module.End k A) Q * seriesExp Q :=
  coefficientwise_seriesExp (leibniz_of_derivation D) hQ

end Derivations

end Contraction
