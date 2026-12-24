import TranscendentalSyntaxMathlib.ContractionSystems.ExactConditions
import TranscendentalSyntaxMathlib.ContractionSystems.OrderTwoOperators
import TranscendentalSyntaxMathlib.ContractionSystems.RequiredPositionSeries

/-!
# Operators on the series of the configuration algebra

Paper II (Algebra) at main 0e8f3800, Section 5, in a linear contraction system (Definition 3.1,
ALG-013): the operators `E_{(τ,B),R}` and `E_{m,R}` of Definition 5.4 (ALG-045) act on the
configuration algebra `Λ(𝕂)` (the paragraph after Lemma 3.2, ALG-014) and, coefficient by
coefficient, on its series `Λ(𝕂)[[z]]`, where the statements of Section 5 are made. This file makes
the passage from `Λ(𝕂)` to the series once, for every statement of the section.

* `seriesIn V`: the series whose coefficients lie in a submodule `V`, such as `Λ_L[[z]]`.
* `coefficientwise_eq_iff`: **two operators agree on `V[[z]]`, applied coefficientwise, exactly
  when they agree on `V`**; the converse reads the identity on the constant series.
  `coefficientwise_mul_eq_iff`: the same for an identity `T(x y) = T(x) y` with `x ∈ V` and
  `y ∈ W`, the form of the module law; `coefficientwise_mem_seriesIn`: an operator that maps `V`
  into `W` maps `V[[z]]` into `W[[z]]`.
* `typedAlgebra L` and `imageAlgebra R B`: `Λ_L`, the combinations of the classes of
  configurations with their types in `L`, and `Img_{B,R}`, those of the classes with no position
  required on `B` (Definition 3.3, ALG-015). `conj_eq_iff`: an identity of operators on the
  formal combinations of classes, on the combinations of the classes in a set, is the same identity
  on `Λ(𝕂)`, on the elements supported there.
* `algebraExpectationAt R τ B` and `algebraMultiplicityExpectation R m`: `E_{(τ,B),R}` and
  `E_{m,R}` on `Λ(𝕂)`; `E_{(1_B,B),R}` is `E_{B,R}` (`algebraExpectationAt_indicator`). Under (C1)
  they map `Λ_L` into itself (`algebraExpectationAt_mem_typedAlgebra`), as in the paragraph after
  Definition 5.4.
* **Theorem 5.7 on the series** (ALG-047), *Staging adds multiplicities*, when the type of
  positions is infinite, so that `Λ(𝕂)` is an algebra: under (C1), (C2) and (C4),
  `E_{(τ',B'),R} E_{(τ,B),R} = E_{(τ + τ', B ∪ B'),R}` and `E_{(0,∅),R} = id` on `Λ(𝕂)[[z]]`
  (`coefficientwise_algebraExpectationAt_comp`, `coefficientwise_algebraExpectationAt_zero_empty`),
  and `E_{m',R} E_{m,R} = E_{m + m',R}` and `E_{0,R} = id` for multiplicities
  (`coefficientwise_algebraMultiplicityExpectation_comp`,
  `coefficientwise_algebraMultiplicityExpectation_zero`).

The package declarations used are `LinearContractionSystem` with `TypesKept`, `Natural` and
`Staged` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `weighted`,
`forced`, `free`, `forced_add_free`, `project`, `project_single_of_kept`,
`project_single_of_not_kept`, `Kept` and `expectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `Orbits`, `toOrbits`,
`descend`, `classExpectation`, `classExpectation_mul_classExpectation` and
`classExpectation_zero_empty` (`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`);
`TypesIn`, `typesIn_smul_iff`, `toOrbits_mem_supported`, `locExp_weighted_mem_supported` and
`classMultiplicityExpectation` (`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`);
`Classes`, `rep` and `ClassAlgebra` (`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`);
`algebraExpectation` (`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`);
`MultiplicityOperators.coefficientwise`, `coeff_coefficientwise`, `coefficientwise_mul`,
`coefficientwise_one` and `support_add_nat`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`). No core declaration
is used.
-/

namespace Contraction

open PowerSeries MultiplicityOperators

/-! ## Identities lifted to the series -/

section Coefficientwise

variable {k A : Type*} [Field k] [CommRing A] [Module k A]

/-- The series whose coefficients lie in a submodule `V`: `V[[z]]`. -/
def seriesIn (V : Submodule k A) : Submodule k (PowerSeries A) where
  carrier := {F | ∀ n, coeff n F ∈ V}
  add_mem' {F G} hF hG n := by
    rw [map_add]
    exact V.add_mem (hF n) (hG n)
  zero_mem' n := by
    rw [map_zero]
    exact V.zero_mem
  smul_mem' c F hF n := V.smul_mem c (hF n)

theorem mem_seriesIn {V : Submodule k A} {F : PowerSeries A} :
    F ∈ seriesIn V ↔ ∀ n, coeff n F ∈ V :=
  Iff.rfl

/-- A constant series lies in `V[[z]]` when its constant lies in `V`. -/
theorem C_mem_seriesIn {V : Submodule k A} {x : A} (hx : x ∈ V) : C x ∈ seriesIn V := fun n => by
  rw [coeff_C]
  split_ifs
  · exact hx
  · exact V.zero_mem

/-- **Identities of operators pass to the series, coefficient by coefficient**: two operators,
applied coefficientwise, agree on the series whose coefficients lie in `V` exactly when they agree
on `V`. The converse reads the identity on the constant series. -/
theorem coefficientwise_eq_iff {T T' : Module.End k A} {V : Submodule k A} :
    (∀ F ∈ seriesIn V, coefficientwise T F = coefficientwise T' F) ↔ ∀ x ∈ V, T x = T' x := by
  refine ⟨fun h x hx => ?_, fun h F hF => ?_⟩
  · have h0 := congrArg (coeff 0) (h (C x) (C_mem_seriesIn hx))
    rwa [coefficientwise_C, coefficientwise_C, coeff_zero_C, coeff_zero_C] at h0
  · ext n
    rw [coeff_coefficientwise, coeff_coefficientwise, h _ (hF n)]

/-- An operator that maps `V` into `W` maps `V[[z]]` into `W[[z]]`, applied coefficientwise. -/
theorem coefficientwise_mem_seriesIn {T : Module.End k A} {V W : Submodule k A}
    (h : ∀ x ∈ V, T x ∈ W) {F : PowerSeries A} (hF : F ∈ seriesIn V) :
    coefficientwise T F ∈ seriesIn W := fun n => by
  rw [coeff_coefficientwise]
  exact h _ (hF n)

/-- **The module law passes to the series, coefficient by coefficient**: `T(F G) = T(F) G` for all
`F ∈ V[[z]]` and `G ∈ W[[z]]`, with `T` applied coefficientwise, exactly when `T(x y) = T(x) y` for
all `x ∈ V` and `y ∈ W`. -/
theorem coefficientwise_mul_eq_iff {T : Module.End k A} {V W : Submodule k A} :
    (∀ F ∈ seriesIn V, ∀ G ∈ seriesIn W,
      coefficientwise T (F * G) = coefficientwise T F * G) ↔
      ∀ x ∈ V, ∀ y ∈ W, T (x * y) = T x * y := by
  refine ⟨fun h x hx y hy => ?_, fun h F hF G hG => ?_⟩
  · have h0 := congrArg (coeff 0) (h (C x) (C_mem_seriesIn hx) (C y) (C_mem_seriesIn hy))
    rwa [← map_mul, coefficientwise_C, coefficientwise_C, ← map_mul, coeff_zero_C,
      coeff_zero_C] at h0
  · ext n
    rw [coeff_coefficientwise, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h _ (hF _) _ (hG _), coeff_coefficientwise]

end Coefficientwise

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## `Λ_L` and `Img_{B,R}` in the configuration algebra -/

/-- The elements of `Λ(𝕂)` supported in a set of classes. -/
noncomputable def supportedAlgebra (s : Set K.Classes) : Submodule k K.ClassAlgebra :=
  MonoidAlgebra.supported k k s

theorem mem_supportedAlgebra {s : Set K.Classes} {x : K.ClassAlgebra} :
    x ∈ K.supportedAlgebra s ↔ x.coeff ∈ Finsupp.supported k k s :=
  Iff.rfl

theorem single_mem_supportedAlgebra {s : Set K.Classes} {c : K.Classes} (hc : c ∈ s) (a : k) :
    MonoidAlgebra.single c a ∈ K.supportedAlgebra s :=
  Finsupp.single_mem_supported k a hc

/-- A property invariant under transport holds of the configuration chosen in the class of `C`
exactly when it holds of `C`. -/
theorem rep_classOf_iff {P : Conf → Prop} (hP : ∀ (π : Equiv.Perm Pos) C, P (π • C) ↔ P C)
    (C : Conf) : P (K.rep (K.classOf C)) ↔ P C :=
  out_mk_iff hP C

/-- `Λ_L`: the combinations of the classes of configurations with their types in `L`. -/
noncomputable def typedAlgebra (L : Set Ty) : Submodule k K.ClassAlgebra :=
  K.supportedAlgebra {c | K.TypesIn L (K.rep c)}

/-- `Img_{B,R}`: the combinations of the classes of configurations with no position required on
`B` relative to `R`, the image of `cp_{B,R}` (Definition 3.3, ALG-015). -/
noncomputable def imageAlgebra (R : Set Ty) (B : Set Sym) : Submodule k K.ClassAlgebra :=
  K.supportedAlgebra {c | K.Kept R B (K.rep c)}

/-- An operator on the formal combinations of classes, read on `Λ(𝕂)` through its coefficients. -/
noncomputable def toAlgebraEnd (T : Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k)) :
    Module.End k K.ClassAlgebra :=
  (MonoidAlgebra.coeffLinearEquiv k).symm.conj T

theorem toAlgebraEnd_apply (T : Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k))
    (x : K.ClassAlgebra) : K.toAlgebraEnd T x = MonoidAlgebra.ofCoeff (T x.coeff) :=
  rfl

theorem coeff_toAlgebraEnd (T : Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k))
    (x : K.ClassAlgebra) : (K.toAlgebraEnd T x).coeff = T x.coeff :=
  rfl

theorem toAlgebraEnd_mul (T T' : Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k)) :
    K.toAlgebraEnd (T' * T) = K.toAlgebraEnd T' * K.toAlgebraEnd T :=
  LinearMap.ext fun _ => rfl

theorem toAlgebraEnd_one : K.toAlgebraEnd (1 : Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k)) = 1 :=
  LinearMap.ext fun _ => rfl

/-- An identity of operators on the formal combinations of classes, on those supported in a set of
classes, is the same identity on `Λ(𝕂)`, on the elements supported there. -/
theorem toAlgebraEnd_eq_iff {T T' : Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k)}
    {s : Set K.Classes} :
    (∀ x ∈ K.supportedAlgebra s, K.toAlgebraEnd T x = K.toAlgebraEnd T' x) ↔
      ∀ g ∈ Finsupp.supported k k s, T g = T' g := by
  constructor
  · intro h g hg
    have h' := congrArg MonoidAlgebra.coeff (h (MonoidAlgebra.ofCoeff g) hg)
    rwa [coeff_toAlgebraEnd, coeff_toAlgebraEnd] at h'
  · intro h x hx
    rw [toAlgebraEnd_apply, toAlgebraEnd_apply]
    exact congrArg MonoidAlgebra.ofCoeff (h _ hx)

/-- An operator on the formal combinations of classes that maps those supported in `s` to those
supported in `t` maps the elements of `Λ(𝕂)` supported in `s` to those supported in `t`. -/
theorem toAlgebraEnd_mem_supportedAlgebra {T : Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k)}
    {s t : Set K.Classes}
    (h : ∀ g ∈ Finsupp.supported k k s, T g ∈ Finsupp.supported k k t) {x : K.ClassAlgebra}
    (hx : x ∈ K.supportedAlgebra s) : K.toAlgebraEnd T x ∈ K.supportedAlgebra t :=
  h _ hx

/-- An operator on the formal combinations of classes with values supported in `t` has its values on
`Λ(𝕂)` supported in `t`. -/
theorem toAlgebraEnd_mem_supportedAlgebra_of_forall
    {T : Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k)} {t : Set K.Classes}
    (h : ∀ g, T g ∈ Finsupp.supported k k t) (x : K.ClassAlgebra) :
    K.toAlgebraEnd T x ∈ K.supportedAlgebra t :=
  h _

/-! ## The expectations on the configuration algebra -/

/-- `E_{(τ,B),R}` on the configuration algebra `Λ(𝕂)` (Definition 5.4(4), ALG-045). -/
noncomputable def algebraExpectationAt (R : Set Ty) (τ : Sym → k) (B : Set Sym) :
    Module.End k K.ClassAlgebra :=
  K.toAlgebraEnd (K.classExpectation R τ B)

/-- `E_{(1_B,B),R}` is `E_{B,R}` (the paragraph after Definition 5.4, ALG-045). -/
theorem algebraExpectationAt_indicator (R : Set Ty) (B : Set Sym) :
    K.algebraExpectationAt R (B.indicator 1) B = K.algebraExpectation R B :=
  rfl

/-- `E_{m,R} = E_{(m,|m|),R}` on `Λ(𝕂)` for a multiplicity `m` (Definition 5.4(4), ALG-045). -/
noncomputable def algebraMultiplicityExpectation (R : Set Ty) (m : Sym → ℕ) :
    Module.End k K.ClassAlgebra :=
  K.toAlgebraEnd (K.classMultiplicityExpectation R m)

theorem algebraMultiplicityExpectation_eq (R : Set Ty) (m : Sym → ℕ) :
    K.algebraMultiplicityExpectation R m =
      K.algebraExpectationAt R (fun f => (m f : k)) (Function.support m) :=
  rfl

/-- `E_{1_B,R}` is `E_{B,R}` on `Λ(𝕂)`. -/
theorem algebraMultiplicityExpectation_indicator (R : Set Ty) (B : Set Sym) :
    K.algebraMultiplicityExpectation R (MultiplicityOperators.indicator B) =
      K.algebraExpectation R B := by
  rw [algebraMultiplicityExpectation, classMultiplicityExpectation_indicator]
  rfl

/-- `cp_{B,R}` keeps the combinations of configurations with any property. -/
theorem project_mem_supported_of {S : Conf → Prop} (R : Set Ty) (B : Set Sym) {w : Conf →₀ k}
    (hw : w ∈ Finsupp.supported k k {D | S D}) :
    K.project R B w ∈ Finsupp.supported k k {D | S D} := by
  rw [linearMap_apply_eq_sum, Finsupp.sum]
  refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_
  by_cases h : K.Kept R B D
  · rw [K.project_single_of_kept h]
    exact Finsupp.single_mem_supported k 1 (hw hD)
  · rw [K.project_single_of_not_kept h]
    exact Submodule.zero_mem _

/-- Under (C1), `E_{(τ,B),R}` maps the combinations of configurations with types in `L` into
themselves. -/
theorem expectation_mem_supported_typesIn (h1 : K.TypesKept) (R : Set Ty) (τ : Sym → k)
    (B : Set Sym) {L : Set Ty} {w : Conf →₀ k}
    (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    K.expectation R τ B w ∈ Finsupp.supported k k {D | K.TypesIn L D} := by
  rw [expectation, mul_apply_eq_comp, forced, free, ← weighted_add]
  exact K.project_mem_supported_of R B (K.locExp_weighted_mem_supported h1 _ hw)

/-- Under (C1), `E_{(τ,B),R}` maps `Λ_L` into itself on the classes. -/
theorem classExpectation_mem_supported_typesIn (h1 : K.TypesKept) (R : Set Ty) (τ : Sym → k)
    (B : Set Sym) {L : Set Ty} {g : Orbits (Equiv.Perm Pos) Conf →₀ k}
    (hg : g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) :
    K.classExpectation R τ B g ∈
      Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out} := by
  rw [classExpectation, descend, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ ?_
  exact toOrbits_mem_supported (fun π C => K.typesIn_smul_iff π C)
    (K.expectation_mem_supported_typesIn h1 R τ B (Finsupp.single_mem_supported k 1 (hg hc)))

/-- Under (C1), `E_{(τ,B),R}` maps `Λ_L` into itself (the paragraph after Definition 5.4,
ALG-045). -/
theorem algebraExpectationAt_mem_typedAlgebra (h1 : K.TypesKept) (R : Set Ty) (τ : Sym → k)
    (B : Set Sym) {L : Set Ty} {x : K.ClassAlgebra} (hx : x ∈ K.typedAlgebra L) :
    K.algebraExpectationAt R τ B x ∈ K.typedAlgebra L :=
  K.toAlgebraEnd_mem_supportedAlgebra
    (fun _ hg => K.classExpectation_mem_supported_typesIn h1 R τ B hg) hx

/-- Under (C1), `E_{m,R}` maps `Λ_L` into itself. -/
theorem algebraMultiplicityExpectation_mem_typedAlgebra (h1 : K.TypesKept) (R : Set Ty)
    (m : Sym → ℕ) {L : Set Ty} {x : K.ClassAlgebra} (hx : x ∈ K.typedAlgebra L) :
    K.algebraMultiplicityExpectation R m x ∈ K.typedAlgebra L :=
  K.algebraExpectationAt_mem_typedAlgebra h1 R _ _ hx

/-! ## Theorem 5.7 on the configuration algebra and its series -/

/-- **Theorem 5.7** (ALG-047) on `Λ(𝕂)`: under (C1), (C2) and (C4),
`E_{(τ',B'),R} E_{(τ,B),R} = E_{(τ + τ', B ∪ B'),R}`. -/
theorem algebraExpectationAt_mul_algebraExpectationAt [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (R : Set Ty) (τ τ' : Sym → k) (B B' : Set Sym) :
    K.algebraExpectationAt R τ' B' * K.algebraExpectationAt R τ B =
      K.algebraExpectationAt R (τ + τ') (B ∪ B') := by
  rw [algebraExpectationAt, algebraExpectationAt, algebraExpectationAt, ← toAlgebraEnd_mul,
    K.classExpectation_mul_classExpectation h1 h2 h4]

/-- **Theorem 5.7** (ALG-047) on `Λ(𝕂)`: `E_{(0,∅),R}` is the identity. -/
theorem algebraExpectationAt_zero_empty (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (R : Set Ty) : K.algebraExpectationAt R 0 ∅ = 1 := by
  rw [algebraExpectationAt, K.classExpectation_zero_empty h1 h2 h4, toAlgebraEnd_one]

/-- **Theorem 5.7, in particular** (ALG-047), on `Λ(𝕂)`: `E_{m',R} E_{m,R} = E_{m + m',R}` for
multiplicities `m` and `m'`. -/
theorem algebraMultiplicityExpectation_mul [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (R : Set Ty) (m m' : Sym → ℕ) :
    K.algebraMultiplicityExpectation R m' * K.algebraMultiplicityExpectation R m =
      K.algebraMultiplicityExpectation R (m + m') := by
  rw [algebraMultiplicityExpectation_eq, algebraMultiplicityExpectation_eq,
    algebraMultiplicityExpectation_eq, K.algebraExpectationAt_mul_algebraExpectationAt h1 h2 h4,
    support_add_nat]
  congr 1
  funext f
  simp

/-- **Theorem 5.7, in particular** (ALG-047), on `Λ(𝕂)`: `E_{0,R}` is the identity. -/
theorem algebraMultiplicityExpectation_zero (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (R : Set Ty) : K.algebraMultiplicityExpectation R 0 = 1 := by
  have h : (fun f => (((0 : Sym → ℕ) f : ℕ) : k)) = 0 := by
    funext f
    simp
  rw [algebraMultiplicityExpectation_eq, h, Function.support_zero,
    K.algebraExpectationAt_zero_empty h1 h2 h4]

variable [Infinite Pos]

/-- **Theorem 5.7** (Paper II at main 0e8f3800, ALG-047), *Staging adds multiplicities*, on the
series `Λ(𝕂)[[z]]` of a linear contraction system that satisfies (C1), (C2) and (C4), with
infinitely many positions: `E_{(τ',B'),R} E_{(τ,B),R} = E_{(τ + τ', B ∪ B'),R}`, the operators
applied coefficientwise. -/
theorem coefficientwise_algebraExpectationAt_comp [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (R : Set Ty) (τ τ' : Sym → k) (B B' : Set Sym)
    (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraExpectationAt R τ' B')
        (coefficientwise (K.algebraExpectationAt R τ B) F) =
      coefficientwise (K.algebraExpectationAt R (τ + τ') (B ∪ B')) F := by
  rw [← coefficientwise_mul, K.algebraExpectationAt_mul_algebraExpectationAt h1 h2 h4]

/-- **Theorem 5.7** (Paper II at main 0e8f3800, ALG-047) on the series `Λ(𝕂)[[z]]`:
`E_{(0,∅),R}` is the identity. -/
theorem coefficientwise_algebraExpectationAt_zero_empty (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (R : Set Ty) (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraExpectationAt R 0 ∅) F = F := by
  rw [K.algebraExpectationAt_zero_empty h1 h2 h4, coefficientwise_one]

/-- **Theorem 5.7, in particular** (Paper II at main 0e8f3800, ALG-047), on the series
`Λ(𝕂)[[z]]`: `E_{m',R} E_{m,R} = E_{m + m',R}` for all multiplicities `m` and `m'`. -/
theorem coefficientwise_algebraMultiplicityExpectation_comp [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (R : Set Ty) (m m' : Sym → ℕ)
    (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraMultiplicityExpectation R m')
        (coefficientwise (K.algebraMultiplicityExpectation R m) F) =
      coefficientwise (K.algebraMultiplicityExpectation R (m + m')) F := by
  rw [← coefficientwise_mul, K.algebraMultiplicityExpectation_mul h1 h2 h4]

/-- **Theorem 5.7, in particular** (Paper II at main 0e8f3800, ALG-047), on the series
`Λ(𝕂)[[z]]`: `E_{0,R}` is the identity. -/
theorem coefficientwise_algebraMultiplicityExpectation_zero (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (R : Set Ty) (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraMultiplicityExpectation R 0) F = F := by
  rw [K.algebraMultiplicityExpectation_zero h1 h2 h4, coefficientwise_one]

end LinearContractionSystem

end Contraction
