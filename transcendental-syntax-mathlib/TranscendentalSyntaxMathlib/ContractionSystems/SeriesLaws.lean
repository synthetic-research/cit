import TranscendentalSyntaxMathlib.ContractionSystems.ContractionFlow
import TranscendentalSyntaxMathlib.ContractionSystems.ModuleLawSeries
import TranscendentalSyntaxMathlib.ContractionSystems.StagingLaws

/-!
# Staging and the module law for executions

Paper II (Algebra) at main 0e8f3800, Corollary 5.16, *Staging and the module law* (ALG-055), and
parts (1) and (2) of Corollary 5.17, *Independent parts* (ALG-056), read in a linear contraction
system (Definition 3.1, ALG-013), on the series of its configuration algebra `Λ(𝕂)` with
infinitely many positions, over a field of characteristic `0`. For a requirement set `R` write
`S_B := log E_{B,R}[e^S]` (`algebraExecution`).

* Corollary 5.16(1): if `T` has no position on `B`, `(S + T)_B = S_B + T`
  (`algebraExecution_add_of_noPositionOn`); if moreover `L` is in the covering regime for `B ∩ B'`
  and `R`, `(S_B + T)_{B'} = (S + T)_{B ∪ B'}` for `S, T ∈ zΛ_L[[z]]`
  (`algebraExecution_algebraExecution_add_of_noPositionOn`), which holds when `B ∩ B' = ∅`
  (`covering_empty`).
* Corollary 5.16(2): the same two identities in the full regime for every
  `T ∈ z(Img_{B,R} ∩ Λ_L)[[z]]` (`algebraExecution_add_of_full`,
  `algebraExecution_algebraExecution_add_of_full`).
* Corollary 5.16(3): under (R), `(S_B)_{B'} = S_{B ∪ B'}` for every `S ∈ zΛ_L[[z]]` exactly in the
  covering regime for `B ∩ B'` (`algebraExecution_algebraExecution_iff`); and, if products are
  realised, `(S + T)_B = S_B + T` for all `S ∈ zΛ_L[[z]]` and `T ∈ z(Img_{B,R} ∩ Λ_L)[[z]]` exactly
  in the full regime for `B` (`algebraExecution_add_iff`). Necessity reads the coefficients of the
  exponentials in degree `1` and in degree `2`, as the proof in the paper does.
* Corollary 5.17(1) and (2), for a linear contraction system in place of stellar resolution, with
  "no position on" in place of "no occurrence on": `S_∅ = S` (`algebraExecution_empty`), and
  `(S + T)_{A ∪ B} = S_A + T_B` when `S` has no position on `B` and `T` none on `A`
  (`algebraExecution_union_add`).

The exponentials stay in `Λ_L`, in `Img_{B,R} ∩ Λ_L` and among the series with no position on
`B`, since each of these is closed under products and contains `1` (`seriesExp_mem_seriesIn`,
`seriesLog_mem_seriesIn`), and `E_{B,R}` fixes `1` (`algebraExpectation_one`).

The package declarations used are `LinearContractionSystem` with `TypesKept`, `Natural`,
`Local`, `Staged`, `Realised`, `positions_one`, `positions_mul`, `typ_mul_left` and `typ_mul_right`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `Kept` and `typesOn`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `Covering`, `Full`,
`Full.covering`, `Full.mono`, `TypesIn` and `typesIn_smul_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `kept_smul_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `NoPositionOn`,
`ProductsRealised` and `kept_mul_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLaw.lean`); `classOf`, `classOf_one`,
`classOf_mul_classOf`, `classOf_rep` and `exists_classOf_eq`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `algebraExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`);
`algebraExpectation_eq`, `classContraction_apply_one` and `locallyNilpotent_classContraction`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`); `locExp_apply_of_apply_eq_zero`
(`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`); `seriesExp`, `seriesLog`,
`coeff_seriesExp`, `coeff_seriesLog`, `constantCoeff_seriesExp`, `constantCoeff_seriesLog`,
`seriesLog_seriesExp`, `seriesExp_seriesLog` and `seriesExp_add`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`); `coefficientwise`,
`coeff_coefficientwise`, `constantCoeff_coefficientwise` and `coefficientwise_one`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `seriesIn`,
`C_mem_seriesIn`, `supportedAlgebra`, `mem_supportedAlgebra`, `single_mem_supportedAlgebra`,
`typedAlgebra`, `imageAlgebra`, `rep_classOf_iff`,
`algebraExpectationAt_zero_empty`, `algebraExpectationAt_indicator` and
`algebraExpectationAt_mem_typedAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`); `algebraExpectation_tower_iff`
and `coefficientwise_algebraExpectation_tower`
(`TranscendentalSyntaxMathlib/ContractionSystems/StagingLaws.lean`); and `noPositionAlgebra`,
`noPositionOn_smul_iff`, `imageAlgebra_inf_typedAlgebra`, `algebraExpectation_module_law_iff`,
`coefficientwise_algebraExpectation_mul_of_noPositionOn` and
`coefficientwise_algebraExpectation_mul_of_full`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLawSeries.lean`). No core declaration is
used.
-/

namespace Contraction

open PowerSeries MultiplicityOperators

/-! ## Series in a subspace closed under products -/

section Closure

variable {k A : Type*} [Field k] [CommRing A] [Module k A]

/-- The series with coefficients in a subspace closed under products are closed under products. -/
theorem mul_mem_seriesIn {V : Submodule k A} (hV : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V)
    {F G : PowerSeries A} (hF : F ∈ seriesIn V) (hG : G ∈ seriesIn V) : F * G ∈ seriesIn V :=
  fun n => by
    rw [coeff_mul]
    exact Submodule.sum_mem _ fun p _ => hV _ (hF p.1) _ (hG p.2)

theorem one_mem_seriesIn {V : Submodule k A} (h1 : (1 : A) ∈ V) :
    (1 : PowerSeries A) ∈ seriesIn V := by
  rw [← map_one (C (R := A))]
  exact C_mem_seriesIn h1

theorem pow_mem_seriesIn {V : Submodule k A} (h1 : (1 : A) ∈ V)
    (hV : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V) {F : PowerSeries A} (hF : F ∈ seriesIn V) :
    ∀ j : ℕ, F ^ j ∈ seriesIn V
  | 0 => by rw [pow_zero]; exact one_mem_seriesIn h1
  | j + 1 => by rw [pow_succ]; exact mul_mem_seriesIn hV (pow_mem_seriesIn h1 hV hF j) hF

theorem monomial_mem_seriesIn {V : Submodule k A} {x : A} (hx : x ∈ V) (n : ℕ) :
    monomial n x ∈ seriesIn V := fun m => by
  rw [coeff_monomial]
  split_ifs
  · exact hx
  · exact V.zero_mem

omit [Module k A] in
theorem constantCoeff_monomial_one (x : A) : constantCoeff (monomial 1 x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right (by omega)]

end Closure

section Exp

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Two series without constant term with the same exponential are equal. -/
theorem eq_of_seriesExp_eq {S S' : PowerSeries A} (hS : constantCoeff S = 0)
    (hS' : constantCoeff S' = 0) (h : seriesExp S = seriesExp S') : S = S' := by
  rw [← seriesLog_seriesExp hS, h, seriesLog_seriesExp hS']

/-- In degree `1`, `e^{z x}` is `x`. -/
theorem coeff_one_seriesExp_monomial (x : A) : coeff 1 (seriesExp (monomial 1 x)) = x := by
  rw [coeff_seriesExp (constantCoeff_monomial_one x)]
  simp [Finset.sum_range_succ]

/-- In degree `2`, `e^{z x}` is `x² / 2`. -/
theorem coeff_two_seriesExp_monomial (x : A) :
    coeff 2 (seriesExp (monomial 1 x)) = algebraMap ℚ A (1 / 2) * (x * x) := by
  rw [coeff_seriesExp (constantCoeff_monomial_one x)]
  have hsq : (monomial 1 x) ^ 2 = monomial 2 (x * x) := by
    rw [pow_two, monomial_mul_monomial]
  simp [Finset.sum_range_succ, hsq, coeff_monomial, coeff_one]

omit [Algebra ℚ A] in
/-- The coefficient of degree `2` of a product. -/
theorem coeff_two_mul (P Q : PowerSeries A) :
    coeff 2 (P * Q) = coeff 0 P * coeff 2 Q + coeff 1 P * coeff 1 Q + coeff 2 P * coeff 0 Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

end Exp

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## Covering for the empty set -/

variable {K} in
/-- Every set of types is in the covering regime for the empty set of symbols, whose graph has no
edge. -/
theorem covering_empty (L R : Set Ty) : K.Covering L ∅ R :=
  fun _ _ _ _ he => absurd he.2 (by simp)

/-! ## Supports closed under products -/

/-- `Λ_L` for the types off a set of symbols is the combinations with no position on it. -/
theorem noPositionAlgebra_eq_typedAlgebra (B : Set Sym) :
    K.noPositionAlgebra B = K.typedAlgebra {a | a ∉ K.typesOn B} :=
  rfl

theorem typesIn_one (L : Set Ty) : K.TypesIn L K.one := fun p hp => by
  rw [K.positions_one] at hp
  exact absurd hp (Finset.notMem_empty p)

theorem typesIn_mul {L : Set Ty} {C D : Conf} (hd : Disjoint (K.positions C) (K.positions D))
    (hC : K.TypesIn L C) (hD : K.TypesIn L D) : K.TypesIn L (K.mul C D) := fun p hp => by
  rw [K.positions_mul hd, Finset.mem_union] at hp
  rcases hp with hp | hp
  · rw [K.typ_mul_left hd hp]
    exact hC p hp
  · rw [K.typ_mul_right hd hp]
    exact hD p hp

theorem kept_one (R : Set Ty) (B : Set Sym) : K.Kept R B K.one := fun p hp => by
  rw [K.positions_one] at hp
  exact absurd hp (Finset.notMem_empty p)

variable [Infinite Pos]

/-- The combinations of the classes with a property invariant under transport, true of the
configuration on no position and of the products of two configurations with it on disjoint
positions, contain `1` and are closed under products. -/
theorem one_mem_supportedAlgebra {P : Conf → Prop} (hP : ∀ (π : Equiv.Perm Pos) C, P (π • C) ↔ P C)
    (hone : P K.one) : (1 : K.ClassAlgebra) ∈ K.supportedAlgebra {c | P (K.rep c)} := by
  rw [MonoidAlgebra.one_def, ← K.classOf_one]
  exact K.single_mem_supportedAlgebra ((K.rep_classOf_iff hP K.one).2 hone) 1

theorem mul_mem_supportedAlgebra {P : Conf → Prop} (hP : ∀ (π : Equiv.Perm Pos) C, P (π • C) ↔ P C)
    (hmul : ∀ C D, Disjoint (K.positions C) (K.positions D) → P C → P D → P (K.mul C D))
    {x y : K.ClassAlgebra} (hx : x ∈ K.supportedAlgebra {c | P (K.rep c)})
    (hy : y ∈ K.supportedAlgebra {c | P (K.rep c)}) :
    x * y ∈ K.supportedAlgebra {c | P (K.rep c)} := by
  classical
  rw [mem_supportedAlgebra, Finsupp.mem_supported] at hx hy ⊢
  intro e he
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset x y he)
  obtain ⟨D, hdisj, rfl⟩ := K.exists_classOf_eq (K.rep c) d
  have hD : P D := (K.rep_classOf_iff hP D).1 (hy hd)
  show P (K.rep (c * K.classOf D))
  rw [← K.classOf_rep c, K.classOf_mul_classOf hdisj, K.rep_classOf_iff hP]
  exact hmul _ _ hdisj (hx hc) hD

theorem one_mem_typedAlgebra (L : Set Ty) : (1 : K.ClassAlgebra) ∈ K.typedAlgebra L :=
  K.one_mem_supportedAlgebra (fun π C => K.typesIn_smul_iff π C) (K.typesIn_one L)

theorem mul_mem_typedAlgebra {L : Set Ty} {x y : K.ClassAlgebra} (hx : x ∈ K.typedAlgebra L)
    (hy : y ∈ K.typedAlgebra L) : x * y ∈ K.typedAlgebra L :=
  K.mul_mem_supportedAlgebra (fun π C => K.typesIn_smul_iff π C)
    (fun _ _ hd hC hD => K.typesIn_mul hd hC hD) hx hy

theorem one_mem_imageAlgebra_inf_typedAlgebra (R L : Set Ty) (B : Set Sym) :
    (1 : K.ClassAlgebra) ∈ K.imageAlgebra R B ⊓ K.typedAlgebra L := by
  rw [K.imageAlgebra_inf_typedAlgebra]
  exact K.one_mem_supportedAlgebra (P := fun C => K.Kept R B C ∧ K.TypesIn L C)
    (fun π C => and_congr (K.kept_smul_iff π C) (K.typesIn_smul_iff π C))
    ⟨K.kept_one R B, K.typesIn_one L⟩

theorem mul_mem_imageAlgebra_inf_typedAlgebra {R L : Set Ty} {B : Set Sym} {x y : K.ClassAlgebra}
    (hx : x ∈ K.imageAlgebra R B ⊓ K.typedAlgebra L)
    (hy : y ∈ K.imageAlgebra R B ⊓ K.typedAlgebra L) :
    x * y ∈ K.imageAlgebra R B ⊓ K.typedAlgebra L := by
  rw [K.imageAlgebra_inf_typedAlgebra] at hx hy ⊢
  exact K.mul_mem_supportedAlgebra (P := fun C => K.Kept R B C ∧ K.TypesIn L C)
    (fun π C => and_congr (K.kept_smul_iff π C) (K.typesIn_smul_iff π C))
    (fun _ _ hd hC hD => ⟨(K.kept_mul_iff hd).2 ⟨hC.1, hD.1⟩, K.typesIn_mul hd hC.2 hD.2⟩) hx hy

/-! ## Exponentials and logarithms in a subspace closed under products -/

variable [CharZero k]

/-- The exponential of a series without constant term in a subspace of `Λ(𝕂)` that contains `1` and
is closed under products lies in it. -/
theorem seriesExp_mem_seriesIn {V : Submodule k K.ClassAlgebra} (h1 : (1 : K.ClassAlgebra) ∈ V)
    (hV : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V) {F : PowerSeries K.ClassAlgebra}
    (hF0 : constantCoeff F = 0) (hF : F ∈ seriesIn V) : seriesExp F ∈ seriesIn V := fun n => by
  rw [coeff_seriesExp hF0]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [IsScalarTower.algebraMap_apply ℚ k K.ClassAlgebra, ← Algebra.smul_def]
  exact V.smul_mem _ (pow_mem_seriesIn h1 hV hF j n)

/-- The logarithm of a series with constant term `1` in such a subspace lies in it. -/
theorem seriesLog_mem_seriesIn {V : Submodule k K.ClassAlgebra} (h1 : (1 : K.ClassAlgebra) ∈ V)
    (hV : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V) {H : PowerSeries K.ClassAlgebra}
    (hH1 : constantCoeff H = 1) (hH : H ∈ seriesIn V) : seriesLog H ∈ seriesIn V := fun n => by
  rw [coeff_seriesLog hH1]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hH' : H - 1 ∈ seriesIn V := Submodule.sub_mem _ hH (one_mem_seriesIn h1)
  split_ifs
  · rw [zero_mul]
    exact V.zero_mem
  · rw [IsScalarTower.algebraMap_apply ℚ k K.ClassAlgebra, ← Algebra.smul_def]
    exact V.smul_mem _ (pow_mem_seriesIn h1 hV hH' j n)

/-! ## Executions -/

omit [CharZero k] in
/-- Under (C2), `E_{B,R}` fixes `1`, the class of the configuration on no position. -/
theorem algebraExpectation_one (h2 : K.Natural) (R : Set Ty) (B : Set Sym) :
    K.algebraExpectation R B 1 = 1 := by
  rw [K.algebraExpectation_eq h2, mul_apply_eq_comp,
    locExp_apply_of_apply_eq_zero (K.locallyNilpotent_classContraction h2 B)
      (K.classContraction_apply_one B), AlgHom.toLinearMap_apply, map_one]

/-- The execution `S_B := log E_{B,R}[e^S]` on the series of `Λ(𝕂)`. -/
noncomputable def algebraExecution (R : Set Ty) (B : Set Sym) (S : PowerSeries K.ClassAlgebra) :
    PowerSeries K.ClassAlgebra :=
  seriesLog (coefficientwise (K.algebraExpectation R B) (seriesExp S))

theorem constantCoeff_coefficientwise_seriesExp (h2 : K.Natural) (R : Set Ty) (B : Set Sym)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    constantCoeff (coefficientwise (K.algebraExpectation R B) (seriesExp S)) = 1 := by
  rw [constantCoeff_coefficientwise, constantCoeff_seriesExp hS, K.algebraExpectation_one h2]

/-- `e^{S_B} = E_{B,R}[e^S]`. -/
theorem seriesExp_algebraExecution (h2 : K.Natural) (R : Set Ty) (B : Set Sym)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    seriesExp (K.algebraExecution R B S) =
      coefficientwise (K.algebraExpectation R B) (seriesExp S) :=
  seriesExp_seriesLog (K.constantCoeff_coefficientwise_seriesExp h2 R B hS)

theorem constantCoeff_algebraExecution (h2 : K.Natural) (R : Set Ty) (B : Set Sym)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    constantCoeff (K.algebraExecution R B S) = 0 :=
  constantCoeff_seriesLog (K.constantCoeff_coefficientwise_seriesExp h2 R B hS)

/-! ## Corollary 5.16(1) and (2): sufficiency -/

/-- **Corollary 5.16(1), the module law** (Paper II at main 0e8f3800, ALG-055): under (C2) and
(C3), `(S + T)_B = S_B + T` for every series `S` without constant term and every series `T`
without constant term and with no position on `B`. -/
theorem algebraExecution_add_of_noPositionOn (h2 : K.Natural) (h3 : K.Local) {R : Set Ty}
    {B : Set Sym} {S T : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0)
    (hT0 : constantCoeff T = 0) (hT : T ∈ seriesIn (K.noPositionAlgebra B)) :
    K.algebraExecution R B (S + T) = K.algebraExecution R B S + T := by
  have hST : constantCoeff (S + T) = 0 := by rw [map_add, hS, hT0, add_zero]
  have hexpT : seriesExp T ∈ seriesIn (K.noPositionAlgebra B) := by
    rw [noPositionAlgebra_eq_typedAlgebra] at hT ⊢
    exact K.seriesExp_mem_seriesIn (K.one_mem_typedAlgebra _)
      (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy) hT0 hT
  refine eq_of_seriesExp_eq (K.constantCoeff_algebraExecution h2 R B hST)
    (by rw [map_add, K.constantCoeff_algebraExecution h2 R B hS, hT0, add_zero]) ?_
  rw [K.seriesExp_algebraExecution h2 R B hST, seriesExp_add hS hT0,
    K.coefficientwise_algebraExpectation_mul_of_noPositionOn h2 h3 _ hexpT,
    seriesExp_add (K.constantCoeff_algebraExecution h2 R B hS) hT0,
    K.seriesExp_algebraExecution h2 R B hS]

/-- **Staging in the covering regime** (Corollary 5.16(1) with `T = 0`, and the sufficiency in
Corollary 5.16(3), Paper II at main 0e8f3800, ALG-055): under (C1), (C2) and (C4),
`(S_B)_{B'} = S_{B ∪ B'}` for every `S ∈ zΛ_L[[z]]` when `L` is in the covering regime for
`B ∩ B'` and `R`. -/
theorem algebraExecution_algebraExecution (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    {L R : Set Ty} {B B' : Set Sym} (hL : K.Covering L (B ∩ B') R)
    {S : PowerSeries K.ClassAlgebra} (hS0 : constantCoeff S = 0)
    (hS : S ∈ seriesIn (K.typedAlgebra L)) :
    K.algebraExecution R B' (K.algebraExecution R B S) = K.algebraExecution R (B ∪ B') S := by
  have hexp : seriesExp S ∈ seriesIn (K.typedAlgebra L) :=
    K.seriesExp_mem_seriesIn (K.one_mem_typedAlgebra L)
      (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy) hS0 hS
  refine eq_of_seriesExp_eq
    (K.constantCoeff_algebraExecution h2 R B' (K.constantCoeff_algebraExecution h2 R B hS0))
    (K.constantCoeff_algebraExecution h2 R (B ∪ B') hS0) ?_
  rw [K.seriesExp_algebraExecution h2 R B' (K.constantCoeff_algebraExecution h2 R B hS0),
    K.seriesExp_algebraExecution h2 R B hS0, K.seriesExp_algebraExecution h2 R (B ∪ B') hS0,
    K.coefficientwise_algebraExpectation_tower h1 h2 h4 hL hexp]

/-- **Corollary 5.16(1), staging** (Paper II at main 0e8f3800, ALG-055): under (C1)–(C4), if
`T ∈ zΛ_L[[z]]` has no position on `B` and `L` is in the covering regime for `B ∩ B'` and `R`,
then `(S_B + T)_{B'} = (S + T)_{B ∪ B'}` for every `S ∈ zΛ_L[[z]]`. -/
theorem algebraExecution_algebraExecution_add_of_noPositionOn (h1 : K.TypesKept)
    (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) {L R : Set Ty} {B B' : Set Sym}
    (hL : K.Covering L (B ∩ B') R) {S T : PowerSeries K.ClassAlgebra} (hS0 : constantCoeff S = 0)
    (hS : S ∈ seriesIn (K.typedAlgebra L)) (hT0 : constantCoeff T = 0)
    (hTL : T ∈ seriesIn (K.typedAlgebra L)) (hT : T ∈ seriesIn (K.noPositionAlgebra B)) :
    K.algebraExecution R B' (K.algebraExecution R B S + T) =
      K.algebraExecution R (B ∪ B') (S + T) := by
  rw [← K.algebraExecution_add_of_noPositionOn h2 h3 hS0 hT0 hT]
  exact K.algebraExecution_algebraExecution h1 h2 h4 hL (by rw [map_add, hS0, hT0, add_zero])
    (Submodule.add_mem _ hS hTL)

/-- **Corollary 5.16(2), the module law** (Paper II at main 0e8f3800, ALG-055): under (C1), (C2)
and (C3), if `L` is in the full regime for `B` and `R`, then `(S + T)_B = S_B + T` for every
`S ∈ zΛ_L[[z]]` and every `T ∈ z(Img_{B,R} ∩ Λ_L)[[z]]`. -/
theorem algebraExecution_add_of_full (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    {L R : Set Ty} {B : Set Sym} (hL : K.Full L B R) {S T : PowerSeries K.ClassAlgebra}
    (hS0 : constantCoeff S = 0) (hS : S ∈ seriesIn (K.typedAlgebra L))
    (hT0 : constantCoeff T = 0) (hT : T ∈ seriesIn (K.imageAlgebra R B ⊓ K.typedAlgebra L)) :
    K.algebraExecution R B (S + T) = K.algebraExecution R B S + T := by
  have hST : constantCoeff (S + T) = 0 := by rw [map_add, hS0, hT0, add_zero]
  have hexpS : seriesExp S ∈ seriesIn (K.typedAlgebra L) :=
    K.seriesExp_mem_seriesIn (K.one_mem_typedAlgebra L)
      (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy) hS0 hS
  have hexpT : seriesExp T ∈ seriesIn (K.imageAlgebra R B ⊓ K.typedAlgebra L) :=
    K.seriesExp_mem_seriesIn (K.one_mem_imageAlgebra_inf_typedAlgebra R L B)
      (fun _ hx _ hy => K.mul_mem_imageAlgebra_inf_typedAlgebra hx hy) hT0 hT
  refine eq_of_seriesExp_eq (K.constantCoeff_algebraExecution h2 R B hST)
    (by rw [map_add, K.constantCoeff_algebraExecution h2 R B hS0, hT0, add_zero]) ?_
  rw [K.seriesExp_algebraExecution h2 R B hST, seriesExp_add hS0 hT0,
    K.coefficientwise_algebraExpectation_mul_of_full h1 h2 h3 hL hexpS hexpT,
    seriesExp_add (K.constantCoeff_algebraExecution h2 R B hS0) hT0,
    K.seriesExp_algebraExecution h2 R B hS0]

/-- **Corollary 5.16(2), staging** (Paper II at main 0e8f3800, ALG-055): under (C1)–(C4), if `L`
is in the full regime for `B` and `R`, then `(S_B + T)_{B'} = (S + T)_{B ∪ B'}` for every
`S ∈ zΛ_L[[z]]` and every `T ∈ z(Img_{B,R} ∩ Λ_L)[[z]]`: the full regime for `B` gives the
covering regime for `B ∩ B'`. -/
theorem algebraExecution_algebraExecution_add_of_full (h1 : K.TypesKept) (h2 : K.Natural)
    (h3 : K.Local) (h4 : K.Staged) {L R : Set Ty} {B B' : Set Sym} (hL : K.Full L B R)
    {S T : PowerSeries K.ClassAlgebra} (hS0 : constantCoeff S = 0)
    (hS : S ∈ seriesIn (K.typedAlgebra L)) (hT0 : constantCoeff T = 0)
    (hT : T ∈ seriesIn (K.imageAlgebra R B ⊓ K.typedAlgebra L)) :
    K.algebraExecution R B' (K.algebraExecution R B S + T) =
      K.algebraExecution R (B ∪ B') (S + T) := by
  rw [← K.algebraExecution_add_of_full h1 h2 h3 hL hS0 hS hT0 hT]
  exact K.algebraExecution_algebraExecution h1 h2 h4
    (hL.mono subset_rfl Set.inter_subset_left).covering (by rw [map_add, hS0, hT0, add_zero])
    (Submodule.add_mem _ hS fun n => (hT n).2)

/-! ## Corollary 5.16(3): necessity -/

/-- In `Λ(𝕂)`, multiplying by the rational `1/2` is the scalar `2⁻¹` of the field. -/
theorem algebraMap_half_mul (z : K.ClassAlgebra) :
    algebraMap ℚ K.ClassAlgebra (1 / 2) * z = (2⁻¹ : k) • z := by
  rw [IsScalarTower.algebraMap_apply ℚ k K.ClassAlgebra, ← Algebra.smul_def]
  congr 1
  simp

/-- **Corollary 5.16(3), staging** (Paper II at main 0e8f3800, ALG-055): under (C1), (C2), (C4)
and (R), `(S_B)_{B'} = S_{B ∪ B'}` for every `S ∈ zΛ_L[[z]]` exactly when `L` is in the covering
regime for `B ∩ B'` and `R`. Necessity reads the coefficient of degree `1` of the exponentials. -/
theorem algebraExecution_algebraExecution_iff (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (hR : K.Realised) {L R : Set Ty} {B B' : Set Sym} :
    (∀ S ∈ seriesIn (K.typedAlgebra L), constantCoeff S = 0 →
      K.algebraExecution R B' (K.algebraExecution R B S) = K.algebraExecution R (B ∪ B') S) ↔
      K.Covering L (B ∩ B') R := by
  refine ⟨fun h => (K.algebraExpectation_tower_iff h1 h2 h4 hR).1 fun x hx => ?_,
    fun hL S hS hS0 => K.algebraExecution_algebraExecution h1 h2 h4 hL hS0 hS⟩
  have hS0 := constantCoeff_monomial_one x
  have h' := congrArg (fun S => coeff 1 (seriesExp S))
    (h (monomial 1 x) (monomial_mem_seriesIn hx 1) hS0)
  rw [K.seriesExp_algebraExecution h2 R B' (K.constantCoeff_algebraExecution h2 R B hS0),
    K.seriesExp_algebraExecution h2 R B hS0, K.seriesExp_algebraExecution h2 R (B ∪ B') hS0,
    coeff_coefficientwise, coeff_coefficientwise, coeff_coefficientwise,
    coeff_one_seriesExp_monomial] at h'
  exact h'

/-- **Corollary 5.16(3), the module law** (Paper II at main 0e8f3800, ALG-055): under (C1), (C2)
and (C3), if products are realised, `(S + T)_B = S_B + T` for all `S ∈ zΛ_L[[z]]` and
`T ∈ z(Img_{B,R} ∩ Λ_L)[[z]]` exactly when `L` is in the full regime for `B` and `R`. Necessity
reads the coefficient of degree `2` of the exponentials at `S = z x` and `T = z y`. -/
theorem algebraExecution_add_iff (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (hprod : K.ProductsRealised) {L R : Set Ty} {B : Set Sym} :
    (∀ S ∈ seriesIn (K.typedAlgebra L), constantCoeff S = 0 →
      ∀ T ∈ seriesIn (K.imageAlgebra R B ⊓ K.typedAlgebra L), constantCoeff T = 0 →
        K.algebraExecution R B (S + T) = K.algebraExecution R B S + T) ↔
      K.Full L B R := by
  refine ⟨fun h => (K.algebraExpectation_module_law_iff h1 h2 h3 hprod).1 ?_,
    fun hL S hS hS0 T hT hT0 => K.algebraExecution_add_of_full h1 h2 h3 hL hS0 hS hT0 hT⟩
  -- The identity at `S = z x` and `T = z y`, read on the exponentials in degree `2`.
  have key : ∀ x ∈ K.typedAlgebra L, ∀ y ∈ K.imageAlgebra R B ⊓ K.typedAlgebra L,
      (2⁻¹ : k) • K.algebraExpectation R B ((x + y) * (x + y)) =
        (2⁻¹ : k) • K.algebraExpectation R B (x * x) + K.algebraExpectation R B x * y +
          (2⁻¹ : k) • (y * y) := by
    intro x hx y hy
    have hS0 := constantCoeff_monomial_one x
    have hT0 := constantCoeff_monomial_one y
    have hST : monomial 1 x + monomial 1 y = monomial 1 (x + y) := (map_add _ _ _).symm
    have h' := congrArg seriesExp (h _ (monomial_mem_seriesIn hx 1) hS0 _
      (monomial_mem_seriesIn hy 1) hT0)
    rw [hST, K.seriesExp_algebraExecution h2 R B (constantCoeff_monomial_one (x + y)),
      seriesExp_add (K.constantCoeff_algebraExecution h2 R B hS0) hT0,
      K.seriesExp_algebraExecution h2 R B hS0] at h'
    have h2' := congrArg (coeff 2) h'
    rw [coeff_two_mul, coeff_coefficientwise, coeff_coefficientwise, coeff_coefficientwise,
      coeff_coefficientwise, coeff_two_seriesExp_monomial, coeff_two_seriesExp_monomial,
      coeff_two_seriesExp_monomial, coeff_one_seriesExp_monomial, coeff_one_seriesExp_monomial,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_seriesExp hS0, constantCoeff_seriesExp hT0, K.algebraExpectation_one h2,
      K.algebraMap_half_mul, K.algebraMap_half_mul, K.algebraMap_half_mul, map_smul, map_smul,
      one_mul, mul_one] at h2'
    rw [h2']
    abel
  intro x hx y hy
  have hy2 := key 0 (Submodule.zero_mem _) y hy
  simp only [zero_add, mul_zero, map_zero, zero_mul, smul_zero] at hy2
  have hyy : K.algebraExpectation R B (y * y) = y * y :=
    smul_right_injective K.ClassAlgebra (inv_ne_zero (two_ne_zero' k)) hy2
  have hxy := key x hx y hy
  have hexp : (x + y) * (x + y) = x * x + (2 : k) • (x * y) + y * y := by
    rw [two_smul]
    ring
  rw [hexp, map_add, map_add, map_smul, hyy, smul_add, smul_add, smul_smul,
    inv_mul_cancel₀ (two_ne_zero' k), one_smul] at hxy
  exact add_left_cancel (add_right_cancel hxy)

/-! ## Corollary 5.17(1) and (2) for a linear contraction system -/

/-- **Corollary 5.17(1)** (Paper II at main 0e8f3800, ALG-056), for a linear contraction system that
satisfies (C1), (C2) and (C4): `S_∅ = S`. -/
theorem algebraExecution_empty (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged) (R : Set Ty)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    K.algebraExecution R ∅ S = S := by
  have hE : K.algebraExpectation R ∅ = 1 := by
    rw [← K.algebraExpectationAt_indicator, Set.indicator_empty]
    exact K.algebraExpectationAt_zero_empty h1 h2 h4 R
  rw [algebraExecution, hE, coefficientwise_one, seriesLog_seriesExp hS]

/-- **Corollary 5.17(2)** (Paper II at main 0e8f3800, ALG-056), for a linear contraction system that
satisfies (C1)–(C4), with "no position on" in place of "no occurrence on": if `S` has no position on
`B` and `T` none on `A`, then `(S + T)_{A ∪ B} = S_A + T_B`. The sets `A` and `B` need not be
disjoint: with `L` the types off `A ∩ B`, both series lie in `Λ_L`, whose graph on `A ∩ B` has no
edge. -/
theorem algebraExecution_union_add (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (h4 : K.Staged) {R : Set Ty} {A B : Set Sym} {S T : PowerSeries K.ClassAlgebra}
    (hS0 : constantCoeff S = 0) (hS : S ∈ seriesIn (K.noPositionAlgebra B))
    (hT0 : constantCoeff T = 0) (hT : T ∈ seriesIn (K.noPositionAlgebra A)) :
    K.algebraExecution R (A ∪ B) (S + T) = K.algebraExecution R A S + K.algebraExecution R B T := by
  set L : Set Ty := {a | a ∉ K.typesOn (A ∩ B)}
  have hsub : ∀ {B' : Set Sym}, A ∩ B ⊆ B' → K.noPositionAlgebra B' ≤ K.typedAlgebra L := by
    intro B' hB' x hx
    rw [noPositionAlgebra_eq_typedAlgebra, typedAlgebra, mem_supportedAlgebra,
      Finsupp.mem_supported] at hx
    rw [typedAlgebra, mem_supportedAlgebra, Finsupp.mem_supported]
    intro c hc p hp hpL
    obtain ⟨f, hf, hfa⟩ := hpL
    exact hx hc p hp ⟨f, hB' hf, hfa⟩
  have hSL : S ∈ seriesIn (K.typedAlgebra L) := fun n => hsub Set.inter_subset_right (hS n)
  have hTL : T ∈ seriesIn (K.typedAlgebra L) := fun n => hsub Set.inter_subset_left (hT n)
  have hL : K.Covering L (A ∩ B) R := fun _ _ ha _ he => absurd he.2 ha
  -- `S_A` has no position on `B`, since `E_{A,R}` keeps the types.
  have hSA : K.algebraExecution R A S ∈ seriesIn (K.noPositionAlgebra B) := by
    rw [noPositionAlgebra_eq_typedAlgebra] at hS ⊢
    refine K.seriesLog_mem_seriesIn (K.one_mem_typedAlgebra _)
      (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy)
      (K.constantCoeff_coefficientwise_seriesExp h2 R A hS0) fun n => ?_
    rw [coeff_coefficientwise, ← K.algebraExpectationAt_indicator]
    exact K.algebraExpectationAt_mem_typedAlgebra h1 R _ A
      (K.seriesExp_mem_seriesIn (K.one_mem_typedAlgebra _)
        (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy) hS0 hS n)
  rw [← K.algebraExecution_algebraExecution_add_of_noPositionOn h1 h2 h3 h4 hL hS0 hSL hT0 hTL hT,
    add_comm, K.algebraExecution_add_of_noPositionOn h2 h3 hT0
      (K.constantCoeff_algebraExecution h2 R A hS0) hSA, add_comm]

end LinearContractionSystem

end Contraction
