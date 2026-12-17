import TranscendentalSyntaxMathlib.ContractionSystems.ClassAlgebra
import TranscendentalSyntaxMathlib.ContractionSystems.RequiredPosition

/-!
# One required position at a time, for a series

The Proposition "One required position at a time", being placed in Paper II Section 4, part (2):
in a linear contraction system (Paper II (Algebra) at main 1bc4e5e9, Definition 3.1, ALG-013) that
satisfies (C1), (C3) and (C4), with (C2) to work on classes, for a configuration `C` with a
position `r` whose type lies in `R ∩ 𝕋_B` and every series `S ∈ zΛ(𝕂)[[z]]`,
`cp_{B,R} e^{D_B} ([C] e^S) = ∑_{r'} cp_{B,R} e^{D_B} ([C/{r, r'}] e^S) +
  cp_{B,R} e^{D_B} (⟨C, S⟩_r e^S)`,
summing over the positions `r'` of `C` such that `{r, r'}` is a pair, with the fusion bracket at
`r`, `⟨C, [G]⟩_r = ∑_{r''} [(C G)/{r, r''}]` over the positions `r''` of `G` that form a pair with
`r`, extended linearly and coefficientwise. Here `Λ(𝕂)` is the configuration algebra of the
paragraph after Lemma 3.2 (ALG-014), and `cp_{B,R}` and `D_B` are the requirement projection and
the contraction operator of Definition 3.3 (ALG-015).

* `coefficientwise_seriesExp`: **the chain rule**. A derivation `δ` of a commutative `ℚ`-algebra,
  applied coefficientwise, sends `e^S` to `δ(S) e^S`, for a series `S` without constant term.
* `algebraExpectation R B`: `cp_{B,R} e^{D_B}` on `Λ(𝕂)`, the expectation for the indicator of
  `B` (`classExpectation`, `expectation_indicator`), with `algebraExpectation_toClassAlgebra`.
* `fusionClass C r`: the fusion bracket `⟨C, ·⟩_r` at a position `r` of `C`, on `Λ(𝕂)`; well
  defined by (C2) (`toClassAlgebra_fusionAt_eq`, `fusionClass_single`), and a derivation of
  `Λ(𝕂)` by (C3) (`fusionClass_mul`).
* `algebraExpectation_single_mul`: part (2) with any `x ∈ Λ(𝕂)` in place of `e^S`, from part (2)
  for one configuration (`project_locExp_contraction_mul_single`) by linearity.
* `algebraExpectation_mul_seriesExp`: **part (2)** for a series, the case `x = e^S`, since
  `⟨C, e^S⟩_r = ⟨C, S⟩_r e^S` by the chain rule.

The paper's proof expands `e^S` into products `[K₁] ⋯ [Kₘ] / m!` and counts the pairs through `r`
that reach each factor: `m` factors, and `m / m! = 1 / (m - 1)!`. Here that count is the chain
rule for the derivation `⟨C, ·⟩_r`, and part (2) for a series is part (2) for one element of
`Λ(𝕂)`, read at the coefficients of `e^S`.

The package declarations used are `LinearContractionSystem` with its fields `contract`,
`positions_contract`, `positions_smul`, `smul_eq_self`, `positions_mul`, `smul_mul`,
`mul_assoc_of_disjoint` and `mul_comm_of_disjoint`, and with `TypesKept`, `Natural`, `Local`,
`Staged`, `IsPair` and `isMatching_singleton`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `locExp`
(`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`); `toOrbits`, `toOrbits_transport`,
`transport`, `descend_toOrbits`, `isPair_smul_map` and `classExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `Required`, `contraction`,
`expectation` and `project`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`);
`expectation_equivariant` and `expectation_indicator`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `mulRight`,
`mem_positions_mul_left`, `mem_positions_mul_right` and `isPair_mul_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLaw.lean`); `fusionAt` and
`project_locExp_contraction_mul_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPosition.lean`); `Classes`, `classOf`,
`rep`, `classOf_rep`, `apart`, `disjoint_apart`, `classOf_apart`, `exists_classOf_eq`,
`classOf_eq_classOf_iff`, `classOf_mul_classOf`, `exists_perm_eqOn_eqOn`, `smul_eq_smul_of_eqOn`,
`ClassAlgebra`, `toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`);
`MultiplicityOperators.coefficientwise` with `coeff_coefficientwise` and
`constantCoeff_coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); and `seriesExp`,
`derivative_seriesExp`, `constantCoeff_seriesExp`, `seriesExp_add` and `seriesExp_zero`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`). No core declaration is used.
-/

namespace Contraction

open Finset PowerSeries MultiplicityOperators

/-! ## The chain rule -/

section ChainRule

variable {k A : Type*} [Field k] [CommRing A] [Module k A]

/-- A derivation applied coefficientwise is a derivation of the series. -/
theorem coefficientwise_mul_of_leibniz {δ : Module.End k A}
    (hδ : ∀ x y, δ (x * y) = δ x * y + x * δ y) (F G : PowerSeries A) :
    coefficientwise δ (F * G) = coefficientwise δ F * G + F * coefficientwise δ G := by
  ext n
  simp only [coeff_coefficientwise, coeff_mul, map_add, map_sum, hδ, sum_add_distrib]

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
    linear_combination -h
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

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## The expectation on the configuration algebra -/

/-- `cp_{B,R} e^{D_B}` on the configuration algebra `Λ(𝕂)`: the expectation `E_{B,R}` on the
classes, for the indicator of `B` (Definition 3.3, ALG-015, and Definition 5.4, ALG-045). -/
noncomputable def algebraExpectation (R : Set Ty) (B : Set Sym) : Module.End k K.ClassAlgebra :=
  (MonoidAlgebra.coeffLinearEquiv k).symm.conj (K.classExpectation R (B.indicator 1) B)

/-- Under (C2), `cp_{B,R} e^{D_B}` on `Λ(𝕂)` is induced by `cp_{B,R} e^{D_B}` on formal
combinations of configurations. -/
theorem algebraExpectation_toClassAlgebra (h2 : K.Natural) (R : Set Ty) (B : Set Sym)
    (w : Conf →₀ k) :
    K.algebraExpectation R B (K.toClassAlgebra w) =
      K.toClassAlgebra (K.project R B (locExp (K.contraction B) w)) := by
  change MonoidAlgebra.ofCoeff (M := K.Classes)
      (K.classExpectation R (B.indicator 1) B (toOrbits w)) =
    MonoidAlgebra.ofCoeff (M := K.Classes)
      (toOrbits (G := Equiv.Perm Pos) (K.project R B (locExp (K.contraction B) w)))
  rw [classExpectation, descend_toOrbits (K.expectation_equivariant h2 R _ B),
    K.expectation_indicator R B, mul_apply_eq_comp]

/-- The class map forgets transport. -/
theorem toClassAlgebra_mapDomain_smul (π : Equiv.Perm Pos) (w : Conf →₀ k) :
    K.toClassAlgebra (Finsupp.mapDomain (π • ·) w) = K.toClassAlgebra w := by
  change MonoidAlgebra.ofCoeff (M := K.Classes) (toOrbits (transport π w)) =
    MonoidAlgebra.ofCoeff (M := K.Classes) (toOrbits (G := Equiv.Perm Pos) w)
  rw [toOrbits_transport]

variable [Infinite Pos]

/-- The class map sends the products with a configuration `G` to the products with its class,
on the configurations whose positions avoid those of `G`. -/
theorem toClassAlgebra_mapDomain_mul {G : Conf} {w : Conf →₀ k}
    (hw : ∀ D ∈ w.support, Disjoint (K.positions D) (K.positions G)) :
    K.toClassAlgebra (Finsupp.mapDomain (fun D => K.mul D G) w) =
      K.toClassAlgebra w * MonoidAlgebra.single (K.classOf G) 1 := by
  have hw' : K.toClassAlgebra w = w.sum fun D a => MonoidAlgebra.single (K.classOf D) a := by
    conv_lhs => rw [← Finsupp.sum_single w]
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun D _ => K.toClassAlgebra_single D _
  rw [Finsupp.mapDomain, map_finsuppSum, hw', Finsupp.sum_mul]
  refine Finsupp.sum_congr fun D hD => ?_
  rw [toClassAlgebra_single, MonoidAlgebra.single_mul_single, K.classOf_mul_classOf (hw D hD),
    mul_one]

/-! ## The fusion bracket at a position -/

/-- The fusion bracket at `r` of `C` with the classes, `⟨C, [G]⟩_r = ∑_{r''} [(C G)/{r, r''}]` for
a representative `G` whose positions avoid those of `C` (`fusionAt`), extended linearly (the
Proposition "One required position at a time", being placed in Paper II Section 4, part (2)). -/
noncomputable def fusionClass (C : Conf) (r : Pos) : Module.End k K.ClassAlgebra :=
  Finsupp.linearCombination k (fun x : K.Classes =>
      K.toClassAlgebra (K.fusionAt C (K.apart C (K.rep x)) r)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

omit [Infinite Pos] in
/-- Under (C2), `⟨C, [G]⟩_r` does not depend on the representative `G` of the class, among those
whose positions avoid those of `C`. -/
theorem toClassAlgebra_fusionAt_eq (h2 : K.Natural) {C G G' : Conf} {r : Pos}
    (hr : r ∈ K.positions C) (hG : Disjoint (K.positions C) (K.positions G))
    (hG' : Disjoint (K.positions C) (K.positions G')) (hcl : K.classOf G = K.classOf G') :
    K.toClassAlgebra (K.fusionAt C G r) = K.toClassAlgebra (K.fusionAt C G' r) := by
  classical
  obtain ⟨π, hπ⟩ := K.classOf_eq_classOf_iff.1 hcl
  have h1 : (K.positions C).map (1 : Equiv.Perm Pos).toEmbedding = K.positions C := by
    rw [← K.positions_smul, one_smul]
  obtain ⟨σ, hσC, hσG⟩ := exists_perm_eqOn_eqOn hG' 1 π (by
    rw [h1, ← K.positions_smul, hπ]
    exact hG)
  have hσC' : σ • C = C := K.smul_eq_self fun p hp => hσC p hp
  have hσG' : σ • G' = G := by
    rw [← hπ]
    exact K.smul_eq_smul_of_eqOn hσG
  have hσr : σ r = r := hσC r hr
  have hmul : σ • K.mul C G' = K.mul C G := by rw [K.smul_mul, hσC', hσG']
  have hposG : K.positions G = (K.positions G').map σ.toEmbedding := by
    rw [← hσG', K.positions_smul]
  have hpair : ∀ q, K.IsPair (K.mul C G) s(r, σ q) ↔ K.IsPair (K.mul C G') s(r, q) := fun q => by
    rw [show s(r, σ q) = Sym2.map σ s(r, q) by rw [Sym2.map_mk, hσr], ← hmul, K.isPair_smul_map]
  rw [fusionAt, fusionAt, map_sum, map_sum, hposG, filter_map, sum_map]
  refine sum_congr (filter_congr fun q _ => hpair q) fun q hq => ?_
  have hq' := (mem_filter.1 hq).2
  have hcontract : K.contract (K.mul C G) {s(r, σ.toEmbedding q)} =
      Finsupp.mapDomain (σ • ·) (K.contract (K.mul C G') {s(r, q)}) := by
    rw [← h2 σ (K.isMatching_singleton hq'), image_singleton, Sym2.map_mk, hσr, hmul]
    rfl
  rw [hcontract, toClassAlgebra_mapDomain_smul]

/-- Under (C2), the fusion bracket at a position `r` of `C` with a class is that of `C` with any
representative whose positions avoid those of `C`. -/
theorem fusionClass_single (h2 : K.Natural) {C G : Conf} {r : Pos} (hr : r ∈ K.positions C)
    (hG : Disjoint (K.positions C) (K.positions G)) (a : k) :
    K.fusionClass C r (MonoidAlgebra.single (K.classOf G) a) =
      a • K.toClassAlgebra (K.fusionAt C G r) := by
  change Finsupp.linearCombination k _ (Finsupp.single (K.classOf G) a) = _
  rw [Finsupp.linearCombination_single]
  congr 1
  exact K.toClassAlgebra_fusionAt_eq h2 hr (K.disjoint_apart C _) hG
    (by rw [classOf_apart, classOf_rep])

/-- Under (C3), the fusion bracket at `r` with a product of two configurations reaches one of the
two factors and leaves the other alone. -/
theorem toClassAlgebra_fusionAt_mul (h3 : K.Local) {C G₁ G₂ : Conf} {r : Pos}
    (hr : r ∈ K.positions C) (h₁ : Disjoint (K.positions C) (K.positions G₁))
    (h₂ : Disjoint (K.positions (K.mul C G₁)) (K.positions G₂)) :
    K.toClassAlgebra (K.fusionAt C (K.mul G₁ G₂) r) =
      K.toClassAlgebra (K.fusionAt C G₁ r) * MonoidAlgebra.single (K.classOf G₂) 1 +
        MonoidAlgebra.single (K.classOf G₁) 1 * K.toClassAlgebra (K.fusionAt C G₂ r) := by
  classical
  have hC₁ := h₂
  rw [K.positions_mul h₁, disjoint_union_left] at h₂
  have h₁₂ := h₂.2
  have hC₂ : Disjoint (K.positions (K.mul C G₂)) (K.positions G₁) := by
    rw [K.positions_mul h₂.1]
    exact disjoint_union_left.2 ⟨h₁, h₁₂.symm⟩
  -- the product `C (G₁ G₂)`, read from each factor
  have e₁ : K.mul C (K.mul G₁ G₂) = K.mul (K.mul C G₁) G₂ :=
    (K.mul_assoc_of_disjoint h₁ h₂.1 h₁₂).symm
  have e₂ : K.mul C (K.mul G₁ G₂) = K.mul (K.mul C G₂) G₁ := by
    rw [K.mul_comm_of_disjoint h₁₂, K.mul_assoc_of_disjoint h₂.1 h₁ h₁₂.symm]
  -- the pairs through `r` that reach a factor `G`, beside another factor `G'`
  have side : ∀ {G G' : Conf}, Disjoint (K.positions C) (K.positions G) →
      Disjoint (K.positions (K.mul C G)) (K.positions G') →
      ∑ r'' ∈ (K.positions G).filter
          (fun r'' => K.IsPair (K.mul (K.mul C G) G') s(r, r'')),
        K.toClassAlgebra (K.contract (K.mul (K.mul C G) G') {s(r, r'')}) =
      K.toClassAlgebra (K.fusionAt C G r) * MonoidAlgebra.single (K.classOf G') 1 := by
    intro G G' hG hG'
    rw [fusionAt, map_sum, sum_mul]
    refine sum_congr (filter_congr fun r'' hr'' => K.isPair_mul_iff hG' fun p hp => ?_)
      fun r'' hr'' => ?_
    · rcases Sym2.mem_iff.1 hp with rfl | rfl
      · exact K.mem_positions_mul_left hG hr
      · exact K.mem_positions_mul_right hG hr''
    · have hP := (mem_filter.1 hr'').2
      rw [h3 hG' (K.isMatching_singleton hP)]
      refine K.toClassAlgebra_mapDomain_mul fun D hD => ?_
      rw [K.positions_contract (K.isMatching_singleton hP) D hD]
      exact disjoint_of_subset_left sdiff_subset hG'
  have hA := side h₁ hC₁
  have hB := side h₂.1 hC₂
  rw [← e₁] at hA
  rw [← e₂] at hB
  rw [fusionAt, map_sum, K.positions_mul h₁₂, filter_union, sum_union (disjoint_filter_filter h₁₂),
    hA, hB, mul_comm (K.toClassAlgebra (K.fusionAt C G₂ r))]

/-- Under (C2) and (C3), the fusion bracket at a position `r` of `C` is a derivation of `Λ(𝕂)`:
`⟨C, x y⟩_r = ⟨C, x⟩_r y + x ⟨C, y⟩_r`. -/
theorem fusionClass_mul (h2 : K.Natural) (h3 : K.Local) {C : Conf} {r : Pos}
    (hr : r ∈ K.positions C) (x y : K.ClassAlgebra) :
    K.fusionClass C r (x * y) = K.fusionClass C r x * y + x * K.fusionClass C r y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    rw [add_mul, map_add, hx, hx', map_add]
    ring
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      rw [mul_add, map_add, hy, hy', map_add]
      ring
    | single g' b =>
      obtain ⟨G₁, h₁, rfl⟩ := K.exists_classOf_eq C g
      obtain ⟨G₂, h₂, rfl⟩ := K.exists_classOf_eq (K.mul C G₁) g'
      have h₂' := h₂
      rw [K.positions_mul h₁, disjoint_union_left] at h₂'
      have hC₁₂ : Disjoint (K.positions C) (K.positions (K.mul G₁ G₂)) := by
        rw [K.positions_mul h₂'.2]
        exact disjoint_union_right.2 ⟨h₁, h₂'.1⟩
      have ha : MonoidAlgebra.single (K.classOf G₁) a =
          a • MonoidAlgebra.single (K.classOf G₁) 1 := by
        rw [MonoidAlgebra.smul_single', mul_one]
      have hb : MonoidAlgebra.single (K.classOf G₂) b =
          b • MonoidAlgebra.single (K.classOf G₂) 1 := by
        rw [MonoidAlgebra.smul_single', mul_one]
      rw [MonoidAlgebra.single_mul_single, K.classOf_mul_classOf h₂'.2,
        K.fusionClass_single h2 hr hC₁₂, K.fusionClass_single h2 hr h₁,
        K.fusionClass_single h2 hr h₂'.1, K.toClassAlgebra_fusionAt_mul h3 hr h₁ h₂, ha, hb]
      simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm b a]

/-! ## One required position at a time -/

open Classical in
/-- **One required position at a time**, part (2) with any `x ∈ Λ(𝕂)` in place of `e^S`: in a
linear contraction system that satisfies (C1), (C2), (C3) and (C4), for a configuration `C` with a
position `r` required on `B` relative to `R`, and summing over the positions `r'` of `C` such that
`{r, r'}` is a pair,
`cp_{B,R} e^{D_B} ([C] x) = ∑_{r'} cp_{B,R} e^{D_B} ([C/{r, r'}] x) + cp_{B,R} e^{D_B} ⟨C, x⟩_r`. -/
theorem algebraExpectation_single_mul [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h3 : K.Local) (h4 : K.Staged) {R : Set Ty} {B : Set Sym} {C : Conf} {r : Pos}
    (hr : r ∈ K.positions C) (hreq : K.Required R B C r) (x : K.ClassAlgebra) :
    K.algebraExpectation R B (MonoidAlgebra.single (K.classOf C) 1 * x) =
      ∑ r' ∈ (K.positions C).filter (fun r' => K.IsPair C s(r, r')),
        K.algebraExpectation R B (K.toClassAlgebra (K.contract C {s(r, r')}) * x) +
      K.algebraExpectation R B (K.fusionClass C r x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [mul_add, map_add, sum_add_distrib, hx, hy]
    abel
  | single g a =>
    obtain ⟨G, hG, rfl⟩ := K.exists_classOf_eq C g
    have hsupp : ∀ r' ∈ (K.positions C).filter (fun r' => K.IsPair C s(r, r')),
        ∀ D ∈ (K.contract C {s(r, r')}).support, Disjoint (K.positions D) (K.positions G) := by
      intro r' hr' D hD
      rw [K.positions_contract (K.isMatching_singleton (mem_filter.1 hr').2) D hD]
      exact disjoint_of_subset_left sdiff_subset hG
    have ha : MonoidAlgebra.single (K.classOf G) a =
        a • MonoidAlgebra.single (K.classOf G) 1 := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [K.fusionClass_single h2 hr hG, ha]
    simp only [mul_smul_comm, map_smul]
    rw [← smul_sum, ← smul_add]
    congr 1
    rw [MonoidAlgebra.single_mul_single, K.classOf_mul_classOf hG, mul_one,
      ← K.toClassAlgebra_single (K.mul C G) 1, K.algebraExpectation_toClassAlgebra h2,
      K.project_locExp_contraction_mul_single h1 h3 h4 hG hr hreq, map_add, map_sum,
      K.algebraExpectation_toClassAlgebra h2]
    congr 1
    refine sum_congr rfl fun r' hr' => ?_
    rw [← K.toClassAlgebra_mapDomain_mul (hsupp r' hr'), K.algebraExpectation_toClassAlgebra h2,
      mulRight, Finsupp.lmapDomain_apply]

open Classical in
/-- **One required position at a time**, part (2), the Proposition being placed in Paper II
Section 4: in a linear contraction system that satisfies (C1), (C3) and (C4), and (C2) to work on
the configuration algebra `Λ(𝕂)`, for a configuration `C` with a position `r` whose type lies in
`R ∩ 𝕋_B` and every series `S ∈ zΛ(𝕂)[[z]]`, summing over the positions `r'` of `C` such that
`{r, r'}` is a pair,
`cp_{B,R} e^{D_B} ([C] e^S) = ∑_{r'} cp_{B,R} e^{D_B} ([C/{r, r'}] e^S) +
  cp_{B,R} e^{D_B} (⟨C, S⟩_r e^S)`,
with the fusion bracket at `r` applied coefficientwise. -/
theorem algebraExpectation_mul_seriesExp [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h3 : K.Local) (h4 : K.Staged) {R : Set Ty} {B : Set Sym} {C : Conf} {r : Pos}
    (hr : r ∈ K.positions C) (hreq : K.Required R B C r) {S : PowerSeries K.ClassAlgebra}
    (hS : constantCoeff S = 0) :
    coefficientwise (K.algebraExpectation R B)
        (PowerSeries.C (MonoidAlgebra.single (K.classOf C) 1) * seriesExp S) =
      ∑ r' ∈ (K.positions C).filter (fun r' => K.IsPair C s(r, r')),
        coefficientwise (K.algebraExpectation R B)
          (PowerSeries.C (K.toClassAlgebra (K.contract C {s(r, r')})) * seriesExp S) +
      coefficientwise (K.algebraExpectation R B)
        (coefficientwise (K.fusionClass C r) S * seriesExp S) := by
  rw [← coefficientwise_seriesExp (K.fusionClass_mul h2 h3 hr) hS]
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_coefficientwise, coeff_C_mul, map_add, map_sum]
  exact K.algebraExpectation_single_mul h1 h2 h3 h4 hr hreq _

end LinearContractionSystem

end Contraction
