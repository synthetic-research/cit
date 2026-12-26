import TranscendentalSyntaxMathlib.ContractionSystems.ConditionalExpectation
import TranscendentalSyntaxMathlib.ContractionSystems.SeriesLaws
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Expectation
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ForgetLabelledPositions

/-!
# Completeness forgets labels

Paper II (Algebra) at main 67ceca11, Proposition 2.11(3) (ALG-012) and Corollary 4.3 (ALG-029),
*Completeness forgets labels*, in stellar resolution with infinitely many positions: its algebra is
`Λ` (`labelledAlgEquiv`, Proposition 3.17(1)), `Λ_L` is its typed algebra
(`LinearContractionSystem.typedAlgebra`), and `Forget : Λ → Alg` is `forgetLabelsAlg`.

* `LabelledExpression.isLiteralOn_value_iff`: by (W1), a labelled expression is a literal on `B`
  exactly when its label is.
* `LabelledConfiguration.kept_compl_mk_iff`: the hypothesis of Proposition 2.11(3), "every label
  of `K` that is a literal on `B` lies in `R`", is that `K` is kept by `cp_{B,Rᶜ}`; and
  `LabelledConfiguration.kept_iff_free_forget`: under it, `K` is kept by `cp_{B,R}` exactly when
  `Forget K` is `B`-free.
* `forgetLabelsAlg_labelledProjection_single`: **Proposition 2.11(3)**,
  `Forget(cp_{B,R} K) = cp_B Forget(K)` on such a `K`, with `cp_{B,R}` on `Λ` that of
  Proposition 3.17(1) (`labelledProjection`, which is that of Definition 2.10 by
  `labelledProjection_single`) and `cp_B` the completeness projection of `Alg` (`closure`); and
  `forgetLabelsAlg_labelledProjection`: in particular `Forget ∘ cp_{B,R} = cp_B ∘ Forget` on `Λ`
  when `R` contains every literal on `B`, as completeness does.
* `forgetLabelsAlg_labelledAlgEquiv_classProject`: the same on `Λ_L` when every literal on `B` in
  `L` lies in `R`, since the configurations with their labels in `L` are then kept by `cp_{B,Rᶜ}`
  (`kept_compl_forget_of_typesIn`); `forgetLabelsAlg_labelledAlgEquiv_locExp`: `Forget`
  intertwines the two operators `e^{D_B}` (Proposition 3.18, ALG-024); and
  `locExp_classContraction_mem_typedAlgebra`: `e^{D_B}` keeps `Λ_L`.
* **Corollary 4.3**, for `L` in which every literal on `B` lies in `R`:
  `forgetLabelsAlg_labelledAlgEquiv_algebraExpectation`, `Forget(E_{B,R}[x]) = E_B[Forget x]` on
  `Λ_L`, and `map_forgetLabelsAlg_coefficientwise_algebraExpectation`, the same for
  `F ∈ Λ_L[[z]]`; `map_forgetLabelsAlg_algebraExecution`, `Forget(log E_{B,R}[e^S]) = (Forget S)_B`
  for `S ∈ zΛ_L[[z]]`, with `(·)_B` the execution under completeness of `Alg` (`hide`); and
  `hide_eq_map_forgetLabelsAlg_algebraExecution`, in particular the execution of `S ∈ zAlg[[z]]`
  on `B` under completeness is `Forget` of the execution under completeness of `ιS`.

The proofs are those of the paper. A label that is a literal on `B` lies in `R`, so an occurrence
is required on `B` relative to `R` exactly when its value is a literal on `B` (W1): `Forget` turns
`cp_{B,R}` into `cp_B`. It commutes with `D_B` (`forgetLabelsAlg_labelledContraction`), so with
`e^{D_B}` (`locExp_intertwine`), and `e^{D_B}` keeps `Λ_L`. It is an algebra homomorphism, so it
commutes with the exponential and the logarithm (`map_seriesExp`, `map_seriesLog`), and
`Forget ∘ ι` is the identity (`forgetLabelsAlg_comp_labelSelfAlg`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`IsLiteralOn`, `Configuration.Free`, `ConfigurationAlgebra`, `closure` and `closure_single`
(`Algebra.lean`); `isLiteralOn_iff_head` (`Matching.lean`); `contraction`, `closureMap` and
`locallyNilpotent_contraction` (`Operator.lean`); `expectationMap`, `expectation` and `hide`
(`Expectation.lean`); `coeff_coeffwise` (`Series.lean`); `locExp_intertwine`
(`ForgetPositions.lean`); `Label`, `Label.sym`, `Label.head`, `Label.IsInstance.head_eq` and
`PlacedLabelledConfiguration` (`PlacedLabelledConfiguration.lean`); `labelledSystem`,
`labelledSystem_typesKept` and `labelledSystem_natural` (`LabelledContractionSystem.lean`);
`LabelledExpression` with `RequiredOn`, `valueList`, `LabelledConfiguration` with `mk`, `ind`,
`Kept` and `forget`, `LabelledConfigurationAlgebra`, `forgetLabelsAlg`, `forgetLabelsAlg_single`,
`labelSelfAlg` and `forgetLabelsAlg_comp_labelSelfAlg` (`LabelledConfiguration.lean`); and
`PlacedLabelledConfiguration.forget`, `kept_forget_iff`, `labelledAlgEquiv`,
`labelledAlgEquiv_single`, `labelledContraction`, `labelledContraction_labelledAlgEquiv`,
`labelledProjection`, `labelledProjection_labelledAlgEquiv`, `labelledProjection_single` and
`forgetLabelsAlg_labelledContraction` (`ForgetLabelledPositions.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`: `typesOn`, `Required` and `Kept`
(`SelectedContractions.lean`); `TypesIn` and `typesIn_smul_iff` (`ExactConditions.lean`);
`ClassAlgebra`, `classOf` and `classOf_rep` (`ClassAlgebra.lean`); `seriesIn`,
`supportedAlgebra`, `mem_supportedAlgebra`, `typedAlgebra`, `imageAlgebra`, `rep_classOf_iff`,
`algebraExpectationAt_indicator` and `algebraExpectationAt_mem_typedAlgebra` (`ClassSeries.lean`);
`classContraction` (`ContractionOrderTwo.lean`); `classProject`,
`locallyNilpotent_classContraction` and `algebraExpectation_eq` (`ContractionFlow.lean`);
`algebraExpectation` (`RequiredPositionSeries.lean`); `coefficientwise` and
`coeff_coefficientwise` (`MultiplicityOperators.lean`); `classProject_eq_self` and
`mem_seriesIn_typedAlgebra_univ` (`ConditionalExpectation.lean`); and `algebraExecution`,
`constantCoeff_coefficientwise_seriesExp`, `seriesExp_mem_seriesIn`, `one_mem_typedAlgebra` and
`mul_mem_typedAlgebra` (`SeriesLaws.lean`). From `TranscendentalSyntaxMathlib/Algebra/`:
`seriesExp`, `seriesLog`, `map_seriesExp` and `map_seriesLog` (`PowerSeries.lean`); and `locExp`
(`Exponential.lean`). No core declaration is used.
-/

namespace Contraction

open PowerSeries MultiplicityOperators

universe u v

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v}

/-! ## The hypothesis of Proposition 2.11(3) -/

namespace LabelledExpression

/-- **(W1) for literals**: a labelled expression is a literal on `B` exactly when its label is a
literal on `B`, since a value has the sign and the symbol of its label. -/
theorem isLiteralOn_value_iff {B : Set Symbol} (x : LabelledExpression Symbol) :
    IsLiteralOn B x.value ↔ ∃ f ∈ B, x.label.sym = some f := by
  rw [isLiteralOn_iff_head, x.isInstance.head_eq, Label.sym]
  constructor
  · rintro ⟨s, f, h, hf⟩
    exact ⟨f, hf, by rw [h]; rfl⟩
  · rintro ⟨f, hf, h⟩
    cases hx : x.label.head with
    | none =>
      rw [hx] at h
      exact absurd h (by simp)
    | some p =>
      rw [hx] at h
      obtain ⟨s, f'⟩ := p
      have hf' : f' = f := Option.some.inj h
      exact ⟨s, f', rfl, hf' ▸ hf⟩

end LabelledExpression

namespace LabelledConfiguration

/-- **The hypothesis of Proposition 2.11(3)**, "every label of `K` that is a literal on `B` lies in
`R`", is that `K` is kept by `cp_{B,Rᶜ}`: no labelled expression of `K` is required on `B`
relative to the complement of `R`. -/
theorem kept_compl_mk_iff {R : Set (Label Symbol)} {B : Set Symbol}
    (L : List (LabelledExpression Symbol)) :
    (mk L).Kept Rᶜ B ↔ ∀ x ∈ L, (∃ f ∈ B, x.label.sym = some f) → x.label ∈ R := by
  change (∀ x ∈ L, ¬ x.RequiredOn Rᶜ B) ↔ _
  refine forall₂_congr fun x _ => ?_
  rw [LabelledExpression.RequiredOn, Set.mem_compl_iff]
  constructor
  · intro h hl
    by_contra hn
    exact h ⟨hn, hl⟩
  · rintro h ⟨hn, hl⟩
    exact hn (h hl)

/-- **(W1) on a labelled configuration**: when every label of `K` that is a literal on `B` lies in
`R`, `K` is kept by `cp_{B,R}` exactly when `Forget K` is `B`-free. -/
theorem kept_iff_free_forget {R : Set (Label Symbol)} {B : Set Symbol}
    {K : LabelledConfiguration Symbol} (hK : K.Kept Rᶜ B) : K.Kept R B ↔ K.forget.Free B := by
  induction K using ind with
  | h L =>
    have hK' := (kept_compl_mk_iff L).1 hK
    change (∀ x ∈ L, ¬ x.RequiredOn R B) ↔ ∀ e ∈ valueList L, ¬ IsLiteralOn B e
    constructor
    · intro h e he hlit
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      have hl := x.isLiteralOn_value_iff.1 hlit
      exact h x hx ⟨hK' x hx hl, hl⟩
    · intro h x hx hreq
      exact h x.value (List.mem_map_of_mem hx) (x.isLiteralOn_value_iff.2 hreq.2)

end LabelledConfiguration

/-! ## Proposition 2.11(3) -/

section Projection

variable [DecidableEq Pos] [Infinite Pos]

open MonoidAlgebra

/-- **Proposition 2.11(3)** (Paper II at main 67ceca11, ALG-012): on a labelled configuration `K`
in which every label that is a literal on `B` lies in `R` (`K` kept by `cp_{B,Rᶜ}`,
`LabelledConfiguration.kept_compl_mk_iff`), `Forget(cp_{B,R} K) = cp_B Forget(K)`, with `cp_{B,R}`
on `Λ` that of Proposition 3.17(1) and `cp_B` the completeness projection of `Alg`. -/
theorem forgetLabelsAlg_labelledProjection_single {R : Set (Label Symbol)} {B : Set Symbol}
    {K : LabelledConfiguration Symbol} (hK : K.Kept Rᶜ B) (a : k) :
    forgetLabelsAlg k Symbol (labelledProjection k Symbol Pos R B (single K a)) =
      closure k B (forgetLabelsAlg k Symbol (single K a)) := by
  rw [labelledProjection_single, forgetLabelsAlg_single, closure_single]
  by_cases h : K.Kept R B
  · rw [ite_eq_left h, ite_eq_left ((LabelledConfiguration.kept_iff_free_forget hK).1 h),
      forgetLabelsAlg_single]
  · rw [ite_eq_right h,
      ite_eq_right fun h' => h ((LabelledConfiguration.kept_iff_free_forget hK).2 h'),
      map_zero]

/-- **Proposition 2.11(3), in particular** (Paper II at main 67ceca11, ALG-012): when `R` contains
every literal on `B`, as completeness does, `Forget ∘ cp_{B,R} = cp_B ∘ Forget` on `Λ`. -/
theorem forgetLabelsAlg_labelledProjection {R : Set (Label Symbol)} {B : Set Symbol}
    (hR : ∀ a : Label Symbol, (∃ f ∈ B, a.sym = some f) → a ∈ R)
    (x : LabelledConfigurationAlgebra k Symbol) :
    forgetLabelsAlg k Symbol (labelledProjection k Symbol Pos R B x) =
      closure k B (forgetLabelsAlg k Symbol x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single K a =>
    refine forgetLabelsAlg_labelledProjection_single ?_ a
    induction K using LabelledConfiguration.ind with
    | h L => exact (LabelledConfiguration.kept_compl_mk_iff L).2 fun x _ hx => hR x.label hx

omit [Infinite Pos] in
/-- On `Λ_L`, read on the algebra of stellar resolution: when every literal on `B` in `L` lies in
`R`, a configuration on positions with its labels in `L` is kept by `cp_{B,Rᶜ}`. -/
theorem kept_compl_forget_of_typesIn {R L : Set (Label Symbol)} {B : Set Symbol}
    (hL : ∀ a ∈ L, (∃ f ∈ B, a.sym = some f) → a ∈ R)
    {C : PlacedLabelledConfiguration Symbol Pos} (hC : (labelledSystem k Symbol Pos).TypesIn L C) :
    C.forget.Kept Rᶜ B :=
  (kept_forget_iff (k := k) C).2 fun p hp hreq => hreq.1 (hL _ (hC p hp) hreq.2)

/-- **Proposition 2.11(3) on `Λ_L`**: when every literal on `B` in `L` lies in `R`, `Forget` turns
`cp_{B,R}` into `cp_B` on `Λ_L`, read on the algebra of stellar resolution (Proposition 3.17(1),
`labelledAlgEquiv`). -/
theorem forgetLabelsAlg_labelledAlgEquiv_classProject {R L : Set (Label Symbol)} {B : Set Symbol}
    (hL : ∀ a ∈ L, (∃ f ∈ B, a.sym = some f) → a ∈ R)
    {y : (labelledSystem k Symbol Pos).ClassAlgebra}
    (hy : y ∈ (labelledSystem k Symbol Pos).typedAlgebra L) :
    forgetLabelsAlg k Symbol
        (labelledAlgEquiv k Symbol Pos ((labelledSystem k Symbol Pos).classProject R B y)) =
      closure k B (forgetLabelsAlg k Symbol (labelledAlgEquiv k Symbol Pos y)) := by
  rw [LinearContractionSystem.typedAlgebra, LinearContractionSystem.supportedAlgebra,
    MonoidAlgebra.supported_eq_span_single] at hy
  refine LinearMap.eqOn_span' (f := ((forgetLabelsAlg k Symbol).toLinearMap.comp
      (labelledAlgEquiv k Symbol Pos).toLinearMap).comp
        ((labelledSystem k Symbol Pos).classProject R B).toLinearMap)
    (g := ((closure k B).toLinearMap.comp (forgetLabelsAlg k Symbol).toLinearMap).comp
      (labelledAlgEquiv k Symbol Pos).toLinearMap) ?_ hy
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨C, rfl⟩ : ∃ C, (labelledSystem k Symbol Pos).classOf C = c :=
    ⟨_, (labelledSystem k Symbol Pos).classOf_rep c⟩
  have hC : (labelledSystem k Symbol Pos).TypesIn L C :=
    ((labelledSystem k Symbol Pos).rep_classOf_iff
      (fun π D => (labelledSystem k Symbol Pos).typesIn_smul_iff π D) C).1 hc
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply]
  rw [← labelledProjection_labelledAlgEquiv, labelledAlgEquiv_single]
  exact forgetLabelsAlg_labelledProjection_single (kept_compl_forget_of_typesIn hL hC) 1

end Projection

/-! ## Corollary 4.3 -/

section Expectation

variable [DecidableEq Pos] [Infinite Pos]

/-- `Forget` intertwines `e^{D_B}` of stellar resolution, read on `Λ`, with `e^{D_B}` of `Alg`,
since it intertwines the two operators `D_B` (Proposition 3.18, ALG-024). -/
theorem forgetLabelsAlg_labelledAlgEquiv_locExp (B : Set Symbol)
    (y : (labelledSystem k Symbol Pos).ClassAlgebra) :
    forgetLabelsAlg k Symbol (labelledAlgEquiv k Symbol Pos
        (locExp ((labelledSystem k Symbol Pos).classContraction B) y)) =
      locExp (contraction k B) (forgetLabelsAlg k Symbol (labelledAlgEquiv k Symbol Pos y)) := by
  refine locExp_intertwine ((forgetLabelsAlg k Symbol).toLinearMap.comp
      (labelledAlgEquiv k Symbol Pos).toLinearMap)
    ((labelledSystem k Symbol Pos).locallyNilpotent_classContraction labelledSystem_natural B)
    (locallyNilpotent_contraction (k := k) B) (LinearMap.ext fun z => ?_) y
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply]
  rw [← labelledContraction_labelledAlgEquiv, forgetLabelsAlg_labelledContraction]

/-- `e^{D_B}` of stellar resolution keeps `Λ_L`: it is `E_{B,∅}`, and no position is required
relative to the empty requirement set. -/
theorem locExp_classContraction_mem_typedAlgebra (B : Set Symbol) {L : Set (Label Symbol)}
    {y : (labelledSystem k Symbol Pos).ClassAlgebra}
    (hy : y ∈ (labelledSystem k Symbol Pos).typedAlgebra L) :
    locExp ((labelledSystem k Symbol Pos).classContraction B) y ∈
      (labelledSystem k Symbol Pos).typedAlgebra L := by
  have h := (labelledSystem k Symbol Pos).algebraExpectationAt_mem_typedAlgebra
    labelledSystem_typesKept ∅ (B.indicator 1) B hy
  rw [LinearContractionSystem.algebraExpectationAt_indicator,
    (labelledSystem k Symbol Pos).algebraExpectation_eq labelledSystem_natural, mul_apply_eq_comp,
    AlgHom.toLinearMap_apply, (labelledSystem k Symbol Pos).classProject_eq_self] at h
  · exact h
  · rw [LinearContractionSystem.imageAlgebra, LinearContractionSystem.mem_supportedAlgebra,
      Finsupp.mem_supported]
    exact fun _ _ _ _ hp => hp.1

/-- **Corollary 4.3 on `Λ_L`** (Paper II at main 67ceca11, ALG-029): when every literal on `B` in
`L` lies in `R`, `Forget(E_{B,R}[x]) = E_B[Forget x]` for `x ∈ Λ_L`, read on the algebra of stellar
resolution. -/
theorem forgetLabelsAlg_labelledAlgEquiv_algebraExpectation {R L : Set (Label Symbol)}
    {B : Set Symbol} (hL : ∀ a ∈ L, (∃ f ∈ B, a.sym = some f) → a ∈ R)
    {y : (labelledSystem k Symbol Pos).ClassAlgebra}
    (hy : y ∈ (labelledSystem k Symbol Pos).typedAlgebra L) :
    forgetLabelsAlg k Symbol (labelledAlgEquiv k Symbol Pos
        ((labelledSystem k Symbol Pos).algebraExpectation R B y)) =
      expectationMap k B (forgetLabelsAlg k Symbol (labelledAlgEquiv k Symbol Pos y)) := by
  rw [(labelledSystem k Symbol Pos).algebraExpectation_eq labelledSystem_natural,
    mul_apply_eq_comp, AlgHom.toLinearMap_apply,
    forgetLabelsAlg_labelledAlgEquiv_classProject hL
      (locExp_classContraction_mem_typedAlgebra B hy),
    forgetLabelsAlg_labelledAlgEquiv_locExp, expectationMap, mul_apply_eq_comp]
  rfl

/-- **Corollary 4.3, the expectation** (Paper II at main 67ceca11, ALG-029): when every literal on
`B` in `L` lies in `R`, `Forget(E_{B,R}[F]) = E_B[Forget F]` for `F ∈ Λ_L[[z]]`, read on the
algebra of stellar resolution. -/
theorem map_forgetLabelsAlg_coefficientwise_algebraExpectation {R L : Set (Label Symbol)}
    {B : Set Symbol} (hL : ∀ a ∈ L, (∃ f ∈ B, a.sym = some f) → a ∈ R)
    {F : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra}
    (hF : F ∈ seriesIn ((labelledSystem k Symbol Pos).typedAlgebra L)) :
    PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
          _ →+* LabelledConfigurationAlgebra k Symbol)
          (coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R B) F)) =
      expectation k B (PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
          _ →+* LabelledConfigurationAlgebra k Symbol) F)) := by
  refine PowerSeries.ext fun n => ?_
  simp only [PowerSeries.coeff_map, coeff_coefficientwise, expectation, coeff_coeffwise,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact forgetLabelsAlg_labelledAlgEquiv_algebraExpectation hL (hF n)

variable [CharZero k]

/-- **Corollary 4.3, the execution** (Paper II at main 67ceca11, ALG-029): when every literal on
`B` in `L` lies in `R`, `Forget(log E_{B,R}[e^S]) = (Forget S)_B` for `S ∈ zΛ_L[[z]]`, read on the
algebra of stellar resolution, with `(·)_B` the execution under completeness of `Alg`. -/
theorem map_forgetLabelsAlg_algebraExecution {R L : Set (Label Symbol)} {B : Set Symbol}
    (hL : ∀ a ∈ L, (∃ f ∈ B, a.sym = some f) → a ∈ R)
    {S : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra} (hS0 : constantCoeff S = 0)
    (hS : S ∈ seriesIn ((labelledSystem k Symbol Pos).typedAlgebra L)) :
    PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
          _ →+* LabelledConfigurationAlgebra k Symbol)
          ((labelledSystem k Symbol Pos).algebraExecution R B S)) =
      hide k B (PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
          _ →+* LabelledConfigurationAlgebra k Symbol) S)) := by
  have hE1 := (labelledSystem k Symbol Pos).constantCoeff_coefficientwise_seriesExp
    labelledSystem_natural R B hS0
  have hE1' : constantCoeff (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
      _ →+* LabelledConfigurationAlgebra k Symbol)
        (coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R B)
          (seriesExp S))) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hE1, map_one]
  have hS0' : constantCoeff (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
      _ →+* LabelledConfigurationAlgebra k Symbol) S) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hS0, map_zero]
  rw [LinearContractionSystem.algebraExecution, map_seriesLog _ hE1, map_seriesLog _ hE1',
    map_forgetLabelsAlg_coefficientwise_algebraExpectation hL
      ((labelledSystem k Symbol Pos).seriesExp_mem_seriesIn
        ((labelledSystem k Symbol Pos).one_mem_typedAlgebra L)
        (fun _ hx _ hy => (labelledSystem k Symbol Pos).mul_mem_typedAlgebra hx hy) hS0 hS),
    map_seriesExp _ hS0, map_seriesExp _ hS0']
  rfl

/-- **Corollary 4.3, in particular** (Paper II at main 67ceca11, ALG-029): for every
`S ∈ zAlg[[z]]`, the execution of `S` on `B` under completeness is `Forget` of the execution under
completeness of `ιS`, `S` labelled by itself, read on the algebra of stellar resolution; any
requirement set `R` that contains every literal on `B` will do. -/
theorem hide_eq_map_forgetLabelsAlg_algebraExecution {R : Set (Label Symbol)} {B : Set Symbol}
    (hR : ∀ a : Label Symbol, (∃ f ∈ B, a.sym = some f) → a ∈ R)
    {S : PowerSeries (ConfigurationAlgebra k Symbol)} (hS0 : constantCoeff S = 0) :
    hide k B S =
      PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
          _ →+* LabelledConfigurationAlgebra k Symbol)
          ((labelledSystem k Symbol Pos).algebraExecution R B
            (PowerSeries.map (labelledAlgEquiv k Symbol Pos).symm.toAlgHom.toRingHom
              (PowerSeries.map (labelSelfAlg k Symbol).toRingHom S)))) := by
  have hback : PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom
      (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
        _ →+* LabelledConfigurationAlgebra k Symbol)
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos).symm.toAlgHom.toRingHom
          (PowerSeries.map (labelSelfAlg k Symbol).toRingHom S))) = S := by
    refine PowerSeries.ext fun n => ?_
    simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply]
    exact AlgHom.congr_fun (forgetLabelsAlg_comp_labelSelfAlg k Symbol) (coeff n S)
  have hT0 : constantCoeff
      (PowerSeries.map (labelledAlgEquiv k Symbol Pos).symm.toAlgHom.toRingHom
        (PowerSeries.map (labelSelfAlg k Symbol).toRingHom S)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hS0, map_zero,
      map_zero]
  rw [map_forgetLabelsAlg_algebraExecution (L := Set.univ) (fun a _ => hR a) hT0
    ((labelledSystem k Symbol Pos).mem_seriesIn_typedAlgebra_univ _), hback]

end Expectation

end Contraction
