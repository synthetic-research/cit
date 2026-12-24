import TranscendentalSyntaxMathlib.ContractionSystems.ContractionFlow
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ForgetLabels
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ForgetPositions
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledConfiguration

/-!
# The algebras of stellar resolution are `Λ` and `Alg`

Paper II (Algebra) at main 0e8f3800, Proposition 3.17 (ALG-023): "Its algebra is `Λ`, and `D_B`
and `cp_{B,R}` are the operators on `Λ` given by Definition 3.7" in (1), and "Its algebra is
`Alg`" in (2), as algebra isomorphisms, when there are infinitely many positions; and Proposition
3.18 (ALG-024), *Forgetting the labels*, on `Λ`.

* `PlacedLabelledConfiguration.forget`: a labelled configuration on positions forgets to a labelled
  configuration (`LabelledConfiguration`), its labelled expressions with the positions forgotten.
  Permuting the positions does not change it (`forget_smul`); it sends `1` to `1` (`forget_one`)
  and the product on disjoint positions to the product (`forget_mul`). Two labelled configurations
  on positions with one image differ by a permutation of the positions
  (`exists_smul_eq_of_forget_eq`), and when there are infinitely many positions every labelled
  configuration is an image (`exists_forget_eq`). Forgetting the positions and then the labels is
  forgetting the labels and then the positions (`forget_forget`).
* `labelledClassMulEquiv` and `labelledAlgEquiv`: **Proposition 3.17(1), its algebra is `Λ`**. The
  classes of labelled configurations on positions under the permutations of the positions, with
  their product, are the labelled configurations, and the algebra of `labelledSystem k Symbol Pos`
  is the labelled configuration algebra `Λ` of Definition 2.7 (ALG-008),
  `LabelledConfigurationAlgebra k Symbol`. Through it, `D_B` and `cp_{B,R}` of Definition 3.7 are
  operators on `Λ`, `labelledContraction` and `labelledProjection`; and `cp_{B,R}` on `Λ` is the
  requirement projection of Definition 2.10 (ALG-011), as the paragraph after Definition 3.7 says
  (`labelledProjection_single`, from `kept_forget_iff`).
* `listClassMulEquiv` and `listAlgEquiv`: **Proposition 3.17(2), its algebra is `Alg`**, as an
  algebra isomorphism from the algebra of `listSystem k Symbol Pos` to `ConfigurationAlgebra k
  Symbol`, built on `PlacedConfiguration.classEquiv`; through it `D_B` is the contraction operator
  of the list model (`listAlgEquiv_classContraction`).
* **Proposition 3.18 on `Λ`**: `Forget : Λ → Alg` of Definition 2.7 (`forgetLabelsAlg`) commutes
  with `D_B`, read on `Λ` through Proposition 3.17(1) and on `Alg` as the contraction operator of
  the list model, on the algebra (`forgetLabelsAlg_labelledContraction`) and coefficientwise on the
  series (`coefficientwise_forgetLabelsAlg_labelledContraction`), and it takes the bracket to the
  bracket on all series (`forgetLabelsAlg_fusionBracket`). The proof carries Proposition 3.18 on
  the algebras of the two systems (`forgetLabels_classContraction`) through the two isomorphisms,
  which `Forget` relates (`forgetLabelsAlg_labelledAlgEquiv`).

The package declarations used are `LinearContractionSystem.Classes`, `classOf`, `rep`,
`classOf_rep`, `classOf_eq_classOf_iff`, `exists_classOf_eq`, `classOf_mul_classOf`, `ClassAlgebra`,
`toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `classContraction` and
`classContraction_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`); `Kept`,
`classProject` and `classProject_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean` and
`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`); `coefficientwise`
and `coeff_coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `fusionBracket`
(`TranscendentalSyntaxMathlib/ContractionSystems/OrderTwoOperators.lean`); `PlacedList`,
`PlacedList.transport`, `PlacedList.mem_transport_positions`, `PlacedList.glue`,
`PlacedList.Apart`, `PlacedConfiguration.mk`, `mk_eq_mk`, `exists_apart`, `smul_mk` and
`mk_mul_mk_of_apart`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`);
`listSystem`, `listSystem_mul` and `listSystem_natural`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ListContractionSystem.lean`);
`PlacedConfiguration.forget`, `forget_mul`, `classEquiv`, `forgetLinear`, `forgetLinear_single`
and `forgetLinear_contraction`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ForgetPositions.lean`); `contraction`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Operator.lean`);
`PlacedLabelledConfiguration`, `smul_values`, `smul_label`, `mul_values`,
`label_mul_of_mem_left` and `label_mul_of_mem_right`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`);
`labelledSystem`, `labelledSystem_mul`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledContractionSystem.lean`);
`forgetLabels`, `forgetLabels_single` and `forgetLabels_classContraction`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ForgetLabels.lean`); and
`LabelledExpression`, `LabelledConfiguration`, `LabelledConfiguration.ofFamily`,
`ofFamily_comp_equiv`, `ofFamily_eq_ofFamily_iff`, `exists_ofFamily`, `ofFamily_sum_elim`,
`ofFamily_fin`, `one_def`, `forget_ofFamily`, `Kept`, `kept_ofFamily`,
`LabelledConfigurationAlgebra`, `forgetLabelsAlg` and `forgetLabelsAlg_single`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledConfiguration.lean`). The core
declarations used are `Item` and `Term.var`.
-/

namespace Contraction

open TranscendentalSyntax PowerSeries MultiplicityOperators

universe u v

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v}

/-! ## Forgetting the positions of labelled configurations -/

namespace PlacedLabelledConfiguration

/-- The labelled expressions of a labelled configuration on positions, read on a list on positions
of its values, indexed by the positions. -/
def familyOn (C : PlacedLabelledConfiguration Symbol Pos) {L : PlacedList Symbol Pos}
    (hL : PlacedConfiguration.mk L = C.values) :
    {p // p ∈ L.positions} → LabelledExpression Symbol :=
  fun p => ⟨L.item p, C.label p, by
    have h := C.labelledBy
    rw [← hL] at h
    exact h p.1 p.2⟩

/-- **Forgetting the positions**: the labelled configuration of a labelled configuration on
positions, its labelled expressions with the positions forgotten. -/
noncomputable def forget (C : PlacedLabelledConfiguration Symbol Pos) :
    LabelledConfiguration Symbol :=
  LabelledConfiguration.ofFamily (C.familyOn (Quotient.out_eq C.values))

/-- Forgetting the positions, read on any list on positions of the values. -/
theorem forget_eq_ofFamily (C : PlacedLabelledConfiguration Symbol Pos) {L : PlacedList Symbol Pos}
    (hL : PlacedConfiguration.mk L = C.values) :
    C.forget = LabelledConfiguration.ofFamily (C.familyOn hL) := by
  obtain ⟨hpos, σ, hσ⟩ :=
    PlacedConfiguration.mk_eq_mk.1 ((Quotient.out_eq C.values).trans hL.symm)
  let β : {p // p ∈ C.values.out.positions} ≃ {p // p ∈ L.positions} :=
    Equiv.subtypeEquivRight fun p => by rw [hpos]
  rw [forget]
  exact LabelledConfiguration.ofFamily_eq_ofFamily_iff.2
    ⟨β, σ, fun p => LabelledExpression.ext (hσ p.1 p.2) rfl⟩

theorem exists_mk_eq (C : PlacedLabelledConfiguration Symbol Pos) :
    ∃ L : PlacedList Symbol Pos, PlacedConfiguration.mk L = C.values :=
  ⟨_, Quotient.out_eq C.values⟩

/-- Permuting the positions does not change the labelled configuration. -/
theorem forget_smul (π : Equiv.Perm Pos) (C : PlacedLabelledConfiguration Symbol Pos) :
    (π • C).forget = C.forget := by
  obtain ⟨L, hL⟩ := C.exists_mk_eq
  have hπL : PlacedConfiguration.mk (L.transport π) = (π • C).values := by
    rw [smul_values, ← hL, PlacedConfiguration.smul_mk]
  rw [forget_eq_ofFamily C hL, forget_eq_ofFamily (π • C) hπL]
  let β : {p // p ∈ L.positions} ≃ {p // p ∈ (L.transport π).positions} :=
    Equiv.subtypeEquiv π fun p => by
      rw [PlacedList.mem_transport_positions, Equiv.symm_apply_apply]
  rw [← LabelledConfiguration.ofFamily_comp_equiv β]
  congr 1
  funext p
  exact LabelledExpression.ext
    (show L.item (π.symm (π p.1)) = L.item p.1 by rw [Equiv.symm_apply_apply])
    (show C.label (π.symm (π p.1)) = C.label p.1 by rw [Equiv.symm_apply_apply])

/-- Every labelled configuration has positions, when there are infinitely many. -/
theorem exists_forget_eq [Infinite Pos] (K : LabelledConfiguration Symbol) :
    ∃ C : PlacedLabelledConfiguration Symbol Pos, C.forget = K := by
  classical
  obtain ⟨n, e, rfl⟩ := LabelledConfiguration.exists_ofFamily K
  let ι : Fin n ↪ Pos := Fin.valEmbedding.trans (Infinite.natEmbedding Pos)
  obtain ⟨L, hpos, hitem⟩ : ∃ L : PlacedList Symbol Pos,
      L.positions = Finset.univ.map ι ∧ ∀ i, L.item (ι i) = (e i).value :=
    ⟨⟨_, Function.extend ι (fun i => (e i).value) fun _ => .term (.var 0)⟩, rfl,
      fun i => by dsimp only; exact ι.injective.extend_apply _ _ i⟩
  have hmem : ∀ i, ι i ∈ L.positions := fun i => by
    rw [hpos]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨ℓ, hlab, hoff⟩ : ∃ ℓ : Pos → Label Symbol,
      (∀ i, ℓ (ι i) = (e i).label) ∧ ∀ p ∉ L.positions, ℓ p = Label.off :=
    ⟨Function.extend ι (fun i => (e i).label) fun _ => Label.off,
      fun i => ι.injective.extend_apply _ _ i,
      fun p hp => Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hp (hi ▸ hmem i)⟩
  have hW : (PlacedConfiguration.mk L).LabelledBy ℓ := fun p hp => by
    rw [hpos] at hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
    rw [hitem, hlab]
    exact (e i).isInstance
  let C : PlacedLabelledConfiguration Symbol Pos := ⟨PlacedConfiguration.mk L, ℓ, hoff, hW⟩
  refine ⟨C, ?_⟩
  rw [forget_eq_ofFamily C (L := L) rfl]
  let β : Fin n ≃ {p // p ∈ L.positions} :=
    Equiv.ofBijective (fun i => ⟨ι i, hmem i⟩)
      ⟨fun i j hij => ι.injective (congrArg Subtype.val hij), fun p => by
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 (hpos ▸ p.2 : (p : Pos) ∈ Finset.univ.map ι)
        exact ⟨i, Subtype.ext hi⟩⟩
  rw [← LabelledConfiguration.ofFamily_comp_equiv β]
  congr 1
  funext i
  exact LabelledExpression.ext (hitem i) (hlab i)

/-- The labelled configuration on no position is the unit. -/
theorem forget_one : (1 : PlacedLabelledConfiguration Symbol Pos).forget = 1 := by
  have h : ∀ p : {p : Pos // p ∈ (∅ : Finset Pos)}, False := fun p => Finset.notMem_empty _ p.2
  rw [forget_eq_ofFamily (1 : PlacedLabelledConfiguration Symbol Pos)
      (L := ⟨∅, fun _ => .term (.var 0)⟩) rfl,
    LabelledConfiguration.one_def, ← LabelledConfiguration.ofFamily_fin []]
  exact LabelledConfiguration.ofFamily_eq_ofFamily_iff.2
    ⟨⟨fun p => (h p).elim, fun i => i.elim0, fun p => (h p).elim, fun i => i.elim0⟩, 1,
      fun p => (h p).elim⟩

/-- Two labelled configurations on positions with one labelled configuration differ by a
permutation of the positions. -/
theorem exists_smul_eq_of_forget_eq {C C' : PlacedLabelledConfiguration Symbol Pos}
    (h : C.forget = C'.forget) : ∃ π : Equiv.Perm Pos, π • C = C' := by
  classical
  obtain ⟨L, hL⟩ := C.exists_mk_eq
  obtain ⟨L', hL'⟩ := C'.exists_mk_eq
  have hCpos : C.values.positions = L.positions := by rw [← hL]; rfl
  have hCpos' : C'.values.positions = L'.positions := by rw [← hL']; rfl
  rw [forget_eq_ofFamily C hL, forget_eq_ofFamily C' hL'] at h
  obtain ⟨β, σ, hβ⟩ := LabelledConfiguration.ofFamily_eq_ofFamily_iff.1 h
  have : Finite {x | x ∈ L.positions} := L.positions.finite_toSet.to_subtype
  refine ⟨β.extendSubtype, ?_⟩
  have hpos : (L.transport β.extendSubtype).positions = L'.positions := by
    ext q
    rw [PlacedList.mem_transport_positions]
    constructor
    · intro hq
      have := β.extendSubtype_mem _ hq
      rwa [Equiv.apply_symm_apply] at this
    · intro hq
      by_contra hn
      have := β.extendSubtype_not_mem _ hn
      rw [Equiv.apply_symm_apply] at this
      exact this hq
  have hmem : ∀ p ∈ L'.positions, β.extendSubtype.symm p ∈ L.positions := fun p hp =>
    PlacedList.mem_transport_positions.1 (by rw [hpos]; exact hp)
  have hβp : ∀ p (hp : β.extendSubtype.symm p ∈ L.positions), (β ⟨_, hp⟩ : Pos) = p :=
    fun p hp => by rw [← β.extendSubtype_apply_of_mem _ hp, Equiv.apply_symm_apply]
  refine PlacedLabelledConfiguration.ext ?_ (funext fun p => ?_)
  · rw [smul_values, ← hL, ← hL', PlacedConfiguration.smul_mk]
    refine PlacedConfiguration.mk_eq_mk.2 ⟨hpos, σ, fun p hp => ?_⟩
    have hp' : β.extendSubtype.symm p ∈ L.positions := PlacedList.mem_transport_positions.1 hp
    have hv := congrArg LabelledExpression.value (hβ ⟨_, hp'⟩)
    change L'.item (β ⟨_, hp'⟩ : Pos) = (L.item (β.extendSubtype.symm p)).rename σ at hv
    rw [hβp p hp'] at hv
    exact hv
  · rw [smul_label]
    by_cases hp : p ∈ L'.positions
    · have hl := congrArg LabelledExpression.label (hβ ⟨_, hmem p hp⟩)
      change C'.label (β ⟨_, hmem p hp⟩ : Pos) = C.label (β.extendSubtype.symm p) at hl
      rw [hβp p (hmem p hp)] at hl
      exact hl.symm
    · have hp' : β.extendSubtype.symm p ∉ L.positions := fun h' => hp (by
        rw [← hpos]
        exact PlacedList.mem_transport_positions.2 h')
      rw [C.label_eq_off _ (by rw [hCpos]; exact hp'), C'.label_eq_off _ (by rw [hCpos']; exact hp)]

/-- Forgetting the positions and then the labels is forgetting the labels and then the
positions. -/
theorem forget_forget (C : PlacedLabelledConfiguration Symbol Pos) :
    C.forget.forget = C.values.forget := by
  obtain ⟨L, hL⟩ := C.exists_mk_eq
  rw [forget_eq_ofFamily C hL, LabelledConfiguration.forget_ofFamily, ← hL]
  rfl

variable [DecidableEq Pos]

/-- On disjoint positions, the product of labelled configurations on positions is the product of
labelled configurations. -/
theorem forget_mul {C C' : PlacedLabelledConfiguration Symbol Pos}
    (hd : Disjoint C.positions C'.positions) : (C * C').forget = C.forget * C'.forget := by
  obtain ⟨L, hL⟩ := C.exists_mk_eq
  obtain ⟨L₀, hL₀⟩ := C'.exists_mk_eq
  obtain ⟨L', hL', hap⟩ := PlacedConfiguration.exists_apart L L₀
  have hL'C : PlacedConfiguration.mk L' = C'.values := hL'.trans hL₀
  have hCpos : C.positions = L.positions := by rw [positions, ← hL]; rfl
  have hCpos' : C'.positions = L'.positions := by rw [positions, ← hL'C]; rfl
  have hLC : PlacedConfiguration.mk (L.glue L') = (C * C').values := by
    rw [mul_values, ← hL, ← hL'C, PlacedConfiguration.mk_mul_mk_of_apart hap]
  have hd' : Disjoint L.positions L'.positions := by rw [← hCpos, ← hCpos']; exact hd
  rw [forget_eq_ofFamily C hL, forget_eq_ofFamily C' hL'C, forget_eq_ofFamily (C * C') hLC,
    ← LabelledConfiguration.ofFamily_sum_elim fun x ⟨p, hx⟩ ⟨q, hx'⟩ =>
      hap p.1 p.2 q.1 q.2 x hx hx']
  refine (LabelledConfiguration.ofFamily_comp_equiv (Equiv.Finset.union _ _ hd')
    ((C * C').familyOn hLC)).symm.trans ?_
  congr 1
  funext s
  rcases s with p | p
  · refine LabelledExpression.ext ?_ (label_mul_of_mem_left (by rw [hCpos]; exact p.2))
    show (L.glue L').item p.1 = L.item p.1
    simp only [PlacedList.glue, p.2, ↓reduceIte]
  · have hpL : p.1 ∉ L.positions := Finset.disjoint_right.1 hd' p.2
    refine LabelledExpression.ext ?_ (label_mul_of_mem_right (by rw [hCpos]; exact hpL))
    show (L.glue L').item p.1 = L'.item p.1
    simp only [PlacedList.glue, hpL, ↓reduceIte]

end PlacedLabelledConfiguration

open PlacedLabelledConfiguration

/-! ## The classes are the labelled configurations -/

section Classes

variable (k) [DecidableEq Pos]

/-- The labelled configuration of a class of labelled configurations on positions. -/
noncomputable def forgetClass (x : (labelledSystem k Symbol Pos).Classes) :
    LabelledConfiguration Symbol :=
  ((labelledSystem k Symbol Pos).rep x).forget

theorem forgetClass_classOf (C : PlacedLabelledConfiguration Symbol Pos) :
    forgetClass k ((labelledSystem k Symbol Pos).classOf C) = C.forget := by
  obtain ⟨π, hπ⟩ := (labelledSystem k Symbol Pos).classOf_eq_classOf_iff.1
    ((labelledSystem k Symbol Pos).classOf_rep ((labelledSystem k Symbol Pos).classOf C))
  rw [forgetClass, ← hπ, forget_smul]

theorem forgetClass_injective :
    Function.Injective (forgetClass k (Symbol := Symbol) (Pos := Pos)) := by
  intro x y h
  obtain ⟨C, rfl⟩ : ∃ C, (labelledSystem k Symbol Pos).classOf C = x :=
    ⟨_, (labelledSystem k Symbol Pos).classOf_rep x⟩
  obtain ⟨D, rfl⟩ : ∃ D, (labelledSystem k Symbol Pos).classOf D = y :=
    ⟨_, (labelledSystem k Symbol Pos).classOf_rep y⟩
  rw [forgetClass_classOf, forgetClass_classOf] at h
  obtain ⟨π, hπ⟩ := exists_smul_eq_of_forget_eq h
  exact ((labelledSystem k Symbol Pos).classOf_eq_classOf_iff.2 ⟨π, hπ⟩).symm

theorem forgetClass_surjective [Infinite Pos] :
    Function.Surjective (forgetClass k (Symbol := Symbol) (Pos := Pos)) := fun K =>
  let ⟨C, hC⟩ := exists_forget_eq (Pos := Pos) K
  ⟨(labelledSystem k Symbol Pos).classOf C, by rw [forgetClass_classOf, hC]⟩

variable {k} in
/-- A labelled configuration on positions is kept by `cp_{B,R}` of stellar resolution exactly when
its labelled configuration is kept by the requirement projection of Definition 2.10 (ALG-011). -/
theorem kept_forget_iff {R : Set (Label Symbol)} {B : Set Symbol}
    (C : PlacedLabelledConfiguration Symbol Pos) :
    C.forget.Kept R B ↔ (labelledSystem k Symbol Pos).Kept R B C := by
  obtain ⟨L, hL⟩ := C.exists_mk_eq
  have hCpos : C.positions = L.positions := by rw [positions, ← hL]; rfl
  rw [forget_eq_ofFamily C hL, LabelledConfiguration.kept_ofFamily]
  constructor
  · intro h p hp
    exact h ⟨p, by rw [← hCpos]; exact hp⟩
  · intro h p
    exact h p.1 (by show (p : Pos) ∈ C.positions; rw [hCpos]; exact p.2)

variable (Symbol Pos) [Infinite Pos]

/-- **The classes are the labelled configurations** (Paper II at main 0e8f3800, Proposition
3.17(1), ALG-023): the classes of labelled configurations on positions under the permutations of
the positions, with their product, are the labelled configurations of Definition 2.2 (ALG-003),
when there are infinitely many positions. -/
noncomputable def labelledClassMulEquiv :
    (labelledSystem k Symbol Pos).Classes ≃* LabelledConfiguration Symbol where
  toEquiv := Equiv.ofBijective (forgetClass k) ⟨forgetClass_injective k, forgetClass_surjective k⟩
  map_mul' x y := by
    obtain ⟨C, rfl⟩ : ∃ C, (labelledSystem k Symbol Pos).classOf C = x :=
      ⟨_, (labelledSystem k Symbol Pos).classOf_rep x⟩
    obtain ⟨D, hCD, rfl⟩ := (labelledSystem k Symbol Pos).exists_classOf_eq C y
    show forgetClass k ((labelledSystem k Symbol Pos).classOf C *
        (labelledSystem k Symbol Pos).classOf D) =
      forgetClass k ((labelledSystem k Symbol Pos).classOf C) *
        forgetClass k ((labelledSystem k Symbol Pos).classOf D)
    rw [(labelledSystem k Symbol Pos).classOf_mul_classOf hCD, labelledSystem_mul,
      forgetClass_classOf, forgetClass_classOf, forgetClass_classOf, forget_mul hCD]

/-- **Proposition 3.17(1), its algebra is `Λ`** (Paper II at main 0e8f3800, ALG-023): the algebra
of stellar resolution as a linear contraction system, with infinitely many positions, is the
labelled configuration algebra `Λ` of Definition 2.7 (ALG-008). -/
noncomputable def labelledAlgEquiv :
    (labelledSystem k Symbol Pos).ClassAlgebra ≃ₐ[k] LabelledConfigurationAlgebra k Symbol :=
  MonoidAlgebra.domCongr k k (labelledClassMulEquiv k Symbol Pos)

/-- **Proposition 3.17(2), its algebra is `Alg`** (Paper II at main 0e8f3800, ALG-023): the classes
of configurations on positions of the list model, with their product, are the configurations of
the list model, when there are infinitely many positions. -/
noncomputable def listClassMulEquiv :
    (listSystem k Symbol Pos).Classes ≃* Configuration Symbol where
  toEquiv := PlacedConfiguration.classEquiv Symbol Pos
  map_mul' x y := by
    obtain ⟨C, rfl⟩ : ∃ C, (listSystem k Symbol Pos).classOf C = x :=
      ⟨_, (listSystem k Symbol Pos).classOf_rep x⟩
    obtain ⟨D, hCD, rfl⟩ := (listSystem k Symbol Pos).exists_classOf_eq C y
    rw [(listSystem k Symbol Pos).classOf_mul_classOf hCD, listSystem_mul]
    exact PlacedConfiguration.forget_mul hCD

/-- **Proposition 3.17(2), its algebra is `Alg`, as an algebra isomorphism** (Paper II at main
0e8f3800, ALG-023): the algebra of the list model as a linear contraction system, with infinitely
many positions, is the configuration algebra `Alg`. -/
noncomputable def listAlgEquiv :
    (listSystem k Symbol Pos).ClassAlgebra ≃ₐ[k] ConfigurationAlgebra k Symbol :=
  MonoidAlgebra.domCongr k k (listClassMulEquiv k Symbol Pos)

variable {k Symbol Pos}

theorem labelledAlgEquiv_single (C : PlacedLabelledConfiguration Symbol Pos) (a : k) :
    labelledAlgEquiv k Symbol Pos
        (MonoidAlgebra.single ((labelledSystem k Symbol Pos).classOf C) a) =
      MonoidAlgebra.single C.forget a := by
  rw [labelledAlgEquiv, MonoidAlgebra.domCongr_single]
  exact congrArg (MonoidAlgebra.single · a) (forgetClass_classOf k C)

theorem listAlgEquiv_single (C : PlacedConfiguration Symbol Pos) (a : k) :
    listAlgEquiv k Symbol Pos (MonoidAlgebra.single ((listSystem k Symbol Pos).classOf C) a) =
      MonoidAlgebra.single C.forget a := by
  rw [listAlgEquiv, MonoidAlgebra.domCongr_single]
  rfl

theorem listAlgEquiv_toClassAlgebra (w : PlacedConfiguration Symbol Pos →₀ k) :
    listAlgEquiv k Symbol Pos ((listSystem k Symbol Pos).toClassAlgebra w) = forgetLinear k w := by
  induction w using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single C a =>
    rw [(listSystem k Symbol Pos).toClassAlgebra_single, listAlgEquiv_single, forgetLinear_single]

/-- Through `listAlgEquiv`, `D_B` of the list model as a linear contraction system is the
contraction operator of the list model. -/
theorem listAlgEquiv_classContraction (B : Set Symbol)
    (x : (listSystem k Symbol Pos).ClassAlgebra) :
    listAlgEquiv k Symbol Pos ((listSystem k Symbol Pos).classContraction B x) =
      contraction k B (listAlgEquiv k Symbol Pos x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single c a =>
    obtain ⟨C, rfl⟩ : ∃ C, (listSystem k Symbol Pos).classOf C = c :=
      ⟨_, (listSystem k Symbol Pos).classOf_rep c⟩
    have h1 : MonoidAlgebra.single C.forget a = a • MonoidAlgebra.single C.forget (1 : k) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [(listSystem k Symbol Pos).classContraction_single listSystem_natural, map_smul,
      listAlgEquiv_toClassAlgebra, forgetLinear_contraction, listAlgEquiv_single, h1, map_smul]

/-- `Forget` relates the two isomorphisms of Proposition 3.17: forgetting the labels on the algebra
of stellar resolution and then the positions is forgetting the positions and then the labels. -/
theorem forgetLabelsAlg_labelledAlgEquiv (x : (labelledSystem k Symbol Pos).ClassAlgebra) :
    forgetLabelsAlg k Symbol (labelledAlgEquiv k Symbol Pos x) =
      listAlgEquiv k Symbol Pos (forgetLabels k Symbol Pos x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single c a =>
    obtain ⟨C, rfl⟩ : ∃ C, (labelledSystem k Symbol Pos).classOf C = c :=
      ⟨_, (labelledSystem k Symbol Pos).classOf_rep c⟩
    rw [labelledAlgEquiv_single, forgetLabelsAlg_single, forgetLabels_single, listAlgEquiv_single,
      forget_forget]

end Classes

/-! ## Proposition 3.18 on `Λ` -/

section Forget

variable [DecidableEq Pos] [Infinite Pos]

variable (k Symbol Pos) in
/-- **`D_B` on `Λ`** (Paper II at main 0e8f3800, Proposition 3.17(1), ALG-023): the contraction
operator of Definition 3.7 (ALG-015) on the algebra of stellar resolution, carried to `Λ` by
`labelledAlgEquiv`. -/
noncomputable def labelledContraction (B : Set Symbol) :
    Module.End k (LabelledConfigurationAlgebra k Symbol) :=
  (labelledAlgEquiv k Symbol Pos).toLinearEquiv.conj
    ((labelledSystem k Symbol Pos).classContraction B)

theorem labelledContraction_labelledAlgEquiv (B : Set Symbol)
    (y : (labelledSystem k Symbol Pos).ClassAlgebra) :
    labelledContraction k Symbol Pos B (labelledAlgEquiv k Symbol Pos y) =
      labelledAlgEquiv k Symbol Pos ((labelledSystem k Symbol Pos).classContraction B y) := by
  simp [labelledContraction, LinearEquiv.conj_apply]

variable (k Symbol Pos) in
/-- **`cp_{B,R}` on `Λ`** (Paper II at main 0e8f3800, Proposition 3.17(1), ALG-023): the
requirement projection of Definition 3.7 (ALG-015) on the algebra of stellar resolution, carried to
`Λ` by `labelledAlgEquiv`. -/
noncomputable def labelledProjection (R : Set (Label Symbol)) (B : Set Symbol) :
    Module.End k (LabelledConfigurationAlgebra k Symbol) :=
  (labelledAlgEquiv k Symbol Pos).toLinearEquiv.conj
    ((labelledSystem k Symbol Pos).classProject R B).toLinearMap

theorem labelledProjection_labelledAlgEquiv (R : Set (Label Symbol)) (B : Set Symbol)
    (y : (labelledSystem k Symbol Pos).ClassAlgebra) :
    labelledProjection k Symbol Pos R B (labelledAlgEquiv k Symbol Pos y) =
      labelledAlgEquiv k Symbol Pos ((labelledSystem k Symbol Pos).classProject R B y) := by
  simp [labelledProjection, LinearEquiv.conj_apply]

open Classical in
/-- **`cp_{B,R}` on `Λ` is the requirement projection of Definition 2.10** (Paper II at main
0e8f3800, the paragraph after Definition 3.7, ALG-015, and Proposition 3.17(1), ALG-023): it keeps
the labelled configurations with no occurrence required on `B` relative to `R`, and sends the
others to `0`. -/
theorem labelledProjection_single (R : Set (Label Symbol)) (B : Set Symbol)
    (K : LabelledConfiguration Symbol) (a : k) :
    labelledProjection k Symbol Pos R B (MonoidAlgebra.single K a) =
      if K.Kept R B then MonoidAlgebra.single K a else 0 := by
  obtain ⟨C, rfl⟩ := exists_forget_eq (Pos := Pos) K
  rw [← labelledAlgEquiv_single (k := k) C a, labelledProjection_labelledAlgEquiv,
    (labelledSystem k Symbol Pos).classProject_single]
  by_cases h : (labelledSystem k Symbol Pos).Kept R B C
  · rw [ite_eq_left h, ite_eq_left ((kept_forget_iff C).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((kept_forget_iff C).1 h'), map_zero]

/-- **Proposition 3.18, `Forget ∘ D_B = D_B ∘ Forget` on `Λ`** (Paper II at main 0e8f3800,
ALG-024): with `D_B` on `Λ` that of Proposition 3.17(1) and `D_B` on `Alg` the contraction operator
of the list model, with infinitely many positions. -/
theorem forgetLabelsAlg_labelledContraction (B : Set Symbol)
    (x : LabelledConfigurationAlgebra k Symbol) :
    forgetLabelsAlg k Symbol (labelledContraction k Symbol Pos B x) =
      contraction k B (forgetLabelsAlg k Symbol x) := by
  obtain ⟨y, rfl⟩ := (labelledAlgEquiv k Symbol Pos).surjective x
  rw [labelledContraction_labelledAlgEquiv, forgetLabelsAlg_labelledAlgEquiv,
    forgetLabelsAlg_labelledAlgEquiv, forgetLabels_classContraction, listAlgEquiv_classContraction]

/-- **Proposition 3.18, `Forget ∘ D_B = D_B ∘ Forget` on the series over `Λ`** (Paper II at main
0e8f3800, ALG-024): coefficientwise, with infinitely many positions. -/
theorem coefficientwise_forgetLabelsAlg_labelledContraction (B : Set Symbol)
    (F : PowerSeries (LabelledConfigurationAlgebra k Symbol)) :
    PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom
        (coefficientwise (labelledContraction k Symbol Pos B) F) =
      coefficientwise (contraction k B)
        (PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom F) := by
  ext n
  simp only [PowerSeries.coeff_map, coeff_coefficientwise, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, forgetLabelsAlg_labelledContraction]

/-- **Proposition 3.18, the bracket on `Λ`** (Paper II at main 0e8f3800, ALG-024):
`Forget {G, H}_B = {Forget G, Forget H}_B` for all series `G` and `H` over `Λ`, with infinitely
many positions. -/
theorem forgetLabelsAlg_fusionBracket (B : Set Symbol)
    (G H : PowerSeries (LabelledConfigurationAlgebra k Symbol)) :
    PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom
        (fusionBracket (coefficientwise (labelledContraction k Symbol Pos B)) G H) =
      fusionBracket (coefficientwise (contraction k B))
        (PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom G)
        (PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom H) := by
  simp only [fusionBracket, map_sub, map_mul, coefficientwise_forgetLabelsAlg_labelledContraction]

end Forget

end Contraction
