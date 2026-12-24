import TranscendentalSyntaxMathlib.ContractionSystems.OrderTwoOperators
import TranscendentalSyntaxMathlib.ContractionSystems.ContractionOrderTwo
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledContractionSystem

/-!
# Forgetting the labels

Paper II (Algebra) at main 0e8f3800, Lemma 2.6, *Labels and values* (ALG-007), and Proposition
3.18, *Forgetting the labels* (ALG-024), for the two linear contraction systems of Proposition
3.17 (ALG-023): stellar resolution, `labelledSystem k Symbol Pos`, and stellar resolution without
labels, `listSystem k Symbol Pos`. A labelled configuration on positions forgets to the
configuration of its values on the same positions, `PlacedLabelledConfiguration.values`.

* **Lemma 2.6** (`labelledSystem_pair_iff`, `labelledSystem_matching_iff` and
  `PlacedLabelledConfiguration.map_values_contract`): a pair of positions is admissible on `B` and
  solvable exactly when its two values form a solvable pair on `B`; the solvable matchings on `B` of
  a labelled configuration and of its values are the same sets of pairs, with
  `Forget(K/M) = Forget(K)/M`. One direction is (W1): an instance has the sign and the symbol of
  its label (`PlacedConfiguration.LabelledBy.typ_eq`). The other is Fact 2.4(1), complementarity
  descends from instances (`Label.Complementary.of_isInstance`), since a solution of the equation
  of two values is a common instance of their arguments
  (`PlacedConfiguration.complementary_item_of_contract_isSome`).
* **Proposition 3.18 on formal combinations** (`mapDomain_values_contraction`): forgetting the
  labels takes `D_B` of stellar resolution to `D_B` without labels, on every labelled
  configuration on positions. The pairs on `B` of the values that are not admissible are not
  solvable, so they contribute nothing.
* **Proposition 3.18** (`forgetLabels`, `forgetLabels_classContraction`,
  `coefficientwise_forgetLabels_classContraction` and `forgetLabels_fusionBracket`), on the
  algebras of the two systems, with infinitely many positions: `Forget`, the algebra homomorphism
  that sends the class of a labelled configuration to the class of its values, satisfies
  `Forget ∘ D_B = D_B ∘ Forget`, on the algebra and coefficientwise on the series, and
  `Forget {G, H}_B = {Forget G, Forget H}_B` for all series `G` and `H`, with no condition on any
  requirement.

The algebra of `listSystem` is the configuration algebra `Alg`, with its `D_B`
(`classLinearEquiv`, `classLinearEquiv_descend_contraction`,
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ForgetPositions.lean`). Proposition 3.18
is stated here for the algebras of the two systems. On the labelled configuration algebra `Λ` and
the configuration algebra `Alg` of Definition 2.7 (ALG-008) themselves, which Proposition 3.17
identifies with these algebras, it is `forgetLabelsAlg_labelledContraction`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ForgetLabelledPositions.lean`).

The package declarations used are `IsPair`, `IsMatching`, `pairSupport` and `mem_pairSupport`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `pairs`, `mem_pairs`,
`edge`, `edgeSymbol_edge`, `EdgeOn`, `weighted_single`, `selected` and `contraction`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `Classes`, `classOf`,
`rep`, `classOf_rep`, `classOf_eq_classOf_iff`, `classOf_smul`, `exists_classOf_eq`,
`classOf_mul_classOf`, `classOf_one`, `ClassAlgebra`, `toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `classContraction` and
`classContraction_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`);
`fusionBracket` (`TranscendentalSyntaxMathlib/ContractionSystems/OrderTwoOperators.lean`);
`coefficientwise` and `coeff_coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `Complementary`,
`PlacedList.solves_equations_iff`, `PlacedList.eq_of_contractRep_eq_some`,
`PlacedConfiguration.contract` and `PlacedConfiguration.contract_mk`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedContraction.lean`);
`PlacedConfiguration.ind`, `PlacedConfiguration.typ` and `PlacedConfiguration.typ_mk_of_mem`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`); `listSystem`,
`listSystem_contract`, `listSystem_natural`, `optionSingle`, `optionSingle_map` and
`contract_isSome`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ListContractionSystem.lean`);
the labelled configurations on positions
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`);
`labelledSystem`, `labelledSystem_contract` and `labelledSystem_natural`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledContractionSystem.lean`); and
`Item.head` and `Item.arg` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`).
The core declarations used are `Item`, `Literal`, `Literal.Complementary`, `Sign` and
`FiniteUnification.Solves`.
-/

namespace Contraction

open TranscendentalSyntax PowerSeries MultiplicityOperators

universe u v

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]

/-! ## Labels and values -/

theorem Sign.eq_flip_of_ne {s s' : Sign} (h : s ≠ s') : s' = s.flip := by
  cases s <;> cases s' <;> first | exact absurd rfl h | rfl

/-- Complementary literals have complementary heads. -/
theorem Item.Complementary.head {e e' : Item Symbol} (h : Item.Complementary e e') :
    Contraction.Complementary (Item.head e) (Item.head e') := by
  obtain ⟨a, b, rfl, rfl, hs, hf, -⟩ := h
  refine ⟨a.sign, a.symbol, rfl, ?_⟩
  show some (b.sign, b.symbol) = some (a.sign.flip, a.symbol)
  rw [← Sign.eq_flip_of_ne hs, hf]

/-- Complementary labels have complementary heads. -/
theorem Label.Complementary.head {a b : Label Symbol} (h : Label.Complementary a b) :
    Contraction.Complementary a.head b.head := by
  induction a using Label.ind with
  | h e =>
    induction b using Label.ind with
    | h e' => exact Item.Complementary.head h

/-- **Complementarity descends from instances** (Paper II at main 0e8f3800, Fact 2.4(1), ALG-005),
for labels: two labels with complementary instances are complementary. -/
theorem Label.Complementary.of_isInstance {e e' : Item Symbol} {a b : Label Symbol}
    (h : Item.Complementary e e') (ha : Label.IsInstance e a) (hb : Label.IsInstance e' b) :
    Label.Complementary a b := by
  induction a using Label.ind with
  | h e₁ =>
    induction b using Label.ind with
    | h e₂ => exact Item.Complementary.of_isInstance h ha hb

namespace PlacedConfiguration

/-- **(W1)** on positions: at each position, the head of the value is that of its label. -/
theorem LabelledBy.typ_eq {V : PlacedConfiguration Symbol Pos} {ℓ : Pos → Label Symbol}
    (h : V.LabelledBy ℓ) {p : Pos} (hp : p ∈ V.positions) : V.typ p = (ℓ p).head := by
  induction V using PlacedConfiguration.ind with
  | h L =>
    rw [typ_mk_of_mem hp]
    exact Label.IsInstance.head_eq (labelledBy_mk.1 h p hp)

/-- Two positions with complementary heads whose pair can be contracted hold complementary
literals: a solution of the equation of the pair is a common instance of the arguments. -/
theorem complementary_item_of_contract_isSome {L : PlacedList Symbol Pos} {p q : Pos}
    (hp : p ∈ L.positions) (hq : q ∈ L.positions)
    (hc : Complementary ((mk L).typ p) ((mk L).typ q))
    (hs : ((mk L).contract {s(p, q)}).isSome) : Item.Complementary (L.item p) (L.item q) := by
  rw [typ_mk_of_mem hp, typ_mk_of_mem hq] at hc
  obtain ⟨s, f, h₁, h₂⟩ := hc
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 hs
  rw [contract_mk] at hD
  obtain ⟨-, θ, hθ, -⟩ := PlacedList.eq_of_contractRep_eq_some hD
  have he := PlacedList.solves_equations_iff.1 hθ.1 _ (Finset.mem_singleton_self _) p
    (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q)
  cases hLp : L.item p with
  | term t => rw [hLp] at h₁; exact absurd h₁ (Option.some_ne_none _).symm
  | literal a =>
    cases hLq : L.item q with
    | term t => rw [hLq] at h₂; exact absurd h₂ (Option.some_ne_none _).symm
    | literal b =>
      rw [hLp] at h₁ he
      rw [hLq] at h₂ he
      obtain ⟨hsa, hfa⟩ := Prod.mk.inj (Option.some.inj h₁)
      obtain ⟨hsb, hfb⟩ := Prod.mk.inj (Option.some.inj h₂)
      refine ⟨a, b, rfl, rfl, fun hab => ?_, hfa.trans hfb.symm, θ, θ, he⟩
      rw [hsa, hsb] at hab
      cases s <;> exact absurd hab (by decide)

/-- A contraction along a set of pairs gives one along each of its subsets. -/
theorem contract_isSome_of_subset {V : PlacedConfiguration Symbol Pos} {N N' : Finset (Sym2 Pos)}
    (hN : N' ⊆ N) (h : (V.contract N).isSome) : (V.contract N').isSome := by
  induction V using PlacedConfiguration.ind with
  | h L =>
    obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 h
    rw [contract_mk] at hD
    obtain ⟨hsub, θ, hθ, -⟩ := PlacedList.eq_of_contractRep_eq_some hD
    refine contract_isSome (fun r hr => hsub ?_) (ρ := θ)
      (PlacedList.solves_equations_iff.2 fun P hP =>
        PlacedList.solves_equations_iff.1 hθ.1 P (hN hP))
    obtain ⟨P, hP, hrP⟩ := mem_pairSupport.1 hr
    exact mem_pairSupport.2 ⟨P, hN hP, hrP⟩

/-- With its labels, a pair of the values that can be contracted is a pair of complementary
labels. -/
theorem LabelledBy.complementary_of_contract_isSome {V : PlacedConfiguration Symbol Pos}
    {ℓ : Pos → Label Symbol} (h : V.LabelledBy ℓ) {p q : Pos} (hp : p ∈ V.positions)
    (hq : q ∈ V.positions) (hc : Complementary (V.typ p) (V.typ q))
    (hs : (V.contract {s(p, q)}).isSome) : Label.Complementary (ℓ p) (ℓ q) := by
  induction V using PlacedConfiguration.ind with
  | h L =>
    exact Label.Complementary.of_isInstance (complementary_item_of_contract_isSome hp hq hc hs)
      (labelledBy_mk.1 h p hp) (labelledBy_mk.1 h q hq)

end PlacedConfiguration

namespace PlacedLabelledConfiguration

theorem typ_values {C : PlacedLabelledConfiguration Symbol Pos} {p : Pos} (hp : p ∈ C.positions) :
    C.values.typ p = (C.label p).head :=
  C.labelledBy.typ_eq hp

theorem contract_isSome_iff {C : PlacedLabelledConfiguration Symbol Pos} {N : Finset (Sym2 Pos)} :
    (C.contract N).isSome ↔ (C.values.contract N).isSome := by
  rw [← map_values_contract, Option.isSome_map]

end PlacedLabelledConfiguration

open PlacedLabelledConfiguration

/-- A pair of complementary labels is a pair of the values. -/
theorem listSystem_isPair_of_labelledSystem_isPair {C : PlacedLabelledConfiguration Symbol Pos}
    {P : Sym2 Pos} (h : (labelledSystem k Symbol Pos).IsPair C P) :
    (listSystem k Symbol Pos).IsPair C.values P :=
  ⟨h.1, h.2.1, fun p hp q hq hpq => by
    show Contraction.Complementary (C.values.typ p) (C.values.typ q)
    rw [typ_values (h.2.1 p hp), typ_values (h.2.1 q hq)]
    exact Label.Complementary.head (h.2.2 p hp q hq hpq)⟩

/-- A pair of the values that can be contracted is a pair of complementary labels. -/
theorem labelledSystem_isPair_of_listSystem_isPair {C : PlacedLabelledConfiguration Symbol Pos}
    {P : Sym2 Pos} (h : (listSystem k Symbol Pos).IsPair C.values P)
    (hs : (C.values.contract {P}).isSome) : (labelledSystem k Symbol Pos).IsPair C P :=
  ⟨h.1, h.2.1, fun p hp q hq hpq => by
    have hP : P = s(p, q) := (Sym2.mem_and_mem_iff hpq).1 ⟨hp, hq⟩
    rw [hP] at hs
    exact C.labelledBy.complementary_of_contract_isSome (h.2.1 p hp) (h.2.1 q hq)
      (h.2.2 p hp q hq hpq) hs⟩

/-- A pair of complementary labels is on `B` exactly when it is on `B` as a pair of the values. -/
theorem labelledSystem_edgeOn_iff {C : PlacedLabelledConfiguration Symbol Pos} {P : Sym2 Pos}
    (h : (labelledSystem k Symbol Pos).IsPair C P) {B : Set Symbol} :
    (labelledSystem k Symbol Pos).EdgeOn B ((labelledSystem k Symbol Pos).edge C P) ↔
      (listSystem k Symbol Pos).EdgeOn B ((listSystem k Symbol Pos).edge C.values P) := by
  obtain ⟨p, hp⟩ : ∃ p, p ∈ P := ⟨P.out.1, Sym2.out_fst_mem P⟩
  have hsym : (labelledSystem k Symbol Pos).edgeSymbol ((labelledSystem k Symbol Pos).edge C P) =
      (listSystem k Symbol Pos).edgeSymbol ((listSystem k Symbol Pos).edge C.values P) := by
    rw [(labelledSystem k Symbol Pos).edgeSymbol_edge h hp,
      (listSystem k Symbol Pos).edgeSymbol_edge (listSystem_isPair_of_labelledSystem_isPair h) hp]
    show (C.label p).head.map Prod.snd = (C.values.typ p).map Prod.snd
    rw [typ_values (h.2.1 p hp)]
  simp only [LinearContractionSystem.EdgeOn, hsym]

/-- **Lemma 2.6, one pair** (Paper II at main 0e8f3800, ALG-007): a pair of positions of a
labelled configuration is admissible on `B` and solvable exactly when its two values form a
solvable pair on `B`. -/
theorem labelledSystem_pair_iff {C : PlacedLabelledConfiguration Symbol Pos} {P : Sym2 Pos}
    {B : Set Symbol} :
    ((labelledSystem k Symbol Pos).IsPair C P ∧
        (labelledSystem k Symbol Pos).EdgeOn B ((labelledSystem k Symbol Pos).edge C P) ∧
        (C.contract {P}).isSome) ↔
      ((listSystem k Symbol Pos).IsPair C.values P ∧
        (listSystem k Symbol Pos).EdgeOn B ((listSystem k Symbol Pos).edge C.values P) ∧
        (C.values.contract {P}).isSome) := by
  rw [contract_isSome_iff]
  constructor
  · rintro ⟨hP, hB, hs⟩
    exact ⟨listSystem_isPair_of_labelledSystem_isPair hP, (labelledSystem_edgeOn_iff hP).1 hB, hs⟩
  · rintro ⟨hP, hB, hs⟩
    have hP' := labelledSystem_isPair_of_listSystem_isPair hP hs
    exact ⟨hP', (labelledSystem_edgeOn_iff hP').2 hB, hs⟩

/-- **Lemma 2.6, matchings** (Paper II at main 0e8f3800, ALG-007): the solvable matchings on `B`
of a labelled configuration and of its values are the same sets of pairs of positions; for each
of them `Forget(K/M) = Forget(K)/M` (`PlacedLabelledConfiguration.map_values_contract`). -/
theorem labelledSystem_matching_iff {C : PlacedLabelledConfiguration Symbol Pos}
    {N : Finset (Sym2 Pos)} {B : Set Symbol} :
    ((labelledSystem k Symbol Pos).IsMatching C N ∧
        (∀ P ∈ N, (labelledSystem k Symbol Pos).EdgeOn B ((labelledSystem k Symbol Pos).edge C P)) ∧
        (C.contract N).isSome) ↔
      ((listSystem k Symbol Pos).IsMatching C.values N ∧
        (∀ P ∈ N, (listSystem k Symbol Pos).EdgeOn B ((listSystem k Symbol Pos).edge C.values P)) ∧
        (C.values.contract N).isSome) := by
  rw [contract_isSome_iff]
  constructor
  · rintro ⟨⟨hN, hd⟩, hB, hs⟩
    exact ⟨⟨fun P hP => listSystem_isPair_of_labelledSystem_isPair (hN P hP), hd⟩,
      fun P hP => (labelledSystem_edgeOn_iff (hN P hP)).1 (hB P hP), hs⟩
  · rintro ⟨⟨hN, hd⟩, hB, hs⟩
    have hN' : ∀ P ∈ N, (labelledSystem k Symbol Pos).IsPair C P := fun P hP =>
      labelledSystem_isPair_of_listSystem_isPair (hN P hP)
        (PlacedConfiguration.contract_isSome_of_subset (Finset.singleton_subset_iff.2 hP) hs)
    exact ⟨⟨hN', hd⟩, fun P hP => (labelledSystem_edgeOn_iff (hN' P hP)).2 (hB P hP), hs⟩

/-! ## Forgetting the labels on formal combinations -/

/-- **Proposition 3.18 on formal combinations** (Paper II at main 0e8f3800, ALG-024): forgetting
the labels of the configurations takes `D_B` of stellar resolution to `D_B` without labels. -/
theorem mapDomain_values_contraction (B : Set Symbol) (C : PlacedLabelledConfiguration Symbol Pos) :
    Finsupp.mapDomain values
        ((labelledSystem k Symbol Pos).contraction B (Finsupp.single C 1)) =
      (listSystem k Symbol Pos).contraction B (Finsupp.single C.values 1) := by
  simp only [LinearContractionSystem.contraction, LinearContractionSystem.selected,
    LinearContractionSystem.weighted_single, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul,
    labelledSystem_contract, listSystem_contract]
  simp only [← optionSingle_map, map_values_contract]
  refine Finset.sum_subset_zero_on_sdiff (fun P hP => ?_) (fun P hP => ?_) (fun P hP => ?_)
  · exact (listSystem k Symbol Pos).mem_pairs.2
      (listSystem_isPair_of_labelledSystem_isPair ((labelledSystem k Symbol Pos).mem_pairs.1 hP))
  · obtain ⟨hP, hPn⟩ := Finset.mem_sdiff.1 hP
    by_cases hB : (listSystem k Symbol Pos).EdgeOn B ((listSystem k Symbol Pos).edge C.values P)
    · cases hs : C.values.contract {P} with
      | none => rw [optionSingle_none, smul_zero]
      | some D =>
        exact absurd ((labelledSystem k Symbol Pos).mem_pairs.2
          (labelledSystem_isPair_of_listSystem_isPair ((listSystem k Symbol Pos).mem_pairs.1 hP)
            (by rw [hs]; rfl))) hPn
    · rw [Set.indicator_of_notMem (s := {e | (listSystem k Symbol Pos).EdgeOn B e}) hB, zero_smul]
  · have h := labelledSystem_edgeOn_iff ((labelledSystem k Symbol Pos).mem_pairs.1 hP) (B := B)
    by_cases hB : (labelledSystem k Symbol Pos).EdgeOn B ((labelledSystem k Symbol Pos).edge C P)
    · rw [Set.indicator_of_mem (s := {e | (labelledSystem k Symbol Pos).EdgeOn B e}) hB,
        Set.indicator_of_mem (s := {e | (listSystem k Symbol Pos).EdgeOn B e}) (h.1 hB),
        Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (s := {e | (labelledSystem k Symbol Pos).EdgeOn B e}) hB,
        Set.indicator_of_notMem (s := {e | (listSystem k Symbol Pos).EdgeOn B e})
          fun h' => hB (h.2 h')]

/-! ## Forgetting the labels on the algebras -/

variable [Infinite Pos]

variable (k Symbol Pos) in
/-- Forgetting the labels on classes: the class of a labelled configuration goes to the class of
its values. -/
noncomputable def forgetLabelsClass :
    (labelledSystem k Symbol Pos).Classes →* (listSystem k Symbol Pos).Classes where
  toFun x := (listSystem k Symbol Pos).classOf ((labelledSystem k Symbol Pos).rep x).values
  map_one' := by
    obtain ⟨π, hπ⟩ := (labelledSystem k Symbol Pos).classOf_eq_classOf_iff.1
      ((labelledSystem k Symbol Pos).classOf_rep ((labelledSystem k Symbol Pos).classOf 1))
    show (listSystem k Symbol Pos).classOf ((labelledSystem k Symbol Pos).rep
      ((labelledSystem k Symbol Pos).classOf 1)).values = (listSystem k Symbol Pos).classOf 1
    rw [← hπ, smul_values, (listSystem k Symbol Pos).classOf_smul, one_values]
  map_mul' x y := by
    obtain ⟨C, rfl⟩ : ∃ C, (labelledSystem k Symbol Pos).classOf C = x :=
      ⟨_, (labelledSystem k Symbol Pos).classOf_rep x⟩
    obtain ⟨D, hCD, rfl⟩ := (labelledSystem k Symbol Pos).exists_classOf_eq C y
    have key : ∀ E : PlacedLabelledConfiguration Symbol Pos,
        (listSystem k Symbol Pos).classOf ((labelledSystem k Symbol Pos).rep
          ((labelledSystem k Symbol Pos).classOf E)).values =
          (listSystem k Symbol Pos).classOf E.values := fun E => by
      obtain ⟨π, hπ⟩ := (labelledSystem k Symbol Pos).classOf_eq_classOf_iff.1
        ((labelledSystem k Symbol Pos).classOf_rep ((labelledSystem k Symbol Pos).classOf E))
      rw [← hπ, smul_values, (listSystem k Symbol Pos).classOf_smul]
    rw [(labelledSystem k Symbol Pos).classOf_mul_classOf hCD, key, key, key]
    exact ((listSystem k Symbol Pos).classOf_mul_classOf (C := C.values) (D := D.values) hCD).symm

theorem forgetLabelsClass_classOf (C : PlacedLabelledConfiguration Symbol Pos) :
    forgetLabelsClass k Symbol Pos ((labelledSystem k Symbol Pos).classOf C) =
      (listSystem k Symbol Pos).classOf C.values := by
  obtain ⟨π, hπ⟩ := (labelledSystem k Symbol Pos).classOf_eq_classOf_iff.1
    ((labelledSystem k Symbol Pos).classOf_rep ((labelledSystem k Symbol Pos).classOf C))
  show (listSystem k Symbol Pos).classOf ((labelledSystem k Symbol Pos).rep
    ((labelledSystem k Symbol Pos).classOf C)).values = _
  rw [← hπ, smul_values, (listSystem k Symbol Pos).classOf_smul]

variable (k Symbol Pos) in
/-- **Forgetting the labels** (Paper II at main 0e8f3800, Definition 2.7, ALG-008), on the algebras
of the two systems of Proposition 3.17: the algebra homomorphism that sends the class of a labelled
configuration to the class of its values (Proposition 2.8, ALG-009: `Forget` is an algebra
homomorphism). -/
noncomputable def forgetLabels :
    (labelledSystem k Symbol Pos).ClassAlgebra →ₐ[k] (listSystem k Symbol Pos).ClassAlgebra :=
  MonoidAlgebra.mapDomainAlgHom k k (forgetLabelsClass k Symbol Pos)

theorem forgetLabels_single (C : PlacedLabelledConfiguration Symbol Pos) (a : k) :
    forgetLabels k Symbol Pos (MonoidAlgebra.single ((labelledSystem k Symbol Pos).classOf C) a) =
      MonoidAlgebra.single ((listSystem k Symbol Pos).classOf C.values) a := by
  rw [forgetLabels, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
    forgetLabelsClass_classOf]

theorem forgetLabels_toClassAlgebra (w : PlacedLabelledConfiguration Symbol Pos →₀ k) :
    forgetLabels k Symbol Pos ((labelledSystem k Symbol Pos).toClassAlgebra w) =
      (listSystem k Symbol Pos).toClassAlgebra (Finsupp.mapDomain values w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.mapDomain_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, Finsupp.mapDomain_add, map_add]
  | single C a =>
    rw [LinearContractionSystem.toClassAlgebra_single, forgetLabels_single,
      Finsupp.mapDomain_single, LinearContractionSystem.toClassAlgebra_single]

/-- **Proposition 3.18, `Forget ∘ D_B = D_B ∘ Forget`** (Paper II at main 0e8f3800, ALG-024), on the
algebras of the two systems of Proposition 3.17, with infinitely many positions. -/
theorem forgetLabels_classContraction (B : Set Symbol)
    (x : (labelledSystem k Symbol Pos).ClassAlgebra) :
    forgetLabels k Symbol Pos ((labelledSystem k Symbol Pos).classContraction B x) =
      (listSystem k Symbol Pos).classContraction B (forgetLabels k Symbol Pos x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single c a =>
    obtain ⟨C, rfl⟩ : ∃ C, (labelledSystem k Symbol Pos).classOf C = c :=
      ⟨_, (labelledSystem k Symbol Pos).classOf_rep c⟩
    rw [(labelledSystem k Symbol Pos).classContraction_single labelledSystem_natural, map_smul,
      forgetLabels_toClassAlgebra, mapDomain_values_contraction, forgetLabels_single,
      (listSystem k Symbol Pos).classContraction_single listSystem_natural]

/-- **Proposition 3.18, `Forget ∘ D_B = D_B ∘ Forget` on the series** (Paper II at main 0e8f3800,
ALG-024): coefficientwise, on the series over the algebras of the two systems of Proposition 3.17,
with infinitely many positions. -/
theorem coefficientwise_forgetLabels_classContraction (B : Set Symbol)
    (F : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra) :
    PowerSeries.map (forgetLabels k Symbol Pos).toRingHom
        (coefficientwise ((labelledSystem k Symbol Pos).classContraction B) F) =
      coefficientwise ((listSystem k Symbol Pos).classContraction B)
        (PowerSeries.map (forgetLabels k Symbol Pos).toRingHom F) := by
  ext n
  simp only [PowerSeries.coeff_map, coeff_coefficientwise, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, forgetLabels_classContraction]

/-- **Proposition 3.18, the bracket** (Paper II at main 0e8f3800, ALG-024):
`Forget {G, H}_B = {Forget G, Forget H}_B` for all series `G` and `H` over the algebra of stellar
resolution, with infinitely many positions. -/
theorem forgetLabels_fusionBracket (B : Set Symbol)
    (G H : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra) :
    PowerSeries.map (forgetLabels k Symbol Pos).toRingHom
        (fusionBracket (coefficientwise ((labelledSystem k Symbol Pos).classContraction B)) G H) =
      fusionBracket (coefficientwise ((listSystem k Symbol Pos).classContraction B))
        (PowerSeries.map (forgetLabels k Symbol Pos).toRingHom G)
        (PowerSeries.map (forgetLabels k Symbol Pos).toRingHom H) := by
  simp only [fusionBracket, map_sub, map_mul, coefficientwise_forgetLabels_classContraction]

end Contraction
