import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Expectation
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ListContractionSystem

/-!
# Forgetting the positions

Paper II (Algebra) at main bf83d994, Proposition 3.11(2) (ALG-023): the algebra of the list model
as a linear contraction system (`listSystem`) is the configuration algebra `Alg` of the list model,
and at the requirement set of all types its requirement projection, contraction operator and
expectation are those of the list model, when there are infinitely many positions.

* `PlacedConfiguration.forget`: a configuration on positions forgets to a configuration of the list
  model, a list up to variants. Permuting the positions does not change it (`forget_smul`); it
  sends `1` to `1` (`forget_one`) and the product on disjoint positions to the product
  (`forget_mul`). Two configurations with one image differ by a permutation of the positions
  (`exists_smul_eq_of_forget_eq`), and when there are infinitely many positions every configuration
  of the list model is an image (`exists_forget_eq`).
* `classEquiv`: with infinitely many positions, the classes under the permutations of the positions
  are the configurations of the list model, and `classLinearEquiv`: their formal combinations are
  the configuration algebra. `forgetLinear` forgets the positions on formal combinations, and
  `classLinearEquiv_descend` carries an operator that commutes with the permutations and agrees on
  each configuration with an operator of the list model to that operator on the classes.
* At the requirement set of all types: `cp_{B,Types}` is the closure `π_B` (`kept_univ_iff`,
  `forgetLinear_project_univ`); `D_B` is the contraction operator of the list model
  (`forgetLinear_contraction`); and `E_{(τ,B),Types}` is `E_B = π_B e^{D_B}` for every `τ`
  (`listSystem_expectation_univ`, `forgetLinear_expectation_univ`,
  `classLinearEquiv_classExpectation_univ`).
* Results of the list model from the theory of contraction systems, with the positions in `ℕ`:
  the contraction paper at a38b294d, Theorem 5.3(3), `E_{B'} E_B = E_{B ∪ B'}`, from Theorem 5.6
  (ALG-047) (`expectationMap_mul_of_listSystem`); its Proposition 4.6(1) and (2)
  (`contraction_comm_of_listSystem`, from `weighted_comm`, and
  `closure_comp_contraction_of_listSystem`, from `project_weighted_comm`); and the local
  nilpotence of `D_A` stated after its Definition 4.1
  (`locallyNilpotent_contraction_of_listSystem`, from `locallyNilpotent_weighted`).
* `locExp_intertwine`: a linear map that intertwines two locally nilpotent operators intertwines
  their exponentials.

The package declarations used are `pairSupport` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`);
`Kept`, `project`, `project_single_of_kept`, `project_single_of_not_kept`, `contraction`,
`selected`, `weighted_single`, `pairs`, `mem_pairs`, `edge`, `EdgeOn`, `edgeSymbol_edge`,
`sym_eq_of_edgeSymbol_eq_some`, `free`, `freeWeight`, `expectation`,
`contraction_eq_forced_add_free`, `pairSupport_singleton`, `weighted_comm`,
`project_weighted_comm` and `locallyNilpotent_weighted`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `IsFree`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `Orbits`,
`toOrbits`, `toOrbits_single`, `toOrbits_surjective`, `Equivariant`, `descend`,
`descend_toOrbits`, `equivariant_locExp`, `commute_descend`, `locallyNilpotent_descend`,
`weighted_equivariant`, `project_equivariant` and `classExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `LocallyNilpotent`,
`LocallyNilpotent.add`, `locExp`, `locExp_apply` and `expSum`
(`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`); the configurations on positions, their
contraction and `listSystem` with `listSystem_contract`, `listSystem_typesKept`,
`listSystem_natural`, `listSystem_staged`, `listSystem_classExpectation_mul_classExpectation`
and `optionSingle`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`,
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedContraction.lean` and
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ListContractionSystem.lean`);
`Configuration`, `Configuration.ofFamily`, `ofFamily_rename`, `ofFamily_comp_equiv`,
`ofFamily_eq_ofFamily_iff`, `exists_ofFamily`, `ofFamily_sum_elim`, `ofFamily_fin` and
`one_def` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Configuration.lean`);
`IsPair`, `equations`, `solves_equations_iff`, `unifierOf`, `principal_unifierOf`, `support`,
`mem_support_singleton`, `residual`, `residual_eq`, `isLiteralOn_iff_head` and `Item.head`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`); `ConfigurationAlgebra`,
`Configuration.Free`, `free_ofFamily` and `closure_single`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Algebra.lean`); `solvablePairs`,
`mem_solvablePairs`, `pairSum`, `contraction`, `contraction_ofFamily`, `closureMap` and
`locallyNilpotent_contraction`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Operator.lean`); and `expectationMap`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Expectation.lean`). The core
declarations used are `Item`, `Term.var`, `Sign`, `FiniteUnification.Solves` and `Principal`.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification

universe u v

variable {Symbol : Type u} {Pos : Type v}

/-! ## Forgetting the positions -/

namespace PlacedList

/-- The items of a list on positions, indexed by its positions. -/
def family (L : PlacedList Symbol Pos) : {p // p ∈ L.positions} → Item Symbol :=
  fun p => L.item p

/-- The configuration of the list model that a list on positions represents: its items, with the
positions forgotten. -/
noncomputable def toConfiguration (L : PlacedList Symbol Pos) : Configuration Symbol :=
  Configuration.ofFamily L.family

theorem toConfiguration_eq_of_variant {L L' : PlacedList Symbol Pos} (h : Variant L L') :
    L.toConfiguration = L'.toConfiguration := by
  obtain ⟨hpos, σ, hσ⟩ := h
  let β : {p // p ∈ L.positions} ≃ {p // p ∈ L'.positions} :=
    Equiv.subtypeEquivRight fun p => by rw [hpos]
  rw [toConfiguration, toConfiguration, ← Configuration.ofFamily_rename σ L.family,
    ← Configuration.ofFamily_comp_equiv β L'.family]
  congr 1
  funext p
  exact (hσ p.1 p.2).symm

end PlacedList

namespace PlacedConfiguration

/-- **Forgetting the positions**: the configuration of the list model, a list up to variants, of a
configuration on positions. -/
noncomputable def forget (C : PlacedConfiguration Symbol Pos) : Configuration Symbol :=
  Quotient.liftOn C PlacedList.toConfiguration fun _ _ h =>
    PlacedList.toConfiguration_eq_of_variant h

theorem forget_mk (L : PlacedList Symbol Pos) : (mk L).forget = L.toConfiguration := rfl

/-- Permuting the positions does not change the configuration. -/
theorem forget_smul (π : Equiv.Perm Pos) (C : PlacedConfiguration Symbol Pos) :
    (π • C).forget = C.forget := by
  induction C using ind with
  | h L =>
    rw [smul_mk, forget_mk, forget_mk]
    let β : {p // p ∈ L.positions} ≃ {p // p ∈ (L.transport π).positions} :=
      Equiv.subtypeEquiv π fun p => by
        rw [PlacedList.mem_transport_positions, Equiv.symm_apply_apply]
    rw [PlacedList.toConfiguration, PlacedList.toConfiguration,
      ← Configuration.ofFamily_comp_equiv β]
    congr 1
    funext p
    show L.item (π.symm (π p.1)) = L.item p.1
    rw [Equiv.symm_apply_apply]

/-- Every configuration of the list model has positions, when there are infinitely many. -/
theorem exists_forget_eq [Infinite Pos] (D : Configuration Symbol) :
    ∃ C : PlacedConfiguration Symbol Pos, C.forget = D := by
  obtain ⟨n, e, rfl⟩ := Configuration.exists_ofFamily D
  let ι : Fin n ↪ Pos := Fin.valEmbedding.trans (Infinite.natEmbedding Pos)
  obtain ⟨L, hpos, hitem⟩ : ∃ L : PlacedList Symbol Pos,
      L.positions = Finset.univ.map ι ∧ ∀ i, L.item (ι i) = e i :=
    ⟨⟨_, Function.extend ι e fun _ => .term (.var 0)⟩, rfl,
      fun i => by dsimp only; exact ι.injective.extend_apply e _ i⟩
  refine ⟨mk L, ?_⟩
  have hmem : ∀ i, ι i ∈ L.positions := fun i => by
    rw [hpos]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  let β : Fin n ≃ {p // p ∈ L.positions} :=
    Equiv.ofBijective (fun i => ⟨ι i, hmem i⟩)
      ⟨fun i j hij => ι.injective (congrArg Subtype.val hij), fun p => by
        have hp : (p : Pos) ∈ Finset.univ.map ι := by
          rw [← hpos]
          exact p.2
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hp
        exact ⟨i, Subtype.ext hi⟩⟩
  rw [forget_mk, PlacedList.toConfiguration, ← Configuration.ofFamily_comp_equiv β]
  congr 1
  funext i
  exact hitem i

/-- The configuration on no position is the unit. -/
theorem forget_one : (1 : PlacedConfiguration Symbol Pos).forget = 1 := by
  have h : ∀ p : {p : Pos // p ∈ (∅ : Finset Pos)}, False := fun p => Finset.notMem_empty _ p.2
  let β : {p : Pos // p ∈ (∅ : Finset Pos)} ≃ Fin ([] : List (Item Symbol)).length :=
    ⟨fun p => (h p).elim, fun i => i.elim0, fun p => (h p).elim, fun i => i.elim0⟩
  show Configuration.ofFamily
    (PlacedList.family (⟨∅, fun _ => .term (.var 0)⟩ : PlacedList Symbol Pos)) = 1
  rw [Configuration.one_def, ← Configuration.ofFamily_fin []]
  exact Configuration.ofFamily_eq_ofFamily_iff.2 ⟨β, 1, fun p => (h p).elim⟩

/-! ## Classes -/

/-- The configuration of the list model of a class of configurations on positions. -/
noncomputable def forgetClass (c : Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos)) :
    Configuration Symbol :=
  Quotient.liftOn' c forget fun C C' h => by
    obtain ⟨π, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    exact forget_smul π C'

theorem forgetClass_mk (C : PlacedConfiguration Symbol Pos) :
    forgetClass (Quotient.mk'' C : Orbits (Equiv.Perm Pos) _) = C.forget := rfl

theorem forgetClass_surjective [Infinite Pos] :
    Function.Surjective (forgetClass (Symbol := Symbol) (Pos := Pos)) := fun D =>
  let ⟨C, hC⟩ := exists_forget_eq D
  ⟨Quotient.mk'' C, hC⟩

/-- Two configurations on positions with one configuration of the list model differ by a
permutation of the positions. -/
theorem exists_smul_eq_of_forget_eq {C C' : PlacedConfiguration Symbol Pos}
    (h : C.forget = C'.forget) : ∃ π : Equiv.Perm Pos, π • C = C' := by
  classical
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L' =>
      obtain ⟨β, σ, hβ⟩ := Configuration.ofFamily_eq_ofFamily_iff.1 h
      have : Finite {x | x ∈ L.positions} := L.positions.finite_toSet.to_subtype
      refine ⟨β.extendSubtype, ?_⟩
      rw [smul_mk]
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
      refine mk_eq_mk.2 ⟨hpos, σ, fun p hp => ?_⟩
      have hp' : β.extendSubtype.symm p ∈ L.positions := PlacedList.mem_transport_positions.1 hp
      have hβp : (β ⟨_, hp'⟩ : Pos) = p := by
        rw [← β.extendSubtype_apply_of_mem _ hp', Equiv.apply_symm_apply]
      have := hβ ⟨_, hp'⟩
      simp only [PlacedList.family, hβp] at this
      exact this

theorem forgetClass_injective :
    Function.Injective (forgetClass (Symbol := Symbol) (Pos := Pos)) := by
  intro c c' h
  induction c using Quotient.inductionOn with
  | h C =>
    induction c' using Quotient.inductionOn with
    | h C' =>
      obtain ⟨π, hπ⟩ := exists_smul_eq_of_forget_eq h
      exact (Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨π, hπ⟩))).symm

variable (Symbol Pos) in
/-- **The classes are the configurations of the list model**, when there are infinitely many
positions. -/
noncomputable def classEquiv [Infinite Pos] :
    Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) ≃ Configuration Symbol :=
  Equiv.ofBijective forgetClass ⟨forgetClass_injective, forgetClass_surjective⟩

variable [DecidableEq Pos]

/-- On disjoint positions, the product of configurations on positions is the product of the list
model. -/
theorem forget_mul {C C' : PlacedConfiguration Symbol Pos}
    (hd : Disjoint C.positions C'.positions) : (C * C').forget = C.forget * C'.forget := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L₀ =>
      obtain ⟨L', hL', hap⟩ := exists_apart L L₀
      rw [← hL'] at hd ⊢
      have hd' : Disjoint L.positions L'.positions := hd
      rw [mk_mul_mk_of_apart hap]
      simp only [forget_mk, PlacedList.toConfiguration]
      rw [← Configuration.ofFamily_sum_elim fun x ⟨p, hx⟩ ⟨q, hx'⟩ =>
          hap p.1 p.2 q.1 q.2 x hx hx']
      refine (Configuration.ofFamily_comp_equiv (Equiv.Finset.union _ _ hd')
        (L.glue L').family).symm.trans ?_
      congr 1
      funext s
      rcases s with p | p
      · show (L.glue L').item p.1 = L.item p.1
        simp only [PlacedList.glue, p.2, ↓reduceIte]
      · show (L.glue L').item p.1 = L'.item p.1
        simp only [PlacedList.glue, Finset.disjoint_right.1 hd' p.2, ↓reduceIte]

end PlacedConfiguration

/-! ## Formal combinations -/

open PlacedConfiguration

/-- **The algebra of the list model is the configuration algebra**: the formal combinations of the
classes are the formal combinations of the configurations of the list model, when there are
infinitely many positions. -/
noncomputable def classLinearEquiv (k : Type*) [Field k] (Symbol : Type u) (Pos : Type v)
    [Infinite Pos] :
    (Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) →₀ k) ≃ₗ[k]
      ConfigurationAlgebra k Symbol :=
  (Finsupp.domLCongr (classEquiv Symbol Pos)).trans (MonoidAlgebra.coeffLinearEquiv k).symm

section Linear

variable (k : Type*) [Field k]

/-- Forgetting the positions on formal combinations. -/
noncomputable def forgetLinear :
    (PlacedConfiguration Symbol Pos →₀ k) →ₗ[k] ConfigurationAlgebra k Symbol :=
  (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ Finsupp.lmapDomain k k forget

theorem forgetLinear_single (C : PlacedConfiguration Symbol Pos) (a : k) :
    forgetLinear k (Finsupp.single C a) = MonoidAlgebra.single C.forget a := by
  simp [forgetLinear]

variable {k} in
theorem forgetLinear_comp {T : Module.End k (PlacedConfiguration Symbol Pos →₀ k)}
    {T' : Module.End k (ConfigurationAlgebra k Symbol)}
    (h : ∀ C, forgetLinear k (T (Finsupp.single C 1)) = T' (MonoidAlgebra.single C.forget 1)) :
    forgetLinear k ∘ₗ T = T' ∘ₗ forgetLinear k := by
  refine Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [h, forgetLinear_single]

theorem classLinearEquiv_toOrbits [Infinite Pos] (w : PlacedConfiguration Symbol Pos →₀ k) :
    classLinearEquiv k Symbol Pos (toOrbits w) = forgetLinear k w := by
  suffices h : (classLinearEquiv k Symbol Pos).toLinearMap ∘ₗ toOrbits = forgetLinear k from
    LinearMap.congr_fun h w
  refine Finsupp.lhom_ext fun C a => ?_
  simp [classLinearEquiv, forgetLinear, toOrbits_single]
  rfl

variable {k}

/-- An operator on configurations on positions that commutes with transport and matches an
operator on the configuration algebra on each configuration induces it on the classes. -/
theorem classLinearEquiv_descend [Infinite Pos]
    {T : Module.End k (PlacedConfiguration Symbol Pos →₀ k)}
    {T' : Module.End k (ConfigurationAlgebra k Symbol)} (hT : Equivariant (Equiv.Perm Pos) T)
    (h : ∀ C, forgetLinear k (T (Finsupp.single C 1)) = T' (MonoidAlgebra.single C.forget 1))
    (x : Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) →₀ k) :
    classLinearEquiv k Symbol Pos (descend (Equiv.Perm Pos) T x) =
      T' (classLinearEquiv k Symbol Pos x) := by
  obtain ⟨w, rfl⟩ := toOrbits_surjective (k := k) (G := Equiv.Perm Pos) x
  rw [descend_toOrbits hT, classLinearEquiv_toOrbits, classLinearEquiv_toOrbits]
  exact LinearMap.congr_fun (forgetLinear_comp h) w

end Linear

/-! ## The requirement projection at all types is the closure -/

section Closure

variable {k : Type*} [Field k] [DecidableEq Pos]

theorem kept_univ_iff (B : Set Symbol) (C : PlacedConfiguration Symbol Pos) :
    (listSystem k Symbol Pos).Kept Set.univ B C ↔ C.forget.Free B := by
  induction C using ind with
  | h L =>
    rw [forget_mk, PlacedList.toConfiguration, Configuration.free_ofFamily]
    constructor
    · intro h p hp
      obtain ⟨s, f, hhead, hf⟩ := isLiteralOn_iff_head.1 hp
      refine h p.1 p.2 ⟨Set.mem_univ _, f, hf, ?_⟩
      show Option.map Prod.snd ((mk L).typ p.1) = some f
      rw [typ_mk_of_mem p.2]
      exact congrArg (Option.map Prod.snd) hhead
    · rintro h p hp ⟨-, f, hf, hsym⟩
      have hsym' : Option.map Prod.snd ((mk L).typ p) = some f := hsym
      rw [typ_mk_of_mem hp] at hsym'
      obtain ⟨⟨s, f'⟩, hhead, rfl⟩ := Option.map_eq_some_iff.1 hsym'
      exact h ⟨p, hp⟩ (isLiteralOn_iff_head.2 ⟨s, f', hhead, hf⟩)

/-- **The requirement projection at all types is the completeness projection** (Paper II at main
bf83d994, Proposition 3.11(2), ALG-023): `cp_{B,Types} = cp_B`. -/
theorem forgetLinear_project_univ (B : Set Symbol) (C : PlacedConfiguration Symbol Pos) :
    forgetLinear k ((listSystem k Symbol Pos).project Set.univ B (Finsupp.single C 1)) =
      closureMap k B (MonoidAlgebra.single C.forget 1) := by
  classical
  simp only [closureMap, AlgHom.toLinearMap_apply]
  rw [closure_single]
  by_cases h : C.forget.Free B
  · rw [LinearContractionSystem.project_single_of_kept _ ((kept_univ_iff B C).2 h),
      forgetLinear_single]
    simp only [h, ↓reduceIte]
  · rw [LinearContractionSystem.project_single_of_not_kept _
      fun h' => h ((kept_univ_iff B C).1 h'), map_zero]
    simp only [h, ↓reduceIte]

end Closure

/-! ## The contraction operator is the contraction operator of the list model -/

section ContractionOperator

variable {k : Type*} [Field k] [DecidableEq Pos]

theorem mem_pairSupport_pair {a b x : Pos} :
    x ∈ pairSupport ({s(a, b)} : Finset (Sym2 Pos)) ↔ x = a ∨ x = b := by
  rw [LinearContractionSystem.pairSupport_singleton, Sym2.mem_toFinset, Sym2.mem_iff]

omit [DecidableEq Pos] in
/-- The equations of a pair of positions and of the ordered pair of its items have the same
solutions. -/
theorem solves_pair_iff {L : PlacedList Symbol Pos}
    {Q : {p // p ∈ L.positions} × {p // p ∈ L.positions}} (ρ : ℕ → Term Symbol) :
    Solves (L.equations {s(Q.1.1, Q.2.1)}) ρ ↔ Solves (equations L.family {Q}) ρ := by
  rw [PlacedList.solves_equations_iff, solves_equations_iff]
  simp only [Finset.mem_singleton, forall_eq, Sym2.mem_iff]
  constructor
  · intro h
    exact h _ (Or.inl rfl) _ (Or.inr rfl)
  · rintro h p (rfl | rfl) q (rfl | rfl)
    · rfl
    · exact h
    · exact h.symm
    · rfl

/-- A pair of the list model gives a pair of positions. -/
theorem isPair_of_isPair {L : PlacedList Symbol Pos} {B : Set Symbol}
    {Q : {p // p ∈ L.positions} × {p // p ∈ L.positions}} (hQ : IsPair B L.family Q) :
    (listSystem k Symbol Pos).IsPair (mk L) s(Q.1.1, Q.2.1) := by
  obtain ⟨f, -, h₁, h₂⟩ := hQ
  have h₁' : (mk L).typ Q.1.1 = some (.pos, f) := by rw [typ_mk_of_mem Q.1.2]; exact h₁
  have h₂' : (mk L).typ Q.2.1 = some (.neg, f) := by rw [typ_mk_of_mem Q.2.2]; exact h₂
  have hne : Q.1.1 ≠ Q.2.1 := fun h => by
    rw [h, h₂'] at h₁'
    simp at h₁'
  refine ⟨fun h => hne (Sym2.mk_isDiag_iff.1 h), fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · rcases Sym2.mem_iff.1 hp with rfl | rfl
    · exact Q.1.2
    · exact Q.2.2
  · rcases Sym2.mem_iff.1 hp with rfl | rfl <;> rcases Sym2.mem_iff.1 hq with rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨.pos, f, h₁', h₂'⟩
    · exact ⟨.neg, f, h₂', h₁'⟩
    · exact absurd rfl hpq

/-- Contracting a solvable pair on positions forgets to the contraction of the list model. -/
theorem forgetLinear_contract_pair {L : PlacedList Symbol Pos} {B : Set Symbol}
    {Q : {p // p ∈ L.positions} × {p // p ∈ L.positions}} (hQ : Q ∈ solvablePairs B L.family) :
    forgetLinear k ((listSystem k Symbol Pos).contract (mk L) {s(Q.1.1, Q.2.1)}) =
      MonoidAlgebra.single (residual L.family {Q}) 1 := by
  obtain ⟨-, hsolv⟩ := mem_solvablePairs.1 hQ
  have hθ := principal_unifierOf hsolv
  have hθ' : Principal (L.equations {s(Q.1.1, Q.2.1)}) (unifierOf L.family {Q}) :=
    (principal_congr_solves solves_pair_iff _).2 hθ
  have hsub : pairSupport {s(Q.1.1, Q.2.1)} ⊆ L.positions := fun x hx => by
    rcases mem_pairSupport_pair.1 hx with rfl | rfl
    · exact Q.1.2
    · exact Q.2.2
  rw [listSystem_contract, contract_mk, PlacedList.contractRep_of_principal hsub hθ',
    optionSingle_some, forgetLinear_single, forget_mk, residual_eq hθ]
  congr 1
  have hmem : ∀ r : {p // p ∈ L.positions},
      r ∈ support ({Q} : Finset _) ↔ r.1 = Q.1.1 ∨ r.1 = Q.2.1 := fun r => by
    rw [mem_support_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val h).symm
      · exact Or.inr (congrArg Subtype.val h).symm
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h).symm
      · exact Or.inr (Subtype.ext h).symm
  let γ : {r : {p // p ∈ L.positions} // r ∉ support ({Q} : Finset _)} ≃
      {p // p ∈ L.positions \ pairSupport {s(Q.1.1, Q.2.1)}} :=
    { toFun := fun r => ⟨r.1.1, Finset.mem_sdiff.2
        ⟨r.1.2, fun h => r.2 ((hmem r.1).2 (mem_pairSupport_pair.1 h))⟩⟩
      invFun := fun p => ⟨⟨p.1, (Finset.mem_sdiff.1 p.2).1⟩,
        fun h => (Finset.mem_sdiff.1 p.2).2 (mem_pairSupport_pair.2 ((hmem _).1 h))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [PlacedList.toConfiguration]
  exact (Configuration.ofFamily_comp_equiv γ _).symm

/-- **The contraction operator of the list model as a contraction system is its contraction
operator** (Paper II at main bf83d994, Proposition 3.11(2), ALG-023): forgetting the positions
takes `D_B` of the contraction system to `D_B` of the configuration algebra. -/
theorem forgetLinear_contraction (B : Set Symbol) (C : PlacedConfiguration Symbol Pos) :
    forgetLinear k ((listSystem k Symbol Pos).contraction B (Finsupp.single C 1)) =
      contraction k B (MonoidAlgebra.single C.forget 1) := by
  induction C using ind with
  | h L =>
  rw [forget_mk, PlacedList.toConfiguration, contraction_ofFamily, pairSum,
    LinearContractionSystem.contraction, LinearContractionSystem.selected,
    LinearContractionSystem.weighted_single, map_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun Q _ _ => s(Q.1.1, Q.2.1)) ?_ ?_ ?_ ?_
  · intro Q hQ _
    exact (LinearContractionSystem.mem_pairs _).2 (isPair_of_isPair (mem_solvablePairs.1 hQ).1)
  · intro Q hQ _ Q' hQ' _ h
    obtain ⟨f, -, h₁, h₂⟩ := (mem_solvablePairs.1 hQ).1
    obtain ⟨f', -, h₁', h₂'⟩ := (mem_solvablePairs.1 hQ').1
    have e₁ : Item.head (L.item Q.1.1) = some (.pos, f) := h₁
    have e₂ : Item.head (L.item Q.2.1) = some (.neg, f) := h₂
    have e₁' : Item.head (L.item Q'.1.1) = some (.pos, f') := h₁'
    have e₂' : Item.head (L.item Q'.2.1) = some (.neg, f') := h₂'
    rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, -⟩
    · exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    · rw [ha, e₂'] at e₁
      simp at e₁
  · intro P hP hne
    have hedge : (listSystem k Symbol Pos).EdgeOn B ((listSystem k Symbol Pos).edge (mk L) P) := by
      by_contra hn
      apply hne
      rw [Set.indicator_of_notMem (s := {e | (listSystem k Symbol Pos).EdgeOn B e}) hn,
        zero_smul, map_zero]
    obtain ⟨D, hD⟩ : ∃ D, (mk L).contract {P} = some D := by
      rcases hc : (mk L).contract {P} with _ | D
      · apply absurd hne
        rw [listSystem_contract, hc, optionSingle_none, smul_zero, map_zero, not_not]
      · exact ⟨D, rfl⟩
    have hP' := (LinearContractionSystem.mem_pairs _).1 hP
    obtain ⟨-, θ, hθ, -⟩ := PlacedList.eq_of_contractRep_eq_some hD
    obtain ⟨f, hf, hsym⟩ := hedge
    induction P using Sym2.ind with
    | mk a b =>
    obtain ⟨hdiag, hmem, hcompl⟩ := hP'
    have ha : a ∈ L.positions := hmem a (Sym2.mem_mk_left a b)
    have hb : b ∈ L.positions := hmem b (Sym2.mem_mk_right a b)
    have hab : a ≠ b := fun h => hdiag (Sym2.mk_isDiag_iff.2 h)
    obtain ⟨s, f', hta, htb⟩ := hcompl a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b) hab
    have hta' : Item.head (L.item a) = some (s, f') := by rw [← typ_mk_of_mem ha]; exact hta
    have htb' : Item.head (L.item b) = some (s.flip, f') := by rw [← typ_mk_of_mem hb]; exact htb
    rw [(listSystem k Symbol Pos).edgeSymbol_edge ⟨hdiag, hmem, hcompl⟩ (Sym2.mem_mk_left a b)]
      at hsym
    have hff' : f = f' := by
      have hsym' : Option.map Prod.snd ((mk L).typ a) = some f := hsym
      have hta2 : (mk L).typ a = some (s, f') := hta
      rw [hta2] at hsym'
      exact (Option.some.inj hsym').symm
    subst hff'
    cases s with
    | pos =>
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), mem_solvablePairs.2 ⟨⟨f, hf, hta', htb'⟩,
        ⟨θ, (solves_pair_iff θ).1 hθ.1⟩⟩, by simp, rfl⟩
    | neg =>
      have hθ' : Solves (L.equations {s(b, a)}) θ := by rw [Sym2.eq_swap]; exact hθ.1
      refine ⟨(⟨b, hb⟩, ⟨a, ha⟩), mem_solvablePairs.2 ⟨⟨f, hf, htb', hta'⟩,
        ⟨θ, (solves_pair_iff θ).1 hθ'⟩⟩, by simp, Sym2.eq_swap⟩
  · intro Q hQ _
    obtain ⟨f, hf, h₁, -⟩ := (mem_solvablePairs.1 hQ).1
    have hP := isPair_of_isPair (k := k) (mem_solvablePairs.1 hQ).1
    have hedge : (listSystem k Symbol Pos).EdgeOn B
        ((listSystem k Symbol Pos).edge (mk L) s(Q.1.1, Q.2.1)) := by
      refine ⟨f, hf, ?_⟩
      rw [(listSystem k Symbol Pos).edgeSymbol_edge hP (Sym2.mem_mk_left _ _)]
      show Option.map Prod.snd ((mk L).typ Q.1.1) = some f
      rw [typ_mk_of_mem Q.1.2]
      exact congrArg (Option.map Prod.snd) h₁
    rw [map_smul, forgetLinear_contract_pair hQ,
      Set.indicator_of_mem (s := {e | (listSystem k Symbol Pos).EdgeOn B e}) hedge, Pi.one_apply,
      one_smul]

end ContractionOperator

/-! ## The expectation at all types is the expectation of the list model -/

section Expectation

variable {k : Type*} [Field k] [DecidableEq Pos]

/-- An operator that intertwines two locally nilpotent operators intertwines their
exponentials. -/
theorem locExp_intertwine {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (φ : V →ₗ[k] W) {D : Module.End k V} {D' : Module.End k W}
    (hD : LocallyNilpotent D) (hD' : LocallyNilpotent D') (h : φ ∘ₗ D = D' ∘ₗ φ) (x : V) :
    φ (locExp D x) = locExp D' (φ x) := by
  have hpow : ∀ n, φ ((D ^ n) x) = (D' ^ n) (φ x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih,
        ← LinearMap.comp_apply, h, LinearMap.comp_apply]
  obtain ⟨n, hn⟩ := hD x
  rw [locExp_apply hD hn, locExp_apply hD' (n := n) (by rw [← hpow, hn, map_zero]), expSum,
    expSum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hpow]

theorem not_isFree_univ {Ty : Type*} (e : Sym2 Ty) :
    ¬ IsFree Set.univ e := fun h => by
  induction e using Sym2.ind with
  | mk a b => exact h a (Sym2.mem_mk_left a b) (Set.mem_univ a)

/-- At all types every pair is forced: `E_{(τ,B),Types} = cp_{B,Types} e^{D_B}`. -/
theorem listSystem_expectation_univ (τ : Symbol → k) (B : Set Symbol) :
    (listSystem k Symbol Pos).expectation Set.univ τ B =
      (listSystem k Symbol Pos).project Set.univ B *
        locExp ((listSystem k Symbol Pos).contraction B) := by
  have hfree : ∀ τ' : Symbol → k,
      (listSystem k Symbol Pos).free Set.univ τ' = (listSystem k Symbol Pos).free Set.univ τ := by
    intro τ'
    rw [LinearContractionSystem.free, LinearContractionSystem.free]
    congr 1
    funext e
    simp [LinearContractionSystem.freeWeight, not_isFree_univ]
  rw [LinearContractionSystem.expectation,
    LinearContractionSystem.contraction_eq_forced_add_free _ Set.univ B, hfree (B.indicator 1)]

theorem equivariant_listSystem_expectation (R : Set (Option (Sign × Symbol))) (τ : Symbol → k)
    (B : Set Symbol) :
    Equivariant (Equiv.Perm Pos) ((listSystem k Symbol Pos).expectation R τ B) :=
  ((listSystem k Symbol Pos).project_equivariant R B).mul
    (equivariant_locExp (((listSystem k Symbol Pos).weighted_equivariant listSystem_natural _).add
      ((listSystem k Symbol Pos).weighted_equivariant listSystem_natural _))
      (((listSystem k Symbol Pos).locallyNilpotent_weighted _).add
        ((listSystem k Symbol Pos).locallyNilpotent_weighted _)
        ((listSystem k Symbol Pos).weighted_comm listSystem_typesKept listSystem_staged _ _)))

/-- **The expectation at all types is the expectation of the list model** (Paper II at main
bf83d994, Proposition 3.11(2), ALG-023, with Definition 5.4, ALG-045): forgetting the positions
takes `E_{(τ,B),Types}` to `E_B` of the configuration algebra, for every `τ`. -/
theorem forgetLinear_expectation_univ (τ : Symbol → k) (B : Set Symbol)
    (w : PlacedConfiguration Symbol Pos →₀ k) :
    forgetLinear k ((listSystem k Symbol Pos).expectation Set.univ τ B w) =
      expectationMap k B (forgetLinear k w) := by
  rw [listSystem_expectation_univ, mul_apply_eq_comp, expectationMap, mul_apply_eq_comp,
    ← locExp_intertwine (forgetLinear k) ((listSystem k Symbol Pos).locallyNilpotent_weighted _)
      (locallyNilpotent_contraction k B) (forgetLinear_comp (forgetLinear_contraction B))]
  exact LinearMap.congr_fun (forgetLinear_comp (forgetLinear_project_univ B)) _

/-- **The expectation on classes is the expectation of the list model**, when there are infinitely
many positions. -/
theorem classLinearEquiv_classExpectation_univ [Infinite Pos] (τ : Symbol → k) (B : Set Symbol)
    (x : Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) →₀ k) :
    classLinearEquiv k Symbol Pos ((listSystem k Symbol Pos).classExpectation Set.univ τ B x) =
      expectationMap k B (classLinearEquiv k Symbol Pos x) :=
  classLinearEquiv_descend (equivariant_listSystem_expectation _ τ B)
    (fun C => by rw [forgetLinear_expectation_univ, forgetLinear_single]) x

/-- **The contraction paper at a38b294d, Theorem 5.3(3), from Paper II's Theorem 5.6** (ALG-047):
`E_{B'} E_B = E_{B ∪ B'}` on the configuration algebra, from staging in the list model as a
contraction system, with the positions in `ℕ`. -/
theorem expectationMap_mul_of_listSystem [CharZero k] (B B' : Set Symbol) :
    expectationMap k B' * expectationMap k B = expectationMap k (Symbol := Symbol) (B ∪ B') := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (classLinearEquiv k Symbol ℕ).surjective x
  rw [mul_apply_eq_comp, ← classLinearEquiv_classExpectation_univ 0 B,
    ← classLinearEquiv_classExpectation_univ 0 B', ← mul_apply_eq_comp,
    listSystem_classExpectation_mul_classExpectation, classLinearEquiv_classExpectation_univ]

end Expectation

/-! ## Results of the list model from the theory of contraction systems -/

section Derived

variable {k : Type*} [Field k]

theorem classLinearEquiv_descend_contraction [DecidableEq Pos] [Infinite Pos] (B : Set Symbol)
    (x : Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) →₀ k) :
    classLinearEquiv k Symbol Pos
        (descend (Equiv.Perm Pos) ((listSystem k Symbol Pos).contraction B) x) =
      contraction k B (classLinearEquiv k Symbol Pos x) :=
  classLinearEquiv_descend ((listSystem k Symbol Pos).weighted_equivariant listSystem_natural _)
    (forgetLinear_contraction B) x

theorem classLinearEquiv_descend_project [DecidableEq Pos] [Infinite Pos] (B : Set Symbol)
    (x : Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) →₀ k) :
    classLinearEquiv k Symbol Pos
        (descend (Equiv.Perm Pos) ((listSystem k Symbol Pos).project Set.univ B) x) =
      closureMap k B (classLinearEquiv k Symbol Pos x) :=
  classLinearEquiv_descend ((listSystem k Symbol Pos).project_equivariant _ _)
    (forgetLinear_project_univ B) x

/-- **The contraction paper at a38b294d, Proposition 4.6(1), from (C1) and (C4)**: contraction
operators commute, from `weighted_comm`, with the positions in `ℕ`. -/
theorem contraction_comm_of_listSystem (A B : Set Symbol) :
    Commute (contraction k A) (contraction k (Symbol := Symbol) B) := by
  have hc : Commute (descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).contraction A))
      (descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).contraction B)) :=
    commute_descend ((listSystem k Symbol ℕ).weighted_equivariant listSystem_natural _)
      ((listSystem k Symbol ℕ).weighted_equivariant listSystem_natural _)
      ((listSystem k Symbol ℕ).weighted_comm listSystem_typesKept listSystem_staged _ _)
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (classLinearEquiv k Symbol ℕ).surjective x
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  calc contraction k A (contraction k B (classLinearEquiv k Symbol ℕ y))
      = classLinearEquiv k Symbol ℕ
          (descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).contraction A)
            (descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).contraction B) y)) := by
        rw [classLinearEquiv_descend_contraction A, classLinearEquiv_descend_contraction B]
    _ = classLinearEquiv k Symbol ℕ
          (descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).contraction B)
            (descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).contraction A) y)) :=
        congrArg _ (LinearMap.congr_fun hc.eq y)
    _ = contraction k B (contraction k A (classLinearEquiv k Symbol ℕ y)) := by
        rw [classLinearEquiv_descend_contraction B, classLinearEquiv_descend_contraction A]

/-- **The contraction paper at a38b294d, Proposition 4.6(2), from (C1)**: for disjoint `A` and
`B`, the closure on `A` commutes with the contraction operator on `B`, from
`project_weighted_comm`, with the positions in `ℕ`. -/
theorem closure_comp_contraction_of_listSystem {A B : Set Symbol} (hAB : Disjoint A B) :
    Commute (closureMap k A) (contraction k B) := by
  have hc0 : Commute ((listSystem k Symbol ℕ).project Set.univ A)
      ((listSystem k Symbol ℕ).contraction B) := by
    refine (listSystem k Symbol ℕ).project_weighted_comm listSystem_typesKept
      fun e he a ha _ hA => ?_
    have heB : (listSystem k Symbol ℕ).EdgeOn B e := by
      by_contra hn
      exact he (Set.indicator_of_notMem (s := {e | (listSystem k Symbol ℕ).EdgeOn B e}) hn _)
    obtain ⟨f, hfB, hsym⟩ := heB
    obtain ⟨f', hfA, hsym'⟩ := hA
    rw [(listSystem k Symbol ℕ).sym_eq_of_edgeSymbol_eq_some hsym ha] at hsym'
    exact Set.disjoint_left.1 hAB (Option.some.inj hsym' ▸ hfA) hfB
  have hc := commute_descend (G := Equiv.Perm ℕ)
    ((listSystem k Symbol ℕ).project_equivariant _ _)
    ((listSystem k Symbol ℕ).weighted_equivariant listSystem_natural _) hc0
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (classLinearEquiv k Symbol ℕ).surjective x
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  calc closureMap k A (contraction k B (classLinearEquiv k Symbol ℕ y))
      = classLinearEquiv k Symbol ℕ
          (descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).project Set.univ A)
            (descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).contraction B) y)) := by
        rw [classLinearEquiv_descend_project A, classLinearEquiv_descend_contraction B]
    _ = classLinearEquiv k Symbol ℕ
          (descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).contraction B)
            (descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).project Set.univ A) y)) :=
        congrArg _ (LinearMap.congr_fun hc.eq y)
    _ = contraction k B (closureMap k A (classLinearEquiv k Symbol ℕ y)) := by
        rw [classLinearEquiv_descend_contraction B, classLinearEquiv_descend_project A]

/-- **The local nilpotence of `D_A`** (the contraction paper at a38b294d, after Definition 4.1),
from `locallyNilpotent_weighted`, with the positions in `ℕ`. -/
theorem locallyNilpotent_contraction_of_listSystem (A : Set Symbol) :
    LocallyNilpotent (contraction k A (Symbol := Symbol)) := by
  intro x
  obtain ⟨y, rfl⟩ := (classLinearEquiv k Symbol ℕ).surjective x
  have hloc : LocallyNilpotent
      (descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).contraction A)) :=
    locallyNilpotent_descend ((listSystem k Symbol ℕ).weighted_equivariant listSystem_natural _)
      ((listSystem k Symbol ℕ).locallyNilpotent_weighted _)
  obtain ⟨n, hn⟩ := hloc y
  have hpow : ∀ (m : ℕ) (z : Orbits (Equiv.Perm ℕ) (PlacedConfiguration Symbol ℕ) →₀ k),
      (contraction k A ^ m) (classLinearEquiv k Symbol ℕ z) =
        classLinearEquiv k Symbol ℕ
          ((descend (Equiv.Perm ℕ) ((listSystem k Symbol ℕ).contraction A) ^ m) z) := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      rw [pow_succ', mul_apply_eq_comp, ih, ← classLinearEquiv_descend_contraction A,
        ← mul_apply_eq_comp, ← pow_succ']
  exact ⟨n, by rw [hpow, hn, map_zero]⟩

end Derived

end Contraction
