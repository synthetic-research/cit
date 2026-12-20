import TranscendentalSyntaxMathlib.ContractionSystems.OrderTwoOperators
import TranscendentalSyntaxMathlib.ContractionSystems.RequiredPositionSeries

/-!
# Contraction is of order two

Paper II (Algebra) at main 1bc4e5e9, in a linear contraction system (Definition 3.1, ALG-013) that
satisfies (C3), with (C2), the standing assumption of Section 3, to work on classes:

* `classContraction B`: the contraction operator `D_B` on the configuration algebra `Λ(𝕂)`
  (Definition 3.3, ALG-015), with `D_B [C] = ∑_P [C/P]` under (C2)
  (`classContraction_toClassAlgebra`).
* `contraction_mul_single`: under (C3), the pairs on `B` of a product `C₁ C₂` lie in `C₁`, in
  `C₂`, or across (`pairsAcross`), and
  `D_B(C₁ C₂) = D_B(C₁) C₂ + C₁ D_B(C₂) + ∑_{P across} (C₁ C₂)/P`, on formal combinations of
  configurations; (C2) is not used.
* `fusionBracket_classContraction_single`: **Proposition 3.6** (ALG-018), *Fusion is binary
  resolution*: `{[C₁], [C₂]}_B` is the sum of `[(C₁ C₂)/P]` over the pairs `P` on `B` of `C₁ C₂`
  with one end in each factor, with the fusion bracket of Definition 3.5 (ALG-017). Read by the
  end `r` in `C₁`, `{[C₁], x}_B = ∑_r ⟨C₁, x⟩_r` for every `x ∈ Λ(𝕂)`
  (`fusionBracket_classContraction_single_eq_sum`), with the fusion bracket at a position of the
  Proposition "One required position at a time", being placed in Paper II Section 4.
* `orderAtMostTwo_classContraction`: **Proposition 3.7** (ALG-019), *Contraction is of order
  two*: the bracket is a derivation in its second argument, so in each (part (2)), and
  `classContraction_mul_mul`: the three-factor identity (part (1)), for all elements of `Λ(𝕂)`.
  On the series: `orderAtMostTwo_coefficientwise_classContraction` and
  `coefficientwise_classContraction_mul_mul`. Symmetry is `fusionBracket_comm`, and
  `classContraction_one`: `D_B(1) = 0`.
* `coefficientwise_classContraction_seriesExp`: **the derivative of an exponential**, the identity
  (lem:exp-derivative) in the proof of Theorem 4.12 (ALG-038),
  `D_B(e^F) = e^F (D_B F + ½ {F, F}_B)` for `F ∈ zΛ(𝕂)[[z]]`.
* `classContraction_stationary_iff`: the stationary points of the Remark "Order two without square
  zero", being placed in Paper II Section 3 (ALG-144).
* `classContraction_flow_equation`: **Theorem 4.12(2)** (ALG-038), the flow equation, with the
  coefficients of `Φ_τ(S)` in `Λ(𝕂)[[τ]]`.

The statements on `Λ(𝕂)` use (C2), (C3) and infinitely many positions, which the product of
`Λ(𝕂)` needs here, positions lying in one fixed type; the split of the pairs of a product uses
(C3) alone. None uses (C1), (C4), (U) or (R). The paper's proof of Proposition 3.6 uses (C2) a
second time, to move the pairs of `C₂` past `C₁` along the commutativity of the product; here the
product of configurations on disjoint positions commutes on the nose (`mul_comm_of_disjoint`).
The paragraph after Theorem 4.12 asserts its part (2) for every linear contraction system that
satisfies (C3); `D_B` on `Λ(𝕂)`, as Definition 3.3 defines it, also needs (C2), the standing
assumption of Section 3.

The package declarations used are `LinearContractionSystem` with its fields `contract`,
`positions_mul`, `typ_mul_left` and `mul_comm_of_disjoint`, and with `Natural`, `Local`, `IsPair`
and `isMatching_singleton`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `pairs`, `mem_pairs`,
`edge`, `edgeSymbol_edge`, `typesOn`, `EdgeOn`, `weighted_single`, `selected` and `contraction`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`);
`descend`, `descend_toOrbits`, `Equivariant`, `toOrbits` and `weighted_equivariant`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `mulRight`, `isPair_mul_iff`,
`edge_mul` and `disjoint_of_mem_support`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLaw.lean`); `fusionAt` and
`edgeOn_of_mem` (`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPosition.lean`);
`Classes`, `classOf`, `rep`, `classOf_rep`, `exists_classOf_eq`, `classOf_mul_classOf`,
`ClassAlgebra`, `toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`);
`toClassAlgebra_mapDomain_mul`, `fusionClass`, `fusionClass_single` and `fusionClass_mul`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`);
`MultiplicityOperators.coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `seriesExp`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`); and `fusionBracket`, `OrderAtMostTwo`
and its consequences, `coefficientwiseLinear`, `paramDerivative` and `flow`
(`TranscendentalSyntaxMathlib/ContractionSystems/OrderTwoOperators.lean`). No core declaration is
used.
-/

namespace Contraction

open Finset PowerSeries MultiplicityOperators

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## The contraction operator on the configuration algebra -/

/-- The contraction operator `D_B` on the configuration algebra `Λ(𝕂)` (Definition 3.3, ALG-015):
`D_B` of formal combinations of configurations, read in classes. Under (C2) it sends `[C]` to
`∑_P [C/P]` (`classContraction_toClassAlgebra`). -/
noncomputable def classContraction (B : Set Sym) : Module.End k K.ClassAlgebra :=
  (MonoidAlgebra.coeffLinearEquiv k).symm.conj (descend (Equiv.Perm Pos) (K.contraction B))

/-- Under (C2), `D_B` on `Λ(𝕂)` is induced by `D_B` on formal combinations of configurations. -/
theorem classContraction_toClassAlgebra (h2 : K.Natural) (B : Set Sym) (w : Conf →₀ k) :
    K.classContraction B (K.toClassAlgebra w) = K.toClassAlgebra (K.contraction B w) := by
  have he : Equivariant (Equiv.Perm Pos) (K.contraction B) := K.weighted_equivariant h2 _
  change MonoidAlgebra.ofCoeff (M := K.Classes)
      (descend (Equiv.Perm Pos) (K.contraction B) (toOrbits w)) =
    MonoidAlgebra.ofCoeff (M := K.Classes) (toOrbits (G := Equiv.Perm Pos) (K.contraction B w))
  rw [descend_toOrbits he]

theorem classContraction_single (h2 : K.Natural) (B : Set Sym) (C : Conf) (a : k) :
    K.classContraction B (MonoidAlgebra.single (K.classOf C) a) =
      a • K.toClassAlgebra (K.contraction B (Finsupp.single C 1)) := by
  rw [← K.toClassAlgebra_single, ← Finsupp.smul_single_one, map_smul, map_smul,
    K.classContraction_toClassAlgebra h2]

/-! ## Pairs inside a factor and pairs across -/

open Classical in
/-- Under (C3), the pairs on `B` of `D G` inside `D` contract to `D_B(D) G`. -/
theorem sum_pairs_inside (h3 : K.Local) (B : Set Sym) {D G : Conf}
    (hd : Disjoint (K.positions D) (K.positions G)) :
    ∑ P ∈ (K.pairs (K.mul D G)).filter (fun P => ∀ p ∈ P, p ∈ K.positions D),
      ({e | K.EdgeOn B e}.indicator 1 (K.edge (K.mul D G) P) : k) • K.contract (K.mul D G) {P} =
    K.mulRight G (K.contraction B (Finsupp.single D 1)) := by
  have hset : (K.pairs (K.mul D G)).filter (fun P => ∀ p ∈ P, p ∈ K.positions D) =
      K.pairs D := by
    ext P
    rw [mem_filter, K.mem_pairs, K.mem_pairs]
    exact ⟨fun h => (K.isPair_mul_iff hd h.2).1 h.1,
      fun h => ⟨(K.isPair_mul_iff hd h.2.1).2 h, h.2.1⟩⟩
  rw [hset, contraction, selected, weighted_single, map_sum]
  refine sum_congr rfl fun P hP => ?_
  have hP' := (K.mem_pairs).1 hP
  rw [K.edge_mul hd hP'.2.1, map_smul, h3 hd (K.isMatching_singleton hP')]
  rfl

open Classical in
/-- The pairs on `B` of `C₁ C₂` with one end in each factor. -/
noncomputable def pairsAcross (B : Set Sym) (C₁ C₂ : Conf) : Finset (Sym2 Pos) :=
  (K.pairs (K.mul C₁ C₂)).filter fun P => K.EdgeOn B (K.edge (K.mul C₁ C₂) P) ∧
    ∃ r ∈ K.positions C₁, ∃ r'' ∈ K.positions C₂, P = s(r, r'')

/-- A pair of `C₁ C₂` lies inside neither factor exactly when it has one end in each. -/
theorem across_iff {C₁ C₂ : Conf} (hd : Disjoint (K.positions C₁) (K.positions C₂))
    {P : Sym2 Pos} (hP : K.IsPair (K.mul C₁ C₂) P) :
    ((¬ ∀ p ∈ P, p ∈ K.positions C₁) ∧ ¬ ∀ p ∈ P, p ∈ K.positions C₂) ↔
      ∃ r ∈ K.positions C₁, ∃ r'' ∈ K.positions C₂, P = s(r, r'') := by
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1 h2
    obtain ⟨p, hp, hp1⟩ := h1
    obtain ⟨q, hq, hq2⟩ := h2
    have hpos : ∀ x ∈ P, x ∈ K.positions C₁ ∨ x ∈ K.positions C₂ := fun x hx => by
      have hx' := hP.2.1 x hx
      rwa [K.positions_mul hd, mem_union] at hx'
    have hp2 : p ∈ K.positions C₂ := (hpos p hp).resolve_left hp1
    have hq1 : q ∈ K.positions C₁ := (hpos q hq).resolve_right hq2
    have hqp : q ≠ p := fun h => hp1 (h ▸ hq1)
    exact ⟨q, hq1, p, hp2, (Sym2.mem_and_mem_iff hqp).1 ⟨hq, hp⟩⟩
  · rintro ⟨r, hr, r'', hr'', rfl⟩
    exact ⟨fun h => disjoint_left.1 hd (h r'' (Sym2.mem_mk_right r r'')) hr'',
      fun h => disjoint_left.1 hd hr (h r (Sym2.mem_mk_left r r''))⟩

open Classical in
/-- **The pairs of a product** (the proof of Proposition 3.6, ALG-018): under (C3), the pairs on
`B` of `C₁ C₂` lie in `C₁`, in `C₂` or across, and
`D_B(C₁ C₂) = D_B(C₁) C₂ + C₁ D_B(C₂) + ∑_{P across} (C₁ C₂)/P`, on formal combinations of
configurations. -/
theorem contraction_mul_single (h3 : K.Local) (B : Set Sym) {C₁ C₂ : Conf}
    (hd : Disjoint (K.positions C₁) (K.positions C₂)) :
    K.contraction B (Finsupp.single (K.mul C₁ C₂) 1) =
      K.mulRight C₂ (K.contraction B (Finsupp.single C₁ 1)) +
        K.mulRight C₁ (K.contraction B (Finsupp.single C₂ 1)) +
        ∑ P ∈ K.pairsAcross B C₁ C₂, K.contract (K.mul C₁ C₂) {P} := by
  have hD : K.contraction B (Finsupp.single (K.mul C₁ C₂) 1) =
      ∑ P ∈ K.pairs (K.mul C₁ C₂), ({e | K.EdgeOn B e}.indicator 1
        (K.edge (K.mul C₁ C₂) P) : k) • K.contract (K.mul C₁ C₂) {P} := by
    rw [contraction, selected, weighted_single]
  have h2 : ∑ P ∈ (K.pairs (K.mul C₁ C₂)).filter (fun P => ∀ p ∈ P, p ∈ K.positions C₂),
      ({e | K.EdgeOn B e}.indicator 1 (K.edge (K.mul C₁ C₂) P) : k) •
        K.contract (K.mul C₁ C₂) {P} =
      K.mulRight C₁ (K.contraction B (Finsupp.single C₂ 1)) := by
    rw [K.mul_comm_of_disjoint hd]
    exact K.sum_pairs_inside h3 B hd.symm
  have hnot : ((K.pairs (K.mul C₁ C₂)).filter fun P => ¬ ∀ p ∈ P, p ∈ K.positions C₁).filter
      (fun P => ∀ p ∈ P, p ∈ K.positions C₂) =
      (K.pairs (K.mul C₁ C₂)).filter (fun P => ∀ p ∈ P, p ∈ K.positions C₂) := by
    ext P
    simp only [mem_filter, K.mem_pairs]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => ?_⟩, h.2⟩⟩
    obtain ⟨x, y⟩ := P
    exact disjoint_left.1 hd (h' x (Sym2.mem_mk_left x y)) (h.2 x (Sym2.mem_mk_left x y))
  have hacross : ∑ P ∈ ((K.pairs (K.mul C₁ C₂)).filter fun P =>
        ¬ ∀ p ∈ P, p ∈ K.positions C₁).filter (fun P => ¬ ∀ p ∈ P, p ∈ K.positions C₂),
      ({e | K.EdgeOn B e}.indicator 1 (K.edge (K.mul C₁ C₂) P) : k) •
        K.contract (K.mul C₁ C₂) {P} =
      ∑ P ∈ K.pairsAcross B C₁ C₂, K.contract (K.mul C₁ C₂) {P} := by
    rw [filter_filter, sum_filter, pairsAcross, sum_filter]
    refine sum_congr rfl fun P hP => ?_
    have hiff := K.across_iff hd ((K.mem_pairs).1 hP)
    by_cases hX : ∃ r ∈ K.positions C₁, ∃ r'' ∈ K.positions C₂, P = s(r, r'')
    · by_cases he : K.EdgeOn B (K.edge (K.mul C₁ C₂) P)
      · rw [ite_eq_left (hiff.2 hX), ite_eq_left ⟨he, hX⟩, Set.indicator_of_mem (by exact he),
          Pi.one_apply, one_smul]
      · rw [ite_eq_left (hiff.2 hX), ite_eq_right (fun h => he h.1),
          Set.indicator_of_notMem (by exact he), zero_smul]
    · rw [ite_eq_right (fun h => hX (hiff.1 h)), ite_eq_right (fun h => hX h.2)]
  rw [hD, ← sum_filter_add_sum_filter_not _ (fun P => ∀ p ∈ P, p ∈ K.positions C₁),
    K.sum_pairs_inside h3 B hd,
    ← sum_filter_add_sum_filter_not _ (fun P => ∀ p ∈ P, p ∈ K.positions C₂), hnot, h2, hacross,
    add_assoc]

open Classical in
/-- The pairs across, read by their end `r` in `C₁`: their contractions are the fusion brackets
`⟨C₁, C₂⟩_r` at the positions `r` of `C₁` whose type is on `B`. -/
theorem sum_pairsAcross (B : Set Sym) {C₁ C₂ : Conf}
    (hd : Disjoint (K.positions C₁) (K.positions C₂)) :
    ∑ P ∈ K.pairsAcross B C₁ C₂, K.contract (K.mul C₁ C₂) {P} =
      ∑ r ∈ (K.positions C₁).filter (fun r => K.typ C₁ r ∈ K.typesOn B), K.fusionAt C₁ C₂ r := by
  simp only [fusionAt]
  rw [sum_sigma']
  refine (sum_bij (fun x _ => s(x.1, x.2)) ?_ ?_ ?_ fun _ _ => rfl).symm
  · rintro ⟨r, r''⟩ hx
    rw [mem_sigma, mem_filter, mem_filter] at hx
    obtain ⟨⟨hr, hB⟩, hr'', hP⟩ := hx
    rw [pairsAcross, mem_filter, K.mem_pairs]
    refine ⟨hP, K.edgeOn_of_mem ?_ hP (Sym2.mem_mk_left r r''), r, hr, r'', hr'', rfl⟩
    rwa [K.typ_mul_left hd hr]
  · rintro ⟨r₁, r₁''⟩ h₁ ⟨r₂, r₂''⟩ h₂ h
    rw [mem_sigma, mem_filter, mem_filter] at h₁ h₂
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₂.2.1 (disjoint_left.1 hd h₁.1.1)
  · intro P hP
    rw [pairsAcross, mem_filter, K.mem_pairs] at hP
    obtain ⟨hpair, ⟨f, hf, hsym⟩, r, hr, r'', hr'', rfl⟩ := hP
    refine ⟨⟨r, r''⟩, ?_, rfl⟩
    rw [mem_sigma, mem_filter, mem_filter]
    refine ⟨⟨hr, f, hf, ?_⟩, hr'', hpair⟩
    rw [← K.typ_mul_left hd hr, ← K.edgeSymbol_edge hpair (Sym2.mem_mk_left r r''), hsym]

/-! ## Proposition 3.6: fusion is binary resolution -/

variable [Infinite Pos]

theorem toClassAlgebra_mulRight_contraction (B : Set Sym) {D G : Conf}
    (hd : Disjoint (K.positions D) (K.positions G)) :
    K.toClassAlgebra (K.mulRight G (K.contraction B (Finsupp.single D 1))) =
      K.toClassAlgebra (K.contraction B (Finsupp.single D 1)) *
        MonoidAlgebra.single (K.classOf G) 1 := by
  rw [contraction, selected, weighted_single, map_sum, map_sum, map_sum, sum_mul]
  refine sum_congr rfl fun P hP => ?_
  rw [map_smul, map_smul, map_smul, smul_mul_assoc]
  congr 1
  exact K.toClassAlgebra_mapDomain_mul fun D' hD' => K.disjoint_of_mem_support hd hP hD'

/-- **Fusion is binary resolution** (Proposition 3.6, ALG-018): under (C2) and (C3), for
configurations `C₁` and `C₂` on disjoint positions, `{[C₁], [C₂]}_B` is the sum of `[(C₁ C₂)/P]`
over the pairs `P` on `B` of `C₁ C₂` with one end in each factor. -/
theorem fusionBracket_classContraction_single (h2 : K.Natural) (h3 : K.Local) (B : Set Sym)
    {C₁ C₂ : Conf} (hd : Disjoint (K.positions C₁) (K.positions C₂)) :
    fusionBracket (K.classContraction B) (MonoidAlgebra.single (K.classOf C₁) 1)
        (MonoidAlgebra.single (K.classOf C₂) 1) =
      ∑ P ∈ K.pairsAcross B C₁ C₂, K.toClassAlgebra (K.contract (K.mul C₁ C₂) {P}) := by
  rw [fusionBracket, MonoidAlgebra.single_mul_single, K.classOf_mul_classOf hd, one_mul,
    K.classContraction_single h2, K.classContraction_single h2, K.classContraction_single h2,
    one_smul, one_smul, one_smul, K.contraction_mul_single h3 B hd, map_add, map_add, map_sum,
    K.toClassAlgebra_mulRight_contraction B hd, K.toClassAlgebra_mulRight_contraction B hd.symm]
  ring

open Classical in
/-- Proposition 3.6 read by the end in the first factor: `{[C], x}_B = ∑_r ⟨C, x⟩_r` for every
`x ∈ Λ(𝕂)`, over the positions `r` of `C` whose type is on `B`. -/
theorem fusionBracket_classContraction_single_eq_sum (h2 : K.Natural) (h3 : K.Local)
    (B : Set Sym) (C : Conf) (x : K.ClassAlgebra) :
    fusionBracket (K.classContraction B) (MonoidAlgebra.single (K.classOf C) 1) x =
      ∑ r ∈ (K.positions C).filter (fun r => K.typ C r ∈ K.typesOn B), K.fusionClass C r x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [fusionBracket_zero_right, map_zero, sum_const_zero]
  | add x y hx hy => rw [fusionBracket_add_right, hx, hy, ← sum_add_distrib]; simp only [map_add]
  | single g a =>
    obtain ⟨G, hG, rfl⟩ := K.exists_classOf_eq C g
    have ha : MonoidAlgebra.single (K.classOf G) a = a • MonoidAlgebra.single (K.classOf G) 1 := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [ha, fusionBracket_smul_right, K.fusionBracket_classContraction_single h2 h3 B hG,
      ← map_sum, K.sum_pairsAcross B hG, map_sum, smul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [← ha, K.fusionClass_single h2 (mem_filter.1 hr).1 hG]

/-! ## Proposition 3.7: contraction is of order two -/

/-- **Contraction is of order two** (Proposition 3.7(2), ALG-019): under (C2) and (C3), the fusion
bracket of `D_B` on `Λ(𝕂)` is a derivation in its second argument, so in each, being symmetric
(`fusionBracket_comm`, `OrderAtMostTwo.fusionBracket_mul_left`). On `[C]`, it is the sum of the
derivations `⟨C, ·⟩_r` (`fusionBracket_classContraction_single_eq_sum`, `fusionClass_mul`). -/
theorem orderAtMostTwo_classContraction (h2 : K.Natural) (h3 : K.Local) (B : Set Sym) :
    OrderAtMostTwo (K.classContraction B) := by
  classical
  intro x y z
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [fusionBracket_zero_left, zero_mul, mul_zero, add_zero]
  | add x x' hx hx' =>
    rw [fusionBracket_add_left, hx, hx', fusionBracket_add_left, fusionBracket_add_left]
    ring
  | single g a =>
    obtain ⟨C, rfl⟩ : ∃ C, K.classOf C = g := ⟨K.rep g, K.classOf_rep g⟩
    have ha : MonoidAlgebra.single (K.classOf C) a = a • MonoidAlgebra.single (K.classOf C) 1 := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [ha, fusionBracket_smul_left, fusionBracket_smul_left, fusionBracket_smul_left,
      K.fusionBracket_classContraction_single_eq_sum h2 h3,
      K.fusionBracket_classContraction_single_eq_sum h2 h3,
      K.fusionBracket_classContraction_single_eq_sum h2 h3, smul_mul_assoc, mul_smul_comm,
      ← smul_add, sum_mul, mul_sum, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun r hr => K.fusionClass_mul h2 h3 (mem_filter.1 hr).1 y z

/-- `D_B(1) = 0` (Proposition 3.7, ALG-019). -/
theorem classContraction_one (h2 : K.Natural) (h3 : K.Local) (B : Set Sym) :
    K.classContraction B 1 = 0 :=
  (K.orderAtMostTwo_classContraction h2 h3 B).map_one

/-- **The three-factor identity** (Proposition 3.7(1), ALG-019), under (C2) and (C3), for all
elements of `Λ(𝕂)`, classes of configurations among them. -/
theorem classContraction_mul_mul (h2 : K.Natural) (h3 : K.Local) (B : Set Sym)
    (x y z : K.ClassAlgebra) :
    K.classContraction B (x * y * z) =
      K.classContraction B x * y * z + x * K.classContraction B y * z +
        x * y * K.classContraction B z + fusionBracket (K.classContraction B) x y * z +
        fusionBracket (K.classContraction B) x z * y +
        fusionBracket (K.classContraction B) y z * x :=
  (K.orderAtMostTwo_classContraction h2 h3 B).apply_mul_mul x y z

/-- **Proposition 3.7(2) on the series** (ALG-019): `D_B` applied coefficientwise to
`Λ(𝕂)[[z]]` is of order at most two. -/
theorem orderAtMostTwo_coefficientwise_classContraction (h2 : K.Natural) (h3 : K.Local)
    (B : Set Sym) : OrderAtMostTwo (coefficientwise (K.classContraction B)) :=
  orderAtMostTwo_coefficientwise (K.orderAtMostTwo_classContraction h2 h3 B)

/-- **Proposition 3.7(1) on the series** (ALG-019). -/
theorem coefficientwise_classContraction_mul_mul (h2 : K.Natural) (h3 : K.Local) (B : Set Sym)
    (F G H : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.classContraction B) (F * G * H) =
      coefficientwise (K.classContraction B) F * G * H +
        F * coefficientwise (K.classContraction B) G * H +
        F * G * coefficientwise (K.classContraction B) H +
        fusionBracket (coefficientwise (K.classContraction B)) F G * H +
        fusionBracket (coefficientwise (K.classContraction B)) F H * G +
        fusionBracket (coefficientwise (K.classContraction B)) G H * F :=
  (K.orderAtMostTwo_coefficientwise_classContraction h2 h3 B).apply_mul_mul F G H

/-! ## The derivative of an exponential and the flow -/

variable [CharZero k]

/-- **The derivative of an exponential** (the identity (lem:exp-derivative) in the proof of
Theorem 4.12, ALG-038), under (C2) and (C3): `D_B(e^F) = e^F (D_B F + ½ {F, F}_B)` for
`F ∈ zΛ(𝕂)[[z]]`. -/
theorem coefficientwise_classContraction_seriesExp (h2 : K.Natural) (h3 : K.Local) (B : Set Sym)
    {F : PowerSeries K.ClassAlgebra} (hF : constantCoeff F = 0) :
    coefficientwise (K.classContraction B) (seriesExp F) =
      seriesExp F * (coefficientwise (K.classContraction B) F +
        (1 / 2 : ℚ) • fusionBracket (coefficientwise (K.classContraction B)) F F) :=
  (K.orderAtMostTwo_classContraction h2 h3 B).coefficientwise_seriesExp hF

/-- **The stationary points** (the Remark "Order two without square zero", being placed in Paper II
Section 3, ALG-144): under (C2) and (C3), for `F ∈ zΛ(𝕂)[[z]]`,
`D_B F + ½ {F, F}_B = 0` exactly when `D_B(e^F) = 0`. -/
theorem classContraction_stationary_iff (h2 : K.Natural) (h3 : K.Local) (B : Set Sym)
    {F : PowerSeries K.ClassAlgebra} (hF : constantCoeff F = 0) :
    coefficientwise (K.classContraction B) F +
        (1 / 2 : ℚ) • fusionBracket (coefficientwise (K.classContraction B)) F F = 0 ↔
      coefficientwise (K.classContraction B) (seriesExp F) = 0 :=
  (K.orderAtMostTwo_classContraction h2 h3 B).stationary_iff hF

/-- **The flow equation** (Theorem 4.12(2), ALG-038), under (C2) and (C3): for a formal parameter
`τ` and `S ∈ zΛ(𝕂)[[z]]`, `Φ_τ(S) = log(e^{τ D_B} e^S)`, with coefficients in `Λ(𝕂)[[τ]]`,
satisfies `∂Φ_τ(S)/∂τ = D_B Φ_τ(S) + ½ {Φ_τ(S), Φ_τ(S)}_B`. -/
theorem classContraction_flow_equation (h2 : K.Natural) (h3 : K.Local) (B : Set Sym)
    {S : PowerSeries K.ClassAlgebra} (hS : constantCoeff S = 0) :
    coefficientwise paramDerivative (flow (K.classContraction B) S) =
      coefficientwise (coefficientwiseLinear (K.classContraction B))
          (flow (K.classContraction B) S) +
        (1 / 2 : ℚ) • fusionBracket (coefficientwise (coefficientwiseLinear (K.classContraction B)))
          (flow (K.classContraction B) S) (flow (K.classContraction B) S) :=
  (K.orderAtMostTwo_classContraction h2 h3 B).flow_equation hS

end LinearContractionSystem

end Contraction
