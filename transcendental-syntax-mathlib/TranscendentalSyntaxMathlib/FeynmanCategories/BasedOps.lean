import TranscendentalSyntaxMathlib.ContractionSystems.ContractionOfProducts
import TranscendentalSyntaxMathlib.FeynmanCategories.TypedGraphs

/-!
# Based maps on flattened typed matchings

Paper II (Algebra) at main 1bc4e5e9, Definition 3.1 (ALG-013), and the restricted correspondence towards identity theorem T5 in Paper II Section 3:
for fixed underlying configuration data, (C1)–(C4) yield based maps on flattened typed matchings,
and the two constructions are inverse on matchings and configurations over the source.

Inspired by Kaufmann and Ward (*Feynman categories*, arXiv:1312.1269, Definition 1.5),
the model uses the category of `TypedGraphs.lean` and its disjoint-position tensor only.
It is not a formalisation of the lax/strong symmetric monoidal functor on families of corollas. *Based* is this formalisation's word, not theirs: the value at a corolla is spanned by the
configurations over it (`LinearContractionSystem.Over`), and graphs without pairs and the
product of configurations are maps of these bases.

* `BasedOp`: a based op on the configurations of `K`, with values `map φ C`, composition
  (`map_comp`), transports along permutations (`map_transport`) and the tensor product
  (`map_tensor`). Its product laws are those of the configurations of `K`.
* `LinearContractionSystem.toBasedOp` (**from a system to an op**): the value of a graph is the
  contraction along its pairs, carried along its origins (`opMap`). (C1) puts the values over
  the target, (C4) gives the transports and, with (C2), composition, and (C3) with (C4) gives the
  tensor product through contraction of products (`contract_mul_union`).
* `BasedOp.toSystem` (**from an op to a system**): `K` with its contraction replaced by the
  values of the op on loop contractions, and `BasedOp.typesKept`, `BasedOp.natural`,
  `BasedOp.local`, `BasedOp.staged`: it satisfies (C1)–(C4). (C4) comes from the relation
  `loop_comp_loop`, (C2) from `transport_comp_loop`, and (C3) from `tensor_loop_id`, Kaufmann and
  Ward's relation (5.4).
* `LinearContractionSystem.toBasedOp_toSystem_contract` and `BasedOp.toSystem_toBasedOp_map`:
  the two constructions are inverse, on matchings and on configurations over the source.
* `LinearContractionSystem.unitary_iff_toBasedOp`: unitarity (U) holds exactly when the op
  carries each configuration to `0` or to one configuration, on every graph.

What is not formalised. The symbol map is not determined by the op: `BasedOp.toSystem` keeps the
symbol map of `K`, and (C1)–(C4) do not mention it. Realisation (R) asks for configurations and
for contractions that are not `0`, a condition on values that no relation among graphs expresses:
the unit system (`unitSystem`) satisfies (C1)–(C4), its op gives every two parallel graphs the same
value (`unitSystem_map_eq`), and it is not realised (`not_realised_unitSystem`). A contraction along a set of pairs that is not a matching, and the value
of an op on a configuration that is not over the source, are not constrained, so the round trips
hold on matchings and on configurations over the source. Ops on families of corollas, as strong
monoidal functors, and Kaufmann and Ward's Proposition 3.4 itself are not formalised.

The package declarations used are `LinearContractionSystem` with `IsMatching`, `TypesKept`,
`Natural`, `Local`, `Staged` and `Unitary`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`), `mulCombination`,
`mulCombination_single_right` and `contract_mul_union`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOfProducts.lean`), and the typed
graphs of `TranscendentalSyntaxMathlib/FeynmanCategories/TypedGraphs.lean`. No core declaration
is used.
-/

namespace Contraction

open Finset

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## Configurations over corollas -/

/-- The corolla of a configuration: its positions, with its types. -/
def corolla (C : Conf) : Corolla Ty Pos := ⟨K.positions C, K.typ C⟩

@[simp] theorem corolla_positions (C : Conf) : (K.corolla C).positions = K.positions C :=
  rfl

@[simp] theorem corolla_typ (C : Conf) : (K.corolla C).typ = K.typ C :=
  rfl

/-- A configuration is *over* a corolla when it has its positions, and its types there. The
configurations over a corolla are the basis of the value of a based op at it. -/
def Over (C : Conf) (S : Corolla Ty Pos) : Prop :=
  (K.corolla C).Agree S

theorem over_self (C : Conf) : K.Over C (K.corolla C) :=
  Corolla.Agree.refl _

/-- Configurations agree when a permutation agrees with another on their positions. -/
theorem smul_congr {π π' : Equiv.Perm Pos} {C : Conf} (h : ∀ p ∈ K.positions C, π p = π' p) :
    π • C = π' • C := by
  have hfix : (π'⁻¹ * π) • C = C := K.smul_eq_self fun p hp => by
    rw [Equiv.Perm.mul_apply, h p hp]
    exact Equiv.symm_apply_apply π' p
  calc π • C = π' • ((π'⁻¹ * π) • C) := by rw [smul_smul, mul_inv_cancel_left]
    _ = π' • C := by rw [hfix]

/-- The product of configurations on disjoint positions is over the union of their corollas. -/
theorem over_mul {C C' : Conf} (hd : Disjoint (K.positions C) (K.positions C')) :
    K.Over (K.mul C C') ((K.corolla C).union (K.corolla C')) := by
  refine ⟨by simp [K.positions_mul hd], fun p hp => ?_⟩
  rw [corolla_positions, K.positions_mul hd, Finset.mem_union] at hp
  rw [corolla_typ, Corolla.union_typ]
  by_cases hpC : p ∈ K.positions C
  · rw [K.typ_mul_left hd hpC]
    simp [hpC]
  · rw [K.typ_mul_right hd (hp.resolve_left hpC)]
    simp [hpC]

/-- A permutation carries a matching of a configuration to a matching of the permuted
configuration. -/
theorem isMatching_smul (π : Equiv.Perm Pos) {C : Conf} {N : Finset (Sym2 Pos)}
    (h : K.IsMatching C N) : K.IsMatching (π • C) (N.image (Sym2.map π)) := by
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hdiag, hmem, hcompl⟩ := h.1 P hP
    refine ⟨by rwa [Sym2.isDiag_map π.injective], fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Sym2.mem_map.1 hx
      rw [K.positions_smul, Finset.mem_map_equiv, Equiv.symm_apply_apply]
      exact hmem p hp
    · obtain ⟨p, hp, rfl⟩ := Sym2.mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := Sym2.mem_map.1 hy
      rw [K.typ_smul, K.typ_smul]
      exact hcompl p hp q hq fun h' => hxy (h' ▸ rfl)
  · simp only [Finset.mem_image]
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hPQ
    have hd := h.2 P hP Q hQ fun h' => hPQ (h' ▸ rfl)
    rw [Finset.disjoint_left] at hd ⊢
    intro x hxP hxQ
    rw [Sym2.mem_toFinset] at hxP hxQ
    obtain ⟨p, hp, rfl⟩ := Sym2.mem_map.1 hxP
    obtain ⟨q, hq, hqp⟩ := Sym2.mem_map.1 hxQ
    rw [π.injective hqp] at hq
    exact hd (Sym2.mem_toFinset.2 hp) (Sym2.mem_toFinset.2 hq)

variable {K}

theorem Over.positions_eq {C : Conf} {S : Corolla Ty Pos} (h : K.Over C S) :
    K.positions C = S.positions :=
  h.1

theorem Over.typ_eq {C : Conf} {S : Corolla Ty Pos} (h : K.Over C S) {p : Pos}
    (hp : p ∈ S.positions) : K.typ C p = S.typ p :=
  h.2 p (by rw [h.1]; exact hp)

theorem Over.trans {C : Conf} {S S' : Corolla Ty Pos} (h : K.Over C S) (h' : S.Agree S') :
    K.Over C S' :=
  Corolla.Agree.trans h h'

theorem Over.isMatching {C : Conf} {S : Corolla Ty Pos} (h : K.Over C S)
    {N : Finset (Sym2 Pos)} (hN : IsMatchingOf K.Compl S.positions S.typ N) :
    K.IsMatching C N :=
  hN.of_agree (Corolla.Agree.symm h)

/-- A permutation carries a configuration over `R` to one over `T` when it carries the positions
and the types of `R` to those of `T`. -/
theorem Over.smul {D : Conf} {R T : Corolla Ty Pos} (hD : K.Over D R) {π : Equiv.Perm Pos}
    (hpos : R.positions.map π.toEmbedding = T.positions)
    (htyp : ∀ p ∈ R.positions, T.typ (π p) = R.typ p) : K.Over (π • D) T := by
  refine ⟨?_, fun q hq => ?_⟩
  · rw [corolla_positions, K.positions_smul, hD.positions_eq, hpos]
  · rw [corolla_positions, K.positions_smul, hD.positions_eq, Finset.mem_map_equiv] at hq
    rw [corolla_typ, ← Equiv.apply_symm_apply π q, K.typ_smul, hD.typ_eq hq, htyp _ hq]

/-- The configurations of `C/N`, for `C` over `S`, are over the corolla that `N` leaves of `S`
(under (C1)). -/
theorem over_rest_of_mem_contract (h1 : K.TypesKept) {S : Corolla Ty Pos} {C : Conf}
    (hC : K.Over C S) {N : Finset (Sym2 Pos)} (hN : K.IsMatching C N) {D : Conf}
    (hD : D ∈ (K.contract C N).support) : K.Over D (S.rest N) := by
  have hpos := K.positions_contract hN D hD
  refine ⟨?_, fun p hp => ?_⟩
  · rw [corolla_positions, hpos, Corolla.rest_positions, hC.positions_eq]
  · rw [corolla_positions] at hp
    have hp' := hp
    rw [hpos] at hp'
    rw [corolla_typ, Corolla.rest_typ, h1 hN D hD p hp,
      hC.typ_eq (hC.positions_eq ▸ (Finset.mem_sdiff.1 hp').1)]

/-! ## The based op of a linear contraction system -/

variable (K)

/-- The value of a typed graph `φ` on a configuration `C`: the contraction of `C` along the pairs
of `φ`, carried along a permutation that inverts the origins of `φ`. -/
noncomputable def opMap {S T : Corolla Ty Pos} (φ : TypedGraph K.Compl S T) (C : Conf) :
    Conf →₀ k :=
  (K.contract C φ.pairs).mapDomain (φ.perm • ·)

/-- The bilinear product of combinations commutes with relabellings that commute with the
product. -/
theorem mapDomain_mulCombination {f g g' : Conf → Conf} {F G : Conf →₀ k}
    (h : ∀ D ∈ F.support, ∀ D' ∈ G.support, f (K.mul D D') = K.mul (g D) (g' D')) :
    (K.mulCombination F G).mapDomain f = K.mulCombination (F.mapDomain g) (G.mapDomain g') := by
  unfold mulCombination
  rw [Finsupp.mapDomain_sum, Finsupp.sum_mapDomain_index
    (h := fun E a => (G.mapDomain g').sum fun E' b => Finsupp.single (K.mul E E') (a * b))
    (by simp) (by intro E a₁ a₂; simp [add_mul, Finsupp.sum_add])]
  refine Finsupp.sum_congr fun D hD => ?_
  rw [Finsupp.mapDomain_sum, Finsupp.sum_mapDomain_index
    (h := fun E' b => Finsupp.single (K.mul (g D) E') (F D * b))
    (by simp) (by intro E' b₁ b₂; simp [mul_add])]
  refine Finsupp.sum_congr fun D' hD' => ?_
  rw [Finsupp.mapDomain_single, h D hD D' hD']

variable {K}

theorem opMap_over (h1 : K.TypesKept) {S T : Corolla Ty Pos} (φ : TypedGraph K.Compl S T)
    {C : Conf} (hC : K.Over C S) : ∀ D ∈ (K.opMap φ C).support, K.Over D T := by
  classical
  intro D hD
  obtain ⟨D₀, hD₀, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hD)
  exact (over_rest_of_mem_contract h1 hC (hC.isMatching φ.isMatching) hD₀).smul
    (φ.map_rest_eq fun _ hq => φ.perm_origin hq) (φ.map_rest_typ fun _ hq => φ.perm_origin hq)

theorem opMap_transport (h4 : K.Staged) {S T : Corolla Ty Pos} (τ : TypedGraph K.Compl S T)
    (hτ : τ.pairs = ∅) {π : Equiv.Perm Pos} (hπ : ∀ q ∈ T.positions, π (τ.origin q) = q)
    {C : Conf} (hC : K.Over C S) : K.opMap τ C = Finsupp.single (π • C) 1 := by
  rw [opMap, hτ, h4.1, Finsupp.mapDomain_single]
  congr 1
  refine K.smul_congr fun p hp => τ.perm_eq_on_rest (fun _ hq => τ.perm_origin hq) hπ ?_
  rw [hτ, pairSupport_empty, Finset.sdiff_empty, ← hC.positions_eq]
  exact hp

theorem opMap_comp (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged) {S T U : Corolla Ty Pos}
    (φ : TypedGraph K.Compl S T) (ψ : TypedGraph K.Compl T U) {C : Conf} (hC : K.Over C S) :
    K.opMap (φ.comp ψ) C = (K.opMap φ C).sum fun D a => a • K.opMap ψ D := by
  have hψ : ∀ P ∈ ψ.pairs, ∀ x ∈ P, x ∈ T.positions := fun P hP x hx => ψ.isMatching.mem hP hx
  have hNM := φ.disjoint_pairs_image hψ
  have hm : K.IsMatching C (φ.pairs ∪ ψ.pairs.image (Sym2.map φ.origin)) :=
    hC.isMatching (φ.comp ψ).isMatching
  have hMr := IsMatchingOf.rest (φ.comp ψ).isMatching hNM
  simp only [opMap]
  rw [TypedGraph.comp_pairs, h4.2 hNM hm, Finsupp.mapDomain_sum, Finsupp.sum_mapDomain_index
    (h := fun D a => a • (K.contract D ψ.pairs).mapDomain (ψ.perm • ·))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun D hD => ?_
  have hDo := over_rest_of_mem_contract h1 hC (hC.isMatching φ.isMatching) hD
  have hDM : K.IsMatching D (ψ.pairs.image (Sym2.map φ.origin)) := hDo.isMatching hMr
  have key : K.contract (φ.perm • D) ψ.pairs =
      (K.contract D (ψ.pairs.image (Sym2.map φ.origin))).mapDomain (φ.perm • ·) := by
    have := h2 φ.perm hDM
    rwa [image_image_map_eq_self fun P hP x hx => φ.perm_origin (hψ P hP x hx)] at this
  rw [Finsupp.mapDomain_smul, key, ← Finsupp.mapDomain_comp]
  congr 1
  refine Finsupp.mapDomain_congr rfl fun E hE => ?_
  rw [Function.comp_apply, smul_smul]
  refine K.smul_congr fun p hp => ?_
  rw [K.positions_contract hDM E hE, hDo.positions_eq, Corolla.rest_positions] at hp
  have hp' : p ∈ S.positions \ pairSupport (φ.comp ψ).pairs := by
    rw [TypedGraph.comp_pairs, pairSupport_union, Finset.mem_sdiff, Finset.mem_union, not_or]
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  obtain ⟨u, hu, rfl⟩ := (φ.comp ψ).origin_surj p hp'
  have hcu : (φ.comp ψ).origin u = φ.origin (ψ.origin u) := by
    simp [TypedGraph.comp_origin, hu]
  rw [(φ.comp ψ).perm_origin hu, Equiv.Perm.mul_apply, hcu,
    φ.perm_origin (ψ.origin_mem_positions hu), ψ.perm_origin hu]

theorem opMap_tensor (h1 : K.TypesKept) (h3 : K.Local) (h4 : K.Staged)
    {S S' T T' : Corolla Ty Pos} (φ : TypedGraph K.Compl S T) (φ' : TypedGraph K.Compl S' T')
    (hS : Disjoint S.positions S'.positions) (hT : Disjoint T.positions T'.positions)
    {C C' : Conf} (hC : K.Over C S) (hC' : K.Over C' S') :
    K.opMap (φ.tensor φ' hS hT) (K.mul C C') = K.mulCombination (K.opMap φ C) (K.opMap φ' C') := by
  have hd : Disjoint (K.positions C) (K.positions C') := by
    rw [hC.positions_eq, hC'.positions_eq]
    exact hS
  have hN := hC.isMatching φ.isMatching
  have hN' := hC'.isMatching φ'.isMatching
  simp only [opMap]
  rw [TypedGraph.tensor_pairs, contract_mul_union h3 h4 hd hN hN']
  refine K.mapDomain_mulCombination fun D hD D' hD' => ?_
  rw [K.smul_mul]
  congr 1
  · refine K.smul_congr fun p hp => ?_
    rw [(over_rest_of_mem_contract h1 hC hN hD).positions_eq] at hp
    obtain ⟨q, hq, rfl⟩ := φ.origin_surj p hp
    have hq' : q ∈ (T.union T').positions := by simp [hq]
    have : (φ.tensor φ' hS hT).origin q = φ.origin q := by simp [TypedGraph.tensor_origin, hq]
    rw [φ.perm_origin hq, ← this, (φ.tensor φ' hS hT).perm_origin hq']
  · refine K.smul_congr fun p hp => ?_
    rw [(over_rest_of_mem_contract h1 hC' hN' hD').positions_eq] at hp
    obtain ⟨q, hq, rfl⟩ := φ'.origin_surj p hp
    have hqT : q ∉ T.positions := Finset.disjoint_right.1 hT hq
    have hq' : q ∈ (T.union T').positions := by simp [hq]
    have : (φ.tensor φ' hS hT).origin q = φ'.origin q := by
      simp [TypedGraph.tensor_origin, hqT]
    rw [φ'.perm_origin hq, ← this, (φ.tensor φ' hS hT).perm_origin hq']

end LinearContractionSystem

/-! ## Based ops -/

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf]

/-- A **based op** over the typed graphs, on the configurations of `K` (being placed in Paper II
Section 3, with the identity theorem T5): a value `map φ C` for every typed graph `φ : S → T` and
every configuration `C` over `S`, a finite combination of configurations over `T`, such that

* composition goes to composition (`map_comp`),
* a graph without pairs carries each configuration to one configuration, along any permutation
  that inverts its origins (`map_transport`): the op is based,
* the tensor product of graphs goes to the product of configurations (`map_tensor`).

Only the positions, types, permutations and products of `K` are used; its contraction and its
symbol map are not. -/
structure BasedOp (K : LinearContractionSystem k Sym Ty Pos Conf) where
  /-- The value of a typed graph on a configuration over its source. -/
  map : ∀ {S T : Corolla Ty Pos}, TypedGraph K.Compl S T → Conf → (Conf →₀ k)
  map_over : ∀ {S T : Corolla Ty Pos} (φ : TypedGraph K.Compl S T) {C : Conf}, K.Over C S →
    ∀ D ∈ (map φ C).support, K.Over D T
  map_comp : ∀ {S T U : Corolla Ty Pos} (φ : TypedGraph K.Compl S T)
    (ψ : TypedGraph K.Compl T U) {C : Conf}, K.Over C S →
      map (φ.comp ψ) C = (map φ C).sum fun D a => a • map ψ D
  map_transport : ∀ {S T : Corolla Ty Pos} (τ : TypedGraph K.Compl S T), τ.pairs = ∅ →
    ∀ {π : Equiv.Perm Pos}, (∀ q ∈ T.positions, π (τ.origin q) = q) → ∀ {C : Conf},
      K.Over C S → map τ C = Finsupp.single (π • C) 1
  map_tensor : ∀ {S S' T T' : Corolla Ty Pos} (φ : TypedGraph K.Compl S T)
    (φ' : TypedGraph K.Compl S' T') (hS : Disjoint S.positions S'.positions)
    (hT : Disjoint T.positions T'.positions) {C C' : Conf}, K.Over C S → K.Over C' S' →
      map (φ.tensor φ' hS hT) (K.mul C C') = K.mulCombination (map φ C) (map φ' C')

namespace LinearContractionSystem

variable (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- **The based op of a linear contraction system** satisfying (C1)–(C4): the value of a typed
graph is the contraction along its pairs, carried along its origins. -/
noncomputable def toBasedOp (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) :
    BasedOp K where
  map φ C := K.opMap φ C
  map_over φ _ hC := opMap_over h1 φ hC
  map_comp φ ψ _ hC := opMap_comp h1 h2 h4 φ ψ hC
  map_transport τ hτ _ hπ _ hC := opMap_transport h4 τ hτ hπ hC
  map_tensor φ φ' hS hT _ _ hC hC' := opMap_tensor h1 h3 h4 φ φ' hS hT hC hC'

end LinearContractionSystem

namespace BasedOp

variable {K : LinearContractionSystem k Sym Ty Pos Conf} (O : BasedOp K)

theorem map_id {S : Corolla Ty Pos} {C : Conf} (hC : K.Over C S) :
    O.map (TypedGraph.id S) C = Finsupp.single C 1 := by
  rw [O.map_transport _ rfl (π := 1) (fun _ _ => rfl) hC, one_smul]

theorem map_transport_comp {S T U : Corolla Ty Pos} (τ : TypedGraph K.Compl S T)
    (hτ : τ.pairs = ∅) {π : Equiv.Perm Pos} (hπ : ∀ q ∈ T.positions, π (τ.origin q) = q)
    (ψ : TypedGraph K.Compl T U) {C : Conf} (hC : K.Over C S) :
    O.map (τ.comp ψ) C = O.map ψ (π • C) := by
  rw [O.map_comp _ _ hC, O.map_transport τ hτ hπ hC,
    Finsupp.sum_single_index (h := fun D a => a • O.map ψ D) (zero_smul _ _), one_smul]

theorem map_comp_transport {S T U : Corolla Ty Pos} (φ : TypedGraph K.Compl S T)
    (τ : TypedGraph K.Compl T U) (hτ : τ.pairs = ∅) {π : Equiv.Perm Pos}
    (hπ : ∀ q ∈ U.positions, π (τ.origin q) = q) {C : Conf} (hC : K.Over C S) :
    O.map (φ.comp τ) C = (O.map φ C).mapDomain (π • ·) := by
  rw [O.map_comp _ _ hC, Finsupp.mapDomain]
  refine Finsupp.sum_congr fun D hD => ?_
  rw [O.map_transport τ hτ hπ (O.map_over φ hC D hD), Finsupp.smul_single_one]

/-- The value of a cast is the value of the graph. -/
theorem map_cast {S T S' T' : Corolla Ty Pos} (φ : TypedGraph K.Compl S T) (hS : S.Agree S')
    (hT : T.Agree T') {C : Conf} (hC : K.Over C S') : O.map (φ.cast hS hT) C = O.map φ C := by
  have hCS : K.Over C S := hC.trans hS.symm
  have hrefl : ∀ D : Conf, (Equiv.refl Pos) • D = D := fun D => K.smul_eq_self fun _ _ => rfl
  rw [TypedGraph.cast_eq_transportAgree_comp,
    O.map_transport_comp _ rfl (π := Equiv.refl Pos) (fun _ _ => by simp) _ hC, hrefl,
    O.map_comp_transport _ _ rfl (π := Equiv.refl Pos) (fun _ _ => by simp) hCS]
  conv_rhs => rw [← Finsupp.mapDomain_id (v := O.map φ C)]
  exact Finsupp.mapDomain_congr rfl fun D _ => hrefl D

/-- Loop contractions along the same pairs, between agreeing corollas, have the same values. -/
theorem map_loop_congr {S T S' T' : Corolla Ty Pos} {N : Finset (Sym2 Pos)}
    (hN : IsMatchingOf K.Compl S.positions S.typ N) (hT : (S.rest N).Agree T)
    (hN' : IsMatchingOf K.Compl S'.positions S'.typ N) (hT' : (S'.rest N).Agree T')
    (hS : S.Agree S') {C : Conf} (hC : K.Over C S) :
    O.map (TypedGraph.loop S' T' N hN' hT') C = O.map (TypedGraph.loop S T N hN hT) C := by
  rw [TypedGraph.loop_eq_cast hN hT hN' hT' hS
      (hT.symm.trans ((Corolla.rest_agree_rest hS N).trans hT')),
    O.map_cast _ _ _ (hC.trans hS)]

/-! ## The linear contraction system of a based op -/

open Classical in
/-- The contraction of a based op: the value on `C` of the loop contraction along `N`. -/
noncomputable def contract (C : Conf) (N : Finset (Sym2 Pos)) : Conf →₀ k :=
  if h : K.IsMatching C N then
    O.map (TypedGraph.loop (K.corolla C) ((K.corolla C).rest N) N h (Corolla.Agree.refl _)) C
  else 0

theorem contract_of_isMatching {C : Conf} {N : Finset (Sym2 Pos)} (h : K.IsMatching C N) :
    O.contract C N = O.map
      (TypedGraph.loop (K.corolla C) ((K.corolla C).rest N) N h (Corolla.Agree.refl _)) C := by
  rw [contract, dite_eq_left h]

/-- **The linear contraction system of a based op**: `K` with its contraction replaced by the
values of the op on loop contractions. -/
noncomputable def toSystem : LinearContractionSystem k Sym Ty Pos Conf :=
  { K with
    contract := O.contract
    positions_contract := fun {C N} h D hD => by
      rw [O.contract_of_isMatching h] at hD
      exact (O.map_over _ (K.over_self C) D hD).positions_eq }

theorem toSystem_contract : O.toSystem.contract = O.contract :=
  rfl

/-- **(C1)** holds in the system of a based op. -/
theorem typesKept : O.toSystem.TypesKept := by
  intro C N h D hD p hp
  have h' : K.IsMatching C N := h
  change D ∈ (O.contract C N).support at hD
  rw [O.contract_of_isMatching h'] at hD
  have hDo := O.map_over _ (K.over_self C) D hD
  exact hDo.typ_eq (by rw [← hDo.positions_eq]; exact hp)

/-- **(C4)** holds in the system of a based op. -/
theorem staged : O.toSystem.Staged := by
  refine ⟨fun C => ?_, fun C N N' hd h => ?_⟩
  · show O.contract C ∅ = _
    rw [O.contract_of_isMatching isMatchingOf_empty,
      O.map_transport _ rfl (π := 1) (fun _ _ => rfl) (K.over_self C), one_smul]
  · have h' : IsMatchingOf K.Compl (K.corolla C).positions (K.corolla C).typ (N ∪ N') := h
    have hN := h'.subset Finset.subset_union_left
    have hN'r := IsMatchingOf.rest h' hd
    show O.contract C (N ∪ N') = (O.contract C N).sum fun D a => a • O.contract D N'
    have e : TypedGraph.loop (K.corolla C) ((K.corolla C).rest (N ∪ N')) (N ∪ N') h'
        (Corolla.Agree.refl _) =
        ((TypedGraph.loop (K.corolla C) ((K.corolla C).rest N) N hN (Corolla.Agree.refl _)).comp
          (TypedGraph.loop ((K.corolla C).rest N) (((K.corolla C).rest N).rest N') N' hN'r
            (Corolla.Agree.refl _))).cast (Corolla.Agree.refl _)
          (Corolla.rest_rest_agree (K.corolla C) N N') := by
      ext1
      · simp [TypedGraph.comp_pairs, Sym2.map_id']
      · funext u
        simp [TypedGraph.comp_origin]
    rw [O.contract_of_isMatching h', O.contract_of_isMatching hN, e,
      O.map_cast _ _ _ (K.over_self C), O.map_comp _ _ (K.over_self C)]
    refine Finsupp.sum_congr fun D hD => ?_
    have hDo := O.map_over _ (K.over_self C) D hD
    have hDN' : IsMatchingOf K.Compl (K.corolla D).positions (K.corolla D).typ N' :=
      hDo.isMatching hN'r
    rw [O.contract_of_isMatching hDN',
      O.map_loop_congr hN'r (Corolla.Agree.refl _) hDN' (Corolla.Agree.refl _) hDo.symm hDo]

/-- **(C2)** holds in the system of a based op. -/
theorem natural : O.toSystem.Natural := by
  intro π C N h
  have h' : K.IsMatching C N := h
  have hπN : IsMatchingOf K.Compl (K.corolla (π • C)).positions (K.corolla (π • C)).typ
      (N.image (Sym2.map π)) := K.isMatching_smul π h'
  have h'' : IsMatchingOf K.Compl (K.corolla C).positions (K.corolla C).typ N := h'
  show O.contract (π • C) (N.image (Sym2.map π)) = Finsupp.mapDomain (π • ·) (O.contract C N)
  have hT : (K.corolla (π • C)).positions = (K.corolla C).positions.map π.toEmbedding :=
    K.positions_smul π C
  have htyp : ∀ p ∈ (K.corolla C).positions, (K.corolla (π • C)).typ (π p) = (K.corolla C).typ p :=
    fun p _ => K.typ_smul π C p
  have hT' : ((K.corolla (π • C)).rest (N.image (Sym2.map π))).positions =
      ((K.corolla C).rest N).positions.map π.toEmbedding := by
    rw [Corolla.rest_positions, Corolla.rest_positions, hT, Finset.map_sdiff,
      pairSupport_image_perm]
  have htyp' : ∀ p ∈ ((K.corolla C).rest N).positions,
      ((K.corolla (π • C)).rest (N.image (Sym2.map π))).typ (π p) = ((K.corolla C).rest N).typ p :=
    fun p _ => K.typ_smul π C p
  have hτπ : ∀ q ∈ (K.corolla (π • C)).positions,
      π ((TypedGraph.transport π (K.corolla C) (K.corolla (π • C)) hT htyp :
        TypedGraph K.Compl _ _).origin q) = q := fun q hq => by
    show π (if q ∈ (K.corolla (π • C)).positions then π.symm q else q) = q
    rw [ite_eq_left hq, Equiv.apply_symm_apply]
  have hτ'π : ∀ q ∈ ((K.corolla (π • C)).rest (N.image (Sym2.map π))).positions,
      π ((TypedGraph.transport π ((K.corolla C).rest N)
        ((K.corolla (π • C)).rest (N.image (Sym2.map π))) hT' htyp' :
          TypedGraph K.Compl _ _).origin q) = q := fun q hq => by
    show π (if q ∈ ((K.corolla (π • C)).rest (N.image (Sym2.map π))).positions then π.symm q
      else q) = q
    rw [ite_eq_left hq, Equiv.apply_symm_apply]
  have hM : N = (N.image (Sym2.map π)).image (Sym2.map
      (TypedGraph.transport π (K.corolla C) (K.corolla (π • C)) hT htyp :
        TypedGraph K.Compl _ _).origin) := by
    refine (image_image_map_eq_self fun P hP x hx => ?_).symm
    have hxC : π x ∈ (K.corolla (π • C)).positions := by
      rw [hT, Finset.mem_map_equiv, Equiv.symm_apply_apply]
      exact h'.mem hP hx
    show (if π x ∈ (K.corolla (π • C)).positions then π.symm (π x) else π x) = x
    rw [ite_eq_left hxC, Equiv.symm_apply_apply]
  have hτo : ∀ q ∈ ((K.corolla (π • C)).rest (N.image (Sym2.map π))).positions,
      (TypedGraph.transport π ((K.corolla C).rest N)
        ((K.corolla (π • C)).rest (N.image (Sym2.map π))) hT' htyp' :
          TypedGraph K.Compl _ _).origin q =
      (TypedGraph.transport π (K.corolla C) (K.corolla (π • C)) hT htyp :
        TypedGraph K.Compl _ _).origin q := fun q hq => by
    show (if q ∈ ((K.corolla (π • C)).rest (N.image (Sym2.map π))).positions then π.symm q
      else q) = if q ∈ (K.corolla (π • C)).positions then π.symm q else q
    rw [ite_eq_left hq, ite_eq_left (Finset.mem_sdiff.1 hq).1]
  rw [O.contract_of_isMatching hπN, O.contract_of_isMatching h',
    ← O.map_transport_comp _ rfl hτπ _ (K.over_self C),
    TypedGraph.transport_comp_loop _ rfl hπN (Corolla.Agree.refl _) hM h'' (Corolla.Agree.refl _)
      _ rfl hτo,
    O.map_comp_transport _ _ rfl hτ'π (K.over_self C)]

/-- **(C3)** holds in the system of a based op. -/
theorem «local» : O.toSystem.Local := by
  intro C C' N hd h
  have h' : IsMatchingOf K.Compl (K.corolla C).positions (K.corolla C).typ N := h
  show O.contract (K.mul C C') N = Finsupp.mapDomain (fun D => K.mul D C') (O.contract C N)
  have hS : Disjoint (K.corolla C).positions (K.corolla C').positions := hd
  have hag := K.over_mul hd
  have hU : IsMatchingOf K.Compl (K.corolla (K.mul C C')).positions
      (K.corolla (K.mul C C')).typ N := hag.isMatching (h'.union_left hS)
  have hTS : Disjoint ((K.corolla C).rest N).positions (K.corolla C').positions :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset hS
  rw [O.contract_of_isMatching hU, O.contract_of_isMatching h',
    O.map_loop_congr (h'.union_left hS)
      (Corolla.rest_union_agree (Corolla.Agree.refl _) hS h'.pairSupport_subset) hU
      (Corolla.Agree.refl _) hag.symm hag,
    ← TypedGraph.tensor_loop_id h' (Corolla.Agree.refl _) hS hTS,
    O.map_tensor _ _ _ _ (K.over_self C) (K.over_self C'), O.map_id (K.over_self C'),
    K.mulCombination_single_right]

end BasedOp

/-! ## The correspondence -/

namespace LinearContractionSystem

variable (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- **From a system to its op and back**: the system of the based op of a linear contraction
system satisfying (C1)–(C4) has its contractions along matchings. -/
theorem toBasedOp_toSystem_contract (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (h4 : K.Staged) {C : Conf} {N : Finset (Sym2 Pos)} (h : K.IsMatching C N) :
    (K.toBasedOp h1 h2 h3 h4).toSystem.contract C N = K.contract C N := by
  show (K.toBasedOp h1 h2 h3 h4).contract C N = _
  rw [BasedOp.contract_of_isMatching _ h]
  show (K.contract C N).mapDomain (TypedGraph.perm _ • ·) = _
  conv_rhs => rw [← Finsupp.mapDomain_id (v := K.contract C N)]
  refine Finsupp.mapDomain_congr rfl fun D hD => K.smul_eq_self fun p hp => ?_
  have hp' : p ∈ ((K.corolla C).rest N).positions := by
    rw [Corolla.rest_positions, corolla_positions, ← K.positions_contract h D hD]
    exact hp
  exact TypedGraph.perm_origin _ hp'

/-- **Unitarity (U)** of a system satisfying (C1)–(C4) is the condition that its based op carries
each configuration to `0` or to one configuration, on every typed graph. -/
theorem unitary_iff_toBasedOp (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (h4 : K.Staged) :
    K.Unitary ↔ ∀ {S T : Corolla Ty Pos} (φ : TypedGraph K.Compl S T) {C : Conf}, K.Over C S →
      (K.toBasedOp h1 h2 h3 h4).map φ C = 0 ∨
        ∃ D, (K.toBasedOp h1 h2 h3 h4).map φ C = Finsupp.single D 1 := by
  constructor
  · intro hU S T φ C hC
    show K.opMap φ C = 0 ∨ ∃ D, K.opMap φ C = Finsupp.single D 1
    rcases hU (hC.isMatching φ.isMatching) with h0 | ⟨D, hD⟩
    · left
      rw [opMap, h0, Finsupp.mapDomain_zero]
    · right
      exact ⟨φ.perm • D, by rw [opMap, hD, Finsupp.mapDomain_single]⟩
  · intro h C N hN
    rw [← K.toBasedOp_toSystem_contract h1 h2 h3 h4 hN]
    show (K.toBasedOp h1 h2 h3 h4).contract C N = 0 ∨
      ∃ D, (K.toBasedOp h1 h2 h3 h4).contract C N = Finsupp.single D 1
    rw [BasedOp.contract_of_isMatching _ hN]
    exact h _ (K.over_self C)

end LinearContractionSystem

namespace BasedOp

variable {K : LinearContractionSystem k Sym Ty Pos Conf} (O : BasedOp K)

/-- **From an op to its system and back**: the based op of the system of a based op has its
values, on every typed graph and every configuration over its source. -/
theorem toSystem_toBasedOp_map {S T : Corolla Ty Pos} (φ : TypedGraph K.Compl S T) {C : Conf}
    (hC : K.Over C S) :
    (O.toSystem.toBasedOp O.typesKept O.natural O.local O.staged).map φ C = O.map φ C := by
  have hm : IsMatchingOf K.Compl (K.corolla C).positions (K.corolla C).typ φ.pairs :=
    hC.isMatching φ.isMatching
  show (O.contract C φ.pairs).mapDomain (φ.perm • ·) = _
  rw [O.contract_of_isMatching hm,
    O.map_loop_congr φ.isMatching (Corolla.Agree.refl _) hm (Corolla.Agree.refl _) hC.symm hC]
  conv_rhs => rw [← TypedGraph.loop_comp_transportPart φ]
  rw [O.map_comp_transport _ φ.transportPart rfl (π := φ.perm) (fun _ hq => φ.perm_origin hq) hC]

end BasedOp

/-! ## Realisation is not a relation -/

namespace LinearContractionSystem

section UnitSystem

variable (k Sym Ty Pos) [Inhabited Ty]

/-- The *unit system*: its one configuration is the unit, on no position, and every contraction
keeps it. -/
noncomputable def unitSystem : LinearContractionSystem k Sym Ty Pos Unit where
  Compl _ _ := False
  compl_symm h := h
  sym _ := none
  isSome_sym h := False.elim h
  sym_eq h := False.elim h
  positions _ := ∅
  typ _ _ := default
  positions_smul _ _ := by simp
  typ_smul _ _ _ := rfl
  smul_eq_self _ := rfl
  mul _ _ := ()
  one := ()
  positions_one := rfl
  positions_mul _ := by simp
  typ_mul_left _ _ := rfl
  typ_mul_right _ _ := rfl
  smul_mul _ _ _ := rfl
  mul_comm_of_disjoint _ := rfl
  mul_assoc_of_disjoint _ _ _ := rfl
  one_mul_eq _ := rfl
  contract C _ := Finsupp.single C 1
  positions_contract _ _ _ := by simp

theorem unitSystem_typesKept : (unitSystem k Sym Ty Pos).TypesKept :=
  fun _ _ _ _ _ _ _ => rfl

theorem unitSystem_natural : (unitSystem k Sym Ty Pos).Natural :=
  fun _ _ _ _ => Finsupp.mapDomain_single.symm

theorem unitSystem_local : (unitSystem k Sym Ty Pos).Local :=
  fun _ _ _ _ _ => Finsupp.mapDomain_single.symm

theorem unitSystem_staged : (unitSystem k Sym Ty Pos).Staged :=
  ⟨fun _ => rfl, fun C _ _ _ _ => by
    show Finsupp.single C 1 = (Finsupp.single C 1).sum fun D a => a • Finsupp.single D 1
    rw [Finsupp.sum_single_index (h := fun D a => a • Finsupp.single D 1) (zero_smul _ _),
      one_smul]⟩

theorem unitSystem_unitary : (unitSystem k Sym Ty Pos).Unitary :=
  fun C _ _ => Or.inr ⟨C, rfl⟩

/-- **Realisation (R) is not a relation**: the unit system satisfies (C1)–(C4), and its based op
gives every two parallel typed graphs the same value, so it satisfies every relation among typed
graphs; but it is not realised as soon as there is a type. -/
theorem unitSystem_map_eq {S T : Corolla Ty Pos}
    (φ ψ : TypedGraph (unitSystem k Sym Ty Pos).Compl S T) (C : Unit) :
    ((unitSystem k Sym Ty Pos).toBasedOp (unitSystem_typesKept k Sym Ty Pos)
        (unitSystem_natural k Sym Ty Pos) (unitSystem_local k Sym Ty Pos)
        (unitSystem_staged k Sym Ty Pos)).map φ C =
      ((unitSystem k Sym Ty Pos).toBasedOp (unitSystem_typesKept k Sym Ty Pos)
        (unitSystem_natural k Sym Ty Pos) (unitSystem_local k Sym Ty Pos)
        (unitSystem_staged k Sym Ty Pos)).map ψ C := by
  show Finsupp.mapDomain _ (Finsupp.single C 1) = Finsupp.mapDomain _ (Finsupp.single C 1)
  rw [Finsupp.mapDomain_single]

theorem not_realised_unitSystem : ¬ (unitSystem k Sym Ty Pos).Realised := by
  rintro ⟨h, -⟩
  obtain ⟨_, p, hp, -⟩ := h default
  exact (Finset.singleton_nonempty p).ne_empty hp.symm

end UnitSystem

end LinearContractionSystem

end Contraction
