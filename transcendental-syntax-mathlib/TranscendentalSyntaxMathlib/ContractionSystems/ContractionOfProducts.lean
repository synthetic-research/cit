import TranscendentalSyntaxMathlib.ContractionSystems.ContractionSystem

/-!
# Contraction of products

Paper II (Algebra) at main 1bc4e5e9, Definition 3.1 (ALG-013), and the step *contraction of
products* of the proof of the identity theorem T5, which is being placed in Paper II Section 3: in
a linear contraction system,

  `(C₁ C₂)/(N₁ ∪ N₂) = (C₁/N₁) (C₂/N₂)`

for configurations `C₁` and `C₂` on disjoint positions and matchings `N₁` of `C₁` and `N₂` of
`C₂`.

* `mulCombination`: the product of two finite formal combinations of configurations, extended
  bilinearly from the product of configurations.
* `isMatching_mul_union`: `N₁ ∪ N₂` is a matching of `C₁ C₂`.
* `contract_mul_union` (**contraction of products**): the identity above, under locality (C3) and
  the second half of staging (C4). The proof stages `N₁ ∪ N₂` as `N₁` then `N₂`, and applies
  (C3) to each factor, through the commutativity of the product.
* `local_iff_contract_mul_union`: under (C4), (C3) holds exactly when contraction of products
  does. (C3) is its case `N₂ = ∅`.

Paper I's Lemma 4.3, for finite families in the contraction systems of its Definition 4.2, is
`contract_prod` in `TranscendentalSyntaxMathlib/ContractionSystems/ProductsOfFamilies.lean`.

The paper's product is commutative up to the bijection that moves the tags, so its proof of the
identity transports along that bijection and uses naturality (C2). Here positions lie in one type,
the product of configurations on disjoint positions is commutative on the nose, and neither (C1) nor
(C2) is used.

The package declarations used are `LinearContractionSystem`, `IsMatching`, `Local`, `Staged` and
`pairSupport` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`). No core
declaration is used.
-/

namespace Contraction

namespace LinearContractionSystem

open Finset

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- The product of two finite formal combinations of configurations, extended bilinearly from the
product of configurations. -/
noncomputable def mulCombination (F G : Conf →₀ k) : Conf →₀ k :=
  F.sum fun D a => G.sum fun D' b => Finsupp.single (K.mul D D') (a * b)

theorem mulCombination_single_right (F : Conf →₀ k) (C' : Conf) :
    K.mulCombination F (Finsupp.single C' 1) = Finsupp.mapDomain (fun D => K.mul D C') F := by
  unfold mulCombination
  rw [Finsupp.mapDomain]
  refine Finsupp.sum_congr fun D _ => ?_
  rw [Finsupp.sum_single_index (by rw [mul_zero, Finsupp.single_zero]), mul_one]

variable {K}

/-- The positions of the pairs of a matching are positions of the configuration. -/
theorem IsMatching.mem_positions {C : Conf} {N : Finset (Sym2 Pos)} (h : K.IsMatching C N)
    {P : Sym2 Pos} (hP : P ∈ N) {p : Pos} (hp : p ∈ P) : p ∈ K.positions C :=
  (h.1 P hP).2.1 p hp

/-- Matchings of configurations on disjoint positions have no pair in common. -/
theorem disjoint_of_isMatching {C C' : Conf} {N N' : Finset (Sym2 Pos)}
    (hd : Disjoint (K.positions C) (K.positions C')) (hN : K.IsMatching C N)
    (hN' : K.IsMatching C' N') : Disjoint N N' := by
  rw [Finset.disjoint_left]
  intro P hP hP'
  exact Finset.disjoint_left.1 hd (hN.mem_positions hP (Sym2.out_fst_mem P))
    (hN'.mem_positions hP' (Sym2.out_fst_mem P))

/-- The union of matchings of two configurations on disjoint positions is a matching of their
product. -/
theorem isMatching_mul_union {C C' : Conf} {N N' : Finset (Sym2 Pos)}
    (hd : Disjoint (K.positions C) (K.positions C')) (hN : K.IsMatching C N)
    (hN' : K.IsMatching C' N') : K.IsMatching (K.mul C C') (N ∪ N') := by
  refine ⟨fun P hP => ?_, fun P hP Q hQ hPQ => ?_⟩
  · rcases Finset.mem_union.1 hP with hP | hP
    · refine ⟨(hN.1 P hP).1, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
      · rw [K.positions_mul hd]
        exact Finset.mem_union_left _ (hN.mem_positions hP hp)
      · rw [K.typ_mul_left hd (hN.mem_positions hP hp), K.typ_mul_left hd (hN.mem_positions hP hq)]
        exact (hN.1 P hP).2.2 p hp q hq hpq
    · refine ⟨(hN'.1 P hP).1, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
      · rw [K.positions_mul hd]
        exact Finset.mem_union_right _ (hN'.mem_positions hP hp)
      · rw [K.typ_mul_right hd (hN'.mem_positions hP hp),
          K.typ_mul_right hd (hN'.mem_positions hP hq)]
        exact (hN'.1 P hP).2.2 p hp q hq hpq
  · have key : ∀ {M : Finset (Sym2 Pos)} {D : Conf}, K.IsMatching D M → ∀ R ∈ M,
        R.toFinset ⊆ K.positions D := fun hM R hR p hp =>
      hM.mem_positions hR (Sym2.mem_toFinset.1 hp)
    rcases Finset.mem_union.1 hP with hP | hP <;> rcases Finset.mem_union.1 hQ with hQ | hQ
    · exact hN.2 P hP Q hQ hPQ
    · exact Finset.disjoint_of_subset_left (key hN P hP)
        (Finset.disjoint_of_subset_right (key hN' Q hQ) hd)
    · exact Finset.disjoint_of_subset_left (key hN' P hP)
        (Finset.disjoint_of_subset_right (key hN Q hQ) hd.symm)
    · exact hN'.2 P hP Q hQ hPQ

/-- The configurations of a contraction along a matching lie on positions of the configuration. -/
theorem positions_subset_of_mem_support {C D : Conf} {N : Finset (Sym2 Pos)}
    (hN : K.IsMatching C N) (hD : D ∈ (K.contract C N).support) :
    K.positions D ⊆ K.positions C := by
  rw [K.positions_contract hN D hD]
  exact Finset.sdiff_subset

/-- **Contraction of products** (Paper II at main 1bc4e5e9, Definition 3.1, ALG-013; the step
*contraction of products* of the proof of the identity theorem T5, being placed in Paper II
Section 3): `(C₁ C₂)/(N₁ ∪ N₂) = (C₁/N₁) (C₂/N₂)` for configurations on disjoint positions and
matchings `N₁` of `C₁` and `N₂` of `C₂`, under locality (C3) and staging (C4). Of (C4) only the
splitting `C/(N ∪ N') = (C/N)/N'` is used, and neither (C1) nor (C2). -/
theorem contract_mul_union (h3 : K.Local) (h4 : K.Staged) {C C' : Conf}
    {N N' : Finset (Sym2 Pos)} (hd : Disjoint (K.positions C) (K.positions C'))
    (hN : K.IsMatching C N) (hN' : K.IsMatching C' N') :
    K.contract (K.mul C C') (N ∪ N') = K.mulCombination (K.contract C N) (K.contract C' N') := by
  rw [h4.2 (disjoint_of_isMatching hd hN hN') (isMatching_mul_union hd hN hN'), h3 hd hN,
    Finsupp.sum_mapDomain_index (h := fun D a => a • K.contract D N') (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]
  unfold mulCombination
  refine Finsupp.sum_congr fun D hD => ?_
  have hdD : Disjoint (K.positions D) (K.positions C') :=
    Finset.disjoint_of_subset_left (positions_subset_of_mem_support hN hD) hd
  rw [K.mul_comm_of_disjoint hdD, h3 hdD.symm hN', Finsupp.mapDomain, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun D' hD' => ?_
  have hdD' : Disjoint (K.positions D') (K.positions D) :=
    Finset.disjoint_of_subset_left (positions_subset_of_mem_support hN' hD') hdD.symm
  rw [K.mul_comm_of_disjoint hdD', Finsupp.smul_single, smul_eq_mul]

/-- Under staging (C4), locality (C3) holds exactly when contraction of products does (Paper II at
main 1bc4e5e9, Definition 3.1, ALG-013): (C3) is the case `N₂ = ∅` of contraction of products. -/
theorem local_iff_contract_mul_union (h4 : K.Staged) :
    K.Local ↔ ∀ ⦃C C' : Conf⦄ ⦃N N' : Finset (Sym2 Pos)⦄,
      Disjoint (K.positions C) (K.positions C') → K.IsMatching C N → K.IsMatching C' N' →
        K.contract (K.mul C C') (N ∪ N') =
          K.mulCombination (K.contract C N) (K.contract C' N') := by
  refine ⟨fun h3 C C' N N' hd hN hN' => contract_mul_union h3 h4 hd hN hN',
    fun h C C' N hd hN => ?_⟩
  have := h hd hN (K.isMatching_empty C')
  rwa [Finset.union_empty, h4.1, mulCombination_single_right] at this

end LinearContractionSystem

end Contraction
