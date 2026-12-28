import TranscendentalSyntaxMathlib.ContractionSystems.ExactConditions

/-!
# The module law

Paper II (Algebra) at main c21fa109, Theorem 5.14(2), *Exact conditions, module law* (ALG-053), in a
linear contraction system (Definition 3.1, ALG-013), for products of configurations: the product
of two configurations on disjoint positions is the product of the system, and that of a formal
combination `F` with a configuration `G` is `mulRight G F`.

* `expectation_mulRight_of_noPositionOn`: under locality (C3), `E_{B,R}[F G] = E_{B,R}[F] G` when
  `G` has no position on `B`. No other axiom is used.
* `expectation_mulRight_of_full`: under (C1) and (C3), the same identity holds for `F ∈ Λ_L` and
  `G ∈ Img_{B,R} ∩ Λ_L` when `L` is in the full regime for `B` and `R`.
* `full_of_toOrbits_expectation_mul`: if products are realised (`ProductsRealised`) and the
  identity holds, read in classes, for every two configurations `F ∈ Λ_L` and
  `G ∈ Img_{B,R} ∩ Λ_L` on disjoint positions, then `L` is in the full regime. No axiom is used.
* `toOrbits_module_law_iff`: the two together, under (C1) and (C3).

The paper states the module law on the series of the configuration algebra, whose product is the
product of classes; for configurations on disjoint positions it is the class of their product. The
statements here are the paper's for configurations `F` and `G` (and, in sufficiency, for
combinations `F`); the paper's statement on combinations and series follows by bilinearity.

The package declarations used are `LinearContractionSystem` with `TypesKept`, `Local`,
`isMatching_singleton`, `positions_mul`, `typ_mul_left` and `typ_mul_right`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `pairs`, `edge`, `weighted`, `forcedWeight`,
`freeWeight`, `project`, `Kept`, `Required`, `typesOn`, `expectation` and their lemmas
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `Orbits`, `toOrbits` and `toOrbits_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `Full`, `TypesIn`, `out_mk_iff`, `toOrbits_mem_supported`,
`toOrbits_ne_zero`, `pairs_eq_singleton`, `expectation_single_of_card_le_one` and
`positions_eq_empty_of_two_positions` (`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`);
`LocallyNilpotent`, `locExp`, `locExp_apply` and `expSum` (`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`). No core
declaration is used.
-/

namespace Contraction

namespace LinearContractionSystem

open Finset

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- Multiplication on the right by a configuration `G`, on formal combinations. -/
noncomputable def mulRight (G : Conf) : (Conf →₀ k) →ₗ[k] (Conf →₀ k) :=
  Finsupp.lmapDomain k k fun D => K.mul D G

theorem mulRight_single (G D : Conf) (a : k) :
    K.mulRight G (Finsupp.single D a) = Finsupp.single (K.mul D G) a := by
  simp [mulRight]

/-- A configuration has *no position on* `B` when no type of it has its symbol in `B`. -/
def NoPositionOn (B : Set Sym) (C : Conf) : Prop :=
  ∀ p ∈ K.positions C, K.typ C p ∉ K.typesOn B

/-- **Products are realised** (Theorem 5.14(2), ALG-053): every two complementary types, possibly
equal, are the types of two configurations on one position each, whose product contracts along its
pair to a nonzero combination. -/
def ProductsRealised : Prop :=
  ∀ ⦃a b : Ty⦄, K.Compl a b → ∃ C C' p q, p ≠ q ∧ K.positions C = {p} ∧ K.positions C' = {q} ∧
    K.typ C p = a ∧ K.typ C' q = b ∧ K.contract (K.mul C C') {s(p, q)} ≠ 0

/-! ## Pairs of a product -/

theorem mem_positions_mul_left {D G : Conf} (hd : Disjoint (K.positions D) (K.positions G))
    {p : Pos} (hp : p ∈ K.positions D) : p ∈ K.positions (K.mul D G) := by
  rw [K.positions_mul hd]
  exact mem_union_left _ hp

theorem mem_positions_mul_right {D G : Conf} (hd : Disjoint (K.positions D) (K.positions G))
    {p : Pos} (hp : p ∈ K.positions G) : p ∈ K.positions (K.mul D G) := by
  rw [K.positions_mul hd]
  exact mem_union_right _ hp

theorem isPair_mul_iff {D G : Conf} (hd : Disjoint (K.positions D) (K.positions G))
    {P : Sym2 Pos} (hP : ∀ p ∈ P, p ∈ K.positions D) :
    K.IsPair (K.mul D G) P ↔ K.IsPair D P := by
  simp only [IsPair, IsPairOf]
  refine and_congr Iff.rfl (and_congr ⟨fun _ => hP, fun _ p hp => K.mem_positions_mul_left hd
    (hP p hp)⟩ ?_)
  refine forall₂_congr fun p hp => forall₂_congr fun q hq => ?_
  rw [K.typ_mul_left hd (hP p hp), K.typ_mul_left hd (hP q hq)]

theorem edge_mul {D G : Conf} (hd : Disjoint (K.positions D) (K.positions G)) {P : Sym2 Pos}
    (hP : ∀ p ∈ P, p ∈ K.positions D) : K.edge (K.mul D G) P = K.edge D P := by
  simp only [edge]
  exact Sym2.map_congr rfl fun p hp => K.typ_mul_left hd (hP p hp)

theorem kept_mul_iff {R : Set Ty} {B : Set Sym} {D G : Conf}
    (hd : Disjoint (K.positions D) (K.positions G)) :
    K.Kept R B (K.mul D G) ↔ K.Kept R B D ∧ K.Kept R B G := by
  constructor
  · intro h
    refine ⟨fun p hp hreq => h p (K.mem_positions_mul_left hd hp) ?_,
      fun p hp hreq => h p (K.mem_positions_mul_right hd hp) ?_⟩
    · rwa [Required, K.typ_mul_left hd hp]
    · rwa [Required, K.typ_mul_right hd hp]
  · rintro ⟨h, h'⟩ p hp hreq
    rw [K.positions_mul hd, mem_union] at hp
    rcases hp with hp | hp
    · exact h p hp (by rwa [Required, ← K.typ_mul_left hd hp])
    · exact h' p hp (by rwa [Required, ← K.typ_mul_right hd hp])

/-! ## Contraction of a product -/

/-- Under (C3), if every pair of `D G` with a nonzero weight lies in `D`, then
`D_c (D G) = (D_c D) G`. -/
theorem weighted_mulRight_single (h3 : K.Local) {c : Sym2 Ty → k} {D G : Conf}
    (hd : Disjoint (K.positions D) (K.positions G))
    (hc : ∀ P ∈ K.pairs (K.mul D G), c (K.edge (K.mul D G) P) ≠ 0 → ∀ p ∈ P, p ∈ K.positions D) :
    K.weighted c (Finsupp.single (K.mul D G) 1) =
      K.mulRight G (K.weighted c (Finsupp.single D 1)) := by
  have hsub : K.pairs D ⊆ K.pairs (K.mul D G) := fun P hP => by
    have hP' := (K.mem_pairs).1 hP
    exact (K.mem_pairs).2 ((K.isPair_mul_iff hd hP'.2.1).2 hP')
  rw [weighted_single, weighted_single, map_sum, ← sum_subset hsub]
  · refine sum_congr rfl fun P hP => ?_
    have hP' := (K.mem_pairs).1 hP
    rw [K.edge_mul hd hP'.2.1, map_smul, h3 hd (K.isMatching_singleton hP')]
    rfl
  · intro P hP hPD
    by_cases hw : c (K.edge (K.mul D G) P) = 0
    · rw [hw, zero_smul]
    · exact absurd ((K.mem_pairs).2 ((K.isPair_mul_iff hd (hc P hP hw)).1 ((K.mem_pairs).1 hP)))
        hPD

theorem weighted_mem_supported_of {S : Conf → Prop}
    (hS : ∀ D, S D → ∀ P ∈ K.pairs D, ∀ D' ∈ (K.contract D {P}).support, S D') (c : Sym2 Ty → k)
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | S D}) :
    K.weighted c w ∈ Finsupp.supported k k {D | S D} := by
  rw [linearMap_apply_eq_sum, Finsupp.sum]
  refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_
  rw [weighted_single]
  refine Submodule.sum_mem _ fun P hP => Submodule.smul_mem _ _ ?_
  rw [Finsupp.mem_supported]
  exact fun D' hD' => hS D (hw hD) P hP D' hD'

theorem weighted_pow_mem_supported_of {S : Conf → Prop}
    (hS : ∀ D, S D → ∀ P ∈ K.pairs D, ∀ D' ∈ (K.contract D {P}).support, S D') (c : Sym2 Ty → k)
    (n : ℕ) {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | S D}) :
    (K.weighted c ^ n) w ∈ Finsupp.supported k k {D | S D} := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact K.weighted_mem_supported_of hS c ih

theorem locExp_weighted_mem_supported_of {S : Conf → Prop}
    (hS : ∀ D, S D → ∀ P ∈ K.pairs D, ∀ D' ∈ (K.contract D {P}).support, S D') (c : Sym2 Ty → k)
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | S D}) :
    locExp (K.weighted c) w ∈ Finsupp.supported k k {D | S D} := by
  obtain ⟨n, hn⟩ := K.locallyNilpotent_weighted c w
  rw [locExp_apply (K.locallyNilpotent_weighted c) hn, expSum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (K.weighted_pow_mem_supported_of hS c i hw)

theorem weighted_mulRight (h3 : K.Local) {c : Sym2 Ty → k} {G : Conf} {S : Conf → Prop}
    (hS : ∀ D, S D → Disjoint (K.positions D) (K.positions G) ∧
      ∀ P ∈ K.pairs (K.mul D G), c (K.edge (K.mul D G) P) ≠ 0 → ∀ p ∈ P, p ∈ K.positions D)
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | S D}) :
    K.weighted c (K.mulRight G w) = K.mulRight G (K.weighted c w) := by
  rw [linearMap_apply_eq_sum (K.mulRight G) w, map_finsuppSum,
    linearMap_apply_eq_sum (K.weighted c) w, map_finsuppSum]
  refine Finsupp.sum_congr fun D hD => ?_
  rw [map_smul, map_smul, mulRight_single,
    K.weighted_mulRight_single h3 (hS D (hw hD)).1 (hS D (hw hD)).2]

theorem locExp_weighted_mulRight (h3 : K.Local) {c : Sym2 Ty → k} {G : Conf} {S : Conf → Prop}
    (hS : ∀ D, S D → Disjoint (K.positions D) (K.positions G) ∧
      ∀ P ∈ K.pairs (K.mul D G), c (K.edge (K.mul D G) P) ≠ 0 → ∀ p ∈ P, p ∈ K.positions D)
    (hclosed : ∀ D, S D → ∀ P ∈ K.pairs D, ∀ D' ∈ (K.contract D {P}).support, S D')
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | S D}) :
    locExp (K.weighted c) (K.mulRight G w) = K.mulRight G (locExp (K.weighted c) w) := by
  have hpow : ∀ n, (K.weighted c ^ n) (K.mulRight G w) = K.mulRight G ((K.weighted c ^ n) w) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih,
        K.weighted_mulRight h3 hS (K.weighted_pow_mem_supported_of hclosed c n hw),
        mul_apply_eq_comp]
  obtain ⟨n, hn⟩ := K.locallyNilpotent_weighted c w
  rw [locExp_apply (K.locallyNilpotent_weighted c) hn,
    locExp_apply (K.locallyNilpotent_weighted c) (n := n) (by rw [hpow, hn, map_zero]), expSum,
    expSum, map_sum]
  exact sum_congr rfl fun i _ => by rw [hpow, map_smul]

theorem project_mulRight {R : Set Ty} {B : Set Sym} {G : Conf} (hG : K.Kept R B G)
    {S : Conf → Prop} (hS : ∀ D, S D → Disjoint (K.positions D) (K.positions G))
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | S D}) :
    K.project R B (K.mulRight G w) = K.mulRight G (K.project R B w) := by
  rw [linearMap_apply_eq_sum (K.mulRight G) w, map_finsuppSum,
    linearMap_apply_eq_sum (K.project R B) w, map_finsuppSum]
  refine Finsupp.sum_congr fun D hD => ?_
  rw [map_smul, map_smul, mulRight_single]
  by_cases hk : K.Kept R B D
  · rw [K.project_single_of_kept ((K.kept_mul_iff (hS D (hw hD))).2 ⟨hk, hG⟩),
      K.project_single_of_kept hk, mulRight_single]
  · rw [K.project_single_of_not_kept fun h => hk ((K.kept_mul_iff (hS D (hw hD))).1 h).1,
      K.project_single_of_not_kept hk, map_zero]

/-- Under (C3), `E_{(τ,B),R}[F G] = E_{(τ,B),R}[F] G` for every combination `F` of configurations
in a set `S` closed under contraction, when `G` is kept and every pair of `D G`, for `D ∈ S`, with a
nonzero weight lies in `D`. -/
theorem expectation_mulRight (h3 : K.Local) {R : Set Ty} {τ : Sym → k} {B : Set Sym} {G : Conf}
    (hG : K.Kept R B G) {S : Conf → Prop}
    (hS : ∀ D, S D → Disjoint (K.positions D) (K.positions G) ∧
      ∀ P ∈ K.pairs (K.mul D G), (K.forcedWeight R B + K.freeWeight R τ) (K.edge (K.mul D G) P) ≠ 0 →
        ∀ p ∈ P, p ∈ K.positions D)
    (hclosed : ∀ D, S D → ∀ P ∈ K.pairs D, ∀ D' ∈ (K.contract D {P}).support, S D')
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | S D}) :
    K.expectation R τ B (K.mulRight G w) = K.mulRight G (K.expectation R τ B w) := by
  rw [expectation, mul_apply_eq_comp, mul_apply_eq_comp, forced, free, ← weighted_add,
    K.locExp_weighted_mulRight h3 hS hclosed hw]
  exact K.project_mulRight hG (fun D hD => (hS D hD).1) (K.locExp_weighted_mem_supported_of hclosed _ hw)

/-- An edge with a nonzero weight in `E_{B,R}` has its symbol in `B`. -/
theorem edgeSymbol_of_weight_ne_zero {R : Set Ty} {B : Set Sym} {e : Sym2 Ty}
    (h : (K.forcedWeight R B + K.freeWeight R (B.indicator 1)) e ≠ (0 : k)) :
    ∃ f ∈ B, K.edgeSymbol e = some f := by
  classical
  by_cases hf : K.forcedWeight R B e = (0 : k)
  · rw [Pi.add_apply, hf, zero_add, freeWeight] at h
    split_ifs at h with hfr
    · rcases hsym : K.edgeSymbol e with _ | f
      · rw [hsym] at h
        exact absurd rfl h
      · rw [hsym] at h
        by_cases hfB : f ∈ B
        · exact ⟨f, hfB, rfl⟩
        · exact absurd (Set.indicator_of_notMem hfB _) h
    · exact absurd rfl h
  · have hS : e ∈ {e | ¬ IsFree R e ∧ K.EdgeOn B e} := by
      by_contra hS
      exact hf (Set.indicator_of_notMem hS _)
    exact hS.2

theorem disjoint_of_mem_support {G D : Conf} (hd : Disjoint (K.positions D) (K.positions G))
    {P : Sym2 Pos} (hP : P ∈ K.pairs D) {D' : Conf} (hD' : D' ∈ (K.contract D {P}).support) :
    Disjoint (K.positions D') (K.positions G) := by
  rw [K.positions_of_mem_support ((K.mem_pairs).1 hP) hD']
  exact disjoint_of_subset_left sdiff_subset hd

/-- When `G` has no position on `B`, the positions of a pair on `B` of `D G`, for `D` on positions
disjoint from those of `G`, lie in `D`. -/
theorem mem_positions_left_of_edgeOn {B : Set Sym} {D G : Conf}
    (hd : Disjoint (K.positions D) (K.positions G)) (hG : K.NoPositionOn B G) {P : Sym2 Pos}
    (hP : P ∈ K.pairs (K.mul D G)) (hon : K.EdgeOn B (K.edge (K.mul D G) P)) {p : Pos}
    (hp : p ∈ P) : p ∈ K.positions D := by
  obtain ⟨f, hfB, hf⟩ := hon
  have hpM := ((K.mem_pairs).1 hP).2.1 p hp
  rw [K.positions_mul hd, mem_union] at hpM
  rcases hpM with hpM | hpM
  · exact hpM
  · exfalso
    apply hG p hpM
    rw [← K.typ_mul_right hd hpM]
    exact ⟨f, hfB, K.sym_eq_of_edgeSymbol_eq_some hf ((K.edge_mem_iff).2 ⟨p, hp, rfl⟩)⟩

/-! ## Theorem 5.14(2) -/

/-- **Theorem 5.14(2), first sufficiency** (Paper II at main c21fa109, ALG-053): in a linear
contraction system that satisfies (C3), `E_{B,R}[F G] = E_{B,R}[F] G` for every combination `F` of
configurations on positions disjoint from those of a configuration `G` with no position on `B`. No
other axiom is used. -/
theorem expectation_mulRight_of_noPositionOn (h3 : K.Local) {R : Set Ty} {B : Set Sym} {G : Conf}
    (hG : K.NoPositionOn B G) {F : Conf →₀ k}
    (hF : F ∈ Finsupp.supported k k {D | Disjoint (K.positions D) (K.positions G)}) :
    K.expectation R (B.indicator 1) B (K.mulRight G F) =
      K.mulRight G (K.expectation R (B.indicator 1) B F) := by
  refine K.expectation_mulRight h3 (fun p hp hreq => hG p hp hreq.2)
    (S := fun D => Disjoint (K.positions D) (K.positions G)) (fun D hD => ⟨hD, ?_⟩)
    (fun D hD P hP D' hD' => K.disjoint_of_mem_support hD hP hD') hF
  intro P hP hw p hp
  exact K.mem_positions_left_of_edgeOn hD hG hP (K.edgeSymbol_of_weight_ne_zero hw) hp

/-- **Theorem 5.14(2), second sufficiency** (Paper II at main c21fa109, ALG-053): in a linear
contraction system that satisfies (C1) and (C3), if `L` is in the full regime for `B` and `R`, then
`E_{B,R}[F G] = E_{B,R}[F] G` for every `F ∈ Λ_L` and every configuration `G ∈ Img_{B,R} ∩ Λ_L`,
on disjoint positions. -/
theorem expectation_mulRight_of_full (h1 : K.TypesKept) (h3 : K.Local) {L R : Set Ty}
    {B : Set Sym} (hL : K.Full L B R) {G : Conf} (hGk : K.Kept R B G) (hGL : K.TypesIn L G)
    {F : Conf →₀ k}
    (hF : F ∈ Finsupp.supported k k
      {D | Disjoint (K.positions D) (K.positions G) ∧ K.TypesIn L D}) :
    K.expectation R (B.indicator 1) B (K.mulRight G F) =
      K.mulRight G (K.expectation R (B.indicator 1) B F) := by
  refine K.expectation_mulRight h3 hGk
    (S := fun D => Disjoint (K.positions D) (K.positions G) ∧ K.TypesIn L D)
    (fun D hD => ⟨hD.1, ?_⟩) (fun D hD P hP D' hD' => ⟨K.disjoint_of_mem_support hD.1 hP hD',
      K.contract_mem_supported h1 hD.2 ((K.mem_pairs).1 hP) hD'⟩) hF
  intro P hP hw p hp
  obtain ⟨f, hfB, hf⟩ := K.edgeSymbol_of_weight_ne_zero hw
  have hP' := (K.mem_pairs).1 hP
  have htypL : ∀ x ∈ K.positions (K.mul D G), K.typ (K.mul D G) x ∈ L := by
    intro x hx
    rw [K.positions_mul hD.1, mem_union] at hx
    rcases hx with hx | hx
    · rw [K.typ_mul_left hD.1 hx]
      exact hD.2 x hx
    · rw [K.typ_mul_right hD.1 hx]
      exact hGL x hx
  have hpM := hP'.2.1 p hp
  rw [K.positions_mul hD.1, mem_union] at hpM
  rcases hpM with hpM | hpM
  · exact hpM
  · exfalso
    obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 hp
    have hpq : p ≠ q := fun h => hP'.1 (by rw [h, Sym2.mk_isDiag_iff])
    have hc := hP'.2.2 p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q) hpq
    have hfp : K.sym (K.typ (K.mul D G) p) = some f :=
      K.sym_eq_of_edgeSymbol_eq_some hf ((K.edge_mem_iff).2 ⟨p, Sym2.mem_mk_left p q, rfl⟩)
    have hR := hL (htypL p (hP'.2.1 p (Sym2.mem_mk_left p q)))
      (htypL q (hP'.2.1 q (Sym2.mem_mk_right p q))) ⟨hc, f, hfB, hfp⟩
    apply hGk p hpM
    rw [Required, ← K.typ_mul_right hD.1 hpM]
    exact ⟨hR, f, hfB, hfp⟩

/-- On a configuration on two positions whose types are complementary, `E_{(τ,B),R}` adds the
contraction along its pair, with the weight of its edge. -/
theorem expectation_single_of_two_positions {C : Conf} {p q : Pos} (hpq : p ≠ q)
    (hC : K.positions C = {p, q}) (hc : K.Compl (K.typ C p) (K.typ C q)) (R : Set Ty)
    (τ : Sym → k) (B : Set Sym) :
    K.expectation R τ B (Finsupp.single C 1) = K.project R B (Finsupp.single C 1) +
      (K.forcedWeight R B + K.freeWeight R τ) (K.edge C s(p, q)) • K.contract C {s(p, q)} := by
  have hpairs := K.pairs_eq_singleton hpq hC hc
  have hD := fun D (hD : D ∈ (K.contract C {s(p, q)}).support) =>
    K.positions_eq_empty_of_two_positions hpq hC hc hD
  have h1st : K.weighted (K.forcedWeight R B + K.freeWeight R τ) (Finsupp.single C 1) =
      (K.forcedWeight R B + K.freeWeight R τ) (K.edge C s(p, q)) • K.contract C {s(p, q)} := by
    rw [weighted_single, hpairs, sum_singleton]
  have h2nd : K.weighted (K.forcedWeight R B + K.freeWeight R τ) (K.contract C {s(p, q)}) = 0 := by
    rw [linearMap_apply_eq_sum]
    refine sum_eq_zero fun D hD' => ?_
    dsimp only
    rw [K.weighted_single_eq_zero (by rw [hD D hD', card_empty]; omega), smul_zero]
  have hsq : (K.weighted (K.forcedWeight R B + K.freeWeight R τ) ^ 2) (Finsupp.single C 1) = 0 := by
    rw [pow_two, mul_apply_eq_comp, h1st, map_smul, h2nd, smul_zero]
  rw [expectation, mul_apply_eq_comp, forced, free, ← weighted_add,
    locExp_apply (K.locallyNilpotent_weighted _) hsq]
  simp only [expSum, sum_range_succ, sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, one_apply_eq_self]
  rw [h1st, map_add, map_smul,
    K.project_eq_self fun D hD' => K.kept_of_positions_eq_empty (hD D hD') R B]

/-- The weight of an edge on `B` in `E_{B,R}` is `1`, whether it is forced or free. -/
theorem weight_indicator_of_edgeSymbol {R : Set Ty} {B : Set Sym} {e : Sym2 Ty} {f : Sym}
    (hf : K.edgeSymbol e = some f) (hfB : f ∈ B) :
    (K.forcedWeight R B + K.freeWeight R (B.indicator 1)) e = (1 : k) := by
  classical
  by_cases hfree : IsFree R e
  · have hnot : e ∉ {e | ¬ IsFree R e ∧ K.EdgeOn B e} := fun h => h.1 hfree
    rw [Pi.add_apply, forcedWeight, Set.indicator_of_notMem hnot, zero_add, freeWeight,
      ite_eq_left hfree, hf]
    exact Set.indicator_of_mem hfB _
  · have hmem : e ∈ {e | ¬ IsFree R e ∧ K.EdgeOn B e} := ⟨hfree, f, hfB, hf⟩
    rw [Pi.add_apply, forcedWeight, Set.indicator_of_mem hmem, freeWeight, ite_eq_right hfree,
      add_zero]
    rfl

theorem project_single_eq_smul (R : Set Ty) (B : Set Sym) (D : Conf) :
    ∃ β : k, K.project R B (Finsupp.single D 1) = β • Finsupp.single D 1 := by
  by_cases h : K.Kept R B D
  · exact ⟨1, by rw [K.project_single_of_kept h, one_smul]⟩
  · exact ⟨0, by rw [K.project_single_of_not_kept h, zero_smul]⟩

/-- A nonzero combination of configurations on no position is not, in classes, a multiple of a
configuration on some position. -/
theorem toOrbits_ne_smul_single {X : Conf →₀ k} (hX : X ≠ 0)
    (h : ∀ D ∈ X.support, K.positions D = ∅) {M : Conf} (hM : K.positions M ≠ ∅) (β : k) :
    toOrbits (G := Equiv.Perm Pos) X ≠ β • Finsupp.single (Quotient.mk'' M) 1 := by
  intro heq
  have hinv : ∀ (π : Equiv.Perm Pos) (C : Conf), K.positions (π • C) = ∅ ↔ K.positions C = ∅ := by
    intro π C
    rw [K.positions_smul, Finset.map_eq_empty]
  have hsupp := toOrbits_mem_supported hinv (w := X) (fun D hD => h D hD)
  obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 (K.toOrbits_ne_zero hX h)
  have hc0 : K.positions c.out = ∅ := hsupp hc
  rw [heq] at hc
  have hcM : c = Quotient.mk'' M := by
    have := Finsupp.support_smul hc
    simpa using Finsupp.support_single_subset this
  rw [hcM] at hc0
  exact hM ((out_mk_iff (P := fun C => K.positions C = ∅) hinv M).1 hc0)

/-- **Theorem 5.14(2), necessity** (Paper II at main c21fa109, ALG-053): if products are realised,
and `E_{B,R}[F G] = E_{B,R}[F] G` holds in classes for all configurations `F ∈ Λ_L` and
`G ∈ Img_{B,R} ∩ Λ_L` on disjoint positions, then `L` is in the full regime for `B` and `R`. No
axiom is used. -/
theorem full_of_toOrbits_expectation_mul (hprod : K.ProductsRealised) {L R : Set Ty}
    {B : Set Sym}
    (h : ∀ F G : Conf, Disjoint (K.positions F) (K.positions G) → K.TypesIn L F →
      K.Kept R B G → K.TypesIn L G →
        toOrbits (G := Equiv.Perm Pos)
            (K.expectation R (B.indicator 1) B (Finsupp.single (K.mul F G) 1)) =
          toOrbits (K.mulRight G (K.expectation R (B.indicator 1) B (Finsupp.single F 1)))) :
    K.Full L B R := by
  intro a b ha hb he
  by_contra haR
  obtain ⟨hc, f, hfB, hf⟩ := he
  obtain ⟨F, G, p, q, hpq, hF, hG, rfl, rfl, hne⟩ := hprod (K.compl_symm hc)
  have hd : Disjoint (K.positions F) (K.positions G) := by
    rw [hF, hG]
    exact disjoint_singleton.2 hpq
  have hFL : K.TypesIn L F := by
    intro x hx
    rw [hF, mem_singleton] at hx
    rw [hx]
    exact hb
  have hGk : K.Kept R B G := by
    intro x hx hreq
    rw [hG, mem_singleton] at hx
    rw [hx] at hreq
    exact haR hreq.1
  have hGL : K.TypesIn L G := by
    intro x hx
    rw [hG, mem_singleton] at hx
    rw [hx]
    exact ha
  have heq := h F G hd hFL hGk hGL
  have hpF : p ∈ K.positions F := by rw [hF]; exact mem_singleton_self p
  have hqG : q ∈ K.positions G := by rw [hG]; exact mem_singleton_self q
  have hM : K.positions (K.mul F G) = {p, q} := by
    rw [K.positions_mul hd, hF, hG, ← Finset.insert_eq]
  have hcM : K.Compl (K.typ (K.mul F G) p) (K.typ (K.mul F G) q) := by
    rw [K.typ_mul_left hd hpF, K.typ_mul_right hd hqG]
    exact K.compl_symm hc
  have hsym : K.edgeSymbol (K.edge (K.mul F G) s(p, q)) = some f := by
    have hP : K.IsPair (K.mul F G) s(p, q) :=
      (K.mem_pairs).1 (by rw [K.pairs_eq_singleton hpq hM hcM]; exact mem_singleton_self _)
    rw [K.edgeSymbol_edge hP (Sym2.mem_mk_right p q), K.typ_mul_right hd hqG, hf]
  rw [K.expectation_single_of_two_positions hpq hM hcM,
    K.weight_indicator_of_edgeSymbol hsym hfB, one_smul,
    K.expectation_single_of_card_le_one (by rw [hF, card_singleton])] at heq
  obtain ⟨β, hβ⟩ := K.project_single_eq_smul R B (K.mul F G)
  obtain ⟨β', hβ'⟩ := K.project_single_eq_smul R B F
  rw [hβ, hβ', map_smul, mulRight_single, map_add, map_smul, map_smul, toOrbits_single] at heq
  have hX := eq_sub_of_add_eq' heq
  rw [← sub_smul] at hX
  exact K.toOrbits_ne_smul_single hne
    (fun D hD => K.positions_eq_empty_of_two_positions hpq hM hcM hD)
    (by rw [hM]; exact (insert_nonempty p {q}).ne_empty) (β' - β) hX

/-- **Theorem 5.14(2)** (Paper II at main c21fa109, ALG-053), *the module law*, for configurations:
in a linear contraction system that satisfies (C1) and (C3) and whose products are realised,
`E_{B,R}[F G] = E_{B,R}[F] G` holds in classes for all configurations `F ∈ Λ_L` and
`G ∈ Img_{B,R} ∩ Λ_L` on disjoint positions exactly when `L` is in the full regime for `B` and
`R`. -/
theorem toOrbits_module_law_iff (h1 : K.TypesKept) (h3 : K.Local) (hprod : K.ProductsRealised)
    {L R : Set Ty} {B : Set Sym} :
    (∀ F G : Conf, Disjoint (K.positions F) (K.positions G) → K.TypesIn L F →
      K.Kept R B G → K.TypesIn L G →
        toOrbits (G := Equiv.Perm Pos)
            (K.expectation R (B.indicator 1) B (Finsupp.single (K.mul F G) 1)) =
          toOrbits (K.mulRight G (K.expectation R (B.indicator 1) B (Finsupp.single F 1)))) ↔
      K.Full L B R := by
  refine ⟨K.full_of_toOrbits_expectation_mul hprod, fun hL F G hd hF hGk hGL => ?_⟩
  rw [← mulRight_single, K.expectation_mulRight_of_full h1 h3 hL hGk hGL
    (Finsupp.single_mem_supported k 1 ⟨hd, hF⟩)]

end LinearContractionSystem

end Contraction
