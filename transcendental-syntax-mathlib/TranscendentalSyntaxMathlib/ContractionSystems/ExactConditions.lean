import TranscendentalSyntaxMathlib.ContractionSystems.Classes

/-!
# Regimes, exact conditions and the laws of staging

Paper II (Algebra) at main c21fa109, Section 5, in a linear contraction system (Definition 3.1,
ALG-013), on its configuration algebra `Λ(𝕂)`: the formal combinations of the classes of
configurations under transport (`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`).

* `IsEdge`, `Covering`, `Full`: the contraction graph `G_B` and the covering and full regimes
  (Definition 5.2, ALG-043).
* `classExpectation_mem_image`, `classExpectation_eq_self_iff` (**Theorem 5.14(1)**, ALG-053):
  `E_{B,R}` takes its values in `Img_{B,R}`; and, under (C2) and (R), `E_{B,R}` fixes
  `Img_{B,R} ∩ Λ_L` exactly when `L` is in the covering regime for `B` and `R`. Sufficiency uses no
  axiom.
* `FreeSymbol`, `CoveredSymbol`: the sets `Sym_free` and `Sym_cov` of Corollary 5.9 (ALG-049).
* `classMultiplicityExpectation_eq_iff` (**Corollary 5.9(1)**, ALG-049): on `Λ_L`, `E_{m,R}` and
  `E_{m',R}` agree when `m` and `m'` agree on `Sym_free` and have the same support in `Sym_cov`;
  under (C2) and (R), only then. Sufficiency uses (C1) alone.
* `classExpectation_tower_iff` (**Corollary 5.9(3)**, ALG-049), *the tower*: on `Λ_L`,
  `E_{B',R} E_{B,R} = E_{B ∪ B',R}` exactly when `L` is in the covering regime for `B ∩ B'` and
  `R`, under (C1), (C2), (C4) and (R); sufficiency does not use (R).

The operators act on `Λ(𝕂)` itself; on the series `Λ(𝕂)[[z]]` they act coefficientwise, so each
statement here is the paper's statement on series read on one coefficient.

The package declarations used are `LinearContractionSystem` with its axioms (`TypesKept`, `Natural`,
`Staged`, `Realised`), `isMatching_singleton` and `mem_positions_smul`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `pairs`, `edge`,
`edgeSymbol`, `weighted`, `forcedWeight`, `freeWeight`, `forced`, `free`, `contraction`, `project`,
`Kept`, `Required`, `typesOn`, `expectation` and their lemmas
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `Orbits`, `toOrbits`,
`descend`, `Equivariant`, `descend_toOrbits`, `weighted_equivariant`, `project_equivariant`,
`classExpectation` and `classExpectation_mul_classExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `MultiplicityOperators.indicator`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `LocallyNilpotent`,
`locExp`, `locExp_apply`, `locExp_apply_congr` and `expSum`
(`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`). No core declaration is used.
-/

namespace Contraction

namespace LinearContractionSystem

open Finset

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## The contraction graph and its regimes (Definition 5.2) -/

/-- `a` and `b` are joined by an edge of the contraction graph `G_B`: they are complementary types
with their symbol in `B`; a loop when `a = b` (Definition 5.2, ALG-043). -/
def IsEdge (B : Set Sym) (a b : Ty) : Prop := K.Compl a b ∧ ∃ f ∈ B, K.sym a = some f

/-- The **covering regime** (Definition 5.2, ALG-043): every edge of `G_B[L]` is forced, that is,
`R ∩ L` is a vertex cover of `G_B[L]`. -/
def Covering (L : Set Ty) (B : Set Sym) (R : Set Ty) : Prop :=
  ∀ ⦃a b : Ty⦄, a ∈ L → b ∈ L → K.IsEdge B a b → a ∈ R ∨ b ∈ R

/-- The **full regime** (Definition 5.2, ALG-043): every vertex of `G_B[L]` with an edge lies in
`R`. -/
def Full (L : Set Ty) (B : Set Sym) (R : Set Ty) : Prop :=
  ∀ ⦃a b : Ty⦄, a ∈ L → b ∈ L → K.IsEdge B a b → a ∈ R

variable {K}

theorem IsEdge.symm {B : Set Sym} {a b : Ty} (h : K.IsEdge B a b) : K.IsEdge B b a := by
  obtain ⟨hc, f, hf, ha⟩ := h
  exact ⟨K.compl_symm hc, f, hf, (K.sym_eq hc).symm.trans ha⟩

theorem IsEdge.mono {B B' : Set Sym} (hB : B' ⊆ B) {a b : Ty} (h : K.IsEdge B' a b) :
    K.IsEdge B a b := by
  obtain ⟨hc, f, hf, ha⟩ := h
  exact ⟨hc, f, hB hf, ha⟩

/-- The full regime implies the covering regime (after Definition 5.2). -/
theorem Full.covering {L : Set Ty} {B : Set Sym} {R : Set Ty} (h : K.Full L B R) :
    K.Covering L B R :=
  fun _ _ ha hb he => Or.inl (h ha hb he)

/-- In the full regime both ends of an edge lie in `R`. -/
theorem Full.mem_right {L : Set Ty} {B : Set Sym} {R : Set Ty} (h : K.Full L B R) {a b : Ty}
    (ha : a ∈ L) (hb : b ∈ L) (he : K.IsEdge B a b) : b ∈ R :=
  h hb ha he.symm

/-- The covering regime passes to subsets of `L` and of `B` (after Definition 5.2). -/
theorem Covering.mono {L L' : Set Ty} {B B' : Set Sym} {R : Set Ty} (h : K.Covering L B R)
    (hL : L' ⊆ L) (hB : B' ⊆ B) : K.Covering L' B' R :=
  fun _ _ ha hb he => h (hL ha) (hL hb) (he.mono hB)

/-- The full regime passes to subsets of `L` and of `B` (after Definition 5.2). -/
theorem Full.mono {L L' : Set Ty} {B B' : Set Sym} {R : Set Ty} (h : K.Full L B R)
    (hL : L' ⊆ L) (hB : B' ⊆ B) : K.Full L' B' R :=
  fun _ _ ha hb he => h (hL ha) (hL hb) (he.mono hB)

/-- If `R` contains every type, every set of types is in the full regime (after Definition 5.2). -/
theorem full_univ (L : Set Ty) (B : Set Sym) : K.Full L B Set.univ :=
  fun _ _ _ _ _ => Set.mem_univ _

variable (K)

/-! ## Configurations on at most two positions -/

/-- The types of `C` lie in `L`. -/
def TypesIn (L : Set Ty) (C : Conf) : Prop := ∀ p ∈ K.positions C, K.typ C p ∈ L

theorem typesIn_smul_iff {L : Set Ty} (π : Equiv.Perm Pos) (C : Conf) :
    K.TypesIn L (π • C) ↔ K.TypesIn L C := by
  constructor
  · intro h p hp
    rw [← K.typ_smul π C p]
    exact h (π p) (K.mem_positions_smul.2 hp)
  · intro h q hq
    have hq' : π (π.symm q) ∈ K.positions (π • C) := by rwa [Equiv.apply_symm_apply]
    rw [← Equiv.apply_symm_apply π q, K.typ_smul]
    exact h _ (K.mem_positions_smul.1 hq')

theorem pairs_eq_empty {C : Conf} (h : (K.positions C).card ≤ 1) : K.pairs C = ∅ := by
  refine eq_empty_of_forall_notMem fun P hP => ?_
  have hP' := (K.mem_pairs).1 hP
  have h2 : 2 ≤ (K.positions C).card := by
    rw [← Sym2.card_toFinset_of_not_isDiag P hP'.1]
    exact card_le_card fun p hp => hP'.2.1 p (Sym2.mem_toFinset.1 hp)
  omega

theorem weighted_single_eq_zero {C : Conf} (h : (K.positions C).card ≤ 1) (c : Sym2 Ty → k) :
    K.weighted c (Finsupp.single C 1) = 0 := by
  rw [weighted_single, K.pairs_eq_empty h, sum_empty]

theorem kept_of_positions_eq_empty {C : Conf} (h : K.positions C = ∅) (R : Set Ty) (B : Set Sym) :
    K.Kept R B C := by
  intro p hp
  rw [h] at hp
  exact absurd hp (notMem_empty p)

/-- On a configuration on at most one position, `E_{(τ,B),R}` is the projection `cp_{B,R}`. -/
theorem expectation_single_of_card_le_one {C : Conf} (h : (K.positions C).card ≤ 1) (R : Set Ty)
    (τ : Sym → k) (B : Set Sym) :
    K.expectation R τ B (Finsupp.single C 1) = K.project R B (Finsupp.single C 1) := by
  rw [expectation, mul_apply_eq_comp, forced, free, ← weighted_add,
    locExp_apply_of_apply_eq_zero (K.locallyNilpotent_weighted _) (K.weighted_single_eq_zero h _)]

theorem pairs_eq_singleton {C : Conf} {p q : Pos} (hpq : p ≠ q) (hC : K.positions C = {p, q})
    (hc : K.Compl (K.typ C p) (K.typ C q)) : K.pairs C = {s(p, q)} := by
  ext P
  rw [mem_pairs, mem_singleton]
  constructor
  · intro hP
    induction P using Sym2.ind with
    | mk x y =>
      have hx : x ∈ K.positions C := hP.2.1 x (Sym2.mem_mk_left x y)
      have hy : y ∈ K.positions C := hP.2.1 y (Sym2.mem_mk_right x y)
      have hxy : x ≠ y := fun h => hP.1 (by rw [h, Sym2.mk_isDiag_iff])
      rw [hC, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy
  · rintro rfl
    refine ⟨fun h => hpq (Sym2.mk_isDiag_iff.1 h), fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rw [hC]
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp
    · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hc
      · exact K.compl_symm hc
      · exact absurd rfl hxy

/-- The witness of a free edge (proofs of Theorem 5.14, ALG-053, and of Theorem 5.6(3), ALG-340,
which Corollary 5.9 cites): on a configuration `C` on two positions `p` and `q` of complementary
types outside `R`, on the symbol `f`, `E_{(τ,B),R} C = C + τ_f C/{p,q}`. -/
theorem expectation_single_of_free_pair {C : Conf} {p q : Pos} (hpq : p ≠ q)
    (hC : K.positions C = {p, q}) (hc : K.Compl (K.typ C p) (K.typ C q)) {R : Set Ty}
    (hp : K.typ C p ∉ R) (hq : K.typ C q ∉ R) {f : Sym} (hf : K.sym (K.typ C p) = some f)
    (τ : Sym → k) (B : Set Sym) :
    K.expectation R τ B (Finsupp.single C 1) =
      Finsupp.single C 1 + τ f • K.contract C {s(p, q)} := by
  classical
  have hpairs := K.pairs_eq_singleton hpq hC hc
  have hP : K.IsPair C s(p, q) := (K.mem_pairs).1 (by rw [hpairs]; exact mem_singleton_self _)
  have hD : ∀ D ∈ (K.contract C {s(p, q)}).support, K.positions D = ∅ := fun D hD => by
    rw [K.positions_of_mem_support hP hD, hC, Sym2.toFinset_mk_eq, sdiff_self]
    rfl
  have hfree : IsFree R (K.edge C s(p, q)) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := (K.edge_mem_iff).1 ha
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact hp
    · exact hq
  have hw : (K.forcedWeight R B + K.freeWeight R τ) (K.edge C s(p, q)) = τ f := by
    have hnot : K.edge C s(p, q) ∉ {e | ¬ IsFree R e ∧ K.EdgeOn B e} := fun h => h.1 hfree
    rw [Pi.add_apply, forcedWeight, Set.indicator_of_notMem hnot, zero_add, freeWeight,
      ite_eq_left hfree, K.edgeSymbol_edge hP (Sym2.mem_mk_left p q), hf]
    rfl
  have h1st : K.weighted (K.forcedWeight R B + K.freeWeight R τ) (Finsupp.single C 1) =
      τ f • K.contract C {s(p, q)} := by
    rw [weighted_single, hpairs, sum_singleton, hw]
  have h2nd : K.weighted (K.forcedWeight R B + K.freeWeight R τ) (K.contract C {s(p, q)}) = 0 := by
    rw [linearMap_apply_eq_sum]
    refine sum_eq_zero fun D hD' => ?_
    dsimp only
    rw [K.weighted_single_eq_zero (by rw [hD D hD', card_empty]; omega), smul_zero]
  have hsq : (K.weighted (K.forcedWeight R B + K.freeWeight R τ) ^ 2) (Finsupp.single C 1) = 0 := by
    rw [pow_two, mul_apply_eq_comp, h1st, map_smul, h2nd, smul_zero]
  have hkept : K.Kept R B C := by
    intro x hx hreq
    rw [hC, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp hreq.1
    · exact hq hreq.1
  rw [expectation, mul_apply_eq_comp, forced, free, ← weighted_add,
    locExp_apply (K.locallyNilpotent_weighted _) hsq]
  simp only [expSum, sum_range_succ, sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, one_apply_eq_self]
  rw [h1st, map_add, map_smul, K.project_single_of_kept hkept,
    K.project_eq_self fun D hD' => K.kept_of_positions_eq_empty (hD D hD') R B]

/-! ## Classes -/

omit [DecidableEq Pos] in
theorem out_mk_iff {P : Conf → Prop} (hP : ∀ (π : Equiv.Perm Pos) C, P (π • C) ↔ P C)
    (C : Conf) : P (Quotient.mk'' C : Orbits (Equiv.Perm Pos) Conf).out ↔ P C := by
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm Pos,
      π • C = (Quotient.mk'' C : Orbits (Equiv.Perm Pos) Conf).out :=
    MulAction.orbitRel_apply.1 (Quotient.mk_out' C)
  rw [← hπ, hP]

omit [DecidableEq Pos] in
/-- The class map sends the combinations of configurations with a property invariant under
transport to the combinations of the classes with that property. -/
theorem toOrbits_mem_supported {P : Conf → Prop} (hP : ∀ (π : Equiv.Perm Pos) C, P (π • C) ↔ P C)
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | P D}) :
    toOrbits (G := Equiv.Perm Pos) w ∈
      Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | P c.out} := by
  rw [← Finsupp.sum_single w, map_finsuppSum, Finsupp.sum]
  refine Submodule.sum_mem _ fun D hD => ?_
  rw [toOrbits_single]
  exact Finsupp.single_mem_supported k _ ((out_mk_iff hP D).2 (hw hD))

/-- Two configurations on no position in the same class are equal, by `smul_eq_self`; so the class
map is injective on the combinations of configurations on no position. -/
theorem toOrbits_ne_zero {w : Conf →₀ k} (hw : w ≠ 0) (h : ∀ D ∈ w.support, K.positions D = ∅) :
    toOrbits (G := Equiv.Perm Pos) w ≠ 0 := by
  intro h0
  apply hw
  have hinj : Set.InjOn (Quotient.mk'' : Conf → Orbits (Equiv.Perm Pos) Conf)
      {D | K.positions D = ∅} := by
    intro D _ D' hD' hDD'
    have hD'0 : K.positions D' = ∅ := hD'
    obtain ⟨π, hπ⟩ := MulAction.orbitRel_apply.1 (Quotient.eq''.1 hDD')
    dsimp only at hπ
    rw [← hπ, K.smul_eq_self fun p hp => absurd (hD'0 ▸ hp) (notMem_empty p)]
  refine Finsupp.mapDomain_injOn _ hinj (fun D hD => h D hD) (by simp) ?_
  rw [Finsupp.mapDomain_zero]
  exact h0

/-- Under (C2), every `E_{(τ,B),R}` commutes with transport. -/
theorem expectation_equivariant (h2 : K.Natural) (R : Set Ty) (τ : Sym → k) (B : Set Sym) :
    Equivariant (Equiv.Perm Pos) (K.expectation R τ B) := by
  have hD : Equivariant (Equiv.Perm Pos) (K.forced R B + K.free R τ) :=
    (K.weighted_equivariant h2 _).add (K.weighted_equivariant h2 _)
  have hn : LocallyNilpotent (K.forced R B + K.free R τ) := by
    rw [forced, free, ← weighted_add]
    exact K.locallyNilpotent_weighted _
  exact (K.project_equivariant R B).mul (equivariant_locExp hD hn)

/-- Under (C2), `E_{(τ,B),R}` on a class is `E_{(τ,B),R}` on any of its configurations, read in
classes. -/
theorem classExpectation_single_mk (h2 : K.Natural) (R : Set Ty) (τ : Sym → k) (B : Set Sym)
    (C : Conf) :
    K.classExpectation R τ B (Finsupp.single (Quotient.mk'' C) 1) =
      toOrbits (K.expectation R τ B (Finsupp.single C 1)) := by
  rw [← toOrbits_single, classExpectation, descend_toOrbits (K.expectation_equivariant h2 R τ B)]

/-- `E_{B,R} = cp_{B,R} e^{D_B}` (Definition 3.7, ALG-015): the expectation for the indicator of
`B`. -/
theorem expectation_indicator (R : Set Ty) (B : Set Sym) :
    K.expectation R (B.indicator 1) B = K.project R B * locExp (K.contraction B) := by
  rw [expectation, K.contraction_eq_forced_add_free R B]

/-! ## Theorem 5.14(1) -/

theorem project_mem_supported (R : Set Ty) (B : Set Sym) (v : Conf →₀ k) :
    K.project R B v ∈ Finsupp.supported k k {D | K.Kept R B D} := by
  rw [linearMap_apply_eq_sum, Finsupp.sum]
  refine Submodule.sum_mem _ fun D _ => Submodule.smul_mem _ _ ?_
  by_cases h : K.Kept R B D
  · rw [K.project_single_of_kept h]
    exact Finsupp.single_mem_supported k 1 h
  · rw [K.project_single_of_not_kept h]
    exact Submodule.zero_mem _

/-- **Theorem 5.14(1), image** (Paper II at main c21fa109, ALG-053): `E_{(τ,B),R}` takes its values
in `Img_{B,R}`, the combinations of classes with no position required on `B`. No axiom is used. -/
theorem classExpectation_mem_image (R : Set Ty) (τ : Sym → k) (B : Set Sym)
    (g : Orbits (Equiv.Perm Pos) Conf →₀ k) :
    K.classExpectation R τ B g ∈ Finsupp.supported k k {c | K.Kept R B c.out} := by
  rw [classExpectation, descend, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
  rw [expectation, mul_apply_eq_comp]
  exact toOrbits_mem_supported (fun π C => K.kept_smul_iff π C) (K.project_mem_supported R B _)

/-- In the covering regime, a configuration with no position required on `B` and its types in `L`
has no pair on `B`, so `E_{B,R}` fixes it. -/
theorem expectation_single_of_covering {L : Set Ty} {B : Set Sym} {R : Set Ty}
    (hL : K.Covering L B R) {C : Conf} (hk : K.Kept R B C) (hC : K.TypesIn L C) :
    K.expectation R (B.indicator 1) B (Finsupp.single C 1) = Finsupp.single C 1 := by
  classical
  have hzero : K.weighted (K.forcedWeight R B + K.freeWeight R (B.indicator 1))
      (Finsupp.single C 1) = 0 := by
    rw [weighted_single]
    refine sum_eq_zero fun P hP => ?_
    have hP' := (K.mem_pairs).1 hP
    obtain ⟨p, hp⟩ : ∃ p, p ∈ P := ⟨_, Sym2.out_fst_mem P⟩
    obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 hp
    have hpq : p ≠ q := fun h => hP'.1 (by rw [h, Sym2.mk_isDiag_iff])
    have hpC := hP'.2.1 p (Sym2.mem_mk_left p q)
    have hqC := hP'.2.1 q (Sym2.mem_mk_right p q)
    have hc := hP'.2.2 p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q) hpq
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (K.isSome_sym hc)
    have hsym : K.edgeSymbol (K.edge C s(p, q)) = some f := by
      rw [K.edgeSymbol_edge hP' (Sym2.mem_mk_left p q), hf]
    have hfB : f ∉ B := by
      intro hfB
      rcases hL (hC p hpC) (hC q hqC) ⟨hc, f, hfB, hf⟩ with h | h
      · exact hk p hpC ⟨h, f, hfB, hf⟩
      · exact hk q hqC ⟨h, f, hfB, (K.sym_eq hc).symm.trans hf⟩
    have hnot : ¬ K.EdgeOn B (K.edge C s(p, q)) := by
      rintro ⟨g, hg, hge⟩
      rw [hsym] at hge
      obtain rfl := Option.some.inj hge
      exact hfB hg
    have hw : (K.forcedWeight R B + K.freeWeight R (B.indicator 1)) (K.edge C s(p, q)) = 0 := by
      rw [Pi.add_apply, forcedWeight, Set.indicator_of_notMem (by exact fun h => hnot h.2), zero_add,
        freeWeight]
      split_ifs
      · rw [hsym]
        exact Set.indicator_of_notMem hfB _
      · rfl
    rw [hw, zero_smul]
  rw [expectation, mul_apply_eq_comp, forced, free, ← weighted_add,
    locExp_apply_of_apply_eq_zero (K.locallyNilpotent_weighted _) hzero,
    K.project_single_of_kept hk]

/-- **Theorem 5.14(1), sufficiency** (Paper II at main c21fa109, ALG-053): if `L` is in the covering
regime for `B` and `R`, then `E_{B,R}` fixes every element of `Img_{B,R} ∩ Λ_L`. No axiom is used. -/
theorem classExpectation_eq_self_of_covering {L : Set Ty} {B : Set Sym} {R : Set Ty}
    (hL : K.Covering L B R) {g : Orbits (Equiv.Perm Pos) Conf →₀ k}
    (hg : g ∈ Finsupp.supported k k {c | K.Kept R B c.out ∧ K.TypesIn L c.out}) :
    K.classExpectation R (B.indicator 1) B g = g := by
  rw [classExpectation, descend, Finsupp.linearCombination_apply]
  conv_rhs => rw [← Finsupp.sum_single g]
  refine Finsupp.sum_congr fun c hc => ?_
  have h := hg hc
  rw [K.expectation_single_of_covering hL h.1 h.2, toOrbits_single, Quotient.out_eq',
    Finsupp.smul_single_one]

theorem positions_eq_empty_of_two_positions {C : Conf} {p q : Pos} (hpq : p ≠ q)
    (hC : K.positions C = {p, q}) (hc : K.Compl (K.typ C p) (K.typ C q)) {D : Conf}
    (hD : D ∈ (K.contract C {s(p, q)}).support) : K.positions D = ∅ := by
  have hP : K.IsPair C s(p, q) :=
    (K.mem_pairs).1 (by rw [K.pairs_eq_singleton hpq hC hc]; exact mem_singleton_self _)
  rw [K.positions_of_mem_support hP hD, hC, Sym2.toFinset_mk_eq, sdiff_self]
  rfl

/-- **Theorem 5.14(1), necessity** (Paper II at main c21fa109, ALG-053): under (C2) and (R), if
`E_{B,R}` fixes every element of `Img_{B,R} ∩ Λ_L`, then `L` is in the covering regime for `B` and
`R`. -/
theorem covering_of_classExpectation_eq_self (h2 : K.Natural) (hR : K.Realised) {L : Set Ty}
    {B : Set Sym} {R : Set Ty}
    (h : ∀ g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf |
      K.Kept R B c.out ∧ K.TypesIn L c.out}, K.classExpectation R (B.indicator 1) B g = g) :
    K.Covering L B R := by
  intro a b ha hb he
  by_contra hab
  rw [not_or] at hab
  obtain ⟨hc, f, hfB, hf⟩ := he
  obtain ⟨C, p, q, hpq, hC, rfl, rfl, hne⟩ := hR.2 hc
  have hkept : K.Kept R B C := by
    intro x hx hreq
    rw [hC, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hab.1 hreq.1
    · exact hab.2 hreq.1
  have htypes : K.TypesIn L C := by
    intro x hx
    rw [hC, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hmem := Finsupp.single_mem_supported k (1 : k) (s := {c : Orbits (Equiv.Perm Pos) Conf |
      K.Kept R B c.out ∧ K.TypesIn L c.out}) (a := Quotient.mk'' C)
    ⟨(out_mk_iff (fun π C => K.kept_smul_iff π C) C).2 hkept,
      (out_mk_iff (fun π C => K.typesIn_smul_iff π C) C).2 htypes⟩
  have hfix := h _ hmem
  rw [K.classExpectation_single_mk h2, K.expectation_single_of_free_pair hpq hC hc hab.1 hab.2 hf,
    map_add, map_smul, toOrbits_single, Set.indicator_of_mem hfB, Pi.one_apply, one_smul,
    add_eq_left] at hfix
  exact K.toOrbits_ne_zero hne (fun D hD => K.positions_eq_empty_of_two_positions hpq hC hc hD) hfix

/-- **Theorem 5.14(1)** (Paper II at main c21fa109, ALG-053), *exact conditions, image*: in a linear
contraction system that satisfies (C2) and (R), `E_{B,R}` fixes every element of
`Img_{B,R} ∩ Λ_L` exactly when `L` is in the covering regime for `B` and `R`. -/
theorem classExpectation_eq_self_iff (h2 : K.Natural) (hR : K.Realised) {L : Set Ty}
    {B : Set Sym} {R : Set Ty} :
    (∀ g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf |
      K.Kept R B c.out ∧ K.TypesIn L c.out}, K.classExpectation R (B.indicator 1) B g = g) ↔
      K.Covering L B R :=
  ⟨K.covering_of_classExpectation_eq_self h2 hR,
    fun hL _ hg => K.classExpectation_eq_self_of_covering hL hg⟩

/-! ## Corollary 5.9(1) -/

/-- `f ∈ Sym_free` (Corollary 5.9, ALG-049): the graph `G_{f}[L]` has a free edge. -/
def FreeSymbol (L R : Set Ty) (f : Sym) : Prop :=
  ∃ a b, a ∈ L ∧ b ∈ L ∧ K.Compl a b ∧ K.sym a = some f ∧ a ∉ R ∧ b ∉ R

/-- `f ∈ Sym_cov` (Corollary 5.9, ALG-049): `f` is not in `Sym_free`, and is the symbol of a type
in `L ∩ R`. -/
def CoveredSymbol (L R : Set Ty) (f : Sym) : Prop :=
  ¬ K.FreeSymbol L R f ∧ ∃ a ∈ L, a ∈ R ∧ K.sym a = some f

/-- `L` is in the covering regime for `B` and `R` exactly when no symbol of `B` lies in
`Sym_free`. -/
theorem covering_iff (L : Set Ty) (B : Set Sym) (R : Set Ty) :
    K.Covering L B R ↔ ∀ f ∈ B, ¬ K.FreeSymbol L R f := by
  constructor
  · rintro h f hf ⟨a, b, ha, hb, hc, hfa, haR, hbR⟩
    rcases h ha hb ⟨hc, f, hf, hfa⟩ with h' | h'
    · exact haR h'
    · exact hbR h'
  · intro h a b ha hb ⟨hc, f, hf, hfa⟩
    by_contra hab
    rw [not_or] at hab
    exact h f hf ⟨a, b, ha, hb, hc, hfa, hab.1, hab.2⟩

theorem mem_typesOn_iff {a : Ty} {f : Sym} (h : K.sym a = some f) (B : Set Sym) :
    a ∈ K.typesOn B ↔ f ∈ B := by
  constructor
  · rintro ⟨g, hg, hga⟩
    rw [h] at hga
    obtain rfl := Option.some.inj hga
    exact hg
  · intro hf
    exact ⟨f, hf, h⟩

theorem edgeOn_iff {e : Sym2 Ty} {f : Sym} (h : K.edgeSymbol e = some f) (B : Set Sym) :
    K.EdgeOn B e ↔ f ∈ B := by
  constructor
  · rintro ⟨g, hg, hge⟩
    rw [h] at hge
    obtain rfl := Option.some.inj hge
    exact hg
  · intro hf
    exact ⟨f, hf, h⟩

theorem contract_mem_supported (h1 : K.TypesKept) {L : Set Ty} {C : Conf} (hC : K.TypesIn L C)
    {P : Sym2 Pos} (hP : K.IsPair C P) :
    K.contract C {P} ∈ Finsupp.supported k k {D | K.TypesIn L D} := by
  rw [Finsupp.mem_supported]
  intro D hD p hp
  have hpos := K.positions_of_mem_support hP hD
  rw [h1 (K.isMatching_singleton hP) D hD p hp]
  rw [hpos] at hp
  exact hC p (mem_sdiff.1 hp).1

theorem weighted_mem_supported (h1 : K.TypesKept) {L : Set Ty} (c : Sym2 Ty → k)
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    K.weighted c w ∈ Finsupp.supported k k {D | K.TypesIn L D} := by
  rw [linearMap_apply_eq_sum, Finsupp.sum]
  refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_
  rw [weighted_single]
  exact Submodule.sum_mem _ fun P hP =>
    Submodule.smul_mem _ _ (K.contract_mem_supported h1 (hw hD) ((K.mem_pairs).1 hP))

theorem weighted_pow_mem_supported (h1 : K.TypesKept) {L : Set Ty} (c : Sym2 Ty → k) (n : ℕ)
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    (K.weighted c ^ n) w ∈ Finsupp.supported k k {D | K.TypesIn L D} := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact K.weighted_mem_supported h1 c ih

theorem locExp_weighted_mem_supported (h1 : K.TypesKept) {L : Set Ty} (c : Sym2 Ty → k)
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    locExp (K.weighted c) w ∈ Finsupp.supported k k {D | K.TypesIn L D} := by
  obtain ⟨n, hn⟩ := K.locallyNilpotent_weighted c w
  rw [locExp_apply (K.locallyNilpotent_weighted c) hn, expSum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (K.weighted_pow_mem_supported h1 c i hw)

theorem weighted_eq_of_mem_supported {L : Set Ty} {c c' : Sym2 Ty → k}
    (h : ∀ C, K.TypesIn L C → ∀ P ∈ K.pairs C, c (K.edge C P) = c' (K.edge C P))
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    K.weighted c w = K.weighted c' w := by
  rw [linearMap_apply_eq_sum (K.weighted c), linearMap_apply_eq_sum (K.weighted c')]
  refine Finsupp.sum_congr fun D hD => ?_
  rw [weighted_single, weighted_single, sum_congr rfl fun P hP => by rw [h D (hw hD) P hP]]

theorem weighted_pow_eq_of_mem_supported (h1 : K.TypesKept) {L : Set Ty} {c c' : Sym2 Ty → k}
    (h : ∀ C, K.TypesIn L C → ∀ P ∈ K.pairs C, c (K.edge C P) = c' (K.edge C P)) (n : ℕ)
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    (K.weighted c ^ n) w = (K.weighted c' ^ n) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
    exact K.weighted_eq_of_mem_supported h (K.weighted_pow_mem_supported h1 c' n hw)

theorem project_eq_of_mem_supported {L R : Set Ty} {B B' : Set Sym}
    (h : ∀ C, K.TypesIn L C → (K.Kept R B C ↔ K.Kept R B' C)) {w : Conf →₀ k}
    (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    K.project R B w = K.project R B' w := by
  rw [linearMap_apply_eq_sum (K.project R B), linearMap_apply_eq_sum (K.project R B')]
  refine Finsupp.sum_congr fun D hD => ?_
  by_cases hk : K.Kept R B D
  · rw [K.project_single_of_kept hk, K.project_single_of_kept ((h D (hw hD)).1 hk)]
  · rw [K.project_single_of_not_kept hk,
      K.project_single_of_not_kept fun h' => hk ((h D (hw hD)).2 h')]

/-- Under (C1), two expectations agree on the combinations of configurations with types in `L`
when their weights agree on the pairs of these configurations and their projections keep the same
of them. -/
theorem expectation_eq_of_mem_supported (h1 : K.TypesKept) {L R : Set Ty} {τ τ' : Sym → k}
    {B B' : Set Sym}
    (hc : ∀ C, K.TypesIn L C → ∀ P ∈ K.pairs C,
      (K.forcedWeight R B + K.freeWeight R τ) (K.edge C P) =
        (K.forcedWeight R B' + K.freeWeight R τ') (K.edge C P))
    (hk : ∀ C, K.TypesIn L C → (K.Kept R B C ↔ K.Kept R B' C)) {w : Conf →₀ k}
    (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    K.expectation R τ B w = K.expectation R τ' B' w := by
  have hD : K.forced R B + K.free R τ = K.weighted (K.forcedWeight R B + K.freeWeight R τ) := by
    rw [forced, free, weighted_add]
  have hD' : K.forced R B' + K.free R τ' =
      K.weighted (K.forcedWeight R B' + K.freeWeight R τ') := by
    rw [forced, free, weighted_add]
  rw [expectation, expectation, mul_apply_eq_comp, mul_apply_eq_comp, hD, hD',
    locExp_apply_congr (K.locallyNilpotent_weighted _) (K.locallyNilpotent_weighted _)
      fun n => K.weighted_pow_eq_of_mem_supported h1 hc n hw]
  exact K.project_eq_of_mem_supported hk (K.locExp_weighted_mem_supported h1 _ hw)

/-- `E_{m,R}` on the configuration algebra (Definition 5.4(4), ALG-045). -/
noncomputable def classMultiplicityExpectation (R : Set Ty) (m : Sym → ℕ) :
    Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k) :=
  K.classExpectation R (fun f => (m f : k)) (Function.support m)

theorem kept_iff_of_symbols {L R : Set Ty} {m m' : Sym → ℕ}
    (hs : ∀ a ∈ L, a ∈ R → ∀ f, K.sym a = some f → (m f = 0 ↔ m' f = 0)) {C : Conf}
    (hC : K.TypesIn L C) :
    K.Kept R (Function.support m) C ↔ K.Kept R (Function.support m') C := by
  have key : ∀ p ∈ K.positions C,
      (K.Required R (Function.support m) C p ↔ K.Required R (Function.support m') C p) := by
    intro p hp
    simp only [Required]
    refine and_congr_right fun hR => ?_
    rcases hsym : K.sym (K.typ C p) with _ | f
    · constructor
      · rintro ⟨g, _, hg⟩
        rw [hsym] at hg
        cases hg
      · rintro ⟨g, _, hg⟩
        rw [hsym] at hg
        cases hg
    · rw [K.mem_typesOn_iff hsym, K.mem_typesOn_iff hsym, Function.mem_support,
        Function.mem_support, not_iff_not]
      exact hs _ (hC p hp) hR f hsym
  exact ⟨fun h p hp hreq => h p hp ((key p hp).2 hreq),
    fun h p hp hreq => h p hp ((key p hp).1 hreq)⟩

theorem weight_eq_of_symbols {L R : Set Ty} {m m' : Sym → ℕ}
    (hfree : ∀ f, K.FreeSymbol L R f → m f = m' f)
    (hs : ∀ a ∈ L, a ∈ R → ∀ f, K.sym a = some f → (m f = 0 ↔ m' f = 0)) {C : Conf}
    (hC : K.TypesIn L C) {P : Sym2 Pos} (hP : P ∈ K.pairs C) :
    (K.forcedWeight R (Function.support m) + K.freeWeight R (fun f => (m f : k)))
        (K.edge C P) =
      (K.forcedWeight R (Function.support m') + K.freeWeight R (fun f => (m' f : k)))
        (K.edge C P) := by
  classical
  have hP' := (K.mem_pairs).1 hP
  obtain ⟨p, hp⟩ : ∃ p, p ∈ P := ⟨_, Sym2.out_fst_mem P⟩
  obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 hp
  have hpq : p ≠ q := fun h => hP'.1 (by rw [h, Sym2.mk_isDiag_iff])
  have hpC := hP'.2.1 p (Sym2.mem_mk_left p q)
  have hqC := hP'.2.1 q (Sym2.mem_mk_right p q)
  have hc := hP'.2.2 p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q) hpq
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (K.isSome_sym hc)
  have hsym : K.edgeSymbol (K.edge C s(p, q)) = some f := by
    rw [K.edgeSymbol_edge hP' (Sym2.mem_mk_left p q), hf]
  simp only [Pi.add_apply, forcedWeight, freeWeight, Set.indicator_apply, Set.mem_ofPred_eq,
    Pi.one_apply, hsym, K.edgeOn_iff hsym, Function.mem_support]
  by_cases hfr : IsFree R (K.edge C s(p, q))
  · have hpR : K.typ C p ∉ R := hfr _ ((K.edge_mem_iff).2 ⟨p, Sym2.mem_mk_left p q, rfl⟩)
    have hqR : K.typ C q ∉ R := hfr _ ((K.edge_mem_iff).2 ⟨q, Sym2.mem_mk_right p q, rfl⟩)
    have hmf := hfree f ⟨_, _, hC p hpC, hC q hqC, hc, hf, hpR, hqR⟩
    simp [hfr, hmf]
  · simp only [IsFree, not_forall, not_not] at hfr
    obtain ⟨a, ha, haR⟩ := hfr
    obtain ⟨x, hx, rfl⟩ := (K.edge_mem_iff).1 ha
    have hxf : K.sym (K.typ C x) = some f := K.sym_eq_of_edgeSymbol_eq_some hsym ha
    have hiff := hs _ (hC x (hP'.2.1 x hx)) haR f hxf
    have hnf : ¬ IsFree R (K.edge C s(p, q)) := fun h => h _ ha haR
    simp [hnf, hiff]

/-- **Corollary 5.9(1), sufficiency** (Paper II at main c21fa109, ALG-049): in a linear contraction
system that satisfies (C1), if `m_f = m'_f` for every `f ∈ Sym_free` and `|m|` and `|m'|` have the
same symbols in `Sym_cov`, then `E_{m,R} = E_{m',R}` on `Λ_L`. Neither (C2) nor (C4) is used. -/
theorem classMultiplicityExpectation_eq_of (h1 : K.TypesKept) {L R : Set Ty} {m m' : Sym → ℕ}
    (hfree : ∀ f, K.FreeSymbol L R f → m f = m' f)
    (hcov : ∀ f, K.CoveredSymbol L R f → (m f = 0 ↔ m' f = 0))
    {g : Orbits (Equiv.Perm Pos) Conf →₀ k}
    (hg : g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) :
    K.classMultiplicityExpectation R m g = K.classMultiplicityExpectation R m' g := by
  have hs : ∀ a ∈ L, a ∈ R → ∀ f, K.sym a = some f → (m f = 0 ↔ m' f = 0) := by
    intro a ha haR f hf
    by_cases h : K.FreeSymbol L R f
    · rw [hfree f h]
    · exact hcov f ⟨h, a, ha, haR, hf⟩
  rw [classMultiplicityExpectation, classMultiplicityExpectation, classExpectation,
    classExpectation, descend, descend, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun c hc => ?_
  rw [K.expectation_eq_of_mem_supported h1 (fun C hC P hP => K.weight_eq_of_symbols hfree hs hC hP)
    (fun C hC => K.kept_iff_of_symbols hs hC) (Finsupp.single_mem_supported k 1 (hg hc))]

/-- **Corollary 5.9(1), necessity** (Paper II at main c21fa109, ALG-049): in a linear contraction
system that satisfies (C2) and (R), over a field of characteristic `0`, if `E_{m,R} = E_{m',R}` on
`Λ_L`, then `m_f = m'_f` for every `f ∈ Sym_free`, and `|m|` and `|m'|` have the same symbols in
`Sym_cov`. -/
theorem eq_of_classMultiplicityExpectation_eq [CharZero k] (h2 : K.Natural) (hR : K.Realised)
    {L R : Set Ty} {m m' : Sym → ℕ}
    (h : ∀ g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out},
      K.classMultiplicityExpectation R m g = K.classMultiplicityExpectation R m' g) :
    (∀ f, K.FreeSymbol L R f → m f = m' f) ∧
      ∀ f, K.CoveredSymbol L R f → (m f = 0 ↔ m' f = 0) := by
  constructor
  · rintro f ⟨a, b, ha, hb, hc, hf, haR, hbR⟩
    obtain ⟨C, p, q, hpq, hC, rfl, rfl, hne⟩ := hR.2 hc
    have htypes : K.TypesIn L C := by
      intro x hx
      rw [hC, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    have hmem := Finsupp.single_mem_supported k (1 : k)
      (s := {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) (a := Quotient.mk'' C)
      ((out_mk_iff (fun π C => K.typesIn_smul_iff π C) C).2 htypes)
    have heq := h _ hmem
    rw [classMultiplicityExpectation, classMultiplicityExpectation, K.classExpectation_single_mk h2,
      K.classExpectation_single_mk h2, K.expectation_single_of_free_pair hpq hC hc haR hbR hf,
      K.expectation_single_of_free_pair hpq hC hc haR hbR hf, map_add, map_add, map_smul,
      map_smul, add_right_inj, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at heq
    rcases heq with heq | heq
    · exact_mod_cast sub_eq_zero.1 heq
    · exact absurd heq
        (K.toOrbits_ne_zero hne fun D hD => K.positions_eq_empty_of_two_positions hpq hC hc hD)
  · rintro f ⟨_, a, ha, haR, hf⟩
    obtain ⟨C, p, hC, rfl⟩ := hR.1 a
    have htypes : K.TypesIn L C := by
      intro x hx
      rw [hC, mem_singleton] at hx
      rw [hx]
      exact ha
    have hmem := Finsupp.single_mem_supported k (1 : k)
      (s := {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) (a := Quotient.mk'' C)
      ((out_mk_iff (fun π C => K.typesIn_smul_iff π C) C).2 htypes)
    have hcard : (K.positions C).card ≤ 1 := by rw [hC, card_singleton]
    have hkept : ∀ n : Sym → ℕ, K.Kept R (Function.support n) C ↔ n f = 0 := by
      intro n
      constructor
      · intro hk
        by_contra hn
        exact hk p (by rw [hC]; exact mem_singleton_self p)
          ⟨haR, (K.mem_typesOn_iff hf _).2 hn⟩
      · intro hn x hx hreq
        rw [hC, mem_singleton] at hx
        rw [hx] at hreq
        exact ((K.mem_typesOn_iff hf _).1 hreq.2) hn
    have hval : ∀ n : Sym → ℕ, K.classMultiplicityExpectation R n
        (Finsupp.single (Quotient.mk'' C) 1) =
          if n f = 0 then Finsupp.single (Quotient.mk'' C) 1 else 0 := by
      intro n
      rw [classMultiplicityExpectation, K.classExpectation_single_mk h2,
        K.expectation_single_of_card_le_one hcard]
      by_cases hn : n f = 0
      · rw [ite_eq_left hn, K.project_single_of_kept ((hkept n).2 hn), toOrbits_single]
      · rw [ite_eq_right hn, K.project_single_of_not_kept fun h' => hn ((hkept n).1 h'), map_zero]
    have heq := h _ hmem
    rw [hval, hval] at heq
    have hne : Finsupp.single (Quotient.mk'' C : Orbits (Equiv.Perm Pos) Conf) (1 : k) ≠ 0 :=
      Finsupp.single_ne_zero.2 one_ne_zero
    by_cases hm : m f = 0 <;> by_cases hm' : m' f = 0
    · exact iff_of_true hm hm'
    · rw [ite_eq_left hm, ite_eq_right hm'] at heq
      exact absurd heq hne
    · rw [ite_eq_right hm, ite_eq_left hm'] at heq
      exact absurd heq.symm hne
    · exact iff_of_false hm hm'

/-- **Corollary 5.9(1)** (Paper II at main c21fa109, ALG-049): in a linear contraction system that
satisfies (C1), (C2) and (R), over a field of characteristic `0`, `E_{m,R} = E_{m',R}` on `Λ_L`
exactly when `m_f = m'_f` for every `f ∈ Sym_free` and `|m|` and `|m'|` have the same symbols in
`Sym_cov`. -/
theorem classMultiplicityExpectation_eq_iff [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (hR : K.Realised) {L R : Set Ty} {m m' : Sym → ℕ} :
    (∀ g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out},
      K.classMultiplicityExpectation R m g = K.classMultiplicityExpectation R m' g) ↔
      (∀ f, K.FreeSymbol L R f → m f = m' f) ∧
        ∀ f, K.CoveredSymbol L R f → (m f = 0 ↔ m' f = 0) :=
  ⟨K.eq_of_classMultiplicityExpectation_eq h2 hR,
    fun h _ hg => K.classMultiplicityExpectation_eq_of h1 h.1 h.2 hg⟩

/-! ## Corollary 5.9(3), the tower -/

theorem classMultiplicityExpectation_indicator (R : Set Ty) (B : Set Sym) :
    K.classMultiplicityExpectation R (MultiplicityOperators.indicator B) =
      K.classExpectation R (B.indicator 1) B := by
  rw [classMultiplicityExpectation, MultiplicityOperators.cast_indicator,
    MultiplicityOperators.support_indicator]

theorem classMultiplicityExpectation_indicator_add (R : Set Ty) (B B' : Set Sym) :
    K.classMultiplicityExpectation R
        (MultiplicityOperators.indicator B + MultiplicityOperators.indicator B') =
      K.classExpectation R (B.indicator 1 + B'.indicator 1) (B ∪ B') := by
  rw [classMultiplicityExpectation, MultiplicityOperators.support_add_nat,
    MultiplicityOperators.support_indicator, MultiplicityOperators.support_indicator]
  congr 1
  funext f
  rw [Pi.add_apply, Nat.cast_add, Pi.add_apply,
    congrFun (MultiplicityOperators.cast_indicator (k := k) B) f,
    congrFun (MultiplicityOperators.cast_indicator (k := k) B') f]

theorem indicator_add_eq_iff (B B' : Set Sym) (f : Sym) :
    (MultiplicityOperators.indicator B + MultiplicityOperators.indicator B') f =
        MultiplicityOperators.indicator (B ∪ B') f ↔ f ∉ B ∩ B' := by
  classical
  by_cases hB : f ∈ B <;> by_cases hB' : f ∈ B' <;>
    simp [MultiplicityOperators.indicator, hB, hB']

theorem indicator_add_eq_zero_iff (B B' : Set Sym) (f : Sym) :
    (MultiplicityOperators.indicator B + MultiplicityOperators.indicator B') f = 0 ↔
      MultiplicityOperators.indicator (B ∪ B') f = 0 := by
  classical
  by_cases hB : f ∈ B <;> by_cases hB' : f ∈ B' <;>
    simp [MultiplicityOperators.indicator, hB, hB']

/-- **Corollary 5.9(3), sufficiency** (Paper II at main c21fa109, ALG-049), *the tower*: in a linear
contraction system that satisfies (C1), (C2) and (C4), over a field of characteristic `0`,
`E_{B',R} E_{B,R} = E_{B ∪ B',R}` on `Λ_L` if `L` is in the covering regime for `B ∩ B'` and
`R`. -/
theorem classExpectation_tower [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    {L R : Set Ty} {B B' : Set Sym} (hL : K.Covering L (B ∩ B') R)
    {g : Orbits (Equiv.Perm Pos) Conf →₀ k}
    (hg : g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) :
    K.classExpectation R (B'.indicator 1) B' (K.classExpectation R (B.indicator 1) B g) =
      K.classExpectation R ((B ∪ B').indicator 1) (B ∪ B') g := by
  rw [← mul_apply_eq_comp, K.classExpectation_mul_classExpectation h1 h2 h4,
    ← classMultiplicityExpectation_indicator_add, ← classMultiplicityExpectation_indicator]
  refine K.classMultiplicityExpectation_eq_of h1 (fun f hf => ?_)
    (fun f _ => indicator_add_eq_zero_iff B B' f) hg
  exact (indicator_add_eq_iff B B' f).2 fun hfB => (K.covering_iff L _ R).1 hL f hfB hf

/-- **Corollary 5.9(3)** (Paper II at main c21fa109, ALG-049), *the tower*: in a linear contraction
system that satisfies (C1), (C2), (C4) and (R), over a field of characteristic `0`,
`E_{B',R} E_{B,R} = E_{B ∪ B',R}` on `Λ_L` exactly when `L` is in the covering regime for `B ∩ B'`
and `R`. -/
theorem classExpectation_tower_iff [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (hR : K.Realised) {L R : Set Ty} {B B' : Set Sym} :
    (∀ g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out},
      K.classExpectation R (B'.indicator 1) B' (K.classExpectation R (B.indicator 1) B g) =
        K.classExpectation R ((B ∪ B').indicator 1) (B ∪ B') g) ↔
      K.Covering L (B ∩ B') R := by
  refine ⟨fun h => ?_, fun hL _ hg => K.classExpectation_tower h1 h2 h4 hL hg⟩
  rw [K.covering_iff]
  intro f hfB hf
  have h' : ∀ g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out},
      K.classMultiplicityExpectation R
          (MultiplicityOperators.indicator B + MultiplicityOperators.indicator B') g =
        K.classMultiplicityExpectation R (MultiplicityOperators.indicator (B ∪ B')) g := by
    intro g hg
    rw [classMultiplicityExpectation_indicator_add, classMultiplicityExpectation_indicator,
      ← K.classExpectation_mul_classExpectation h1 h2 h4, mul_apply_eq_comp]
    exact h g hg
  exact (indicator_add_eq_iff B B' f).1 ((K.eq_of_classMultiplicityExpectation_eq h2 hR h').1 f hf)
    hfB

end LinearContractionSystem

end Contraction
