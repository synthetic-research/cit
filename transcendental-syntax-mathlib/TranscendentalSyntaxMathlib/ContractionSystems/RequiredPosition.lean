import TranscendentalSyntaxMathlib.ContractionSystems.ExactConditions
import TranscendentalSyntaxMathlib.ContractionSystems.ModuleLaw

/-!
# One required position at a time

The Proposition "One required position at a time", being placed in Paper II Section 4: part (1),
and part (2) for one configuration in place of `e^S`. Part (1), in a linear contraction system
(Paper II (Algebra) at main 1bc4e5e9, Definition 3.1, ALG-013) that satisfies (C1) and (C4): for a
configuration `C` with a position `r` whose type lies in `R ∩ 𝕋_B`, and summing over the positions
`r'` of `C` such that `{r, r'}` is a pair on `B`,
`cp_{B,R} e^{D_B} [C] = ∑_{r'} cp_{B,R} e^{D_B} [C/{r, r'}]`. A required position must be linked
to one of its partners, and what remains is again an expectation: the Schwinger–Dyson, or Tutte,
recursion. Here `cp_{B,R}` and `D_B` are the requirement projection and the contraction operator of
Definition 3.3 (ALG-015).

* `project_locExp_contraction_single`: the statement on formal combinations of configurations,
  under (C1) and (C4); naturality (C2) is not used.
* `expectation_indicator_single`: the same with the package's expectation. The paper's
  `cp_{B,R} e^{D_B}` is `expectation R (B.indicator 1) B` (`expectation_indicator`), the
  expectation `E_{(τ,B),R}` of Definition 5.4 (ALG-045) for `τ = 1_B`, which is also the
  expectation of `multiplicityOperators` (`multiplicityOperators_expectation`).
* `classExpectation_indicator_single`: the statement on the configuration algebra, the formal
  combinations of classes of configurations, as the paper states it, under (C1), (C2) and (C4).

The paper proves part (1) from the matching identity (Proposition 3.9, ALG-021), which the package
has for the list model only. The proof here splits `D_B = D_{B,∖r} + D_{B,r}` into the pairs away
from `r` and the pairs through `r` (`contraction_eq_away_add_at`). Under (C1) and (C4) the two
commute, by the argument of Lemma 5.5(1) (ALG-046), so `e^{D_B} = e^{D_{B,∖r}} e^{D_{B,r}}`. On `C`,
`D_{B,r}` squares to zero, so `e^{D_{B,r}} [C] = [C] + D_{B,r} [C]`; and `cp_{B,R}` kills
`e^{D_{B,∖r}} [C]`, since by (C1) the pairs away from `r` keep `r` and its type. What is left is
`cp_{B,R} e^{D_{B,∖r}} D_{B,r} [C] = cp_{B,R} e^{D_B} D_{B,r} [C]`.

* `pairWeighted`: contraction with weights on pairs, which may read the positions of a pair as well
  as its edge, with `pairWeighted_comm` (Lemma 5.5(1) for these weights) and
  `locallyNilpotent_pairWeighted`.
* `contractionAt`, `contractionAway`: the operators `D_{B,r}` and `D_{B,∖r}`.

* `project_locExp_contraction_mul_single`: part (2) for one factor, under (C1), (C3) and (C4):
  for a configuration `G` on positions other than those of `C`,
  `cp_{B,R} e^{D_B} [C G] = ∑_{r'} cp_{B,R} e^{D_B} ([C/{r, r'}] G) + cp_{B,R} e^{D_B} ⟨C, G⟩_r`,
  with the fusion bracket at `r`, `⟨C, G⟩_r = ∑_{r''} (C G)/{r, r''}` over the partners `r''` of
  `r` in `G` (`fusionAt`). This is the coefficient of `z` in part (2) for `S = z [G]`: part (1)
  for `C G`, with (C3) for the pairs inside `C`. Part (2) itself, for a series `S` and its
  exponential `e^S`, is in
  `TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`, on the
  configuration algebra of `TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`.

The package declarations used are `LinearContractionSystem` with `TypesKept`, `Natural`, `Staged`,
`IsPair`, `IsMatching`, `isMatching_singleton` and `linearMap_apply_eq_sum`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`), with `Local`,
`positions_mul` and `typ_mul_left` for part (2); `pairs`, `mem_pairs`,
`edge`, `edgeSymbol_edge`, `EdgeOn`, `typesOn`, `pairs_of_mem_support`, `edge_of_mem_support`,
`positions_of_mem_support`, `card_positions_of_mem_support`, `linearMap_ext_single`,
`weighted_single`, `selected`, `contraction`, `project`, `project_single_of_not_kept`, `Required`,
`expectation` and `multiplicityOperators`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `toOrbits`,
`descend_toOrbits` and `classExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `expectation_equivariant`,
`classExpectation_single_mk` and `expectation_indicator`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `mulRight` and
`isPair_mul_iff` (`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLaw.lean`);
`MultiplicityOperators.expectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `LocallyNilpotent`,
`locExp`, `locExp_apply`, `locExp_apply_of_apply_eq_zero`, `locExp_add_of_commute`, `expSum` and
`pow_apply_eq_zero_of_le` (`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`). No core
declaration is used.
-/

namespace Contraction

namespace LinearContractionSystem

open Finset

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## Contraction with weights on pairs -/

/-- The operator that contracts each pair `P` of a configuration `C` with the weight
`c (edge C P) P`, which reads the positions of the pair as well as its edge. The operators `D_c`
of `weighted` are those whose weight reads only the edge. -/
noncomputable def pairWeighted (c : Sym2 Ty → Sym2 Pos → k) : (Conf →₀ k) →ₗ[k] (Conf →₀ k) :=
  Finsupp.linearCombination k fun C => ∑ P ∈ K.pairs C, c (K.edge C P) P • K.contract C {P}

theorem pairWeighted_single (c : Sym2 Ty → Sym2 Pos → k) (C : Conf) :
    K.pairWeighted c (Finsupp.single C 1) =
      ∑ P ∈ K.pairs C, c (K.edge C P) P • K.contract C {P} := by
  simp [pairWeighted, Finsupp.linearCombination_single]

/-- The value of a `pairWeighted` operator on a contraction along one pair, under (C1) and (C4):
the pairs of `C` disjoint from `P`, contracted together with `P`. -/
theorem pairWeighted_contract_pair (h1 : K.TypesKept) (h4 : K.Staged) {C : Conf}
    {P : Sym2 Pos} (hP : K.IsPair C P) (c : Sym2 Ty → Sym2 Pos → k) :
    K.pairWeighted c (K.contract C {P}) =
      ∑ Q ∈ K.pairs C, if Disjoint Q.toFinset P.toFinset then
        c (K.edge C Q) Q • K.contract C ({P} ∪ {Q}) else 0 := by
  rw [linearMap_apply_eq_sum, Finsupp.sum]
  have h : ∀ D ∈ (K.contract C {P}).support,
      (K.contract C {P}) D • K.pairWeighted c (Finsupp.single D 1) =
        ∑ Q ∈ K.pairs C, if Disjoint Q.toFinset P.toFinset then
          c (K.edge C Q) Q • ((K.contract C {P}) D • K.contract D {Q}) else 0 := by
    intro D hD
    rw [pairWeighted_single, K.pairs_of_mem_support h1 hP hD, sum_filter, smul_sum]
    refine sum_congr rfl fun Q hQ => ?_
    split_ifs with hdisj
    · have hQD : Q ∈ K.pairs D := by
        rw [K.pairs_of_mem_support h1 hP hD, mem_filter]
        exact ⟨hQ, hdisj⟩
      rw [K.edge_of_mem_support h1 hP hD hQD, smul_comm]
    · exact smul_zero _
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun Q hQ => ?_
  split_ifs with hdisj
  · rw [← smul_sum]
    congr 1
    have hQ' := (K.mem_pairs).1 hQ
    have hPQ : P ≠ Q := by
      rintro rfl
      obtain ⟨p, hp⟩ : ∃ p, p ∈ P := ⟨_, Sym2.out_fst_mem P⟩
      exact disjoint_left.1 hdisj (Sym2.mem_toFinset.2 hp) (Sym2.mem_toFinset.2 hp)
    have hdisjN : Disjoint ({P} : Finset (Sym2 Pos)) {Q} := disjoint_singleton.2 hPQ
    have hmatch : K.IsMatching C ({P} ∪ {Q}) := by
      refine ⟨fun R hR => ?_, fun R hR R' hR' hRR' => ?_⟩
      · rcases mem_union.1 hR with h | h <;> rw [mem_singleton.1 h]
        · exact hP
        · exact hQ'
      · rcases mem_union.1 hR with h | h <;> rcases mem_union.1 hR' with h' | h' <;>
          rw [mem_singleton.1 h, mem_singleton.1 h'] at hRR' ⊢
        · exact absurd rfl hRR'
        · exact hdisj.symm
        · exact hdisj
        · exact absurd rfl hRR'
    rw [h4.2 hdisjN hmatch, Finsupp.sum]
  · exact sum_const_zero

theorem pairWeighted_pairWeighted_single (h1 : K.TypesKept) (h4 : K.Staged)
    (c c' : Sym2 Ty → Sym2 Pos → k) (C : Conf) :
    K.pairWeighted c (K.pairWeighted c' (Finsupp.single C 1)) =
      ∑ P ∈ K.pairs C, ∑ Q ∈ K.pairs C, if Disjoint Q.toFinset P.toFinset then
        c' (K.edge C P) P • c (K.edge C Q) Q • K.contract C ({P} ∪ {Q}) else 0 := by
  rw [pairWeighted_single, map_sum]
  refine sum_congr rfl fun P hP => ?_
  rw [map_smul, K.pairWeighted_contract_pair h1 h4 ((K.mem_pairs).1 hP), smul_sum]
  refine sum_congr rfl fun Q _ => ?_
  split_ifs <;> simp

/-- Lemma 5.5(1) for weights on pairs: under (C1) and (C4), any two `pairWeighted` operators
commute. The proof is that of `weighted_comm`. -/
theorem pairWeighted_comm (h1 : K.TypesKept) (h4 : K.Staged) (c c' : Sym2 Ty → Sym2 Pos → k) :
    Commute (K.pairWeighted c) (K.pairWeighted c') := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, K.pairWeighted_pairWeighted_single h1 h4,
    K.pairWeighted_pairWeighted_single h1 h4, sum_comm]
  refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
  by_cases hd : Disjoint P.toFinset Q.toFinset
  · have hd' : Disjoint Q.toFinset P.toFinset := hd.symm
    simp only [hd, hd', ↓reduceIte]
    rw [smul_comm, union_comm]
  · have hd' : ¬ Disjoint Q.toFinset P.toFinset := fun h => hd h.symm
    simp only [hd, hd', ↓reduceIte]

theorem pairWeighted_pow_single_eq_zero (c : Sym2 Ty → Sym2 Pos → k) :
    ∀ n (C : Conf), (K.positions C).card < 2 * n →
      (K.pairWeighted c ^ n) (Finsupp.single C 1) = 0
  | 0, C, h => absurd h (Nat.not_lt_zero _)
  | n + 1, C, h => by
    rw [pow_succ, mul_apply_eq_comp, pairWeighted_single, map_sum]
    refine sum_eq_zero fun P hP => ?_
    rw [map_smul, linearMap_apply_eq_sum]
    have hP' := (K.mem_pairs).1 hP
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun D hD => ?_)
    have hcard := K.card_positions_of_mem_support hP' hD
    dsimp only
    rw [pairWeighted_pow_single_eq_zero c n D (by omega), smul_zero]

/-- Every `pairWeighted` operator is locally nilpotent: each contraction removes two positions. No
axiom is used. -/
theorem locallyNilpotent_pairWeighted (c : Sym2 Ty → Sym2 Pos → k) :
    LocallyNilpotent (K.pairWeighted c) := by
  intro w
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add w w' hw hw' =>
    obtain ⟨a, ha⟩ := hw
    obtain ⟨b, hb⟩ := hw'
    refine ⟨a + b, ?_⟩
    rw [map_add, pow_apply_eq_zero_of_le ha (Nat.le_add_right a b),
      pow_apply_eq_zero_of_le hb (Nat.le_add_left b a), add_zero]
  | single C a =>
    refine ⟨(K.positions C).card + 1, ?_⟩
    rw [← Finsupp.smul_single_one, map_smul,
      K.pairWeighted_pow_single_eq_zero c _ C (by omega), smul_zero]

/-! ## The pairs through one position -/

open Classical in
/-- The weight of the pairs on `B` through the position `r`. -/
noncomputable def atWeight (B : Set Sym) (r : Pos) (e : Sym2 Ty) (P : Sym2 Pos) : k :=
  if r ∈ P ∧ K.EdgeOn B e then 1 else 0

open Classical in
/-- The weight of the pairs on `B` away from the position `r`. -/
noncomputable def awayWeight (B : Set Sym) (r : Pos) (e : Sym2 Ty) (P : Sym2 Pos) : k :=
  if r ∉ P ∧ K.EdgeOn B e then 1 else 0

/-- `D_{B,r}`: the pairs on `B` through the position `r`, each once. -/
noncomputable def contractionAt (B : Set Sym) (r : Pos) : (Conf →₀ k) →ₗ[k] (Conf →₀ k) :=
  K.pairWeighted (K.atWeight B r)

/-- `D_{B,∖r}`: the pairs on `B` away from the position `r`, each once. -/
noncomputable def contractionAway (B : Set Sym) (r : Pos) : (Conf →₀ k) →ₗ[k] (Conf →₀ k) :=
  K.pairWeighted (K.awayWeight B r)

theorem contractionAway_single (B : Set Sym) (r : Pos) (C : Conf) :
    K.contractionAway B r (Finsupp.single C 1) =
      ∑ P ∈ K.pairs C, K.awayWeight B r (K.edge C P) P • K.contract C {P} :=
  K.pairWeighted_single _ C

theorem locallyNilpotent_contractionAt (B : Set Sym) (r : Pos) :
    LocallyNilpotent (K.contractionAt B r) :=
  K.locallyNilpotent_pairWeighted _

theorem locallyNilpotent_contractionAway (B : Set Sym) (r : Pos) :
    LocallyNilpotent (K.contractionAway B r) :=
  K.locallyNilpotent_pairWeighted _

/-- `D_B = D_{B,∖r} + D_{B,r}`: a pair on `B` passes through `r` or not. -/
theorem contraction_eq_away_add_at (B : Set Sym) (r : Pos) :
    K.contraction B = K.contractionAway B r + K.contractionAt B r := by
  classical
  refine linearMap_ext_single fun C => ?_
  rw [contraction, selected, weighted_single, LinearMap.add_apply, contractionAway, contractionAt,
    pairWeighted_single, pairWeighted_single, ← sum_add_distrib]
  refine sum_congr rfl fun P _ => ?_
  rw [← add_smul]
  congr 1
  by_cases hB : K.EdgeOn B (K.edge C P)
  · by_cases hr : r ∈ P <;> simp [awayWeight, atWeight, hB, hr]
  · simp [awayWeight, atWeight, hB]

/-- A pair through a position whose type has its symbol in `B` is on `B`. -/
theorem edgeOn_of_mem {B : Set Sym} {C : Conf} {r : Pos} (hB : K.typ C r ∈ K.typesOn B)
    {P : Sym2 Pos} (hP : K.IsPair C P) (hr : r ∈ P) : K.EdgeOn B (K.edge C P) := by
  obtain ⟨f, hf, hsym⟩ := hB
  exact ⟨f, hf, by rw [K.edgeSymbol_edge hP hr, hsym]⟩

/-- On a configuration whose type at `r` is on `B`, `D_{B,r}` contracts each pair through `r`
once. -/
theorem contractionAt_single {B : Set Sym} {C : Conf} {r : Pos} (hB : K.typ C r ∈ K.typesOn B) :
    K.contractionAt B r (Finsupp.single C 1) =
      ∑ P ∈ (K.pairs C).filter (r ∈ ·), K.contract C {P} := by
  rw [contractionAt, pairWeighted_single, sum_filter]
  refine sum_congr rfl fun P hP => ?_
  by_cases hr : r ∈ P
  · rw [atWeight, ite_eq_left ⟨hr, K.edgeOn_of_mem hB ((K.mem_pairs).1 hP) hr⟩, one_smul,
      ite_eq_left hr]
  · rw [atWeight, ite_eq_right (fun h => hr h.1), zero_smul, ite_eq_right hr]

/-- `D_{B,r}` vanishes on a configuration without the position `r`. -/
theorem contractionAt_single_of_notMem {B : Set Sym} {D : Conf} {r : Pos}
    (hr : r ∉ K.positions D) : K.contractionAt B r (Finsupp.single D 1) = 0 := by
  rw [contractionAt, pairWeighted_single]
  refine sum_eq_zero fun P hP => ?_
  have hrP : r ∉ P := fun h => hr (((K.mem_pairs).1 hP).2.1 r h)
  rw [atWeight, ite_eq_right (fun h => hrP h.1), zero_smul]

/-- `D_{B,r}` vanishes after a contraction along a pair through `r`. -/
theorem contractionAt_contract {B : Set Sym} {C : Conf} {r : Pos} {P : Sym2 Pos}
    (hP : K.IsPair C P) (hr : r ∈ P) : K.contractionAt B r (K.contract C {P}) = 0 := by
  rw [linearMap_apply_eq_sum]
  refine Finset.sum_eq_zero fun D hD => ?_
  have hrD : r ∉ K.positions D := by
    rw [K.positions_of_mem_support hP hD, mem_sdiff]
    exact fun h => h.2 (Sym2.mem_toFinset.2 hr)
  dsimp only
  rw [K.contractionAt_single_of_notMem hrD, smul_zero]

theorem contractionAt_contractionAt_single {B : Set Sym} {C : Conf} {r : Pos}
    (hB : K.typ C r ∈ K.typesOn B) :
    K.contractionAt B r (K.contractionAt B r (Finsupp.single C 1)) = 0 := by
  rw [K.contractionAt_single hB, map_sum]
  exact sum_eq_zero fun P hP =>
    K.contractionAt_contract ((K.mem_pairs).1 (mem_filter.1 hP).1) (mem_filter.1 hP).2

/-- Under (C1), the projection kills `D_{B,∖r}ⁿ C` when `r` is a position of `C` required on `B`:
the pairs away from `r` keep `r` and its type. -/
theorem project_mul_pow_contractionAway_single (h1 : K.TypesKept) {R : Set Ty} {B : Set Sym}
    {r : Pos} (n : ℕ) {D : Conf} (hr : r ∈ K.positions D) (hreq : K.Required R B D r) :
    (K.project R B * K.contractionAway B r ^ n) (Finsupp.single D 1) = 0 := by
  induction n generalizing D with
  | zero => rw [pow_zero, mul_one, K.project_single_of_not_kept fun h => h r hr hreq]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_apply_eq_comp, contractionAway_single, map_sum]
    refine sum_eq_zero fun P hP => ?_
    have hP' := (K.mem_pairs).1 hP
    by_cases hrP : r ∈ P
    · rw [awayWeight, ite_eq_right (fun h => h.1 hrP), zero_smul, map_zero]
    · rw [map_smul, linearMap_apply_eq_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun D' hD' => ?_)
      have hrD' : r ∈ K.positions D' := by
        rw [K.positions_of_mem_support hP' hD', mem_sdiff]
        exact ⟨hr, fun h => hrP (Sym2.mem_toFinset.1 h)⟩
      have hreq' : K.Required R B D' r := by
        rw [Required, h1 (K.isMatching_singleton hP') D' hD' r hrD']
        exact hreq
      dsimp only
      rw [ih hrD' hreq', smul_zero]

theorem project_locExp_contractionAway_single (h1 : K.TypesKept) {R : Set Ty} {B : Set Sym}
    {r : Pos} {C : Conf} (hr : r ∈ K.positions C) (hreq : K.Required R B C r) :
    K.project R B (locExp (K.contractionAway B r) (Finsupp.single C 1)) = 0 := by
  obtain ⟨m, hm⟩ := K.locallyNilpotent_contractionAway B r (Finsupp.single C 1)
  rw [locExp_apply (K.locallyNilpotent_contractionAway B r) hm, expSum, map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [map_smul, ← mul_apply_eq_comp, K.project_mul_pow_contractionAway_single h1 i hr hreq,
    smul_zero]

/-- **One required position at a time**, part (1), summed over the pairs through `r`: under (C1)
and (C4), `cp_{B,R} e^{D_B} [C] = ∑_P cp_{B,R} e^{D_B} [C/P]` over the pairs `P` of `C` through a
position `r` of `C` required on `B` relative to `R`. -/
theorem project_locExp_contraction_single_eq_sum_pairs [CharZero k] (h1 : K.TypesKept)
    (h4 : K.Staged) {R : Set Ty} {B : Set Sym} {C : Conf} {r : Pos} (hr : r ∈ K.positions C)
    (hreq : K.Required R B C r) :
    K.project R B (locExp (K.contraction B) (Finsupp.single C 1)) =
      ∑ P ∈ (K.pairs C).filter (r ∈ ·),
        K.project R B (locExp (K.contraction B) (K.contract C {P})) := by
  have hU := K.locallyNilpotent_contractionAway B r
  have hT := K.locallyNilpotent_contractionAt B r
  have hexp : locExp (K.contraction B) =
      locExp (K.contractionAway B r) * locExp (K.contractionAt B r) := by
    rw [K.contraction_eq_away_add_at B r]
    exact locExp_add_of_commute hU hT (K.pairWeighted_comm h1 h4 _ _)
  have hTT := K.contractionAt_contractionAt_single (C := C) (r := r) hreq.2
  have hT2 : (K.contractionAt B r ^ 2) (Finsupp.single C 1) = 0 := by
    rw [pow_two, mul_apply_eq_comp, hTT]
  have hexpT : locExp (K.contractionAt B r) (Finsupp.single C 1) =
      Finsupp.single C 1 + K.contractionAt B r (Finsupp.single C 1) := by
    rw [locExp_apply hT hT2]
    simp [expSum, Finset.sum_range_succ]
  have hexpTT : locExp (K.contraction B) (K.contractionAt B r (Finsupp.single C 1)) =
      locExp (K.contractionAway B r) (K.contractionAt B r (Finsupp.single C 1)) := by
    rw [hexp, mul_apply_eq_comp, locExp_apply_of_apply_eq_zero hT hTT]
  calc K.project R B (locExp (K.contraction B) (Finsupp.single C 1))
      = K.project R B (locExp (K.contractionAway B r) (Finsupp.single C 1)) +
          K.project R B (locExp (K.contractionAway B r)
            (K.contractionAt B r (Finsupp.single C 1))) := by
        rw [hexp, mul_apply_eq_comp, hexpT, map_add, map_add]
    _ = K.project R B (locExp (K.contraction B) (K.contractionAt B r (Finsupp.single C 1))) := by
        rw [K.project_locExp_contractionAway_single h1 hr hreq, zero_add, hexpTT]
    _ = _ := by rw [K.contractionAt_single hreq.2, map_sum, map_sum]

/-- The pairs through `r` are the `{r, r'}` for the positions `r'` of `C` that form a pair with
`r`. -/
theorem filter_pairs_eq_image {C : Conf} {r : Pos} [DecidablePred fun r' => K.IsPair C s(r, r')] :
    (K.pairs C).filter (r ∈ ·) =
      ((K.positions C).filter fun r' => K.IsPair C s(r, r')).image fun r' => s(r, r') := by
  ext P
  simp only [mem_filter, mem_image, mem_pairs]
  constructor
  · rintro ⟨hP, hrP⟩
    obtain ⟨r', rfl⟩ := Sym2.mem_iff_exists.1 hrP
    exact ⟨r', ⟨hP.2.1 r' (Sym2.mem_mk_right r r'), hP⟩, rfl⟩
  · rintro ⟨r', ⟨-, hP⟩, rfl⟩
    exact ⟨hP, Sym2.mem_mk_left r r'⟩

open Classical in
/-- **One required position at a time**, part (1), the Proposition being placed in Paper II
Section 4: in a linear contraction system that satisfies (C1) and (C4), for a configuration `C`
with a position `r` required on `B` relative to `R` (its type lies in `R ∩ 𝕋_B`), and summing over
the positions `r'` of `C` such that `{r, r'}` is a pair,
`cp_{B,R} e^{D_B} [C] = ∑_{r'} cp_{B,R} e^{D_B} [C/{r, r'}]`. Every pair through `r` is on `B`,
since the type of `r` is. This is the statement on formal combinations of configurations; (C2) is
not used. -/
theorem project_locExp_contraction_single [CharZero k] (h1 : K.TypesKept) (h4 : K.Staged)
    {R : Set Ty} {B : Set Sym} {C : Conf} {r : Pos} (hr : r ∈ K.positions C)
    (hreq : K.Required R B C r) :
    K.project R B (locExp (K.contraction B) (Finsupp.single C 1)) =
      ∑ r' ∈ (K.positions C).filter (fun r' => K.IsPair C s(r, r')),
        K.project R B (locExp (K.contraction B) (K.contract C {s(r, r')})) := by
  rw [K.project_locExp_contraction_single_eq_sum_pairs h1 h4 hr hreq, K.filter_pairs_eq_image,
    sum_image fun a _ b _ h => Sym2.congr_right.1 h]

open Classical in
/-- **One required position at a time**, part (1), with the package's expectation
`E_{B,R} = cp_{B,R} e^{D_B}`, the expectation for the indicator of `B`
(`expectation_indicator`). -/
theorem expectation_indicator_single [CharZero k] (h1 : K.TypesKept) (h4 : K.Staged)
    {R : Set Ty} {B : Set Sym} {C : Conf} {r : Pos} (hr : r ∈ K.positions C)
    (hreq : K.Required R B C r) :
    K.expectation R (B.indicator 1) B (Finsupp.single C 1) =
      ∑ r' ∈ (K.positions C).filter (fun r' => K.IsPair C s(r, r')),
        K.expectation R (B.indicator 1) B (K.contract C {s(r, r')}) := by
  simp only [K.expectation_indicator R B, mul_apply_eq_comp]
  exact K.project_locExp_contraction_single h1 h4 hr hreq

open Classical in
/-- **One required position at a time**, part (1), on the configuration algebra, the formal
combinations of the classes of configurations, as Paper II states it: under (C1), (C2) and (C4),
`E_{B,R} [C] = ∑_{r'} E_{B,R} [C/{r, r'}]`. -/
theorem classExpectation_indicator_single [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) {R : Set Ty} {B : Set Sym} {C : Conf} {r : Pos} (hr : r ∈ K.positions C)
    (hreq : K.Required R B C r) :
    K.classExpectation R (B.indicator 1) B (Finsupp.single (Quotient.mk'' C) 1) =
      ∑ r' ∈ (K.positions C).filter (fun r' => K.IsPair C s(r, r')),
        K.classExpectation R (B.indicator 1) B (toOrbits (K.contract C {s(r, r')})) := by
  rw [K.classExpectation_single_mk h2, K.expectation_indicator_single h1 h4 hr hreq, map_sum]
  refine sum_congr rfl fun r' _ => ?_
  rw [classExpectation, descend_toOrbits (K.expectation_equivariant h2 R _ B)]

/-- The paper's operator `cp_{B,R} e^{D_B}` is the expectation of `multiplicityOperators` for the
indicator of `B`. -/
theorem multiplicityOperators_expectation (h1 : K.TypesKept) (h4 : K.Staged) (R : Set Ty)
    (τ : Sym → k) (B : Set Sym) :
    (K.multiplicityOperators h1 h4 R).expectation τ B = K.expectation R τ B :=
  rfl

/-! ## Part (2) for one factor -/

open Classical in
/-- The fusion bracket at `r` of `C` with a configuration `G`: `⟨C, G⟩_r = ∑_{r''} (C G)/{r, r''}`
over the positions `r''` of `G` that form a pair with `r` (the Proposition "One required position
at a time", being placed in Paper II Section 4, part (2)). -/
noncomputable def fusionAt (C G : Conf) (r : Pos) : Conf →₀ k :=
  ∑ r'' ∈ (K.positions G).filter (fun r'' => K.IsPair (K.mul C G) s(r, r'')),
    K.contract (K.mul C G) {s(r, r'')}

open Classical in
/-- **One required position at a time**, part (2), for one factor, the Proposition being placed in
Paper II Section 4: in a linear contraction system that satisfies (C1), (C3) and (C4), for a
configuration `C` with a position `r` required on `B` relative to `R`, and a configuration `G` on
other positions,
`cp_{B,R} e^{D_B} [C G] = ∑_{r'} cp_{B,R} e^{D_B} ([C/{r, r'}] G) + cp_{B,R} e^{D_B} ⟨C, G⟩_r`,
summing over the positions `r'` of `C` such that `{r, r'}` is a pair. This is the coefficient of `z`
in part (2) for `S = z [G]`. -/
theorem project_locExp_contraction_mul_single [CharZero k] (h1 : K.TypesKept) (h3 : K.Local)
    (h4 : K.Staged) {R : Set Ty} {B : Set Sym} {C G : Conf} {r : Pos}
    (hdisj : Disjoint (K.positions C) (K.positions G)) (hr : r ∈ K.positions C)
    (hreq : K.Required R B C r) :
    K.project R B (locExp (K.contraction B) (Finsupp.single (K.mul C G) 1)) =
      ∑ r' ∈ (K.positions C).filter (fun r' => K.IsPair C s(r, r')),
        K.project R B (locExp (K.contraction B) (K.mulRight G (K.contract C {s(r, r')}))) +
      K.project R B (locExp (K.contraction B) (K.fusionAt C G r)) := by
  have hrCG : r ∈ K.positions (K.mul C G) := by
    rw [K.positions_mul hdisj]
    exact mem_union_left _ hr
  have hreqCG : K.Required R B (K.mul C G) r := by
    rw [Required, K.typ_mul_left hdisj hr]
    exact hreq
  rw [K.project_locExp_contraction_single h1 h4 hrCG hreqCG, K.positions_mul hdisj, filter_union,
    sum_union (disjoint_filter_filter hdisj), fusionAt, map_sum, map_sum]
  congr 1
  refine sum_congr (filter_congr fun r' hr' => K.isPair_mul_iff hdisj fun p hp => ?_)
    fun r' hr' => ?_
  · rcases Sym2.mem_iff.1 hp with rfl | rfl
    · exact hr
    · exact hr'
  · have hP : K.IsPair C s(r, r') := (mem_filter.1 hr').2
    rw [h3 hdisj (K.isMatching_singleton hP)]
    rfl

end LinearContractionSystem

end Contraction
