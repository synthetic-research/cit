import Mathlib.Data.Sym.Card
import TranscendentalSyntaxMathlib.Algebra.Selections
import TranscendentalSyntaxMathlib.ContractionSystems.ContractionSystem
import TranscendentalSyntaxMathlib.ContractionSystems.MultiplicityOperators

/-!
# Contractions selected by labels

Paper II (Algebra) at main c21fa109, Sections 3.3 and 5: the contraction operator and the
requirement projection of Definition 3.7 (ALG-015), the free and forced pairs and the operators of
Definition 5.4 (ALG-045), Lemma 5.5, *Contractions selected by labels* (ALG-046), and Theorem 5.7,
*Staging adds multiplicities* (ALG-047), in a linear contraction system (Definition 3.1, ALG-013).

The operators act on the formal combinations `Conf →₀ k` of configurations, before configurations
are identified with their transports; `TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean` passes them to the classes.

* `edge`, `edgeSymbol`: the edge of the contraction graph that a pair forms and its symbol
  (Definitions 5.2 and 5.4); whether an edge is free relative to a requirement set is
  `Contraction.IsFree` of `TranscendentalSyntaxMathlib/Algebra/Selections.lean`.
* `weighted c`: the operator `D_c` that contracts each pair with the weight `c` of its edge, the
  paper's `D_m` for the marks `m = c`; its `D_Φ` is `D_c` for the indicator of `Φ` (`selected`),
  its `D^forced_B` and `D^free_τ` are `forced` and `free`, and its `D_B` is `contraction`, with
  `D_B = D^forced_B + D^free_{1_B}` (`contraction_eq_forced_add_free`).
* `project`: the requirement projection `cp_{B,R} = cp_{R ∩ 𝕋_B}`, which keeps the configurations
  with no position required on `B` (`Kept`). `SelectionLaw.lean` has `cp_q` for any `q`.
* `locallyNilpotent_weighted`: every `D_c` is locally nilpotent; this uses no axiom.
* `weighted_comm` (**Lemma 5.5(1)**): under (C1) and (C4), `D_c D_{c'} = D_{c'} D_c`.
* `project_weighted_comm` (**Lemma 5.5(2)**, for `q = R ∩ 𝕋_B`): under (C1),
  `cp_{B,R} D_c = D_c cp_{B,R}` when no edge with a nonzero weight has an end required on `B`, in
  particular when every edge of `Φ` is free or has its symbol outside `B`.
* `multiplicityOperators`: under (C1) and (C4), the operators form a `MultiplicityOperators`, and
  `expectation_mul_expectation` (**Theorem 5.7**) follows:
  `E_{(τ',B'),R} E_{(τ,B),R} = E_{(τ + τ', B ∪ B'),R}`.

The package declarations used are `LinearContractionSystem` with `IsPair`, `IsMatching`,
`TypesKept`, `Staged`, `isMatching_singleton`, `IsMatching.subset`, `contractLinear` and
`linearMap_apply_eq_sum` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `MultiplicityOperators`
and `MultiplicityOperators.expectation_mul_expectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `LocallyNilpotent`, `locExp` and
`pow_apply_eq_zero_of_le` (`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`); `IsFree`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`). No core declaration is used.
-/

namespace Contraction

namespace LinearContractionSystem

open Finset

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## Pairs and their edges -/

/-- The pairs of a configuration. -/
noncomputable def pairs (C : Conf) : Finset (Sym2 Pos) := by
  classical exact (K.positions C).sym2.filter (K.IsPair C)

theorem mem_pairs {C : Conf} {P : Sym2 Pos} : P ∈ K.pairs C ↔ K.IsPair C P := by
  classical
  simp only [pairs, mem_filter, mem_sym2_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

/-- The edge of the contraction graph that a pair of `C` forms: its two types (Definition 5.2,
ALG-043). -/
def edge (C : Conf) (P : Sym2 Pos) : Sym2 Ty := P.map (K.typ C)

open Classical in
/-- The symbol of an edge: the symbol of its ends when they have the same one (Definition 5.2,
ALG-043). -/
noncomputable def edgeSymbol (e : Sym2 Ty) : Option Sym :=
  Sym2.lift ⟨fun a b => if K.sym a = K.sym b then K.sym a else none, fun a b => by
    by_cases h : K.sym a = K.sym b
    · simp [h]
    · simp [h, Ne.symm h]⟩ e

theorem sym_eq_of_edgeSymbol_eq_some {e : Sym2 Ty} {f : Sym} (h : K.edgeSymbol e = some f)
    {a : Ty} (ha : a ∈ e) : K.sym a = some f := by
  classical
  induction e using Sym2.ind with
  | mk x y =>
    simp only [edgeSymbol, Sym2.lift_mk] at h
    split_ifs at h with hxy
    rcases Sym2.mem_iff.1 ha with rfl | rfl
    · exact h
    · rw [← hxy, h]

/-- The types on the symbols of `B`: the set `𝕋_B` (Definition 3.1, ALG-013). -/
def typesOn (B : Set Sym) : Set Ty := {a | ∃ f ∈ B, K.sym a = some f}

/-- An edge is *on* `B` when its symbol lies in `B`. -/
def EdgeOn (B : Set Sym) (e : Sym2 Ty) : Prop := ∃ f ∈ B, K.edgeSymbol e = some f

theorem edge_mem_iff {C : Conf} {P : Sym2 Pos} {a : Ty} :
    a ∈ K.edge C P ↔ ∃ p ∈ P, K.typ C p = a := by
  simp [edge, Sym2.mem_map]

/-- The two ends of a pair have complementary types, so the symbol of its edge is the symbol of
each end. -/
theorem edgeSymbol_edge {C : Conf} {P : Sym2 Pos} (hP : K.IsPair C P) {p : Pos} (hp : p ∈ P) :
    K.edgeSymbol (K.edge C P) = K.sym (K.typ C p) := by
  classical
  obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 hp
  have hpq : p ≠ q := fun h => hP.1 (by rw [h, Sym2.mk_isDiag_iff])
  have hc := hP.2.2 p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q) hpq
  simp [edge, edgeSymbol, Sym2.map_mk, Sym2.lift_mk, K.sym_eq hc]

/-! ## Positions and pairs after one contraction -/

theorem pairSupport_singleton (P : Sym2 Pos) : pairSupport {P} = P.toFinset := by
  simp [pairSupport]

theorem positions_of_mem_support {C D : Conf} {P : Sym2 Pos} (hP : K.IsPair C P)
    (hD : D ∈ (K.contract C {P}).support) : K.positions D = K.positions C \ P.toFinset := by
  rw [K.positions_contract (K.isMatching_singleton hP) D hD, pairSupport_singleton]

theorem disjoint_toFinset_iff {P Q : Sym2 Pos} :
    Disjoint Q.toFinset P.toFinset ↔ ∀ q ∈ Q, q ∉ P := by
  rw [disjoint_left]
  simp [Sym2.mem_toFinset]

/-- Under (C1), the pairs of a configuration of `C/P` are the pairs of `C` disjoint from `P`. -/
theorem pairs_of_mem_support (h1 : K.TypesKept) {C D : Conf} {P : Sym2 Pos} (hP : K.IsPair C P)
    (hD : D ∈ (K.contract C {P}).support) :
    K.pairs D = (K.pairs C).filter fun Q => Disjoint Q.toFinset P.toFinset := by
  have hpos := K.positions_of_mem_support hP hD
  have htyp := h1 (K.isMatching_singleton hP) D hD
  ext Q
  rw [mem_filter, mem_pairs, mem_pairs, disjoint_toFinset_iff]
  constructor
  · rintro ⟨hdiag, hmem, hc⟩
    have hmemC : ∀ q ∈ Q, q ∈ K.positions D := hmem
    rw [hpos] at hmem
    refine ⟨⟨hdiag, fun q hq => (mem_sdiff.1 (hmem q hq)).1, fun q hq q' hq' hqq' => ?_⟩,
      fun q hq => fun h => (mem_sdiff.1 (hmem q hq)).2 (Sym2.mem_toFinset.2 h)⟩
    rw [← htyp q (hmemC q hq), ← htyp q' (hmemC q' hq')]
    exact hc q hq q' hq' hqq'
  · rintro ⟨⟨hdiag, hmem, hc⟩, hdisj⟩
    have hmemD : ∀ q ∈ Q, q ∈ K.positions D := fun q hq => by
      rw [hpos]
      exact mem_sdiff.2 ⟨hmem q hq, fun h => hdisj q hq (Sym2.mem_toFinset.1 h)⟩
    refine ⟨hdiag, hmemD, fun q hq q' hq' hqq' => ?_⟩
    rw [htyp q (hmemD q hq), htyp q' (hmemD q' hq')]
    exact hc q hq q' hq' hqq'

/-- Under (C1), the pairs of a configuration of `C/P` form the same edges as in `C`. -/
theorem edge_of_mem_support (h1 : K.TypesKept) {C D : Conf} {P Q : Sym2 Pos}
    (hP : K.IsPair C P) (hD : D ∈ (K.contract C {P}).support) (hQ : Q ∈ K.pairs D) :
    K.edge D Q = K.edge C Q := by
  have htyp := h1 (K.isMatching_singleton hP) D hD
  have hmem := ((K.mem_pairs).1 hQ).2.1
  simp only [edge]
  exact Sym2.map_congr rfl fun q hq => htyp q (hmem q hq)

/-! ## The operators -/

/-- The operator `D_c`: it sends a configuration `C` to the sum of `c(e) C/P` over the pairs `P` of
`C`, where `e` is the edge of `P`: the paper's `D_m` for `m = c` (Definition 3.7, ALG-015). Its
`D_Φ` is `D_c` for the indicator of a set of edges `Φ` (Definition 5.4(2), ALG-045). -/
noncomputable def weighted (c : Sym2 Ty → k) : (Conf →₀ k) →ₗ[k] (Conf →₀ k) :=
  Finsupp.linearCombination k fun C => ∑ P ∈ K.pairs C, c (K.edge C P) • K.contract C {P}

theorem weighted_single (c : Sym2 Ty → k) (C : Conf) :
    K.weighted c (Finsupp.single C 1) = ∑ P ∈ K.pairs C, c (K.edge C P) • K.contract C {P} := by
  simp [weighted, Finsupp.linearCombination_single]

/-- Two linear maps on formal combinations of configurations agree when they agree on the
configurations. -/
theorem linearMap_ext_single {M : Type*} [AddCommGroup M] [Module k M]
    {φ ψ : (Conf →₀ k) →ₗ[k] M} (h : ∀ C, φ (Finsupp.single C 1) = ψ (Finsupp.single C 1)) :
    φ = ψ :=
  Finsupp.lhom_ext fun C a => by
    rw [← Finsupp.smul_single_one, map_smul, map_smul, h]

theorem weighted_add (c c' : Sym2 Ty → k) :
    K.weighted (c + c') = K.weighted c + K.weighted c' := by
  refine linearMap_ext_single fun C => ?_
  rw [LinearMap.add_apply, weighted_single, weighted_single, weighted_single, ← sum_add_distrib]
  exact sum_congr rfl fun P _ => by rw [Pi.add_apply, add_smul]

theorem weighted_zero : K.weighted (0 : Sym2 Ty → k) = 0 :=
  linearMap_ext_single fun C => by simp [weighted_single]

/-- `D_c` reads `c` only on the edges of pairs. -/
theorem weighted_congr {c c' : Sym2 Ty → k}
    (h : ∀ C, ∀ P ∈ K.pairs C, c (K.edge C P) = c' (K.edge C P)) :
    K.weighted c = K.weighted c' :=
  linearMap_ext_single fun C => by
    rw [weighted_single, weighted_single]
    exact sum_congr rfl fun P hP => by rw [h C P hP]

/-- `D_Φ` for a set `Φ` of edges (Definition 5.4(2), ALG-045). -/
noncomputable def selected (Φ : Set (Sym2 Ty)) : (Conf →₀ k) →ₗ[k] (Conf →₀ k) :=
  K.weighted (Φ.indicator 1)

/-- The contraction operator `D_B` of Definition 3.7 (ALG-015): all pairs on `B`, each once. -/
noncomputable def contraction (B : Set Sym) : (Conf →₀ k) →ₗ[k] (Conf →₀ k) :=
  K.selected {e | K.EdgeOn B e}

/-- The weight of `D^forced_B`: `1` on the forced edges on `B`. -/
noncomputable def forcedWeight (R : Set Ty) (B : Set Sym) : Sym2 Ty → k :=
  {e | ¬ IsFree R e ∧ K.EdgeOn B e}.indicator 1

open Classical in
/-- The weight of `D^free_τ`: `τ_f` on the free edges on `f`. -/
noncomputable def freeWeight (R : Set Ty) (τ : Sym → k) (e : Sym2 Ty) : k :=
  if IsFree R e then (K.edgeSymbol e).elim 0 τ else 0

/-- `D^forced_B`: the forced pairs on `B`, each once (Definition 5.4(2), ALG-045). -/
noncomputable def forced (R : Set Ty) (B : Set Sym) : (Conf →₀ k) →ₗ[k] (Conf →₀ k) :=
  K.weighted (K.forcedWeight R B)

/-- `D^free_τ = ∑_f τ_f D^free_{f}`: each free pair on `f` with the factor `τ_f` (Definition 5.4(2),
ALG-045). On a configuration the sum is finite, since it runs over its pairs. -/
noncomputable def free (R : Set Ty) (τ : Sym → k) : (Conf →₀ k) →ₗ[k] (Conf →₀ k) :=
  K.weighted (K.freeWeight R τ)

theorem freeWeight_add (R : Set Ty) (τ τ' : Sym → k) :
    K.freeWeight R (τ + τ') = K.freeWeight R τ + K.freeWeight R τ' := by
  classical
  ext e
  simp only [freeWeight, Pi.add_apply]
  split_ifs
  · cases K.edgeSymbol e <;> simp
  · simp

theorem freeWeight_zero (R : Set Ty) : K.freeWeight R (0 : Sym → k) = 0 := by
  classical
  ext e
  simp only [freeWeight, Pi.zero_apply]
  split_ifs
  · cases K.edgeSymbol e <;> simp
  · rfl

theorem free_add (R : Set Ty) (τ τ' : Sym → k) :
    K.free R (τ + τ') = K.free R τ + K.free R τ' := by
  rw [free, freeWeight_add, weighted_add, free, free]

theorem free_zero (R : Set Ty) : K.free R (0 : Sym → k) = 0 := by
  rw [free, freeWeight_zero, weighted_zero]

theorem forcedWeight_union (R : Set Ty) {B B' : Set Sym} (h : Disjoint B B') :
    K.forcedWeight R (B ∪ B') = K.forcedWeight R B + K.forcedWeight R B' := by
  classical
  ext e
  simp only [forcedWeight, Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
    EdgeOn, Set.mem_union]
  by_cases hfree : IsFree R e
  · simp [hfree]
  · rcases hsym : K.edgeSymbol e with _ | f
    · simp
    · by_cases hf : f ∈ B
      · have hf' : f ∉ B' := Set.disjoint_left.1 h hf
        simp [hfree, hf, hf']
      · simp [hfree, hf]

theorem forced_union (R : Set Ty) {B B' : Set Sym} (h : Disjoint B B') :
    K.forced R (B ∪ B') = K.forced R B + K.forced R B' := by
  rw [forced, K.forcedWeight_union R h, weighted_add, forced, forced]

/-- `D_B = D^forced_B + D^free_{1_B}` (Definition 5.4(2), ALG-045): a pair on `B` is forced or
free. -/
theorem contraction_eq_forced_add_free (R : Set Ty) (B : Set Sym) :
    K.contraction B = K.forced R B + K.free R (B.indicator 1) := by
  classical
  rw [contraction, selected, forced, free, ← weighted_add]
  congr 1
  ext e
  simp only [forcedWeight, freeWeight, Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq,
    Pi.one_apply, EdgeOn]
  by_cases hfree : IsFree R e
  · simp only [hfree, not_true_eq_false, false_and, ite_false, ite_true, zero_add]
    rcases hsym : K.edgeSymbol e with _ | f
    · simp
    · by_cases hf : f ∈ B <;> simp [hf]
  · simp only [hfree, not_false_eq_true, true_and, ite_false, add_zero]

/-! ## The requirement projection -/

/-- A position of `C` is *required* on `B` relative to the requirement set `R` when its type lies
in `R` and has its symbol in `B` (Definition 3.7, ALG-015; Section 5.1). -/
def Required (R : Set Ty) (B : Set Sym) (C : Conf) (p : Pos) : Prop :=
  K.typ C p ∈ R ∧ K.typ C p ∈ K.typesOn B

/-- `cp_{B,R}` keeps `C` when no position of `C` is required on `B` (Definition 3.7, ALG-015). -/
def Kept (R : Set Ty) (B : Set Sym) (C : Conf) : Prop :=
  ∀ p ∈ K.positions C, ¬ K.Required R B C p

open Classical in
/-- The requirement projection `cp_{B,R}` (Definition 3.7, ALG-015): it keeps the configurations
with no position required on `B` and sends the others to `0`. -/
noncomputable def project (R : Set Ty) (B : Set Sym) : (Conf →₀ k) →ₗ[k] (Conf →₀ k) :=
  Finsupp.linearCombination k fun C => if K.Kept R B C then Finsupp.single C 1 else 0

open Classical in
theorem project_single (R : Set Ty) (B : Set Sym) (C : Conf) :
    K.project R B (Finsupp.single C 1) = if K.Kept R B C then Finsupp.single C 1 else 0 := by
  simp [project, Finsupp.linearCombination_single]

theorem project_single_of_kept {R : Set Ty} {B : Set Sym} {C : Conf} (h : K.Kept R B C) :
    K.project R B (Finsupp.single C 1) = Finsupp.single C 1 := by
  classical
  rw [project_single]
  simp [h]

theorem project_single_of_not_kept {R : Set Ty} {B : Set Sym} {C : Conf} (h : ¬ K.Kept R B C) :
    K.project R B (Finsupp.single C 1) = 0 := by
  classical
  rw [project_single]
  simp [h]

theorem project_eq_self {R : Set Ty} {B : Set Sym} {w : Conf →₀ k}
    (h : ∀ D ∈ w.support, K.Kept R B D) : K.project R B w = w := by
  rw [linearMap_apply_eq_sum]
  conv_rhs => rw [← Finsupp.sum_single w]
  exact Finsupp.sum_congr fun D hD => by
    rw [K.project_single_of_kept (h D hD), Finsupp.smul_single_one]

theorem project_eq_zero {R : Set Ty} {B : Set Sym} {w : Conf →₀ k}
    (h : ∀ D ∈ w.support, ¬ K.Kept R B D) : K.project R B w = 0 := by
  rw [linearMap_apply_eq_sum]
  exact Finset.sum_eq_zero fun D hD => by
    dsimp only
    rw [K.project_single_of_not_kept (h D hD), smul_zero]

theorem typesOn_union (B B' : Set Sym) : K.typesOn (B ∪ B') = K.typesOn B ∪ K.typesOn B' := by
  ext a
  simp only [typesOn, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf | hf, h⟩
    · exact Or.inl ⟨f, hf, h⟩
    · exact Or.inr ⟨f, hf, h⟩
  · rintro (⟨f, hf, h⟩ | ⟨f, hf, h⟩)
    · exact ⟨f, Or.inl hf, h⟩
    · exact ⟨f, Or.inr hf, h⟩

theorem kept_union_iff {R : Set Ty} {B B' : Set Sym} {C : Conf} :
    K.Kept R (B ∪ B') C ↔ K.Kept R B C ∧ K.Kept R B' C := by
  simp only [Kept, Required, typesOn_union, Set.mem_union]
  constructor
  · intro h
    exact ⟨fun p hp ⟨hR, hB⟩ => h p hp ⟨hR, Or.inl hB⟩,
      fun p hp ⟨hR, hB⟩ => h p hp ⟨hR, Or.inr hB⟩⟩
  · rintro ⟨h, h'⟩ p hp ⟨hR, hB | hB⟩
    · exact h p hp ⟨hR, hB⟩
    · exact h' p hp ⟨hR, hB⟩

theorem kept_empty (R : Set Ty) (C : Conf) : K.Kept R ∅ C := by
  rintro p _ ⟨_, f, hf, _⟩
  exact hf

theorem project_mul_project (R : Set Ty) (B B' : Set Sym) :
    K.project R B' * K.project R B = K.project R (B ∪ B') := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp]
  by_cases hB : K.Kept R B C
  · rw [K.project_single_of_kept hB]
    by_cases hB' : K.Kept R B' C
    · rw [K.project_single_of_kept hB', K.project_single_of_kept (K.kept_union_iff.2 ⟨hB, hB'⟩)]
    · rw [K.project_single_of_not_kept hB',
        K.project_single_of_not_kept fun h => hB' (K.kept_union_iff.1 h).2]
  · rw [K.project_single_of_not_kept hB, map_zero,
      K.project_single_of_not_kept fun h => hB (K.kept_union_iff.1 h).1]

theorem project_empty (R : Set Ty) : K.project R (∅ : Set Sym) = 1 :=
  linearMap_ext_single fun C => by rw [K.project_single_of_kept (K.kept_empty R C)]; rfl

/-! ## Local nilpotence -/

theorem card_positions_of_mem_support {C D : Conf} {P : Sym2 Pos} (hP : K.IsPair C P)
    (hD : D ∈ (K.contract C {P}).support) :
    (K.positions D).card + 2 = (K.positions C).card := by
  rw [K.positions_of_mem_support hP hD, card_sdiff_of_subset, Sym2.card_toFinset_of_not_isDiag P hP.1]
  · have : 2 ≤ (K.positions C).card := by
      rw [← Sym2.card_toFinset_of_not_isDiag P hP.1]
      exact card_le_card fun p hp => hP.2.1 p (Sym2.mem_toFinset.1 hp)
    omega
  · exact fun p hp => hP.2.1 p (Sym2.mem_toFinset.1 hp)

theorem weighted_pow_single_eq_zero (c : Sym2 Ty → k) :
    ∀ n (C : Conf), (K.positions C).card < 2 * n → (K.weighted c ^ n) (Finsupp.single C 1) = 0
  | 0, C, h => absurd h (Nat.not_lt_zero _)
  | n + 1, C, h => by
    rw [pow_succ, mul_apply_eq_comp, weighted_single, map_sum]
    refine sum_eq_zero fun P hP => ?_
    rw [map_smul, linearMap_apply_eq_sum]
    have hP' := (K.mem_pairs).1 hP
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun D hD => ?_)
    have hcard := K.card_positions_of_mem_support hP' hD
    dsimp only
    rw [weighted_pow_single_eq_zero c n D (by omega), smul_zero]

/-- Every `D_c` is locally nilpotent: each contraction removes two positions. No axiom is used. -/
theorem locallyNilpotent_weighted (c : Sym2 Ty → k) : LocallyNilpotent (K.weighted c) := by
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
      K.weighted_pow_single_eq_zero c _ C (by omega), smul_zero]

/-! ## Lemma 5.5 -/

/-- The value of `D_c` on a contraction along one pair, under (C1) and (C4): the pairs of `C`
disjoint from `P`, contracted together with `P`. -/
theorem weighted_contract_pair (h1 : K.TypesKept) (h4 : K.Staged) {C : Conf} {P : Sym2 Pos}
    (hP : K.IsPair C P) (c : Sym2 Ty → k) :
    K.weighted c (K.contract C {P}) =
      ∑ Q ∈ K.pairs C, if Disjoint Q.toFinset P.toFinset then
        c (K.edge C Q) • K.contract C ({P} ∪ {Q}) else 0 := by
  rw [linearMap_apply_eq_sum, Finsupp.sum]
  have h : ∀ D ∈ (K.contract C {P}).support,
      (K.contract C {P}) D • K.weighted c (Finsupp.single D 1) =
        ∑ Q ∈ K.pairs C, if Disjoint Q.toFinset P.toFinset then
          c (K.edge C Q) • ((K.contract C {P}) D • K.contract D {Q}) else 0 := by
    intro D hD
    rw [weighted_single, K.pairs_of_mem_support h1 hP hD, sum_filter, smul_sum]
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

/-- `D_c D_{c'}` on a configuration, under (C1) and (C4): the ordered pairs of disjoint pairs. -/
theorem weighted_weighted_single (h1 : K.TypesKept) (h4 : K.Staged) (c c' : Sym2 Ty → k)
    (C : Conf) :
    K.weighted c (K.weighted c' (Finsupp.single C 1)) =
      ∑ P ∈ K.pairs C, ∑ Q ∈ K.pairs C, if Disjoint Q.toFinset P.toFinset then
        c' (K.edge C P) • c (K.edge C Q) • K.contract C ({P} ∪ {Q}) else 0 := by
  rw [weighted_single, map_sum]
  refine sum_congr rfl fun P hP => ?_
  rw [map_smul, K.weighted_contract_pair h1 h4 ((K.mem_pairs).1 hP), smul_sum]
  refine sum_congr rfl fun Q _ => ?_
  split_ifs <;> simp

/-- **Lemma 5.5(1)** (Paper II at main c21fa109, ALG-046): in a linear contraction system that
satisfies (C1) and (C4), `D_c D_{c'} = D_{c'} D_c` for all weights, or marks, `c` and `c'` on the
edges, in particular `D_Φ D_{Φ'} = D_{Φ'} D_Φ` for all sets of edges `Φ` and `Φ'`. -/
theorem weighted_comm (h1 : K.TypesKept) (h4 : K.Staged) (c c' : Sym2 Ty → k) :
    Commute (K.weighted c) (K.weighted c') := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, K.weighted_weighted_single h1 h4,
    K.weighted_weighted_single h1 h4, sum_comm]
  refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
  by_cases hd : Disjoint P.toFinset Q.toFinset
  · have hd' : Disjoint Q.toFinset P.toFinset := hd.symm
    simp only [hd, hd', ↓reduceIte]
    rw [smul_comm, union_comm]
  · have hd' : ¬ Disjoint Q.toFinset P.toFinset := fun h => hd h.symm
    simp only [hd, hd', ↓reduceIte]

/-- Under (C1), a position kept by a contraction along `P` keeps its type, so a requirement of
`C` outside `P` is a requirement of every configuration of `C/P`. -/
theorem not_kept_of_mem_support (h1 : K.TypesKept) {R : Set Ty} {B : Set Sym} {C D : Conf}
    {P : Sym2 Pos} (hP : K.IsPair C P) (hD : D ∈ (K.contract C {P}).support) {p : Pos}
    (hp : p ∈ K.positions C) (hpP : p ∉ P) (hreq : K.Required R B C p) : ¬ K.Kept R B D := by
  have hpD : p ∈ K.positions D := by
    rw [K.positions_of_mem_support hP hD]
    exact mem_sdiff.2 ⟨hp, fun h => hpP (Sym2.mem_toFinset.1 h)⟩
  intro hkept
  apply hkept p hpD
  rw [Required, h1 (K.isMatching_singleton hP) D hD p hpD]
  exact hreq

/-- Under (C1), the configurations of a contraction of a kept configuration are kept. -/
theorem kept_of_mem_support (h1 : K.TypesKept) {R : Set Ty} {B : Set Sym} {C D : Conf}
    {P : Sym2 Pos} (hP : K.IsPair C P) (hD : D ∈ (K.contract C {P}).support)
    (hC : K.Kept R B C) : K.Kept R B D := by
  intro p hpD hreq
  have hpos := K.positions_of_mem_support hP hD
  have hpC : p ∈ K.positions C := (mem_sdiff.1 (hpos ▸ hpD)).1
  apply hC p hpC
  rw [Required, ← h1 (K.isMatching_singleton hP) D hD p hpD]
  exact hreq

/-- **Lemma 5.5(2)** (Paper II at main c21fa109, ALG-046) for `q = R ∩ 𝕋_B`: in a linear
contraction system that satisfies (C1), `cp_{B,R} D_c = D_c cp_{B,R}` if no edge with a nonzero
weight has an end required on `B`, an end in `R` whose symbol lies in `B`. For the indicator of a
set of edges `Φ`, this holds when every edge of `Φ` is free or has its symbol outside `B`. -/
theorem project_weighted_comm (h1 : K.TypesKept) {R : Set Ty} {B : Set Sym} {c : Sym2 Ty → k}
    (hc : ∀ e, c e ≠ 0 → ∀ a ∈ e, a ∈ R → a ∉ K.typesOn B) :
    Commute (K.project R B) (K.weighted c) := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hC : K.Kept R B C
  · rw [K.project_single_of_kept hC, weighted_single, map_sum]
    refine sum_congr rfl fun P hP => ?_
    rw [map_smul, K.project_eq_self fun D hD => K.kept_of_mem_support h1 ((K.mem_pairs).1 hP) hD hC]
  · rw [K.project_single_of_not_kept hC, map_zero, weighted_single, map_sum]
    refine sum_eq_zero fun P hP => ?_
    have hP' := (K.mem_pairs).1 hP
    by_cases hcP : c (K.edge C P) = 0
    · rw [hcP, zero_smul, map_zero]
    · simp only [Kept, not_forall, not_not] at hC
      obtain ⟨p, hp, hreq⟩ := hC
      have hpP : p ∉ P := fun hpP => hc _ hcP (K.typ C p) ((K.edge_mem_iff).2 ⟨p, hpP, rfl⟩)
        hreq.1 hreq.2
      rw [map_smul, K.project_eq_zero fun D hD =>
        K.not_kept_of_mem_support h1 hP' hD hp hpP hreq, smul_zero]

/-! ## The operators of multiplicities -/

/-- A forced edge on `B'` has no end required on `B` when `B` and `B'` are disjoint. -/
theorem forcedWeight_ne_zero {R : Set Ty} {B B' : Set Sym} (h : Disjoint B B') {e : Sym2 Ty}
    (he : K.forcedWeight R B' e ≠ (0 : k)) : ∀ a ∈ e, a ∈ R → a ∉ K.typesOn B := by
  intro a ha _ ⟨g, hg, hga⟩
  have hS : e ∈ {e | ¬ IsFree R e ∧ K.EdgeOn B' e} := by
    by_contra hS
    exact he (Set.indicator_of_notMem hS _)
  obtain ⟨_, f, hf', hfe⟩ := hS
  rw [K.sym_eq_of_edgeSymbol_eq_some hfe ha] at hga
  cases hga
  exact Set.disjoint_left.1 h hg hf'

/-- A free edge has no end in `R`. -/
theorem freeWeight_ne_zero {R : Set Ty} {B : Set Sym} {τ : Sym → k} {e : Sym2 Ty}
    (he : K.freeWeight R τ e ≠ 0) : ∀ a ∈ e, a ∈ R → a ∉ K.typesOn B := by
  classical
  intro a ha haR
  simp only [freeWeight] at he
  split_ifs at he with hf
  · exact absurd haR (hf a ha)
  · exact absurd rfl he

/-- A forced pair on a symbol of `B` has an end required on `B`, so `D^forced_{B'}` vanishes on the
image of `cp_{B,R}` for `B' ⊆ B` (step 1 of Theorem 5.6's proof at main 1bc4e5e9, ALG-047). -/
theorem forced_mul_project {R : Set Ty} {B B' : Set Sym} (h : B' ⊆ B) :
    K.forced R B' * K.project R B = 0 := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp, LinearMap.zero_apply]
  by_cases hC : K.Kept R B C
  · rw [K.project_single_of_kept hC, forced, weighted_single]
    refine sum_eq_zero fun P hP => ?_
    have hP' := (K.mem_pairs).1 hP
    have hS : K.edge C P ∉ {e | ¬ IsFree R e ∧ K.EdgeOn B' e} := by
      rintro ⟨hforced, f, hfB', hfe⟩
      simp only [IsFree, not_forall, not_not] at hforced
      obtain ⟨a, ha, haR⟩ := hforced
      obtain ⟨p, hp, rfl⟩ := (K.edge_mem_iff).1 ha
      exact hC p (hP'.2.1 p hp) ⟨haR, f, h hfB', K.sym_eq_of_edgeSymbol_eq_some hfe ha⟩
    rw [forcedWeight, Set.indicator_of_notMem hS, zero_smul]
  · rw [K.project_single_of_not_kept hC, map_zero]

/-- **The operators of multiplicities** (Paper II at main c21fa109, Definition 5.4, ALG-045) of a
linear contraction system that satisfies (C1) and (C4), for the requirement set `R`, on the formal
combinations of configurations. Lemma 5.5 (ALG-046) gives the commutations. -/
noncomputable def multiplicityOperators (h1 : K.TypesKept) (h4 : K.Staged) (R : Set Ty) :
    MultiplicityOperators k (Conf →₀ k) Sym (Sym → k) where
  forced B := K.forced R B
  free :=
    { toFun := K.free R
      map_zero' := K.free_zero R
      map_add' := K.free_add R }
  project B := K.project R B
  forced_union h := K.forced_union R h
  forced_mul_project h := K.forced_mul_project h
  project_mul_project B B' := K.project_mul_project R B B'
  project_empty := K.project_empty R
  commute_forced _ _ := K.weighted_comm h1 h4 _ _
  commute_forced_free _ _ := K.weighted_comm h1 h4 _ _
  commute_free _ _ := K.weighted_comm h1 h4 _ _
  commute_project_forced h := K.project_weighted_comm h1 fun _ he => K.forcedWeight_ne_zero h he
  commute_project_free _ _ := K.project_weighted_comm h1 fun _ he => K.freeWeight_ne_zero he
  locallyNilpotent B τ := by
    change LocallyNilpotent (K.weighted (K.forcedWeight R B) + K.weighted (K.freeWeight R τ))
    rw [← weighted_add]
    exact K.locallyNilpotent_weighted _

/-- `E_{(τ,B),R} = cp_{B,R} e^{D^forced_B + D^free_τ}` (Definition 5.4(4), ALG-045), on the formal
combinations of configurations. -/
noncomputable def expectation (R : Set Ty) (τ : Sym → k) (B : Set Sym) :
    Module.End k (Conf →₀ k) :=
  K.project R B * locExp (K.forced R B + K.free R τ)

/-- **Theorem 5.7** (Paper II at main c21fa109, ALG-047), *Staging adds multiplicities*, in a linear
contraction system that satisfies (C1) and (C4), on the formal combinations of configurations:
`E_{(τ',B'),R} E_{(τ,B),R} = E_{(τ + τ', B ∪ B'),R}`. No regime is assumed, and neither locality
(C3) nor naturality (C2) is used; (C2) is needed only to pass to the classes of configurations. -/
theorem expectation_mul_expectation [CharZero k] (h1 : K.TypesKept) (h4 : K.Staged)
    (R : Set Ty) (τ τ' : Sym → k) (B B' : Set Sym) :
    K.expectation R τ' B' * K.expectation R τ B = K.expectation R (τ + τ') (B ∪ B') :=
  (K.multiplicityOperators h1 h4 R).expectation_mul_expectation τ τ' B B'

/-- **Theorem 5.7** (Paper II at main c21fa109, ALG-047): `E_{(0,∅),R}` is the identity. -/
theorem expectation_zero_empty (h1 : K.TypesKept) (h4 : K.Staged) (R : Set Ty) :
    K.expectation R 0 ∅ = 1 :=
  (K.multiplicityOperators h1 h4 R).expectation_zero_empty

end LinearContractionSystem

end Contraction
