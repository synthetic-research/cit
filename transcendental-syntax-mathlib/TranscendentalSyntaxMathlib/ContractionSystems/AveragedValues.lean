import Mathlib.Data.List.Permutation
import TranscendentalSyntaxMathlib.ContractionSystems.SelectionLaw

/-!
# Averaged values and the matching identity

Paper II (Algebra) at main 0e8f3800, Section 3.3: the averaged value `val(C, N)` of a matching `N`
of a configuration `C` (the paragraph before Proposition 3.14, ALG-021), and Proposition 3.14,
*Matching identity*, in every linear contraction system (Definition 3.1, ALG-013) that satisfies
(C1).

* `orderings N`: the orderings of a finite set, the lists with each of its elements once; there are
  `|N|!` of them (`card_orderings`), and they begin with each element of `N` followed by an ordering
  of the rest (`sum_orderings`).
* `averagedContraction N`: `(1/k!) ∑_σ C/σ` over the `k!` orderings `σ` of a set of `k` pairs `N`,
  on formal combinations of configurations; `averagedValue C N`, its class in `Λ(𝕂)`: the paper's
  `val(C, N)`. It satisfies the recursion `val(C, N) = (1/|N|) ∑_{P ∈ N} val(C/P, N \ {P})`
  (`averagedContraction_apply`).
* **Proposition 3.14** in `Λ(𝕂)` (`inv_factorial_smul_classWeighted_pow`,
  `locExp_classWeighted_single`): under (C1) and the standing axiom (C2), for marks in the field,
  `(D_m^k / k!) [C] = ∑_{|N| = k} m(N) val(C, N)` and `e^{D_m} [C] = ∑_N m(N) val(C, N)`, over the
  matchings `N` of `C` (`matchings`), with `m(N)` the product of the marks of the pairs of `N`
  (`markProd`). They are the classes of the same identities on formal combinations of
  configurations, which need (C1) alone and have the averaged contraction in place of `val(C, N)`
  (`inv_factorial_smul_weighted_pow`, `locExp_weighted_single`); their proof is the paper's
  induction on `k`, through the recursion, and holds over every field. Under (C4),
  `val(C, N) = [C/N]` (`averagedValue_of_staged`, by Lemma 3.2).
* Under (C1) and (C2), the averaged value does not depend on the positions
  (`averagedValue_smul`). Under (C1), on formal combinations of configurations, `cp_q` keeps the
  averaged contraction of a matching `N` that is complete for `q` and sends it to `0` otherwise
  (`projectTypes_averagedContraction`), so that `E_σ C` is the sum of `m(N)` times the averaged
  contraction of `N` over the matchings complete for the required types
  (`selectionExpectation_single`): the identity for `E_σ [C]` of Proposition 4.2 (ALG-028), with
  the averaged contraction in place of `val(C, N)`.
* Under (C1) and (C3), with infinitely many positions and characteristic `0`, the averaged value of
  a product along the union of matchings of the factors is the product of the averaged values
  (`averagedValue_mul`): the identity `val(Γ) = ∏_j val(Γ_j)` of the proof of Theorem 3.15
  (ALG-022). It is proved by induction through the recursion, without counting shuffles.

The package declarations used are `LinearContractionSystem` with `positions_contract`,
`mul_comm_of_disjoint`, `IsPair`, `IsMatching`, `TypesKept`, `Natural`, `Local`, `Staged`,
`isMatching_singleton`, `IsMatching.subset`, `isMatching_of_mem_support`, `contractLinear`,
`contractLinear_single`, `contractList`, `contractList_cons`, `linearMap_apply_eq_sum`,
`pairSupport`, `mem_pairSupport` and `staged_iff` (`ContractionSystems/ContractionSystem.lean`);
`pairs`, `mem_pairs`, `edge`, `weighted`, `weighted_single`, `pairs_of_mem_support`,
`edge_of_mem_support`, `positions_of_mem_support`, `pairSupport_singleton`,
`weighted_pow_single_eq_zero` and `locallyNilpotent_weighted`
(`ContractionSystems/SelectedContractions.lean`); `classOf`, `ClassAlgebra`, `toClassAlgebra`,
`toClassAlgebra_single` and `toClassAlgebra_single_mul` (`ContractionSystems/ClassAlgebra.lean`);
`classWeighted`, `classWeighted_toClassAlgebra` and `locExp_classWeighted_toClassAlgebra`
(`ContractionSystems/ContractionFlow.lean`);
`toClassAlgebra_mapDomain_smul` (`ContractionSystems/RequiredPositionSeries.lean`); `Selection`
(`Algebra/Selections.lean`); `TypesOutside`, `projectTypes`, `projectTypes_eq_self`,
`projectTypes_eq_zero` and `selectionExpectation` (`ContractionSystems/SelectionLaw.lean`); and
`locExp`, `locExp_apply` and `expSum` (`Algebra/Exponential.lean`). No core declaration is used.
-/

namespace Contraction

open Finset

/-! ## Orderings of a finite set -/

section Orderings

variable {α : Type*} [DecidableEq α]

/-- The orderings of a finite set: the lists with each of its elements once. -/
noncomputable def orderings (N : Finset α) : Finset (List α) := N.toList.permutations.toFinset

theorem mem_orderings {N : Finset α} {l : List α} :
    l ∈ orderings N ↔ l.Nodup ∧ l.toFinset = N := by
  rw [orderings, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 N.nodup_toList, by rw [List.toFinset_eq_of_perm _ _ h, toList_toFinset]⟩
  · rintro ⟨hl, rfl⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hl (Finset.nodup_toList _) (by rw [toList_toFinset])

/-- A set with `k` elements has `k!` orderings. -/
theorem card_orderings (N : Finset α) : (orderings N).card = N.card.factorial := by
  rw [orderings, List.toFinset_card_of_nodup (List.nodup_permutations _ N.nodup_toList),
    List.length_permutations, Finset.length_toList]

theorem orderings_empty : orderings (∅ : Finset α) = {[]} := by
  ext l
  rw [mem_orderings, mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    exact (List.toFinset_eq_empty_iff l).1 h
  · rintro rfl
    exact ⟨List.nodup_nil, rfl⟩

theorem cons_mem_orderings {N : Finset α} {P : α} {l : List α} :
    P :: l ∈ orderings N ↔ P ∈ N ∧ l ∈ orderings (N.erase P) := by
  rw [mem_orderings, mem_orderings, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨hP, hl⟩, h⟩
    rw [← h]
    exact ⟨mem_insert_self _ _, hl, (erase_insert fun h' => hP (List.mem_toFinset.1 h')).symm⟩
  · rintro ⟨hP, hl, h⟩
    refine ⟨⟨fun h' => ?_, hl⟩, by rw [h, insert_erase hP]⟩
    have := List.mem_toFinset.2 h'
    rw [h] at this
    exact notMem_erase P N this

/-- An ordering of a nonempty set begins with one of its elements, followed by an ordering of the
rest. -/
theorem sum_orderings {M : Type*} [AddCommMonoid M] {N : Finset α} (hN : N.Nonempty)
    (f : List α → M) :
    ∑ l ∈ orderings N, f l = ∑ P ∈ N, ∑ l ∈ orderings (N.erase P), f (P :: l) := by
  have : Inhabited α := ⟨hN.choose⟩
  rw [Finset.sum_sigma' N (fun P => orderings (N.erase P))]
  refine (Finset.sum_nbij' (fun x => x.1 :: x.2) (fun l => ⟨l.headI, l.tail⟩) ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨P, l⟩ h
    exact cons_mem_orderings.2 (mem_sigma.1 h)
  · intro l hl
    match l, hl with
    | [], hl =>
      have := (mem_orderings.1 hl).2
      rw [List.toFinset_nil] at this
      exact absurd this.symm hN.ne_empty
    | P :: l, hl => exact mem_sigma.2 (cons_mem_orderings.1 hl)
  · rintro ⟨P, l⟩ _
    rfl
  · intro l hl
    match l, hl with
    | [], hl =>
      have := (mem_orderings.1 hl).2
      rw [List.toFinset_nil] at this
      exact absurd this.symm hN.ne_empty
    | P :: l, _ => rfl
  · intro _ _
    rfl

end Orderings

section Transport

variable {Pos : Type*}

theorem sym2Map_symm_map (π : Equiv.Perm Pos) (P : Sym2 Pos) :
    Sym2.map π.symm (Sym2.map π P) = P := by
  refine Sym2.ind (fun a b => ?_) P
  simp

theorem sym2Map_map_symm (π : Equiv.Perm Pos) (P : Sym2 Pos) :
    Sym2.map π (Sym2.map π.symm P) = P := by
  refine Sym2.ind (fun a b => ?_) P
  simp

end Transport

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## The averaged value -/

/-- The averaged contraction along a set of pairs `N`: `(1/k!) ∑_σ C/σ` over the `k!` orderings `σ`
of the `k` pairs of `N` (the paragraph before Proposition 3.14, ALG-021), on formal combinations of
configurations. -/
noncomputable def averagedContraction (N : Finset (Sym2 Pos)) : Module.End k (Conf →₀ k) :=
  ((N.card.factorial : k)⁻¹) • ∑ l ∈ orderings N, K.contractList l

/-- **The averaged value** `val(C, N) = (1/k!) ∑_σ [C/σ]` of a set of `k` pairs `N` of a
configuration `C`, over the `k!` orderings `σ` of `N` (the paragraph before Proposition 3.14,
ALG-021), in the configuration algebra `Λ(𝕂)`. -/
noncomputable def averagedValue (C : Conf) (N : Finset (Sym2 Pos)) : K.ClassAlgebra :=
  K.toClassAlgebra (K.averagedContraction N (Finsupp.single C 1))

theorem averagedContraction_empty : K.averagedContraction ∅ = 1 := by
  rw [averagedContraction, orderings_empty, sum_singleton, card_empty, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul]
  rfl

theorem averagedValue_empty (C : Conf) :
    K.averagedValue C ∅ = MonoidAlgebra.single (K.classOf C) 1 := by
  rw [averagedValue, averagedContraction_empty, one_apply_eq_self, toClassAlgebra_single]

/-- **The recursion of the averaged value**: an ordering of `N` begins with one of its pairs `P`,
so `val(C, N) = (1/|N|) ∑_{P ∈ N} val(C/P, N \ {P})`, read linearly in `C/P`. -/
theorem averagedContraction_apply {N : Finset (Sym2 Pos)} (hN : N.Nonempty) (w : Conf →₀ k) :
    K.averagedContraction N w =
      ((N.card : k)⁻¹) • ∑ P ∈ N, K.averagedContraction (N.erase P) (K.contractLinear {P} w) := by
  obtain ⟨n, hn⟩ : ∃ n, N.card = n + 1 := ⟨N.card - 1, by have := hN.card_pos; omega⟩
  have hcard : ∀ P ∈ N, (N.erase P).card = n := fun P hP => by
    rw [card_erase_of_mem hP, hn, Nat.add_sub_cancel]
  rw [averagedContraction, LinearMap.smul_apply, LinearMap.sum_apply, sum_orderings hN, hn,
    Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, Finset.smul_sum]
  push_cast
  refine congrArg _ (sum_congr rfl fun P hP => ?_)
  rw [averagedContraction, hcard P hP, LinearMap.smul_apply, LinearMap.sum_apply]
  refine congrArg _ (sum_congr rfl fun l _ => ?_)
  rw [contractList_cons, LinearMap.comp_apply]

/-! ## Matchings and their marks -/

open Classical in
/-- The matchings of a configuration. -/
noncomputable def matchings (C : Conf) : Finset (Finset (Sym2 Pos)) :=
  (K.pairs C).powerset.filter (K.IsMatching C)

theorem isMatching_iff_forall_mem_pairs {C : Conf} {N : Finset (Sym2 Pos)} :
    K.IsMatching C N ↔ (∀ P ∈ N, P ∈ K.pairs C) ∧
      ∀ P ∈ N, ∀ Q ∈ N, P ≠ Q → Disjoint P.toFinset Q.toFinset := by
  simp only [K.mem_pairs]
  exact Iff.rfl

theorem mem_matchings {C : Conf} {N : Finset (Sym2 Pos)} :
    N ∈ K.matchings C ↔ K.IsMatching C N := by
  classical
  rw [matchings, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨fun P hP => (K.mem_pairs).2 (h.1 P hP), h⟩⟩

/-- The product `m(N)` of the marks of the pairs of `N`, each read on its edge. -/
def markProd (m : Sym2 Ty → k) (C : Conf) (N : Finset (Sym2 Pos)) : k :=
  ∏ P ∈ N, m (K.edge C P)

theorem markProd_empty (m : Sym2 Ty → k) (C : Conf) : K.markProd m C ∅ = 1 :=
  prod_empty

/-- A pair is not disjoint from itself. -/
theorem not_disjoint_self_of_isPair {C : Conf} {P : Sym2 Pos} (hP : K.IsPair C P) :
    ¬ Disjoint P.toFinset P.toFinset := by
  rw [disjoint_self_iff_empty]
  intro h
  have := Sym2.card_toFinset_of_not_isDiag P hP.1
  rw [h, card_empty] at this
  exact absurd this (by norm_num)

/-- Under (C1), the matchings of a configuration of `C/P` are the matchings of `C` disjoint from
`P`. -/
theorem isMatching_iff_of_mem_support (h1 : K.TypesKept) {C D : Conf} {P : Sym2 Pos}
    (hP : K.IsPair C P) (hD : D ∈ (K.contract C {P}).support) {N : Finset (Sym2 Pos)} :
    K.IsMatching D N ↔ K.IsMatching C N ∧ ∀ Q ∈ N, Disjoint Q.toFinset P.toFinset := by
  rw [isMatching_iff_forall_mem_pairs, isMatching_iff_forall_mem_pairs,
    K.pairs_of_mem_support h1 hP hD]
  simp only [mem_filter]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨fun Q hQ => (h Q hQ).1, h'⟩, fun Q hQ => (h Q hQ).2⟩
  · rintro ⟨⟨h, h'⟩, h''⟩
    exact ⟨fun Q hQ => ⟨h Q hQ, h'' Q hQ⟩, h'⟩

theorem markProd_of_mem_support (h1 : K.TypesKept) {C D : Conf} {P : Sym2 Pos}
    (hP : K.IsPair C P) (hD : D ∈ (K.contract C {P}).support) (m : Sym2 Ty → k)
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching D N) : K.markProd m D N = K.markProd m C N :=
  prod_congr rfl fun Q hQ => by
    rw [K.edge_of_mem_support h1 hP hD ((K.mem_pairs).2 (hN.1 Q hQ))]

/-- The matchings of `C` with `n + 1` pairs and a chosen pair are the pairs of `C` with a matching
of `n` pairs disjoint from it. -/
theorem sum_matchings_succ {M : Type*} [AddCommMonoid M] (C : Conf) (n : ℕ)
    (g : Sym2 Pos → Finset (Sym2 Pos) → M) :
    ∑ N ∈ K.matchings C with N.card = n + 1, ∑ P ∈ N, g P (N.erase P) =
      ∑ P ∈ K.pairs C, ∑ N ∈ K.matchings C with N.card = n ∧
        ∀ Q ∈ N, Disjoint Q.toFinset P.toFinset, g P N := by
  classical
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2, x.1.erase x.2⟩) (fun x => ⟨insert x.1 x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨N, P⟩ h
    obtain ⟨hN', hP⟩ := mem_sigma.1 h
    obtain ⟨hNm, hcard⟩ := mem_filter.1 hN'
    have hN : K.IsMatching C N := (K.mem_matchings).1 hNm
    refine mem_sigma.2 ⟨(K.mem_pairs).2 (hN.1 P hP),
      mem_filter.2 ⟨(K.mem_matchings).2 (hN.subset (erase_subset _ _)), ?_, fun Q hQ => ?_⟩⟩
    · rw [card_erase_of_mem hP, hcard, Nat.add_sub_cancel]
    · exact hN.2 Q (mem_of_mem_erase hQ) P hP (ne_of_mem_erase hQ)
  · rintro ⟨P, N⟩ h
    obtain ⟨hP, hN'⟩ := mem_sigma.1 h
    obtain ⟨hNm, hcard, hdisj⟩ := mem_filter.1 hN'
    have hN : K.IsMatching C N := (K.mem_matchings).1 hNm
    have hP' := (K.mem_pairs).1 hP
    have hPN : P ∉ N := fun h => K.not_disjoint_self_of_isPair hP' (hdisj P h)
    have hins : K.IsMatching C (insert P N) := by
      refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
      · rcases mem_insert.1 hQ with rfl | hQ
        · exact hP'
        · exact hN.1 Q hQ
      · rcases mem_insert.1 hQ with rfl | hQN <;> rcases mem_insert.1 hQ' with rfl | hQN'
        · exact absurd rfl hne
        · exact (hdisj Q' hQN').symm
        · exact hdisj Q hQN
        · exact hN.2 Q hQN Q' hQN' hne
    refine mem_sigma.2 ⟨mem_filter.2 ⟨(K.mem_matchings).2 hins, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem hPN, hcard]
  · rintro ⟨N, P⟩ h
    obtain ⟨-, hP⟩ := mem_sigma.1 h
    show (⟨insert P (N.erase P), P⟩ : (_ : Finset (Sym2 Pos)) × Sym2 Pos) = ⟨N, P⟩
    rw [insert_erase hP]
  · rintro ⟨P, N⟩ h
    obtain ⟨hP, hN'⟩ := mem_sigma.1 h
    have hPN : P ∉ N := fun h' =>
      K.not_disjoint_self_of_isPair ((K.mem_pairs).1 hP) ((mem_filter.1 hN').2.2 P h')
    show (⟨P, (insert P N).erase P⟩ : (_ : Sym2 Pos) × Finset (Sym2 Pos)) = ⟨P, N⟩
    rw [erase_insert hPN]
  · intro _ _
    rfl

/-! ## The matching identity -/

/-- The identity of Proposition 3.14 (ALG-021) for the `k`-th power on formal combinations of
configurations: under (C1), `(D_m^k / k!) C = ∑_{|N| = k} m(N) (1/k!) ∑_σ C/σ` over the matchings
`N` of `C` with `k` pairs, with the averaged contraction in place of `val(C, N)`. Its class is the
paper's display, `inv_factorial_smul_classWeighted_pow`. -/
theorem inv_factorial_smul_weighted_pow (h1 : K.TypesKept) (m : Sym2 Ty → k) :
    ∀ (n : ℕ) (C : Conf), ((n.factorial : k)⁻¹) • (K.weighted m ^ n) (Finsupp.single C 1) =
      ∑ N ∈ K.matchings C with N.card = n,
        K.markProd m C N • K.averagedContraction N (Finsupp.single C 1)
  | 0, C => by
    classical
    have h : (K.matchings C).filter (fun N => N.card = 0) = {∅} := by
      ext N
      rw [mem_filter, K.mem_matchings, mem_singleton, card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ K.isMatching_empty C, h⟩⟩
    rw [h, sum_singleton, markProd_empty, averagedContraction_empty, one_smul, pow_zero,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  | n + 1, C => by
    classical
    -- for a pair `P`, the identity for `n` at each configuration of `C/P`
    have hstep : ∀ P ∈ K.pairs C, ((n.factorial : k)⁻¹) • (K.weighted m ^ n) (K.contract C {P}) =
        ∑ N ∈ K.matchings C with N.card = n ∧ ∀ Q ∈ N, Disjoint Q.toFinset P.toFinset,
          K.markProd m C N • K.averagedContraction N (K.contract C {P}) := by
      intro P hP
      have hP' := (K.mem_pairs).1 hP
      have hD : ∀ D ∈ (K.contract C {P}).support,
          ((n.factorial : k)⁻¹) • (K.weighted m ^ n) (Finsupp.single D 1) =
            ∑ N ∈ K.matchings C with N.card = n ∧ ∀ Q ∈ N, Disjoint Q.toFinset P.toFinset,
              K.markProd m C N • K.averagedContraction N (Finsupp.single D 1) := fun D hD => by
        have hfilter : (K.matchings D).filter (fun N => N.card = n) = (K.matchings C).filter
            (fun N => N.card = n ∧ ∀ Q ∈ N, Disjoint Q.toFinset P.toFinset) := by
          ext N
          simp only [mem_filter, K.mem_matchings, K.isMatching_iff_of_mem_support h1 hP' hD]
          tauto
        rw [inv_factorial_smul_weighted_pow h1 m n D, hfilter]
        refine sum_congr rfl fun N hN => ?_
        have hNC : K.IsMatching C N := (K.mem_matchings).1 (mem_filter.1 hN).1
        have hND : K.IsMatching D N :=
          (K.isMatching_iff_of_mem_support h1 hP' hD).2 ⟨hNC, (mem_filter.1 hN).2.2⟩
        rw [K.markProd_of_mem_support h1 hP' hD m hND]
      calc ((n.factorial : k)⁻¹) • (K.weighted m ^ n) (K.contract C {P})
          = ∑ D ∈ (K.contract C {P}).support, (K.contract C {P}) D •
              (((n.factorial : k)⁻¹) • (K.weighted m ^ n) (Finsupp.single D 1)) := by
            rw [linearMap_apply_eq_sum (K.weighted m ^ n), Finsupp.smul_sum, Finsupp.sum]
            exact sum_congr rfl fun D _ => smul_comm _ _ _
        _ = ∑ D ∈ (K.contract C {P}).support, (K.contract C {P}) D •
              ∑ N ∈ K.matchings C with N.card = n ∧ ∀ Q ∈ N, Disjoint Q.toFinset P.toFinset,
                K.markProd m C N • K.averagedContraction N (Finsupp.single D 1) :=
            sum_congr rfl fun D hD' => by rw [hD D hD']
        _ = ∑ N ∈ K.matchings C with N.card = n ∧ ∀ Q ∈ N, Disjoint Q.toFinset P.toFinset,
              K.markProd m C N • K.averagedContraction N (K.contract C {P}) := by
            simp only [Finset.smul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun N _ => ?_
            rw [linearMap_apply_eq_sum (K.averagedContraction N) (K.contract C {P}),
              Finsupp.sum, Finset.smul_sum]
            exact sum_congr rfl fun D _ => smul_comm _ _ _
    -- the left side: contract one pair, then apply `hstep`
    have hL : ((n + 1).factorial : k)⁻¹ • (K.weighted m ^ (n + 1)) (Finsupp.single C 1) =
        ((n + 1 : ℕ) : k)⁻¹ • ∑ P ∈ K.pairs C, ∑ N ∈ K.matchings C with N.card = n ∧
          ∀ Q ∈ N, Disjoint Q.toFinset P.toFinset,
            (m (K.edge C P) * K.markProd m C N) •
              K.averagedContraction N (K.contract C {P}) := by
      rw [pow_succ, mul_apply_eq_comp, weighted_single, map_sum, Nat.factorial_succ,
        Nat.cast_mul, mul_inv, mul_smul]
      congr 1
      rw [Finset.smul_sum]
      refine sum_congr rfl fun P hP => ?_
      rw [map_smul, smul_comm, hstep P hP, Finset.smul_sum]
      exact sum_congr rfl fun N _ => by rw [smul_smul]
    -- the right side: the recursion of the averaged value
    have hR : ∑ N ∈ K.matchings C with N.card = n + 1,
        K.markProd m C N • K.averagedContraction N (Finsupp.single C 1) =
        ((n + 1 : ℕ) : k)⁻¹ • ∑ N ∈ K.matchings C with N.card = n + 1, ∑ P ∈ N,
          (m (K.edge C P) * K.markProd m C (N.erase P)) •
            K.averagedContraction (N.erase P) (K.contract C {P}) := by
      rw [Finset.smul_sum]
      refine sum_congr rfl fun N hN => ?_
      have hcard := (mem_filter.1 hN).2
      have hne : N.Nonempty := by
        rw [← card_pos, hcard]
        exact Nat.succ_pos n
      rw [K.averagedContraction_apply hne, hcard, smul_comm]
      congr 1
      rw [Finset.smul_sum]
      refine sum_congr rfl fun P hP => ?_
      rw [contractLinear_single]
      simp only [markProd]
      rw [← mul_prod_erase N (fun P => m (K.edge C P)) hP]
    rw [hL, hR, K.sum_matchings_succ C n
      (fun P N => (m (K.edge C P) * K.markProd m C N) • K.averagedContraction N (K.contract C {P}))]

/-- A matching of `C` has at most as many pairs as `C` has positions. -/
theorem card_le_of_isMatching {C : Conf} {N : Finset (Sym2 Pos)} (hN : K.IsMatching C N) :
    N.card ≤ (K.positions C).card := by
  have hsub : pairSupport N ⊆ K.positions C := fun p hp => by
    obtain ⟨P, hP, hp⟩ := mem_pairSupport.1 hp
    exact (hN.1 P hP).2.1 p hp
  have hcard : (pairSupport N).card = ∑ P ∈ N, P.toFinset.card :=
    card_biUnion fun P hP Q hQ hne => hN.2 P hP Q hQ hne
  have hle : N.card ≤ ∑ P ∈ N, P.toFinset.card := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun P hP => ?_
    rw [Sym2.card_toFinset_of_not_isDiag P (hN.1 P hP).1]
    norm_num
  rw [← hcard] at hle
  exact hle.trans (card_le_card hsub)

/-- The identity of Proposition 3.14 (ALG-021) for the exponential on formal combinations of
configurations: under (C1), `e^{D_m} C = ∑_N m(N) (1/|N|!) ∑_σ C/σ` over the matchings `N` of `C`,
with the averaged contraction in place of `val(C, N)`. Its class is the paper's display,
`locExp_classWeighted_single`. -/
theorem locExp_weighted_single (h1 : K.TypesKept) (m : Sym2 Ty → k) (C : Conf) :
    locExp (K.weighted m) (Finsupp.single C 1) =
      ∑ N ∈ K.matchings C, K.markProd m C N • K.averagedContraction N (Finsupp.single C 1) := by
  rw [locExp_apply (K.locallyNilpotent_weighted m)
    (K.weighted_pow_single_eq_zero m ((K.positions C).card + 1) C (by omega)), expSum]
  simp only [K.inv_factorial_smul_weighted_pow h1 m]
  exact sum_fiberwise_of_maps_to (fun N hN => mem_range.2
    (Nat.lt_succ_of_le (K.card_le_of_isMatching ((K.mem_matchings).1 hN)))) _

/-- Under (C2), the powers of `D_m` on `Λ(𝕂)` are induced by those on formal combinations of
configurations. -/
theorem classWeighted_pow_toClassAlgebra (h2 : K.Natural) (m : Sym2 Ty → k) (n : ℕ)
    (w : Conf →₀ k) :
    (K.classWeighted m ^ n) (K.toClassAlgebra w) = K.toClassAlgebra ((K.weighted m ^ n) w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, K.classWeighted_toClassAlgebra h2, pow_succ',
      mul_apply_eq_comp]

/-- **Proposition 3.14**, *Matching identity* (ALG-021), for the `k`-th power, in `Λ(𝕂)`: under
(C1) and the standing axiom (C2), for marks in the field,
`(D_m^k / k!) [C] = ∑_{|N| = k} m(N) val(C, N)` over the matchings `N` of `C` with `k` pairs. -/
theorem inv_factorial_smul_classWeighted_pow (h1 : K.TypesKept) (h2 : K.Natural)
    (m : Sym2 Ty → k) (n : ℕ) (C : Conf) :
    ((n.factorial : k)⁻¹) • (K.classWeighted m ^ n) (K.toClassAlgebra (Finsupp.single C 1)) =
      ∑ N ∈ K.matchings C with N.card = n, K.markProd m C N • K.averagedValue C N := by
  rw [K.classWeighted_pow_toClassAlgebra h2, ← map_smul,
    K.inv_factorial_smul_weighted_pow h1 m n C, map_sum]
  simp only [map_smul, averagedValue]

/-- **Proposition 3.14**, *Matching identity* (ALG-021), in `Λ(𝕂)`: under (C1) and the standing
axiom (C2), for marks in the field, `e^{D_m} [C] = ∑_N m(N) val(C, N)` over the matchings `N` of
`C`. -/
theorem locExp_classWeighted_single (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → k)
    (C : Conf) :
    locExp (K.classWeighted m) (K.toClassAlgebra (Finsupp.single C 1)) =
      ∑ N ∈ K.matchings C, K.markProd m C N • K.averagedValue C N := by
  rw [K.locExp_classWeighted_toClassAlgebra h2, K.locExp_weighted_single h1 m C, map_sum]
  simp only [map_smul, averagedValue]

/-! ## Staging -/

/-- Under (C1) and (C4), on formal combinations of configurations, the averaged contraction of a
matching `N` of `C` is its global contraction: `(1/|N|!) ∑_σ C/σ = C/N` (Lemma 3.2, ALG-014,
applied to each ordering). -/
theorem averagedContraction_single_of_staged [CharZero k] (h1 : K.TypesKept) (h4 : K.Staged)
    {C : Conf} {N : Finset (Sym2 Pos)} (hN : K.IsMatching C N) :
    K.averagedContraction N (Finsupp.single C 1) = K.contract C N := by
  have hσ := ((K.staged_iff h1).1 h4).2
  rw [averagedContraction, LinearMap.smul_apply, LinearMap.sum_apply,
    sum_congr rfl fun l hl => hσ l hN (mem_orderings.1 hl).1 (mem_orderings.1 hl).2,
    sum_const, card_orderings, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]

/-- Under (C1) and (C4), the averaged value is the class of the global contraction:
`val(C, N) = [C/N]` (Lemma 3.2, ALG-014, applied to each ordering). -/
theorem averagedValue_of_staged [CharZero k] (h1 : K.TypesKept) (h4 : K.Staged) {C : Conf}
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching C N) :
    K.averagedValue C N = K.toClassAlgebra (K.contract C N) := by
  rw [averagedValue, K.averagedContraction_single_of_staged h1 h4 hN]

/-! ## Transport -/

/-- Under (C1), the rest of an ordering of a matching is an ordering of a matching of every
configuration of a contraction along its first pair. -/
theorem isMatching_toFinset_of_mem_support (h1 : K.TypesKept) {C D : Conf} {P : Sym2 Pos}
    {l : List (Sym2 Pos)} (hl : (P :: l).Nodup) (hN : K.IsMatching C (P :: l).toFinset)
    (hD : D ∈ (K.contract C {P}).support) : K.IsMatching D l.toFinset := by
  have hdisj : Disjoint ({P} : Finset (Sym2 Pos)) l.toFinset :=
    disjoint_singleton_left.2 fun h => (List.nodup_cons.1 hl).1 (List.mem_toFinset.1 h)
  have h : ({P} : Finset (Sym2 Pos)) ∪ l.toFinset = (P :: l).toFinset := by
    rw [List.toFinset_cons, insert_eq]
  exact K.isMatching_of_mem_support h1 hdisj (h ▸ hN) hD

/-- Under (C1) and (C2), iterated contraction commutes with transport. -/
theorem contractList_smul (h1 : K.TypesKept) (h2 : K.Natural) (π : Equiv.Perm Pos) :
    ∀ (l : List (Sym2 Pos)) (C : Conf), l.Nodup → K.IsMatching C l.toFinset →
      K.contractList (l.map (Sym2.map π)) (Finsupp.single (π • C) 1) =
        Finsupp.mapDomain (π • ·) (K.contractList l (Finsupp.single C 1))
  | [], C, _, _ => by
    rw [List.map_nil, contractList_nil, LinearMap.id_apply, LinearMap.id_apply,
      Finsupp.mapDomain_single]
  | P :: l, C, hl, hN => by
    have hP : K.IsMatching C {P} :=
      hN.subset (by rw [List.toFinset_cons]; exact singleton_subset_iff.2 (mem_insert_self _ _))
    have hnat := h2 π hP
    rw [image_singleton] at hnat
    have hrest : ∀ D ∈ (K.contract C {P}).support,
        K.contractList (l.map (Sym2.map π)) (Finsupp.single (π • D) 1) =
          Finsupp.mapDomain (π • ·) (K.contractList l (Finsupp.single D 1)) := fun D hD =>
      contractList_smul h1 h2 π l D (List.nodup_cons.1 hl).2
        (K.isMatching_toFinset_of_mem_support h1 hl hN hD)
    rw [List.map_cons, contractList_cons, LinearMap.comp_apply, contractLinear_single, hnat,
      contractList_cons, LinearMap.comp_apply, contractLinear_single,
      linearMap_apply_eq_sum (K.contractList (l.map (Sym2.map π))),
      Finsupp.sum_mapDomain_index
        (h := fun D (a : k) => a • K.contractList (l.map (Sym2.map π)) (Finsupp.single D 1))
        (fun _ => zero_smul k _) (fun _ _ _ => add_smul _ _ _),
      linearMap_apply_eq_sum (K.contractList l), Finsupp.mapDomain_sum]
    refine Finsupp.sum_congr fun D hD => ?_
    simp only [Finsupp.mapDomain_smul, hrest D hD]

/-- Under (C1) and (C2), the averaged contraction commutes with transport. -/
theorem averagedContraction_smul (h1 : K.TypesKept) (h2 : K.Natural) (π : Equiv.Perm Pos)
    {C : Conf} {N : Finset (Sym2 Pos)} (hN : K.IsMatching C N) :
    K.averagedContraction (N.image (Sym2.map π)) (Finsupp.single (π • C) 1) =
      Finsupp.mapDomain (π • ·) (K.averagedContraction N (Finsupp.single C 1)) := by
  have hinj : Function.Injective (Sym2.map π) := Sym2.map.injective π.injective
  have hcard : (N.image (Sym2.map π)).card = N.card := card_image_of_injective _ hinj
  rw [averagedContraction, averagedContraction, hcard, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sum_apply, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
  congr 1
  refine (sum_nbij' (List.map (Sym2.map π)) (List.map (Sym2.map π.symm)) ?_ ?_ ?_ ?_ ?_).symm
  · intro l hl
    obtain ⟨hnd, hl⟩ := mem_orderings.1 hl
    exact mem_orderings.2 ⟨hnd.map hinj, by rw [List.toFinset_map, hl]⟩
  · intro l hl
    obtain ⟨hnd, hl⟩ := mem_orderings.1 hl
    refine mem_orderings.2 ⟨hnd.map (Sym2.map.injective π.symm.injective), ?_⟩
    rw [List.toFinset_map, hl, image_image]
    ext P
    simp [sym2Map_symm_map]
  · intro l _
    simp [Function.comp_def, sym2Map_symm_map]
  · intro l _
    simp [Function.comp_def, sym2Map_map_symm]
  · intro l hl
    obtain ⟨hnd, hl⟩ := mem_orderings.1 hl
    rw [K.contractList_smul h1 h2 π l C hnd (hl ▸ hN)]

/-- Under (C1) and (C2), the averaged value does not depend on the positions:
`val(π C, π N) = val(C, N)`. -/
theorem averagedValue_smul (h1 : K.TypesKept) (h2 : K.Natural) (π : Equiv.Perm Pos) {C : Conf}
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching C N) :
    K.averagedValue (π • C) (N.image (Sym2.map π)) = K.averagedValue C N := by
  rw [averagedValue, averagedValue, K.averagedContraction_smul h1 h2 π hN,
    toClassAlgebra_mapDomain_smul]

/-! ## The requirement projection -/

/-- A set of pairs `N` is *complete* for a set of types `q` in `C` when every position of `C` whose
type lies in `q` is in a pair of `N`. -/
def CompleteFor (q : Set Ty) (C : Conf) (N : Finset (Sym2 Pos)) : Prop :=
  ∀ p ∈ K.positions C, K.typ C p ∈ q → p ∈ pairSupport N

/-- Under (C1), every configuration of `C/σ` for an ordering `σ` of a matching `N` lies on the
positions of `C` outside `⋃N`, with the types of `C`. -/
theorem positions_typ_of_mem_support_contractList (h1 : K.TypesKept) :
    ∀ (l : List (Sym2 Pos)) (C : Conf), l.Nodup → K.IsMatching C l.toFinset →
      ∀ D ∈ (K.contractList l (Finsupp.single C 1)).support,
        K.positions D = K.positions C \ pairSupport l.toFinset ∧
          ∀ p ∈ K.positions D, K.typ D p = K.typ C p
  | [], C, _, _, D, hD => by
    rw [contractList_nil, LinearMap.id_apply, Finsupp.support_single _ one_ne_zero,
      mem_singleton] at hD
    subst hD
    refine ⟨?_, fun _ _ => rfl⟩
    rw [List.toFinset_nil]
    simp [pairSupport]
  | P :: l, C, hl, hN, D, hD => by
    classical
    have hP : K.IsPair C P := hN.1 P (by rw [List.toFinset_cons]; exact mem_insert_self _ _)
    rw [contractList_cons, LinearMap.comp_apply, contractLinear_single,
      linearMap_apply_eq_sum (K.contractList l)] at hD
    obtain ⟨E, hE, hDE⟩ := mem_biUnion.1 (Finsupp.support_sum hD)
    have hDE' : D ∈ (K.contractList l (Finsupp.single E 1)).support :=
      Finsupp.support_smul hDE
    obtain ⟨hpos, htyp⟩ := positions_typ_of_mem_support_contractList h1 l E
      (List.nodup_cons.1 hl).2 (K.isMatching_toFinset_of_mem_support h1 hl hN hE) D hDE'
    have hposE := K.positions_of_mem_support hP hE
    have htypE := h1 (K.isMatching_singleton hP) E hE
    refine ⟨?_, fun p hp => ?_⟩
    · rw [hpos, hposE, List.toFinset_cons]
      ext p
      simp only [mem_sdiff, mem_pairSupport, mem_insert, Sym2.mem_toFinset]
      constructor
      · rintro ⟨⟨hp, hpP⟩, hp'⟩
        refine ⟨hp, ?_⟩
        rintro ⟨Q, hQ | hQ, hpQ⟩
        · exact hpP (hQ ▸ hpQ)
        · exact hp' ⟨Q, hQ, hpQ⟩
      · rintro ⟨hp, hp'⟩
        exact ⟨⟨hp, fun hpP => hp' ⟨P, Or.inl rfl, hpP⟩⟩,
          fun ⟨Q, hQ, hpQ⟩ => hp' ⟨Q, Or.inr hQ, hpQ⟩⟩
    · have hpE : p ∈ K.positions E := by
        rw [hpos] at hp
        exact (mem_sdiff.1 hp).1
      rw [htyp p hp, htypE p hpE]

/-- Under (C1), on formal combinations of configurations, `cp_q` keeps the averaged contraction of
a matching `N` that is complete for `q`, and sends it to `0` otherwise. -/
theorem projectTypes_averagedContraction (h1 : K.TypesKept) (q : Set Ty) {C : Conf}
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching C N) [Decidable (K.CompleteFor q C N)] :
    K.projectTypes q (K.averagedContraction N (Finsupp.single C 1)) =
      if K.CompleteFor q C N then K.averagedContraction N (Finsupp.single C 1) else 0 := by
  rw [averagedContraction, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  split_ifs with hc
  · refine congrArg _ (sum_congr rfl fun l hl => ?_)
    obtain ⟨hnd, hl⟩ := mem_orderings.1 hl
    refine K.projectTypes_eq_self fun D hD p hp hpq => ?_
    obtain ⟨hpos, htyp⟩ :=
      K.positions_typ_of_mem_support_contractList h1 l C hnd (hl ▸ hN) D hD
    rw [hpos, hl] at hp
    rw [htyp p (by rw [hpos, hl]; exact hp)] at hpq
    exact (mem_sdiff.1 hp).2 (hc p (mem_sdiff.1 hp).1 hpq)
  · rw [sum_eq_zero fun l hl => ?_, smul_zero]
    obtain ⟨hnd, hl⟩ := mem_orderings.1 hl
    simp only [CompleteFor, not_forall] at hc
    obtain ⟨p, hp, hpq, hpN⟩ := hc
    refine K.projectTypes_eq_zero fun D hD hout => ?_
    obtain ⟨hpos, htyp⟩ :=
      K.positions_typ_of_mem_support_contractList h1 l C hnd (hl ▸ hN) D hD
    have hpD : p ∈ K.positions D := by
      rw [hpos, hl]
      exact mem_sdiff.2 ⟨hp, hpN⟩
    exact hout p hpD (by rw [htyp p hpD]; exact hpq)

/-- Under (C1), on formal combinations of configurations, `E_σ C` is the sum of `m(N)` times the
averaged contraction of `N` over the matchings `N` of `C` complete for the required types: the
identity for `E_σ [C]` of Proposition 4.2 (ALG-028), with the averaged contraction in place of
`val(C, N)`. -/
theorem selectionExpectation_single (h1 : K.TypesKept) (σ : Selection k Ty) (C : Conf)
    [DecidablePred (K.CompleteFor σ.required C)] :
    K.selectionExpectation σ (Finsupp.single C 1) =
      ∑ N ∈ K.matchings C with K.CompleteFor σ.required C N,
        K.markProd σ.marks C N • K.averagedContraction N (Finsupp.single C 1) := by
  rw [selectionExpectation, mul_apply_eq_comp, K.locExp_weighted_single h1, map_sum,
    sum_filter]
  refine sum_congr rfl fun N hN => ?_
  rw [map_smul, K.projectTypes_averagedContraction h1 _ ((K.mem_matchings).1 hN)]
  split_ifs <;> simp

/-! ## Products -/

/-- The averaged values along `N` of the configurations of a formal combination, summed. -/
theorem toClassAlgebra_averagedContraction (N : Finset (Sym2 Pos)) (w : Conf →₀ k) :
    K.toClassAlgebra (K.averagedContraction N w) = w.sum fun D a => a • K.averagedValue D N := by
  rw [linearMap_apply_eq_sum (K.averagedContraction N), map_finsuppSum]
  exact Finsupp.sum_congr fun D _ => by rw [map_smul, averagedValue]

/-- The recursion of the averaged value, read in `Λ(𝕂)`, for every set of pairs. -/
theorem sum_toClassAlgebra_averagedContraction [CharZero k] (C : Conf)
    (N : Finset (Sym2 Pos)) :
    ∑ P ∈ N, K.toClassAlgebra (K.averagedContraction (N.erase P) (K.contract C {P})) =
      (N.card : k) • K.averagedValue C N := by
  rcases N.eq_empty_or_nonempty with rfl | hN
  · rw [sum_empty, card_empty, Nat.cast_zero, zero_smul]
  · rw [averagedValue, K.averagedContraction_apply hN, map_smul, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (card_pos.2 hN).ne'), one_smul, map_sum]
    exact sum_congr rfl fun P _ => by rw [contractLinear_single]

variable [Infinite Pos]

/-- **The averaged value of a product** (the proof of Theorem 3.15, ALG-022): under (C1) and (C3),
for configurations `C` and `D` with disjoint positions and matchings `N` of `C` and `N'` of `D`,
`val(C D, N ∪ N') = val(C, N) val(D, N')`. A first pair of `N ∪ N'` lies in one factor, and (C3)
contracts that factor alone; the recursion then gives the identity by induction on `|N| + |N'|`,
since `|N|/(|N| + |N'|) + |N'|/(|N| + |N'|) = 1`. -/
theorem averagedValue_mul [CharZero k] (h1 : K.TypesKept) (h3 : K.Local) :
    ∀ (s : ℕ) {C D : Conf} {N N' : Finset (Sym2 Pos)}, N.card + N'.card = s →
      Disjoint (K.positions C) (K.positions D) → K.IsMatching C N → K.IsMatching D N' →
        K.averagedValue (K.mul C D) (N ∪ N') = K.averagedValue C N * K.averagedValue D N' := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro C D N N' hs hCD hN hN'
  rcases (N ∪ N').eq_empty_or_nonempty with he | hne
  · obtain ⟨rfl, rfl⟩ := union_eq_empty.1 he
    rw [union_empty, averagedValue_empty, averagedValue_empty, averagedValue_empty,
      MonoidAlgebra.single_mul_single, K.classOf_mul_classOf hCD, one_mul]
  -- the pairs of `N` and of `N'` are different
  have hdisjN : Disjoint N N' := by
    rw [Finset.disjoint_left]
    intro P hP hP'
    obtain ⟨p, hp⟩ := Sym2.toFinset_nonempty P
    exact Finset.disjoint_left.1 hCD ((hN.1 P hP).2.1 p (Sym2.mem_toFinset.1 hp))
      ((hN'.1 P hP').2.1 p (Sym2.mem_toFinset.1 hp))
  have hcard : (N ∪ N').card = N.card + N'.card := card_union_of_disjoint hdisjN
  have hpos : 0 < N.card + N'.card := by
    rw [← hcard]
    exact card_pos.2 hne
  -- the terms with a first pair in `N`
  have hleft : ∀ P ∈ N, K.toClassAlgebra (K.averagedContraction ((N ∪ N').erase P)
      (K.contract (K.mul C D) {P})) =
      K.toClassAlgebra (K.averagedContraction (N.erase P) (K.contract C {P})) *
        K.averagedValue D N' := fun P hPm => by
    have hP : K.IsPair C P := hN.1 P hPm
    have hPN' : P ∉ N' := disjoint_left.1 hdisjN hPm
    rw [erase_union_distrib, erase_eq_of_notMem hPN', h3 hCD (K.isMatching_singleton hP),
      toClassAlgebra_averagedContraction, toClassAlgebra_averagedContraction,
      Finsupp.sum_mapDomain_index (h := fun E (a : k) => a • K.averagedValue E (N.erase P ∪ N'))
        (fun _ => zero_smul k _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_mul]
    refine Finsupp.sum_congr fun E hE => ?_
    have hposE := K.positions_of_mem_support hP hE
    have hEN : K.IsMatching E (N.erase P) := by
      refine K.isMatching_of_mem_support h1 (disjoint_singleton_left.2 (notMem_erase P N)) ?_ hE
      rwa [← insert_eq, insert_erase hPm]
    have hED : Disjoint (K.positions E) (K.positions D) := by
      rw [hposE]
      exact disjoint_of_subset_left sdiff_subset hCD
    have hlt : (N.erase P).card + N'.card < s := by
      have := card_pos.2 ⟨P, hPm⟩
      rw [card_erase_of_mem hPm]
      omega
    rw [ih _ hlt rfl hED hEN hN', smul_mul_assoc]
  -- the terms with a first pair in `N'`
  have hright : ∀ P ∈ N', K.toClassAlgebra (K.averagedContraction ((N ∪ N').erase P)
      (K.contract (K.mul C D) {P})) =
      K.averagedValue C N *
        K.toClassAlgebra (K.averagedContraction (N'.erase P) (K.contract D {P})) :=
      fun P hPm => by
    have hP : K.IsPair D P := hN'.1 P hPm
    have hPN : P ∉ N := disjoint_right.1 hdisjN hPm
    rw [erase_union_distrib, erase_eq_of_notMem hPN, K.mul_comm_of_disjoint hCD,
      h3 hCD.symm (K.isMatching_singleton hP), toClassAlgebra_averagedContraction,
      toClassAlgebra_averagedContraction,
      Finsupp.sum_mapDomain_index (h := fun E (a : k) => a • K.averagedValue E (N ∪ N'.erase P))
        (fun _ => zero_smul k _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.mul_sum]
    refine Finsupp.sum_congr fun E hE => ?_
    have hposE := K.positions_of_mem_support hP hE
    have hEN : K.IsMatching E (N'.erase P) := by
      refine K.isMatching_of_mem_support h1 (disjoint_singleton_left.2 (notMem_erase P N')) ?_ hE
      rwa [← insert_eq, insert_erase hPm]
    have hCE : Disjoint (K.positions C) (K.positions E) := by
      rw [hposE]
      exact disjoint_of_subset_right sdiff_subset hCD
    have hlt : N.card + (N'.erase P).card < s := by
      have := card_pos.2 ⟨P, hPm⟩
      rw [card_erase_of_mem hPm]
      omega
    rw [← K.mul_comm_of_disjoint hCE, ih _ hlt rfl hCE hN hEN, mul_smul_comm]
  -- the recursion for the product
  have hrec := K.sum_toClassAlgebra_averagedContraction (K.mul C D) (N ∪ N')
  rw [sum_union hdisjN, sum_congr rfl hleft, sum_congr rfl hright, ← sum_mul, ← mul_sum,
    K.sum_toClassAlgebra_averagedContraction C N, K.sum_toClassAlgebra_averagedContraction D N',
    smul_mul_assoc, mul_smul_comm, ← add_smul, hcard, Nat.cast_add] at hrec
  have hne' : (N.card : k) + (N'.card : k) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.2 hpos.ne'
  have := congrArg (fun x => ((N.card : k) + (N'.card : k))⁻¹ • x) hrec
  simp only [smul_smul, inv_mul_cancel₀ hne', one_smul] at this
  exact this.symm

end LinearContractionSystem

end Contraction
