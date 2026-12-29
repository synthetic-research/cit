import Mathlib.Data.Finset.Sym
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linear contraction systems

Paper II (Algebra) at e8453b24, Section 3.1: Definition 3.1, *Linear contraction systems*
(ALG-013), and Lemma 3.2, *Pair by pair* (ALG-014).

* `LinearContractionSystem`: the data of Definition 3.1. The types carry a symmetric
  complementarity and a partial symbol map, defined and equal on complementary types. Positions
  are taken in one fixed type `Pos`: a configuration has a finite set of positions and a type at
  each, permutations of `Pos` transport configurations, the product is defined on configurations
  with disjoint positions, and contraction along a set of pairs is a finite formal combination of
  configurations (`Conf →₀ k`), on the positions outside the pairs when the set is a matching.
  With the positions in one type, the product is associative, commutative and unital on the nose,
  and a contraction of a contraction needs no transport.
* `IsPair`, `IsMatching`: the pairs and matchings of a configuration (Definition 3.1); transport
  carries the positions, pairs and matchings of a configuration onto those of its transport
  (`mem_positions_smul`, `isPair_smul_map`, `isMatching_smul_iff`).
* `TypesKept`, `Natural`, `Local`, `Staged`: the contraction axioms (C1)–(C4); `Unitary` and
  `Realised`: the optional conditions (U) and (R).
* `contractLinear`, `contractList`: contraction extended linearly, and the iterated contraction
  `C/σ` along an ordering `σ` of pairs.
* `staged_iff` (**Lemma 3.2**): under (C1), (C4) holds exactly when `C/∅ = C` and `C/σ = C/N` for
  every matching `N` of every configuration `C` and every ordering `σ` of `N`.

Paper II states the data with a set `𝕂[S]` of configurations for each finite set `S`, transports
along bijections, and a product into `𝕂[S ⊔ S']` that is associative, commutative and unital up to
the bijections that move the tags. Here `𝕂[S]` is the set of configurations whose positions are
`S`, for `S` a finite subset of `Pos`, and a bijection between finite subsets of `Pos` acts through
any permutation of `Pos` that extends it, which `smul_eq_self` makes independent of the choice.
That contraction lands on the positions outside the matching, part of the typing of contraction in
the paper, is the field `positions_contract`.

No package or core declaration is used.
-/

namespace Contraction

open Finset

/-! ## Pairs and matchings -/

section Pairs

variable {Ty Pos : Type*} [DecidableEq Pos]

/-- The positions `⋃N` of a set of pairs `N`. -/
def pairSupport (N : Finset (Sym2 Pos)) : Finset Pos := N.biUnion Sym2.toFinset

theorem mem_pairSupport {N : Finset (Sym2 Pos)} {p : Pos} :
    p ∈ pairSupport N ↔ ∃ P ∈ N, p ∈ P := by
  simp [pairSupport, Sym2.mem_toFinset]

/-- A *pair* of a configuration on the positions `S` with the types `t` (Paper II, Definition 3.1,
ALG-013): two distinct positions of `S` with complementary types. -/
def IsPairOf (Compl : Ty → Ty → Prop) (S : Finset Pos) (t : Pos → Ty) (P : Sym2 Pos) : Prop :=
  ¬ P.IsDiag ∧ (∀ p ∈ P, p ∈ S) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Compl (t p) (t q)

/-- A *matching* of a configuration on the positions `S` with the types `t` (Paper II,
Definition 3.1, ALG-013): a set of pairwise disjoint pairs. -/
def IsMatchingOf (Compl : Ty → Ty → Prop) (S : Finset Pos) (t : Pos → Ty)
    (N : Finset (Sym2 Pos)) : Prop :=
  (∀ P ∈ N, IsPairOf Compl S t P) ∧ ∀ P ∈ N, ∀ Q ∈ N, P ≠ Q → Disjoint P.toFinset Q.toFinset

end Pairs

/-! ## The data -/

/-- **Linear contraction systems** (Paper II at e8453b24, Definition 3.1, ALG-013), with the
positions taken in the type `Pos`:

* types `Ty` with a symmetric *complementarity* `Compl` and a partial map `sym` to the symbols
  `Sym`, defined at every type complementary to some type and equal on complementary types;
* configurations `Conf`, each with a finite set of `positions` and a type `typ C p` at each
  position `p`; permutations of `Pos` *transport* them, moving their positions and keeping their
  types, and a transport depends only on what the permutation does on the positions;
* a *product* of configurations with disjoint positions, on the union of their positions and with
  the types of the factors, natural, associative, commutative and unital with the unit `one` on no
  position;
* the *contraction* `contract C N`, a finite formal combination of configurations, which lies on
  the positions of `C` outside `⋃N` when `N` is a matching of `C`.

The contraction axioms (C1)–(C4) and the conditions (U) and (R) are the predicates `TypesKept`,
`Natural`, `Local`, `Staged`, `Unitary` and `Realised`, since each statement of the paper names the
axioms it uses. -/
structure LinearContractionSystem (k : Type*) [Field k] (Sym Ty Pos Conf : Type*)
    [DecidableEq Pos] [MulAction (Equiv.Perm Pos) Conf] where
  /-- Complementarity of types. -/
  Compl : Ty → Ty → Prop
  compl_symm {a b : Ty} : Compl a b → Compl b a
  /-- The symbol of a type, where it has one. -/
  sym : Ty → Option Sym
  isSome_sym {a b : Ty} : Compl a b → (sym a).isSome
  sym_eq {a b : Ty} : Compl a b → sym a = sym b
  /-- The positions of a configuration. -/
  positions : Conf → Finset Pos
  /-- The type of a configuration at a position. -/
  typ : Conf → Pos → Ty
  positions_smul (π : Equiv.Perm Pos) (C : Conf) :
    positions (π • C) = (positions C).map π.toEmbedding
  typ_smul (π : Equiv.Perm Pos) (C : Conf) (p : Pos) : typ (π • C) (π p) = typ C p
  smul_eq_self {π : Equiv.Perm Pos} {C : Conf} : (∀ p ∈ positions C, π p = p) → π • C = C
  /-- The product of two configurations, meaningful when their positions are disjoint. -/
  mul : Conf → Conf → Conf
  /-- The unit: the configuration on no position. -/
  one : Conf
  positions_one : positions one = ∅
  positions_mul {C C' : Conf} :
    Disjoint (positions C) (positions C') → positions (mul C C') = positions C ∪ positions C'
  typ_mul_left {C C' : Conf} {p : Pos} :
    Disjoint (positions C) (positions C') → p ∈ positions C → typ (mul C C') p = typ C p
  typ_mul_right {C C' : Conf} {p : Pos} :
    Disjoint (positions C) (positions C') → p ∈ positions C' → typ (mul C C') p = typ C' p
  smul_mul (π : Equiv.Perm Pos) (C C' : Conf) : π • mul C C' = mul (π • C) (π • C')
  mul_comm_of_disjoint {C C' : Conf} :
    Disjoint (positions C) (positions C') → mul C C' = mul C' C
  mul_assoc_of_disjoint {C C' C'' : Conf} : Disjoint (positions C) (positions C') →
    Disjoint (positions C) (positions C'') → Disjoint (positions C') (positions C'') →
    mul (mul C C') C'' = mul C (mul C' C'')
  one_mul_eq (C : Conf) : mul one C = C
  /-- The contraction `C/N` along a set of pairs `N`, a finite formal combination. -/
  contract : Conf → Finset (Sym2 Pos) → (Conf →₀ k)
  positions_contract {C : Conf} {N : Finset (Sym2 Pos)} :
    IsMatchingOf Compl (positions C) (typ C) N →
      ∀ D ∈ (contract C N).support, positions D = positions C \ pairSupport N

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- A *pair* of a configuration (Definition 3.1, ALG-013). -/
def IsPair (C : Conf) (P : Sym2 Pos) : Prop := IsPairOf K.Compl (K.positions C) (K.typ C) P

/-- A *matching* of a configuration (Definition 3.1, ALG-013). -/
def IsMatching (C : Conf) (N : Finset (Sym2 Pos)) : Prop :=
  IsMatchingOf K.Compl (K.positions C) (K.typ C) N

theorem mem_positions_smul {π : Equiv.Perm Pos} {C : Conf} {p : Pos} :
    π p ∈ K.positions (π • C) ↔ p ∈ K.positions C := by
  rw [K.positions_smul, Finset.mem_map_equiv, Equiv.symm_apply_apply]

theorem isPair_smul_map (π : Equiv.Perm Pos) (C : Conf) (P : Sym2 Pos) :
    K.IsPair (π • C) (Sym2.map π P) ↔ K.IsPair C P := by
  simp only [IsPair, IsPairOf, Sym2.isDiag_map π.injective, Sym2.mem_map]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h p hp
      exact K.mem_positions_smul.1 (h (π p) ⟨p, hp, rfl⟩)
    · rintro h _ ⟨p, hp, rfl⟩
      exact K.mem_positions_smul.2 (h p hp)
  · constructor
    · intro h p hp q hq hpq
      have := h (π p) ⟨p, hp, rfl⟩ (π q) ⟨q, hq, rfl⟩ (π.injective.ne hpq)
      rwa [K.typ_smul, K.typ_smul] at this
    · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      rw [K.typ_smul, K.typ_smul]
      exact h p hp q hq fun h' => hpq (h' ▸ rfl)

/-- Transport carries the matchings of a configuration onto those of its transport. -/
theorem isMatching_smul_iff (π : Equiv.Perm Pos) (C : Conf) (N : Finset (Sym2 Pos)) :
    K.IsMatching (π • C) (N.image (Sym2.map π)) ↔ K.IsMatching C N := by
  constructor
  · intro h
    refine ⟨fun P hP => (K.isPair_smul_map π C P).1 (h.1 _ (mem_image_of_mem _ hP)),
      fun P hP Q hQ hPQ => ?_⟩
    have hd := h.2 _ (mem_image_of_mem _ hP) _ (mem_image_of_mem _ hQ)
      (fun h' => hPQ (Sym2.map.injective π.injective h'))
    rw [disjoint_left] at hd ⊢
    intro p hp hq
    exact hd (Sym2.mem_toFinset.2 (Sym2.mem_map.2 ⟨p, Sym2.mem_toFinset.1 hp, rfl⟩))
      (Sym2.mem_toFinset.2 (Sym2.mem_map.2 ⟨p, Sym2.mem_toFinset.1 hq, rfl⟩))
  · intro h
    refine ⟨fun P' hP' => ?_, fun P' hP' Q' hQ' hPQ => ?_⟩
    · obtain ⟨P, hP, rfl⟩ := mem_image.1 hP'
      exact (K.isPair_smul_map π C P).2 (h.1 P hP)
    · obtain ⟨P, hP, rfl⟩ := mem_image.1 hP'
      obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hQ'
      have hd := h.2 P hP Q hQ (fun h' => hPQ (h' ▸ rfl))
      rw [disjoint_left] at hd ⊢
      intro p hp hq
      obtain ⟨p', hp', rfl⟩ := Sym2.mem_map.1 (Sym2.mem_toFinset.1 hp)
      obtain ⟨q', hq', hqp⟩ := Sym2.mem_map.1 (Sym2.mem_toFinset.1 hq)
      rw [π.injective hqp] at hq'
      exact hd (Sym2.mem_toFinset.2 hp') (Sym2.mem_toFinset.2 hq')

/-! ## The axioms -/

/-- **(C1) Types are kept** (Definition 3.1, ALG-013): every configuration of `C/N` has the types of
`C` on its positions. -/
def TypesKept : Prop :=
  ∀ ⦃C : Conf⦄ ⦃N : Finset (Sym2 Pos)⦄, K.IsMatching C N →
    ∀ D ∈ (K.contract C N).support, ∀ p ∈ K.positions D, K.typ D p = K.typ C p

/-- **(C2) Naturality** (Definition 3.1, ALG-013): `(π • C)/(πN) = π • (C/N)`. -/
def Natural : Prop :=
  ∀ (π : Equiv.Perm Pos) ⦃C : Conf⦄ ⦃N : Finset (Sym2 Pos)⦄, K.IsMatching C N →
    K.contract (π • C) (N.image (Sym2.map π)) = Finsupp.mapDomain (π • ·) (K.contract C N)

/-- **(C3) Locality** (Definition 3.1, ALG-013): `(C C')/N = (C/N) C'` for every matching `N` of
`C`. -/
def Local : Prop :=
  ∀ ⦃C C' : Conf⦄ ⦃N : Finset (Sym2 Pos)⦄, Disjoint (K.positions C) (K.positions C') →
    K.IsMatching C N →
      K.contract (K.mul C C') N = Finsupp.mapDomain (fun D => K.mul D C') (K.contract C N)

/-- **(C4) Staging** (Definition 3.1, ALG-013): `C/∅ = C`, and `C/(N ∪ N') = (C/N)/N'` for every
matching `N ∪ N'` of `C` that is the union of disjoint sets of pairs `N` and `N'`. -/
def Staged : Prop :=
  (∀ C : Conf, K.contract C ∅ = Finsupp.single C 1) ∧
    ∀ ⦃C : Conf⦄ ⦃N N' : Finset (Sym2 Pos)⦄, Disjoint N N' → K.IsMatching C (N ∪ N') →
      K.contract C (N ∪ N') = (K.contract C N).sum fun D a => a • K.contract D N'

/-- **(U) Unitarity** (Definition 3.1, ALG-013): every contraction is `0` or one configuration. -/
def Unitary : Prop :=
  ∀ ⦃C : Conf⦄ ⦃N : Finset (Sym2 Pos)⦄, K.IsMatching C N →
    K.contract C N = 0 ∨ ∃ D, K.contract C N = Finsupp.single D 1

/-- **(R) Realisation** (Definition 3.1, ALG-013): every type is the type of a configuration on one
position, and every two complementary types are the types of a configuration on two positions whose
contraction along its pair is not `0`. -/
def Realised : Prop :=
  (∀ a : Ty, ∃ C p, K.positions C = {p} ∧ K.typ C p = a) ∧
    ∀ ⦃a b : Ty⦄, K.Compl a b → ∃ C p q, p ≠ q ∧ K.positions C = {p, q} ∧ K.typ C p = a ∧
      K.typ C q = b ∧ K.contract C {s(p, q)} ≠ 0

/-! ## Pairs and matchings -/

variable {K} in
theorem IsMatching.subset {C : Conf} {N N' : Finset (Sym2 Pos)} (h : K.IsMatching C N)
    (hN : N' ⊆ N) : K.IsMatching C N' :=
  ⟨fun P hP => h.1 P (hN hP), fun P hP Q hQ hPQ => h.2 P (hN hP) Q (hN hQ) hPQ⟩

theorem isMatching_empty (C : Conf) : K.IsMatching C ∅ :=
  ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩

theorem isMatching_singleton {C : Conf} {P : Sym2 Pos} (h : K.IsPair C P) :
    K.IsMatching C {P} :=
  ⟨fun Q hQ => by rwa [mem_singleton.1 hQ], fun Q hQ Q' hQ' hne => by
    rw [mem_singleton.1 hQ, mem_singleton.1 hQ'] at hne
    exact absurd rfl hne⟩

/-- Under (C1), the rest of a matching is a matching of every configuration of a contraction along
its first part. -/
theorem isMatching_of_mem_support (h1 : K.TypesKept) {C D : Conf} {N N' : Finset (Sym2 Pos)}
    (hdisj : Disjoint N N') (h : K.IsMatching C (N ∪ N')) (hD : D ∈ (K.contract C N).support) :
    K.IsMatching D N' := by
  have hN : K.IsMatching C N := h.subset subset_union_left
  have hpos := K.positions_contract hN D hD
  refine ⟨fun P hP => ⟨(h.1 P (mem_union_right _ hP)).1, fun p hp => ?_, fun p hp q hq hpq => ?_⟩,
    fun P hP Q hQ hPQ => h.2 P (mem_union_right _ hP) Q (mem_union_right _ hQ) hPQ⟩
  · rw [hpos, mem_sdiff, mem_pairSupport]
    refine ⟨(h.1 P (mem_union_right _ hP)).2.1 p hp, fun ⟨Q, hQ, hpQ⟩ => ?_⟩
    have hPQ : P ≠ Q := fun hPQ => disjoint_left.1 hdisj hQ (hPQ ▸ hP)
    exact disjoint_left.1 (h.2 P (mem_union_right _ hP) Q (mem_union_left _ hQ) hPQ)
      (Sym2.mem_toFinset.2 hp) (Sym2.mem_toFinset.2 hpQ)
  · have hpD : p ∈ K.positions D := by
      rw [hpos, mem_sdiff, mem_pairSupport]
      refine ⟨(h.1 P (mem_union_right _ hP)).2.1 p hp, fun ⟨Q, hQ, hpQ⟩ => ?_⟩
      have hPQ : P ≠ Q := fun hPQ => disjoint_left.1 hdisj hQ (hPQ ▸ hP)
      exact disjoint_left.1 (h.2 P (mem_union_right _ hP) Q (mem_union_left _ hQ) hPQ)
        (Sym2.mem_toFinset.2 hp) (Sym2.mem_toFinset.2 hpQ)
    have hqD : q ∈ K.positions D := by
      rw [hpos, mem_sdiff, mem_pairSupport]
      refine ⟨(h.1 P (mem_union_right _ hP)).2.1 q hq, fun ⟨Q, hQ, hqQ⟩ => ?_⟩
      have hPQ : P ≠ Q := fun hPQ => disjoint_left.1 hdisj hQ (hPQ ▸ hP)
      exact disjoint_left.1 (h.2 P (mem_union_right _ hP) Q (mem_union_left _ hQ) hPQ)
        (Sym2.mem_toFinset.2 hq) (Sym2.mem_toFinset.2 hqQ)
    rw [h1 hN D hD p hpD, h1 hN D hD q hqD]
    exact (h.1 P (mem_union_right _ hP)).2.2 p hp q hq hpq

/-! ## Contraction extended linearly -/

/-- Contraction along `N`, extended linearly to formal combinations of configurations. -/
noncomputable def contractLinear (N : Finset (Sym2 Pos)) : (Conf →₀ k) →ₗ[k] (Conf →₀ k) :=
  Finsupp.linearCombination k fun C => K.contract C N

theorem contractLinear_single (N : Finset (Sym2 Pos)) (C : Conf) :
    K.contractLinear N (Finsupp.single C 1) = K.contract C N := by
  simp [contractLinear, Finsupp.linearCombination_single]

/-- The *iterated contraction* `C/σ = (⋯((C/P₁)/P₂)⋯)/Pₖ` along a sequence of pairs
`σ = (P₁, …, Pₖ)` (the paragraph before Lemma 3.2, ALG-014), extended linearly. -/
noncomputable def contractList : List (Sym2 Pos) → (Conf →₀ k) →ₗ[k] (Conf →₀ k)
  | [] => LinearMap.id
  | P :: σ => contractList σ ∘ₗ K.contractLinear {P}

theorem contractList_nil : K.contractList [] = LinearMap.id := rfl

theorem contractList_cons (P : Sym2 Pos) (σ : List (Sym2 Pos)) :
    K.contractList (P :: σ) = K.contractList σ ∘ₗ K.contractLinear {P} := rfl

theorem contractList_append (σ σ' : List (Sym2 Pos)) :
    K.contractList (σ ++ σ') = K.contractList σ' ∘ₗ K.contractList σ := by
  induction σ with
  | nil => rfl
  | cons P σ ih => rw [List.cons_append, contractList_cons, ih, contractList_cons,
      LinearMap.comp_assoc]

/-- A linear map on formal combinations of configurations is the sum of its values on the
configurations. -/
theorem linearMap_apply_eq_sum {M : Type*} [AddCommGroup M] [Module k M]
    (T : (Conf →₀ k) →ₗ[k] M) (w : Conf →₀ k) :
    T w = w.sum fun D a => a • T (Finsupp.single D 1) := by
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun D _ => ?_
  rw [← Finsupp.smul_single_one, map_smul]

/-- **Lemma 3.2** (Paper II at e8453b24, ALG-014), *Pair by pair*: in a linear contraction system
that satisfies (C1), axiom (C4) holds exactly when `C/∅ = C` and `C/σ = C/N` for every
configuration `C`, every matching `N` of `C` and every ordering `σ` of `N`. -/
theorem staged_iff (h1 : K.TypesKept) :
    K.Staged ↔ (∀ C : Conf, K.contract C ∅ = Finsupp.single C 1) ∧
      ∀ ⦃C : Conf⦄ ⦃N : Finset (Sym2 Pos)⦄ (σ : List (Sym2 Pos)), K.IsMatching C N →
        σ.Nodup → σ.toFinset = N → K.contractList σ (Finsupp.single C 1) = K.contract C N := by
  constructor
  · rintro ⟨h0, h4⟩
    refine ⟨h0, fun C N σ => ?_⟩
    induction σ generalizing C N with
    | nil =>
      intro _ _ hσ
      rw [← hσ, List.toFinset_nil, h0]
      rfl
    | cons P σ ih =>
      intro hN hnd hσ
      rw [List.nodup_cons] at hnd
      have hN' : N = {P} ∪ σ.toFinset := by
        rw [← hσ, List.toFinset_cons, insert_eq]
      have hdisj : Disjoint ({P} : Finset (Sym2 Pos)) σ.toFinset :=
        disjoint_singleton_left.2 fun h => hnd.1 (List.mem_toFinset.1 h)
      rw [hN'] at hN
      rw [contractList_cons, LinearMap.comp_apply, contractLinear_single,
        linearMap_apply_eq_sum, hN', h4 hdisj hN]
      exact Finsupp.sum_congr fun D hD => by
        rw [ih _ _ (K.isMatching_of_mem_support h1 hdisj hN hD) hnd.2 rfl]
  · rintro ⟨h0, hσ⟩
    refine ⟨h0, fun C N N' hdisj hNN' => ?_⟩
    have hN : K.IsMatching C N := hNN'.subset subset_union_left
    have hnd : (N.toList ++ N'.toList).Nodup := by
      rw [List.nodup_append]
      refine ⟨N.nodup_toList, N'.nodup_toList, fun P hP Q hQ hPQ => ?_⟩
      rw [mem_toList] at hP hQ
      exact disjoint_left.1 hdisj hP (hPQ ▸ hQ)
    rw [← hσ _ hNN' hnd (by rw [List.toFinset_append, toList_toFinset, toList_toFinset]),
      contractList_append, LinearMap.comp_apply, hσ _ hN N.nodup_toList (toList_toFinset N),
      linearMap_apply_eq_sum]
    exact Finsupp.sum_congr fun D hD => by
      rw [hσ _ (K.isMatching_of_mem_support h1 hdisj hNN' hD) N'.nodup_toList
        (toList_toFinset N')]

end LinearContractionSystem

end Contraction
