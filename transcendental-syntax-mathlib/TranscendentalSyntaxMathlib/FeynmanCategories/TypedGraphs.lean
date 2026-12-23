import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Fintype
import TranscendentalSyntaxMathlib.ContractionSystems.TypedSets

/-!
# Flattened typed matchings (a restricted model towards T5)

Paper II (Algebra) at main 1bc4e5e9, Definition 3.1 (ALG-013), and a flattened typed-matching model towards identity theorem T5 in Paper II Section 3. The Feynman categories are those of Kaufmann and Ward (*Feynman categories*,
arXiv:1312.1269), with the relations of their Section 5.1.

A *corolla* (`Corolla`) is a finite set of positions with a type at each. A *typed graph*
`φ : S → T` (`TypedGraph`) is a matching `φ.pairs` of `S`, by complementary types, and a
type-preserving bijection `φ.origin` from the positions of `T` onto the positions of `S` that the
pairs leave. Graphs compose by insertion (`TypedGraph.comp`): the pairs of `ψ` are carried back
along the origins of `φ` and added to the pairs of `φ`. A graph from a family of corollas on
disjoint positions is represented here only by a graph from their union, forgetting vertex incidence.
The *merger* (`merger`) is the identity of the union; no comparison with the full family category is proved. The graphs need not be connected.

* `TypedGraph.id_comp`, `TypedGraph.comp_id`, `TypedGraph.comp_assoc`: the corollas and the typed
  graphs form a category (the instance on `TypedGraphCategory`).
* `TypedGraph.tensor`: the disjoint union of graphs between corollas on disjoint positions, with
  the product laws `tensor_id`, `tensor_comp_tensor`, `tensor_comm`, `tensor_assoc` and
  `id_tensor`, up to `cast` between corollas that agree on their positions.
* `loop` (loop contractions), `transport` (graphs without pairs, along a permutation of the
  positions), `merger` and `transportPart`.
* `loop_comp_transportPart` (**the normal form**): every graph is a transport after a loop
  contraction after a merger; `eq_of_loop_comp_eq`: the normal form is unique.
* The relations: `loop_comp_loop` and `loop_empty` for staging (C4), `transport_comp_loop` for
  naturality (C2), `merger_comp_loop` for locality (C3) as Kaufmann and Ward's relation (5.4), and
  `edgeContraction_eq` for Getzler and Kapranov's composition as their relation (5.5).
* `perm`, `perm_origin`, `transportPart_eq_transport`, `cast_eq_transportAgree_comp`: a chosen
  permutation inverting the origins of a graph, and casts as composites with transports, used for
  the correspondence with linear contraction systems.

What is not formalised: the families of corollas as objects (the free symmetric monoidal
category over this one, and so `G_T` itself), and the equivalence with Kaufmann and Ward's
description of `G_T` by graphs up to isomorphism. The type of a corolla is given at every position
and read only on its positions; `Corolla.Agree` and `TypedGraph.cast` pass between corollas that
differ only elsewhere. The tensor product is defined only for corollas on disjoint positions.

The package declarations used are `pairSupport`, `mem_pairSupport`, `IsPairOf` and
`IsMatchingOf` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`). No core
declaration is used.
-/

namespace Contraction

open Finset

/-! ## The positions of a set of pairs -/

section PairSupport

variable {Pos : Type*} [DecidableEq Pos]

theorem mem_pairSupport_image {f : Pos → Pos} {N : Finset (Sym2 Pos)} {p : Pos} :
    p ∈ pairSupport (N.image (Sym2.map f)) ↔ ∃ q ∈ pairSupport N, f q = p := by
  simp only [mem_pairSupport, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, hp⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hp
    exact ⟨a, ⟨Q, hQ, ha⟩, rfl⟩
  · rintro ⟨a, ⟨Q, hQ, ha⟩, rfl⟩
    exact ⟨_, ⟨Q, hQ, rfl⟩, Sym2.mem_map.2 ⟨a, ha, rfl⟩⟩

theorem IsMatchingOf.mem {Ty : Type*} {Compl : Ty → Ty → Prop} {S : Finset Pos} {t : Pos → Ty}
    {N : Finset (Sym2 Pos)} (h : IsMatchingOf Compl S t N) {P : Sym2 Pos} (hP : P ∈ N) {p : Pos}
    (hp : p ∈ P) : p ∈ S :=
  (h.1 P hP).2.1 p hp

end PairSupport

/-! ## Typed corollas -/

/-- A *typed corolla*: a finite set of positions in `Pos`, with a type at each. Only the types at
the positions matter. -/
structure Corolla (Ty Pos : Type*) where
  /-- The positions (the flags of the corolla). -/
  positions : Finset Pos
  /-- The type at each position. -/
  typ : Pos → Ty

namespace Corolla

variable {Ty Pos : Type*} [DecidableEq Pos]

/-- The corolla left by a set of pairs `N`: the positions outside `⋃N`, with the same types. -/
def rest (S : Corolla Ty Pos) (N : Finset (Sym2 Pos)) : Corolla Ty Pos :=
  ⟨S.positions \ pairSupport N, S.typ⟩

/-- The union of two corollas, the merged corolla of the family `(S, S')`; its types are those of
`S` on the positions of `S`, and those of `S'` elsewhere. -/
def union (S S' : Corolla Ty Pos) : Corolla Ty Pos :=
  ⟨S.positions ∪ S'.positions, fun p => if p ∈ S.positions then S.typ p else S'.typ p⟩

@[simp] theorem rest_positions (S : Corolla Ty Pos) (N : Finset (Sym2 Pos)) :
    (S.rest N).positions = S.positions \ pairSupport N :=
  rfl

@[simp] theorem rest_typ (S : Corolla Ty Pos) (N : Finset (Sym2 Pos)) : (S.rest N).typ = S.typ :=
  rfl

@[simp] theorem union_positions (S S' : Corolla Ty Pos) :
    (S.union S').positions = S.positions ∪ S'.positions :=
  rfl

theorem union_typ (S S' : Corolla Ty Pos) (p : Pos) :
    (S.union S').typ p = if p ∈ S.positions then S.typ p else S'.typ p :=
  rfl

/-- Two corollas *agree* when they have the same positions and the same types at them. -/
def Agree (S S' : Corolla Ty Pos) : Prop :=
  S.positions = S'.positions ∧ ∀ p ∈ S.positions, S.typ p = S'.typ p

omit [DecidableEq Pos] in
theorem Agree.refl (S : Corolla Ty Pos) : S.Agree S := ⟨rfl, fun _ _ => rfl⟩

omit [DecidableEq Pos] in
theorem Agree.symm {S S' : Corolla Ty Pos} (h : S.Agree S') : S'.Agree S :=
  ⟨h.1.symm, fun p hp => (h.2 p (h.1 ▸ hp)).symm⟩

omit [DecidableEq Pos] in
theorem Agree.trans {S S' S'' : Corolla Ty Pos} (h : S.Agree S') (h' : S'.Agree S'') :
    S.Agree S'' :=
  ⟨h.1.trans h'.1, fun p hp => (h.2 p hp).trans (h'.2 p (h.1 ▸ hp))⟩

/-- The unions of two corollas on disjoint positions, in either order, agree. -/
theorem union_agree_union_comm {S S' : Corolla Ty Pos} (h : Disjoint S.positions S'.positions) :
    (S.union S').Agree (S'.union S) := by
  refine ⟨Finset.union_comm _ _, fun p hp => ?_⟩
  simp only [union]
  by_cases hpS : p ∈ S.positions
  · simp [hpS, Finset.disjoint_left.1 h hpS]
  · have hpS' : p ∈ S'.positions := (Finset.mem_union.1 hp).resolve_left hpS
    simp [hpS, hpS']

end Corolla

variable {Ty Pos : Type*} [DecidableEq Pos]

/-- A matching of a corolla is a matching of every corolla that agrees with it. -/
theorem IsMatchingOf.of_agree {Compl : Ty → Ty → Prop} {S S' : Corolla Ty Pos}
    {N : Finset (Sym2 Pos)} (h : IsMatchingOf Compl S.positions S.typ N) (hS : S.Agree S') :
    IsMatchingOf Compl S'.positions S'.typ N := by
  refine ⟨fun P hP => ⟨(h.1 P hP).1, fun p hp => hS.1 ▸ h.mem hP hp, fun p hp q hq hpq => ?_⟩, h.2⟩
  rw [← hS.2 p (h.mem hP hp), ← hS.2 q (h.mem hP hq)]
  exact (h.1 P hP).2.2 p hp q hq hpq

/-- Matchings of two corollas on disjoint positions form a matching of their union. -/
theorem IsMatchingOf.union_corolla {Compl : Ty → Ty → Prop} {S S' : Corolla Ty Pos}
    {N N' : Finset (Sym2 Pos)} (h : IsMatchingOf Compl S.positions S.typ N)
    (h' : IsMatchingOf Compl S'.positions S'.typ N') (hd : Disjoint S.positions S'.positions) :
    IsMatchingOf Compl (S.union S').positions (S.union S').typ (N ∪ N') := by
  have hsub : ∀ {M : Finset (Sym2 Pos)} {R : Corolla Ty Pos},
      IsMatchingOf Compl R.positions R.typ M → ∀ P ∈ M, P.toFinset ⊆ R.positions :=
    fun hM P hP p hp => hM.mem hP (Sym2.mem_toFinset.1 hp)
  refine ⟨fun P hP => ?_, fun P hP Q hQ hPQ => ?_⟩
  · rcases Finset.mem_union.1 hP with hP | hP
    · refine ⟨(h.1 P hP).1, fun p hp => Finset.mem_union_left _ (h.mem hP hp),
        fun p hp q hq hpq => ?_⟩
      simp only [Corolla.union, h.mem hP hp, h.mem hP hq, ite_true]
      exact (h.1 P hP).2.2 p hp q hq hpq
    · refine ⟨(h'.1 P hP).1, fun p hp => Finset.mem_union_right _ (h'.mem hP hp),
        fun p hp q hq hpq => ?_⟩
      simp only [Corolla.union, Finset.disjoint_right.1 hd (h'.mem hP hp),
        Finset.disjoint_right.1 hd (h'.mem hP hq), ite_false]
      exact (h'.1 P hP).2.2 p hp q hq hpq
  · rcases Finset.mem_union.1 hP with hP | hP <;> rcases Finset.mem_union.1 hQ with hQ | hQ
    · exact h.2 P hP Q hQ hPQ
    · exact Finset.disjoint_of_subset_left (hsub h P hP)
        (Finset.disjoint_of_subset_right (hsub h' Q hQ) hd)
    · exact Finset.disjoint_of_subset_left (hsub h' P hP)
        (Finset.disjoint_of_subset_right (hsub h Q hQ) hd.symm)
    · exact h'.2 P hP Q hQ hPQ

/-- The empty set of pairs is a matching. -/
theorem isMatchingOf_empty {Compl : Ty → Ty → Prop} {S : Finset Pos} {t : Pos → Ty} :
    IsMatchingOf Compl S t ∅ :=
  ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩

/-- A matching of a corolla is a matching of its union with a corolla on other positions. -/
theorem IsMatchingOf.union_left {Compl : Ty → Ty → Prop} {S S' : Corolla Ty Pos}
    {N : Finset (Sym2 Pos)} (h : IsMatchingOf Compl S.positions S.typ N)
    (hd : Disjoint S.positions S'.positions) :
    IsMatchingOf Compl (S.union S').positions (S.union S').typ N := by
  simpa using h.union_corolla (isMatchingOf_empty (S := S'.positions) (t := S'.typ)) hd

namespace Corolla

/-- The rest of a union along pairs of its first corolla is the union of the rest. -/
theorem rest_union_agree {S S' T : Corolla Ty Pos} {N : Finset (Sym2 Pos)}
    (hT : (S.rest N).Agree T) (hd : Disjoint S.positions S'.positions)
    (hN : pairSupport N ⊆ S.positions) : ((S.union S').rest N).Agree (T.union S') := by
  have hN' : Disjoint (pairSupport N) S'.positions := Finset.disjoint_of_subset_left hN hd
  refine ⟨?_, fun p hp => ?_⟩
  · rw [rest_positions, union_positions, union_positions, ← hT.1, rest_positions,
      Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hN'.symm]
  · simp only [rest_positions, union_positions, Finset.mem_sdiff, Finset.mem_union] at hp
    simp only [rest_typ, union_typ]
    by_cases hpS : p ∈ S.positions
    · have hpT : p ∈ T.positions := hT.1 ▸ Finset.mem_sdiff.2 ⟨hpS, hp.2⟩
      simp [hpS, hpT, ← hT.2 p (Finset.mem_sdiff.2 ⟨hpS, hp.2⟩)]
    · have hpT : p ∉ T.positions := fun h => hpS (Finset.mem_sdiff.1 (hT.1 ▸ h)).1
      simp [hpS, hpT]

/-- The union of corollas is associative, up to agreement. -/
theorem union_assoc_agree (S S' S'' : Corolla Ty Pos) :
    ((S.union S').union S'').Agree (S.union (S'.union S'')) := by
  refine ⟨Finset.union_assoc _ _ _, fun p _ => ?_⟩
  simp only [union_typ, union_positions, Finset.mem_union]
  by_cases hp : p ∈ S.positions <;> by_cases hp' : p ∈ S'.positions <;> simp [hp, hp']

/-- A corolla on no position is a unit for the union, up to agreement. -/
theorem union_agree_of_positions_eq_empty {E : Corolla Ty Pos} (hE : E.positions = ∅)
    (S : Corolla Ty Pos) : S.Agree (E.union S) :=
  ⟨by simp [hE], fun p _ => by simp [union_typ, hE]⟩

end Corolla

/-! ## Typed graphs into one corolla -/

/-- A *flattened typed matching* from the corolla `S` to the corolla `T`, in normal form: a matching `pairs` of `S` (its ghost edges, each joining two
positions of complementary types) and, for each position `q` of `T`, the position `origin q` of `S`
that it comes from. `origin` is a type-preserving bijection from the positions of `T` onto those of
`S` outside the pairs, and the identity outside `T`. -/
@[ext]
structure TypedGraph (Compl : Ty → Ty → Prop) (S T : Corolla Ty Pos) where
  /-- The ghost edges: a matching of `S`. -/
  pairs : Finset (Sym2 Pos)
  /-- The position of `S` that each position of `T` comes from. -/
  origin : Pos → Pos
  isMatching : IsMatchingOf Compl S.positions S.typ pairs
  origin_mem : ∀ q ∈ T.positions, origin q ∈ S.positions \ pairSupport pairs
  origin_injOn : Set.InjOn origin T.positions
  origin_surj : ∀ p ∈ S.positions \ pairSupport pairs, ∃ q ∈ T.positions, origin q = p
  typ_origin : ∀ q ∈ T.positions, S.typ (origin q) = T.typ q
  origin_of_not_mem : ∀ q ∉ T.positions, origin q = q

namespace TypedGraph

variable {Compl : Ty → Ty → Prop} {S T U V : Corolla Ty Pos}

/-- The identity graph: no pair, each position its own origin. -/
protected def id (S : Corolla Ty Pos) : TypedGraph Compl S S where
  pairs := ∅
  origin := fun q => q
  isMatching := ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩
  origin_mem q hq := by simpa using hq
  origin_injOn _ _ _ _ h := h
  origin_surj p hp := ⟨p, by simpa using hp, rfl⟩
  typ_origin _ _ := rfl
  origin_of_not_mem _ _ := rfl

theorem origin_mem_positions (φ : TypedGraph Compl S T) {q : Pos} (hq : q ∈ T.positions) :
    φ.origin q ∈ S.positions :=
  (Finset.mem_sdiff.1 (φ.origin_mem q hq)).1

theorem origin_not_mem_pairSupport (φ : TypedGraph Compl S T) {q : Pos} (hq : q ∈ T.positions) :
    φ.origin q ∉ pairSupport φ.pairs :=
  (Finset.mem_sdiff.1 (φ.origin_mem q hq)).2

/-- The pairs of `T` carried to `S` by a graph `φ`, together with the pairs of `φ`, form a matching
of `S`. -/
theorem isMatchingOf_union_image (φ : TypedGraph Compl S T) {N : Finset (Sym2 Pos)}
    (hN : IsMatchingOf Compl T.positions T.typ N) :
    IsMatchingOf Compl S.positions S.typ (φ.pairs ∪ N.image (Sym2.map φ.origin)) := by
  have himage : ∀ Q ∈ N, ∀ p ∈ Sym2.map φ.origin Q,
      p ∈ S.positions ∧ p ∉ pairSupport φ.pairs := by
    intro Q hQ p hp
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hp
    exact ⟨φ.origin_mem_positions (hN.mem hQ ha), φ.origin_not_mem_pairSupport (hN.mem hQ ha)⟩
  refine ⟨fun P hP => ?_, fun P hP Q hQ hPQ => ?_⟩
  · rcases Finset.mem_union.1 hP with hP | hP
    · exact φ.isMatching.1 P hP
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hdiag, hmem, hcompl⟩ := hN.1 Q hQ
      refine ⟨fun hd => hdiag ?_, fun p hp => (himage Q hQ p hp).1, fun p hp p' hp' hne => ?_⟩
      · induction Q using Sym2.ind with
        | mk a b =>
          rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
          rw [Sym2.mk_isDiag_iff]
          exact φ.origin_injOn (hmem a (Sym2.mem_mk_left a b)) (hmem b (Sym2.mem_mk_right a b)) hd
      · obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hp
        obtain ⟨a', ha', rfl⟩ := Sym2.mem_map.1 hp'
        rw [φ.typ_origin a (hmem a ha), φ.typ_origin a' (hmem a' ha')]
        exact hcompl a ha a' ha' fun h => hne (h ▸ rfl)
  · have hsub : ∀ R ∈ φ.pairs, ∀ p ∈ R, p ∈ pairSupport φ.pairs := fun R hR p hp =>
      mem_pairSupport.2 ⟨R, hR, hp⟩
    rw [Finset.disjoint_left]
    intro p hpP hpQ
    rw [Sym2.mem_toFinset] at hpP hpQ
    rcases Finset.mem_union.1 hP with hP | hP <;> rcases Finset.mem_union.1 hQ with hQ | hQ
    · exact Finset.disjoint_left.1 (φ.isMatching.2 P hP Q hQ hPQ) (Sym2.mem_toFinset.2 hpP)
        (Sym2.mem_toFinset.2 hpQ)
    · obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 hQ
      exact (himage Q' hQ' p hpQ).2 (hsub P hP p hpP)
    · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hP
      exact (himage P' hP' p hpP).2 (hsub Q hQ p hpQ)
    · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hpP
      obtain ⟨b, hb, hab⟩ := Sym2.mem_map.1 hpQ
      have hab' : b = a := φ.origin_injOn (hN.mem hQ' hb) (hN.mem hP' ha) hab
      subst hab'
      have hne : P' ≠ Q' := fun h => hPQ (h ▸ rfl)
      exact Finset.disjoint_left.1 (hN.2 P' hP' Q' hQ' hne) (Sym2.mem_toFinset.2 ha)
        (Sym2.mem_toFinset.2 hb)

/-- *Insertion*: the composite of `φ : S → T` and `ψ : T → U`. Its pairs are those of `φ` and
those of `ψ` carried to `S`, and the origin of a position of `U` is the origin under `φ` of its
origin under `ψ`. -/
def comp (φ : TypedGraph Compl S T) (ψ : TypedGraph Compl T U) : TypedGraph Compl S U where
  pairs := φ.pairs ∪ ψ.pairs.image (Sym2.map φ.origin)
  origin := fun u => if u ∈ U.positions then φ.origin (ψ.origin u) else u
  isMatching := φ.isMatchingOf_union_image ψ.isMatching
  origin_mem u hu := by
    simp only [hu, ite_true]
    have hT := ψ.origin_mem_positions hu
    refine Finset.mem_sdiff.2 ⟨φ.origin_mem_positions hT, ?_⟩
    rw [pairSupport_union, Finset.mem_union, not_or, mem_pairSupport_image]
    refine ⟨φ.origin_not_mem_pairSupport hT, ?_⟩
    rintro ⟨q, hq, hqe⟩
    have hqT : q ∈ T.positions := ψ.isMatching.pairSupport_subset hq
    exact ψ.origin_not_mem_pairSupport hu (φ.origin_injOn hqT hT hqe ▸ hq)
  origin_injOn u hu u' hu' h := by
    simp only [Finset.mem_coe] at hu hu'
    simp only [hu, hu', ite_true] at h
    exact ψ.origin_injOn hu hu'
      (φ.origin_injOn (ψ.origin_mem_positions hu) (ψ.origin_mem_positions hu') h)
  origin_surj p hp := by
    rw [Finset.mem_sdiff, pairSupport_union, Finset.mem_union, not_or,
      mem_pairSupport_image] at hp
    obtain ⟨hpS, hpN, hpI⟩ := hp
    obtain ⟨q, hq, rfl⟩ := φ.origin_surj p (Finset.mem_sdiff.2 ⟨hpS, hpN⟩)
    have hq' : q ∉ pairSupport ψ.pairs := fun h => hpI ⟨q, h, rfl⟩
    obtain ⟨u, hu, rfl⟩ := ψ.origin_surj q (Finset.mem_sdiff.2 ⟨hq, hq'⟩)
    exact ⟨u, hu, by simp [hu]⟩
  typ_origin u hu := by
    simp only [hu, ite_true]
    rw [φ.typ_origin _ (ψ.origin_mem_positions hu), ψ.typ_origin u hu]
  origin_of_not_mem u hu := by simp [hu]

@[simp] theorem id_pairs (S : Corolla Ty Pos) :
    (TypedGraph.id S : TypedGraph Compl S S).pairs = ∅ :=
  rfl

@[simp] theorem id_origin (S : Corolla Ty Pos) :
    (TypedGraph.id S : TypedGraph Compl S S).origin = fun q => q :=
  rfl

theorem comp_pairs (φ : TypedGraph Compl S T) (ψ : TypedGraph Compl T U) :
    (φ.comp ψ).pairs = φ.pairs ∪ ψ.pairs.image (Sym2.map φ.origin) :=
  rfl

theorem comp_origin (φ : TypedGraph Compl S T) (ψ : TypedGraph Compl T U) :
    (φ.comp ψ).origin = fun u => if u ∈ U.positions then φ.origin (ψ.origin u) else u :=
  rfl

theorem id_comp (φ : TypedGraph Compl S T) : (TypedGraph.id S).comp φ = φ := by
  ext1
  · rw [comp_pairs, id_pairs, Finset.empty_union, id_origin, Sym2.map_id', Finset.image_id]
  · funext u
    rw [comp_origin, id_origin]
    by_cases hu : u ∈ T.positions
    · simp [hu]
    · simp [hu, φ.origin_of_not_mem u hu]

theorem comp_id (φ : TypedGraph Compl S T) : φ.comp (TypedGraph.id T) = φ := by
  ext1
  · rw [comp_pairs, id_pairs, Finset.image_empty, Finset.union_empty]
  · funext u
    rw [comp_origin, id_origin]
    by_cases hu : u ∈ T.positions
    · simp [hu]
    · simp [hu, φ.origin_of_not_mem u hu]

theorem comp_assoc (φ : TypedGraph Compl S T) (ψ : TypedGraph Compl T U)
    (χ : TypedGraph Compl U V) : (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := by
  ext1
  · rw [comp_pairs, comp_pairs, comp_pairs, comp_pairs, Finset.image_union, Finset.image_image,
      Finset.union_assoc]
    congr 2
    refine Finset.image_congr fun Q hQ => ?_
    simp only [Function.comp_apply, Sym2.map_map]
    refine Sym2.map_congr rfl fun x hx => ?_
    simp [comp_origin, χ.isMatching.mem (Finset.mem_coe.1 hQ) hx]
  · funext v
    simp only [comp_origin]
    by_cases hv : v ∈ V.positions
    · simp [hv, χ.origin_mem_positions hv]
    · simp [hv]

/-! ## Corollas that agree -/

/-- A graph between corollas with the same positions and types as `S` and `T`, with the same pairs
and origins. -/
def cast (φ : TypedGraph Compl S T) {S' T' : Corolla Ty Pos} (hS : S.Agree S') (hT : T.Agree T') :
    TypedGraph Compl S' T' where
  pairs := φ.pairs
  origin := φ.origin
  isMatching := φ.isMatching.of_agree hS
  origin_mem q hq := by
    rw [← hS.1]
    exact φ.origin_mem q (hT.1 ▸ hq)
  origin_injOn := hT.1 ▸ φ.origin_injOn
  origin_surj p hp := by
    obtain ⟨q, hq, hqp⟩ := φ.origin_surj p (hS.1 ▸ hp)
    exact ⟨q, hT.1 ▸ hq, hqp⟩
  typ_origin q hq := by
    have hqT : q ∈ T.positions := hT.1 ▸ hq
    rw [← hS.2 _ (φ.origin_mem_positions hqT), φ.typ_origin q hqT, hT.2 q hqT]
  origin_of_not_mem q hq := φ.origin_of_not_mem q (hT.1 ▸ hq)

@[simp] theorem cast_pairs (φ : TypedGraph Compl S T) {S' T' : Corolla Ty Pos} (hS : S.Agree S')
    (hT : T.Agree T') : (φ.cast hS hT).pairs = φ.pairs :=
  rfl

@[simp] theorem cast_origin (φ : TypedGraph Compl S T) {S' T' : Corolla Ty Pos} (hS : S.Agree S')
    (hT : T.Agree T') : (φ.cast hS hT).origin = φ.origin :=
  rfl

end TypedGraph

/-- The objects of the *typed graph category* for the complementarity `Compl`: the typed
corollas. -/
structure TypedGraphCategory (Ty Pos : Type*) (Compl : Ty → Ty → Prop) where
  /-- The corolla. -/
  corolla : Corolla Ty Pos

/-- The typed graph category: the typed corollas and the typed graphs between them, composed by
insertion. -/
instance (Compl : Ty → Ty → Prop) : CategoryTheory.Category (TypedGraphCategory Ty Pos Compl) where
  Hom S T := TypedGraph Compl S.corolla T.corolla
  id S := TypedGraph.id S.corolla
  comp φ ψ := φ.comp ψ
  id_comp := TypedGraph.id_comp
  comp_id := TypedGraph.comp_id
  assoc := TypedGraph.comp_assoc

/-! ## Graphs side by side -/

namespace TypedGraph

variable {Compl : Ty → Ty → Prop} {S S' S'' T T' T'' U U' : Corolla Ty Pos}

/-- The *tensor product* of graphs on disjoint corollas: the two graphs side by side, from the union
of their sources to the union of their targets. -/
def tensor (φ : TypedGraph Compl S T) (φ' : TypedGraph Compl S' T')
    (hS : Disjoint S.positions S'.positions) (hT : Disjoint T.positions T'.positions) :
    TypedGraph Compl (S.union S') (T.union T') where
  pairs := φ.pairs ∪ φ'.pairs
  origin := fun q => if q ∈ T.positions then φ.origin q else φ'.origin q
  isMatching := φ.isMatching.union_corolla φ'.isMatching hS
  origin_mem q hq := by
    rw [Finset.mem_sdiff, pairSupport_union, Finset.mem_union, not_or]
    by_cases hqT : q ∈ T.positions
    · simp only [hqT, ite_true]
      have h1 := φ.origin_mem_positions hqT
      refine ⟨Finset.mem_union_left _ h1, φ.origin_not_mem_pairSupport hqT, fun h => ?_⟩
      exact Finset.disjoint_left.1 hS h1 (φ'.isMatching.pairSupport_subset h)
    · simp only [hqT, ite_false]
      have hqT' : q ∈ T'.positions := (Finset.mem_union.1 hq).resolve_left hqT
      have h1 := φ'.origin_mem_positions hqT'
      refine ⟨Finset.mem_union_right _ h1, fun h => ?_, φ'.origin_not_mem_pairSupport hqT'⟩
      exact Finset.disjoint_left.1 hS (φ.isMatching.pairSupport_subset h) h1
  origin_injOn q hq q' hq' h := by
    simp only [Corolla.union_positions, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hq hq'
    by_cases hqT : q ∈ T.positions <;> by_cases hqT' : q' ∈ T.positions <;>
      simp only [hqT, hqT', ite_true, ite_false] at h
    · exact φ.origin_injOn hqT hqT' h
    · exact absurd h fun h => Finset.disjoint_left.1 hS (φ.origin_mem_positions hqT)
        (h ▸ φ'.origin_mem_positions (hq'.resolve_left hqT'))
    · exact absurd h.symm fun h => Finset.disjoint_left.1 hS (φ.origin_mem_positions hqT')
        (h ▸ φ'.origin_mem_positions (hq.resolve_left hqT))
    · exact φ'.origin_injOn (hq.resolve_left hqT) (hq'.resolve_left hqT') h
  origin_surj p hp := by
    rw [Finset.mem_sdiff, Corolla.union_positions, pairSupport_union, Finset.mem_union,
      Finset.mem_union, not_or] at hp
    obtain ⟨hpS | hpS', hpN, hpN'⟩ := hp
    · obtain ⟨q, hq, rfl⟩ := φ.origin_surj p (Finset.mem_sdiff.2 ⟨hpS, hpN⟩)
      exact ⟨q, Finset.mem_union_left _ hq, by simp [hq]⟩
    · obtain ⟨q, hq, rfl⟩ := φ'.origin_surj p (Finset.mem_sdiff.2 ⟨hpS', hpN'⟩)
      have hqT : q ∉ T.positions := Finset.disjoint_right.1 hT hq
      exact ⟨q, Finset.mem_union_right _ hq, by simp [hqT]⟩
  typ_origin q hq := by
    simp only [Corolla.union]
    by_cases hqT : q ∈ T.positions
    · simp [hqT, φ.origin_mem_positions hqT, φ.typ_origin q hqT]
    · have hqT' : q ∈ T'.positions := (Finset.mem_union.1 hq).resolve_left hqT
      have hS' : φ'.origin q ∉ S.positions :=
        Finset.disjoint_right.1 hS (φ'.origin_mem_positions hqT')
      simp [hqT, hS', φ'.typ_origin q hqT']
  origin_of_not_mem q hq := by
    rw [Corolla.union_positions, Finset.mem_union, not_or] at hq
    simp [hq.1, φ'.origin_of_not_mem q hq.2]

theorem tensor_pairs (φ : TypedGraph Compl S T) (φ' : TypedGraph Compl S' T')
    (hS : Disjoint S.positions S'.positions) (hT : Disjoint T.positions T'.positions) :
    (φ.tensor φ' hS hT).pairs = φ.pairs ∪ φ'.pairs :=
  rfl

theorem tensor_origin (φ : TypedGraph Compl S T) (φ' : TypedGraph Compl S' T')
    (hS : Disjoint S.positions S'.positions) (hT : Disjoint T.positions T'.positions) :
    (φ.tensor φ' hS hT).origin = fun q => if q ∈ T.positions then φ.origin q else φ'.origin q :=
  rfl

/-- The tensor product of identities is the identity. -/
theorem tensor_id (hS : Disjoint S.positions S'.positions) :
    (TypedGraph.id S : TypedGraph Compl S S).tensor (TypedGraph.id S') hS hS =
      TypedGraph.id (S.union S') := by
  ext1
  · simp [tensor_pairs]
  · funext q
    simp [tensor_origin]

/-- **The interchange law**: the tensor product is a functor,
`(φ ⊗ φ') ≫ (ψ ⊗ ψ') = (φ ≫ ψ) ⊗ (φ' ≫ ψ')`. -/
theorem tensor_comp_tensor (φ : TypedGraph Compl S T) (φ' : TypedGraph Compl S' T')
    (ψ : TypedGraph Compl T U) (ψ' : TypedGraph Compl T' U')
    (hS : Disjoint S.positions S'.positions) (hT : Disjoint T.positions T'.positions)
    (hU : Disjoint U.positions U'.positions) :
    (φ.tensor φ' hS hT).comp (ψ.tensor ψ' hT hU) = (φ.comp ψ).tensor (φ'.comp ψ') hS hU := by
  ext1
  · rw [comp_pairs, tensor_pairs, tensor_pairs, tensor_pairs, comp_pairs, comp_pairs,
      Finset.image_union, Finset.union_union_union_comm]
    congr 2
    · refine Finset.image_congr fun Q hQ => Sym2.map_congr rfl fun x hx => ?_
      simp [tensor_origin, ψ.isMatching.mem (Finset.mem_coe.1 hQ) hx]
    · refine Finset.image_congr fun Q hQ => Sym2.map_congr rfl fun x hx => ?_
      have hx' : x ∈ T'.positions := ψ'.isMatching.mem (Finset.mem_coe.1 hQ) hx
      simp [tensor_origin, Finset.disjoint_right.1 hT hx']
  · funext u
    simp only [comp_origin, tensor_origin, Corolla.union_positions, Finset.mem_union]
    by_cases hu : u ∈ U.positions
    · simp [hu, ψ.origin_mem_positions hu]
    · by_cases hu' : u ∈ U'.positions
      · have h1 := ψ'.origin_mem_positions hu'
        simp [hu, hu', Finset.disjoint_right.1 hT h1]
      · simp [hu, hu']

/-- The tensor product is commutative: `φ' ⊗ φ` is `φ ⊗ φ'`, between the unions taken in the other
order. -/
theorem tensor_comm (φ : TypedGraph Compl S T) (φ' : TypedGraph Compl S' T')
    (hS : Disjoint S.positions S'.positions) (hT : Disjoint T.positions T'.positions) :
    φ'.tensor φ hS.symm hT.symm =
      (φ.tensor φ' hS hT).cast (Corolla.union_agree_union_comm hS)
        (Corolla.union_agree_union_comm hT) := by
  ext1
  · simp [tensor_pairs, Finset.union_comm]
  · funext q
    simp only [cast_origin, tensor_origin]
    by_cases hq : q ∈ T.positions
    · simp [hq, Finset.disjoint_left.1 hT hq]
    · by_cases hq' : q ∈ T'.positions
      · simp [hq, hq']
      · simp [hq, hq', φ.origin_of_not_mem q hq, φ'.origin_of_not_mem q hq']

/-- The tensor product is associative: `(φ ⊗ φ') ⊗ φ''` is `φ ⊗ (φ' ⊗ φ'')`, between the unions
bracketed the other way. -/
theorem tensor_assoc (φ : TypedGraph Compl S T) (φ' : TypedGraph Compl S' T')
    (φ'' : TypedGraph Compl S'' T'') (hS₁₂ : Disjoint S.positions S'.positions)
    (hS₁₂₃ : Disjoint (S.union S').positions S''.positions)
    (hS₂₃ : Disjoint S'.positions S''.positions)
    (hS₁₂₃' : Disjoint S.positions (S'.union S'').positions)
    (hT₁₂ : Disjoint T.positions T'.positions)
    (hT₁₂₃ : Disjoint (T.union T').positions T''.positions)
    (hT₂₃ : Disjoint T'.positions T''.positions)
    (hT₁₂₃' : Disjoint T.positions (T'.union T'').positions) :
    (φ.tensor φ' hS₁₂ hT₁₂).tensor φ'' hS₁₂₃ hT₁₂₃ =
      (φ.tensor (φ'.tensor φ'' hS₂₃ hT₂₃) hS₁₂₃' hT₁₂₃').cast
        (Corolla.union_assoc_agree S S' S'').symm (Corolla.union_assoc_agree T T' T'').symm := by
  ext1
  · simp [tensor_pairs, Finset.union_assoc]
  · funext q
    simp only [cast_origin, tensor_origin, Corolla.union_positions, Finset.mem_union]
    by_cases hq : q ∈ T.positions <;> by_cases hq' : q ∈ T'.positions <;> simp [hq, hq']

/-- The identity of a corolla on no position is a unit for the tensor product. -/
theorem id_tensor {E : Corolla Ty Pos} (hE : E.positions = ∅) (φ : TypedGraph Compl S T) :
    (TypedGraph.id E).tensor φ (by simp [hE]) (by simp [hE]) =
      φ.cast (Corolla.union_agree_of_positions_eq_empty hE S)
        (Corolla.union_agree_of_positions_eq_empty hE T) := by
  ext1
  · simp [tensor_pairs]
  · funext q
    simp [tensor_origin, hE]

/-! ## Loop contractions, transports and mergers -/

/-- The *loop contraction* `ξ_N : S → T` along a matching `N` of `S`, onto a corolla `T` that
agrees with the corolla left by `N`: its pairs are `N`, and each position of `T` is its own
origin. -/
def loop (S T : Corolla Ty Pos) (N : Finset (Sym2 Pos))
    (hN : IsMatchingOf Compl S.positions S.typ N) (hT : (S.rest N).Agree T) :
    TypedGraph Compl S T where
  pairs := N
  origin := fun q => q
  isMatching := hN
  origin_mem q hq := by
    rw [← Corolla.rest_positions, hT.1]
    exact hq
  origin_injOn _ _ _ _ h := h
  origin_surj p hp := ⟨p, by rw [← hT.1]; exact hp, rfl⟩
  typ_origin q hq := hT.2 q (by rw [hT.1]; exact hq)
  origin_of_not_mem _ _ := rfl

@[simp] theorem loop_pairs (S T : Corolla Ty Pos) (N : Finset (Sym2 Pos))
    (hN : IsMatchingOf Compl S.positions S.typ N) (hT : (S.rest N).Agree T) :
    (loop S T N hN hT).pairs = N :=
  rfl

@[simp] theorem loop_origin (S T : Corolla Ty Pos) (N : Finset (Sym2 Pos))
    (hN : IsMatchingOf Compl S.positions S.typ N) (hT : (S.rest N).Agree T) :
    (loop S T N hN hT).origin = fun q => q :=
  rfl

/-- The *transport* along a permutation `π` of the positions, from `S` to a corolla `T` on the
image of the positions of `S`, with the types carried along: no pair, and the origin of a position
`q` of `T` is `π⁻¹ q`. -/
def transport (π : Equiv.Perm Pos) (S T : Corolla Ty Pos)
    (hT : T.positions = S.positions.map π.toEmbedding)
    (htyp : ∀ p ∈ S.positions, T.typ (π p) = S.typ p) : TypedGraph Compl S T where
  pairs := ∅
  origin := fun q => if q ∈ T.positions then π.symm q else q
  isMatching := isMatchingOf_empty
  origin_mem q hq := by
    have hq' := hq
    rw [hT, Finset.mem_map_equiv] at hq'
    simpa [hq] using hq'
  origin_injOn q hq q' hq' h := by
    simp only [Finset.mem_coe] at hq hq'
    simpa [hq, hq'] using h
  origin_surj p hp := by
    have hpT : π p ∈ T.positions := by
      rw [hT, Finset.mem_map_equiv, Equiv.symm_apply_apply]
      simpa using hp
    exact ⟨π p, hpT, by simp [hpT]⟩
  typ_origin q hq := by
    have hq' : π.symm q ∈ S.positions := by rwa [hT, Finset.mem_map_equiv] at hq
    simp only [hq, ite_true]
    rw [← htyp _ hq', Equiv.apply_symm_apply]
  origin_of_not_mem q hq := by simp [hq]

@[simp] theorem transport_pairs (π : Equiv.Perm Pos) (S T : Corolla Ty Pos)
    (hT : T.positions = S.positions.map π.toEmbedding)
    (htyp : ∀ p ∈ S.positions, T.typ (π p) = S.typ p) :
    (transport π S T hT htyp : TypedGraph Compl S T).pairs = ∅ :=
  rfl

theorem transport_origin (π : Equiv.Perm Pos) (S T : Corolla Ty Pos)
    (hT : T.positions = S.positions.map π.toEmbedding)
    (htyp : ∀ p ∈ S.positions, T.typ (π p) = S.typ p) :
    (transport π S T hT htyp : TypedGraph Compl S T).origin =
      fun q => if q ∈ T.positions then π.symm q else q :=
  rfl

/-- The *merger* of the family `(S, S')`: the graph with no pair from the family to the union of
its corollas. A graph from the family `(S, S')` to a corolla is a graph from `S.union S'`. -/
abbrev merger (S S' : Corolla Ty Pos) : TypedGraph Compl (S.union S') (S.union S') :=
  TypedGraph.id (S.union S')

/-- The *transport part* of a graph: the graph with no pair from the corolla left by its pairs to
its target, with the same origins. -/
def transportPart (φ : TypedGraph Compl S T) : TypedGraph Compl (S.rest φ.pairs) T where
  pairs := ∅
  origin := φ.origin
  isMatching := isMatchingOf_empty
  origin_mem q hq := by simpa using φ.origin_mem q hq
  origin_injOn := φ.origin_injOn
  origin_surj p hp := φ.origin_surj p (by simpa using hp)
  typ_origin := φ.typ_origin
  origin_of_not_mem := φ.origin_of_not_mem

/-! ## The normal form -/

/-- **The normal form**: every typed graph is a transport after a loop contraction (after the
merger of its source family, which in this model is the identity of the merged corolla). -/
theorem loop_comp_transportPart (φ : TypedGraph Compl S T) :
    (loop S (S.rest φ.pairs) φ.pairs φ.isMatching (Corolla.Agree.refl _)).comp φ.transportPart =
      φ := by
  ext1
  · simp [comp_pairs, transportPart]
  · funext u
    simp only [comp_origin, loop_origin, transportPart]
    by_cases hu : u ∈ T.positions
    · simp [hu]
    · simp [hu, φ.origin_of_not_mem u hu]

/-- **The normal form is unique**: if two transports after loop contractions are equal, the loop
contractions have the same pairs and the transports the same origins. -/
theorem eq_of_loop_comp_eq {R R' : Corolla Ty Pos} {N N' : Finset (Sym2 Pos)}
    {hN : IsMatchingOf Compl S.positions S.typ N} {hR : (S.rest N).Agree R}
    {hN' : IsMatchingOf Compl S.positions S.typ N'} {hR' : (S.rest N').Agree R'}
    {τ : TypedGraph Compl R T} {τ' : TypedGraph Compl R' T} (hτ : τ.pairs = ∅)
    (hτ' : τ'.pairs = ∅) (h : (loop S R N hN hR).comp τ = (loop S R' N' hN' hR').comp τ') :
    N = N' ∧ ∀ q ∈ T.positions, τ.origin q = τ'.origin q := by
  have hp := congrArg TypedGraph.pairs h
  have ho := congrArg TypedGraph.origin h
  simp only [comp_pairs, loop_pairs, hτ, hτ', Finset.image_empty, Finset.union_empty] at hp
  refine ⟨hp, fun q hq => ?_⟩
  have := congrFun ho q
  simpa [comp_origin, hq] using this

/-- The origins of a graph are inverted by a permutation of the positions. -/
theorem exists_perm (φ : TypedGraph Compl S T) :
    ∃ π : Equiv.Perm Pos, ∀ q ∈ T.positions, π (φ.origin q) = q := by
  classical
  let R : Finset Pos := S.positions \ pairSupport φ.pairs
  let f : {q // q ∈ T.positions} → {p // p ∈ R} := fun q => ⟨φ.origin q, φ.origin_mem q q.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun q q' h => Subtype.ext (φ.origin_injOn q.2 q'.2 (congrArg Subtype.val h)),
      fun p => ?_⟩
    obtain ⟨q, hq, hqp⟩ := φ.origin_surj p.1 p.2
    exact ⟨⟨q, hq⟩, Subtype.ext hqp⟩
  have : Finite {x | x ∈ R} := R.finite_toSet.to_subtype
  refine ⟨(Equiv.ofBijective f hf).symm.extendSubtype, fun q hq => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (φ.origin_mem q hq)]
  exact congrArg Subtype.val (Equiv.ofBijective_symm_apply_apply f hf ⟨q, hq⟩)

/-! ## The relations -/

/-- **(C4) in the model**: loop contractions compose by union, `ξ_{N'} ∘ ξ_N = ξ_{N ∪ N'}`. -/
theorem loop_comp_loop {N N' : Finset (Sym2 Pos)} (hN : IsMatchingOf Compl S.positions S.typ N)
    (hT : (S.rest N).Agree T) (hN' : IsMatchingOf Compl T.positions T.typ N')
    (hU : (T.rest N').Agree U) (hNN' : IsMatchingOf Compl S.positions S.typ (N ∪ N'))
    (hU' : (S.rest (N ∪ N')).Agree U) :
    (loop S T N hN hT).comp (loop T U N' hN' hU) = loop S U (N ∪ N') hNN' hU' := by
  ext1
  · simp [comp_pairs]
  · funext u
    simp [comp_origin]

/-- **(C4) in the model, the empty matching**: `ξ_∅` is the identity. -/
theorem loop_empty (hN : IsMatchingOf Compl S.positions S.typ ∅) (hT : (S.rest ∅).Agree S) :
    loop S S ∅ hN hT = TypedGraph.id S := by
  ext1 <;> rfl

/-- **(C2) in the model**: a loop contraction after a transport `τ` is the loop contraction along
the pairs carried back by `τ`, followed by a transport with the same origins. -/
theorem transport_comp_loop {T' S' : Corolla Ty Pos} (τ : TypedGraph Compl S T) (hτ : τ.pairs = ∅)
    {N M : Finset (Sym2 Pos)} (hN : IsMatchingOf Compl T.positions T.typ N)
    (hT' : (T.rest N).Agree T') (hM : M = N.image (Sym2.map τ.origin))
    (hMm : IsMatchingOf Compl S.positions S.typ M) (hS' : (S.rest M).Agree S')
    (τ' : TypedGraph Compl S' T') (hτ' : τ'.pairs = ∅)
    (hτo : ∀ q ∈ T'.positions, τ'.origin q = τ.origin q) :
    τ.comp (loop T T' N hN hT') = (loop S S' M hMm hS').comp τ' := by
  ext1
  · simp [comp_pairs, hτ, hτ', hM]
  · funext u
    simp only [comp_origin, loop_origin]
    by_cases hu : u ∈ T'.positions
    · simp [hu, hτo u hu]
    · simp [hu]

/-- **(C3) as Kaufmann and Ward's relation (5.4)**: a loop contraction on the first corolla of the
family `(S, S')` commutes with its merger, `ξ_N ∘ μ = μ ∘ (ξ_N ⊔ id)`. -/
theorem merger_comp_loop {N : Finset (Sym2 Pos)} (hN : IsMatchingOf Compl S.positions S.typ N)
    (hT : (S.rest N).Agree T) (hS : Disjoint S.positions S'.positions)
    (hTS : Disjoint T.positions S'.positions) :
    (merger S S').comp (loop (S.union S') (T.union S') N (hN.union_left hS)
        (Corolla.rest_union_agree hT hS hN.pairSupport_subset)) =
      ((loop S T N hN hT).tensor (TypedGraph.id S') hS hTS).comp (merger T S') := by
  rw [id_comp, comp_id]
  ext1
  · simp [tensor_pairs]
  · funext q
    simp [tensor_origin]

/-- **Getzler and Kapranov's composition as Kaufmann and Ward's relation (5.5)**: the edge
contraction that joins the position `p` of `S` to the position `q` of `S'` is the loop contraction
of the pair `{p, q}` after the merger of `S` and `S'`. In this model a graph from the family
`(S, S')` is a graph from the merged corolla `S.union S'`, so the relation is the unit law of
insertion. -/
theorem edgeContraction_eq {p q : Pos}
    (h : IsMatchingOf Compl (S.union S').positions (S.union S').typ {s(p, q)})
    (hT : ((S.union S').rest {s(p, q)}).Agree T) :
    loop (S.union S') T {s(p, q)} h hT = (merger S S').comp (loop (S.union S') T {s(p, q)} h hT) :=
  (id_comp _).symm

/-- A permutation of the positions that inverts the origins of a graph. -/
noncomputable def perm (φ : TypedGraph Compl S T) : Equiv.Perm Pos :=
  Classical.choose φ.exists_perm

theorem perm_origin (φ : TypedGraph Compl S T) {q : Pos} (hq : q ∈ T.positions) :
    φ.perm (φ.origin q) = q :=
  Classical.choose_spec φ.exists_perm q hq

/-- A permutation that inverts the origins of a graph carries the positions left by its pairs onto
the positions of its target. -/
theorem map_rest_eq (φ : TypedGraph Compl S T) {π : Equiv.Perm Pos}
    (hπ : ∀ q ∈ T.positions, π (φ.origin q) = q) :
    (S.positions \ pairSupport φ.pairs).map π.toEmbedding = T.positions := by
  ext q
  rw [Finset.mem_map_equiv]
  constructor
  · intro hq
    obtain ⟨q', hq', hq'e⟩ := φ.origin_surj _ hq
    have := hπ q' hq'
    rw [hq'e, Equiv.apply_symm_apply] at this
    exact this ▸ hq'
  · intro hq
    have h := hπ q hq
    rw [← h, Equiv.symm_apply_apply]
    exact φ.origin_mem q hq

/-- Two permutations that invert the origins of a graph agree on the positions left by its
pairs. -/
theorem perm_eq_on_rest (φ : TypedGraph Compl S T) {π π' : Equiv.Perm Pos}
    (hπ : ∀ q ∈ T.positions, π (φ.origin q) = q) (hπ' : ∀ q ∈ T.positions, π' (φ.origin q) = q)
    {p : Pos} (hp : p ∈ S.positions \ pairSupport φ.pairs) : π p = π' p := by
  obtain ⟨q, hq, rfl⟩ := φ.origin_surj p hp
  rw [hπ q hq, hπ' q hq]

/-- The transport part of a graph is the transport along any permutation that inverts its
origins. -/
theorem transportPart_eq_transport (φ : TypedGraph Compl S T) {π : Equiv.Perm Pos}
    (hπ : ∀ q ∈ T.positions, π (φ.origin q) = q) :
    φ.transportPart = transport π (S.rest φ.pairs) T (φ.map_rest_eq hπ).symm
      (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := φ.origin_surj p hp
        rw [hπ q hq, ← φ.typ_origin q hq]
        rfl) := by
  ext1
  · rfl
  · funext q
    show φ.origin q = if q ∈ T.positions then π.symm q else q
    by_cases hq : q ∈ T.positions
    · simp only [hq, ↓reduceIte]
      exact ((Equiv.symm_apply_eq π).2 (hπ q hq).symm).symm
    · simp only [hq, ↓reduceIte]
      exact φ.origin_of_not_mem q hq

/-- The transport along the identity between agreeing corollas. -/
def transportAgree {S S' : Corolla Ty Pos} (h : S.Agree S') : TypedGraph Compl S S' :=
  transport (Equiv.refl Pos) S S' (by simp [h.1]) (fun p hp => (h.2 p hp).symm)

@[simp] theorem transportAgree_pairs {S S' : Corolla Ty Pos} (h : S.Agree S') :
    (transportAgree h : TypedGraph Compl S S').pairs = ∅ :=
  rfl

@[simp] theorem transportAgree_origin {S S' : Corolla Ty Pos} (h : S.Agree S') :
    (transportAgree h : TypedGraph Compl S S').origin = fun q => q := by
  funext q
  show (if q ∈ S'.positions then (Equiv.refl Pos).symm q else q) = q
  split_ifs <;> rfl

/-- A cast is a composite with transports along the identity permutation. -/
theorem cast_eq_transportAgree_comp (φ : TypedGraph Compl S T) {S' T' : Corolla Ty Pos}
    (hS : S.Agree S') (hT : T.Agree T') :
    φ.cast hS hT = (transportAgree hS.symm).comp (φ.comp (transportAgree hT)) := by
  ext1
  · simp [comp_pairs, Sym2.map_id']
  · funext u
    simp only [cast_origin, comp_origin, transportAgree_origin]
    by_cases hu : u ∈ T'.positions
    · simp [hu]
    · have huT : u ∉ T.positions := fun h => hu (hT.1 ▸ h)
      simp [hu, φ.origin_of_not_mem u huT]

/-- The pairs of a matching left after part of it is contracted form a matching of the rest. -/
theorem _root_.Contraction.IsMatchingOf.rest {Compl : Ty → Ty → Prop} {S : Corolla Ty Pos}
    {N N' : Finset (Sym2 Pos)} (h : IsMatchingOf Compl S.positions S.typ (N ∪ N'))
    (hd : Disjoint N N') : IsMatchingOf Compl (S.rest N).positions (S.rest N).typ N' := by
  refine ⟨fun P hP => ⟨(h.1 P (Finset.mem_union_right _ hP)).1, fun p hp => ?_,
    (h.1 P (Finset.mem_union_right _ hP)).2.2⟩,
    fun P hP Q hQ hPQ => h.2 P (Finset.mem_union_right _ hP) Q (Finset.mem_union_right _ hQ) hPQ⟩
  rw [Corolla.rest_positions, Finset.mem_sdiff, mem_pairSupport]
  refine ⟨h.mem (Finset.mem_union_right _ hP) hp, fun ⟨Q, hQ, hpQ⟩ => ?_⟩
  have hPQ : P ≠ Q := fun hPQ => Finset.disjoint_left.1 hd hQ (hPQ ▸ hP)
  exact Finset.disjoint_left.1 (h.2 P (Finset.mem_union_right _ hP) Q (Finset.mem_union_left _ hQ)
    hPQ) (Sym2.mem_toFinset.2 hp) (Sym2.mem_toFinset.2 hpQ)

/-- The rest of a rest is the rest along the union, up to agreement. -/
theorem _root_.Contraction.Corolla.rest_rest_agree (S : Corolla Ty Pos)
    (N N' : Finset (Sym2 Pos)) : ((S.rest N).rest N').Agree (S.rest (N ∪ N')) :=
  ⟨by simp [pairSupport_union, sdiff_sdiff_left], fun _ _ => rfl⟩

/-- A permutation that inverts the origins of a graph carries the types of the positions left by
its pairs to the types of its target. -/
theorem map_rest_typ (φ : TypedGraph Compl S T) {π : Equiv.Perm Pos}
    (hπ : ∀ q ∈ T.positions, π (φ.origin q) = q) :
    ∀ p ∈ (S.rest φ.pairs).positions, T.typ (π p) = (S.rest φ.pairs).typ p := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := φ.origin_surj p hp
  rw [hπ q hq, ← φ.typ_origin q hq]
  rfl

/-- The pairs of a graph are disjoint from pairs of its target carried back along its origins. -/
theorem disjoint_pairs_image (φ : TypedGraph Compl S T) {N : Finset (Sym2 Pos)}
    (hN : ∀ P ∈ N, ∀ x ∈ P, x ∈ T.positions) : Disjoint φ.pairs (N.image (Sym2.map φ.origin)) := by
  rw [Finset.disjoint_left]
  intro P hP hP'
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP'
  have hx := Sym2.out_fst_mem Q
  exact φ.origin_not_mem_pairSupport (hN Q hQ _ hx)
    (mem_pairSupport.2 ⟨_, hP, Sym2.mem_map.2 ⟨_, hx, rfl⟩⟩)

/-- A loop contraction on the first corolla of a union, tensored with an identity, is the loop
contraction on the union. -/
theorem tensor_loop_id {N : Finset (Sym2 Pos)} (hN : IsMatchingOf Compl S.positions S.typ N)
    (hT : (S.rest N).Agree T) (hS : Disjoint S.positions S'.positions)
    (hTS : Disjoint T.positions S'.positions) :
    (loop S T N hN hT).tensor (TypedGraph.id S') hS hTS =
      loop (S.union S') (T.union S') N (hN.union_left hS)
        (Corolla.rest_union_agree hT hS hN.pairSupport_subset) := by
  ext1
  · simp [tensor_pairs]
  · funext q
    simp [tensor_origin]

/-- Loop contractions along the same pairs between agreeing corollas are casts of each other. -/
theorem loop_eq_cast {S' T' : Corolla Ty Pos} {N : Finset (Sym2 Pos)}
    (hN : IsMatchingOf Compl S.positions S.typ N) (hT : (S.rest N).Agree T)
    (hN' : IsMatchingOf Compl S'.positions S'.typ N) (hT' : (S'.rest N).Agree T')
    (hS : S.Agree S') (hTT : T.Agree T') :
    loop S' T' N hN' hT' = (loop S T N hN hT).cast hS hTT := by
  ext1 <;> rfl

/-- A matching restricts to its subsets. -/
theorem _root_.Contraction.IsMatchingOf.subset {Compl : Ty → Ty → Prop} {S : Finset Pos}
    {t : Pos → Ty} {N N' : Finset (Sym2 Pos)} (h : IsMatchingOf Compl S t N) (h' : N' ⊆ N) :
    IsMatchingOf Compl S t N' :=
  ⟨fun P hP => h.1 P (h' hP), fun P hP Q hQ => h.2 P (h' hP) Q (h' hQ)⟩

/-- Agreeing corollas leave agreeing corollas. -/
theorem _root_.Contraction.Corolla.rest_agree_rest {S S' : Corolla Ty Pos} (h : S.Agree S')
    (N : Finset (Sym2 Pos)) : (S.rest N).Agree (S'.rest N) :=
  ⟨by simp [h.1], fun p hp => h.2 p (Finset.mem_sdiff.1 hp).1⟩

/-- The positions of pairs carried along a permutation are the carried positions. -/
theorem _root_.Contraction.pairSupport_image_perm (π : Equiv.Perm Pos) (N : Finset (Sym2 Pos)) :
    pairSupport (N.image (Sym2.map π)) = (pairSupport N).map π.toEmbedding := by
  ext p
  rw [mem_pairSupport_image, Finset.mem_map_equiv]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨π.symm p, hp, π.apply_symm_apply p⟩

/-- Pairs carried along `f` and then along `g` are the same pairs when `g` undoes `f` on their
positions. -/
theorem _root_.Contraction.image_image_map_eq_self {f g : Pos → Pos} {N : Finset (Sym2 Pos)}
    (h : ∀ P ∈ N, ∀ x ∈ P, g (f x) = x) : (N.image (Sym2.map f)).image (Sym2.map g) = N := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := N)]
  refine Finset.image_congr fun P hP => ?_
  rw [Function.comp_apply, Sym2.map_map,
    Sym2.map_congr rfl (f := g ∘ f) (g := id) fun x hx => h P hP x hx, Sym2.map_id]

end TypedGraph

end Contraction
