import TranscendentalSyntaxMathlib.ContractionSystems.ContractionSystem

/-!
# Systems on typed sets

Paper II (Algebra) at main 1bc4e5e9, Definition 3.1 (ALG-013), for the linear contraction systems
with one configuration on each typed set, as in the Proposition "Coherence does not give locality",
being placed in Paper II Section 3, and in Paper I (Structure) at main 1bc4e5e9, Proposition 4.41
(STR-084), items (3) and (5).

* `TypedSet Ty Pos`: a *typed set*, a finite set of positions in `Pos` with a type at each, with its
  transport along the permutations of `Pos` (a `MulAction`), its `union` with another, the typed
  set `erase C T` left when the positions of `T` are removed, and the typed set `single p a` on one
  position. A typed set is the union of its restriction to `T` and of what is left
  (`erase_sdiff_union_erase`).
* `WitnessType`: the types `a⁺`, `a⁻` and `e`, with `a⁺` and `a⁻` the only complementary pair, of
  one symbol, and `e` complementary to no type; `plusMinus p q` is the typed set `[a⁺, a⁻]` on the
  positions `p` and `q`.
* `typedSetSystem k Pos w`: the linear contraction system with one configuration on each typed set
  over these types, the union as product, and the contraction of `C` along `N` equal to the typed
  set left outside `⋃N`, with the coefficient `w C N`.
* The axioms as conditions on the weight `w`: every such system keeps types, (C1)
  (`typedSetSystem_typesKept`); weights `0` or `1` give (U) (`typedSetSystem_unitary`), weights kept
  by transport give (C2) (`typedSetSystem_natural`), weights that do not see a second factor give
  (C3) (`typedSetSystem_local`), weights that multiply along stages give (C4)
  (`typedSetSystem_staged`), and weights not zero along a pair give (R) (`typedSetSystem_realised`).

The package declarations used are `LinearContractionSystem`, `pairSupport`, `mem_pairSupport`,
`IsPairOf`, `IsMatchingOf`, `IsMatching`, `TypesKept`, `Natural`, `Local`, `Staged`, `Unitary` and
`Realised` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`). No core
declaration is used.
-/

namespace Contraction

open Finset

/-! ## Pair supports -/

section PairSupport

variable {Pos : Type*} [DecidableEq Pos]

@[simp] theorem pairSupport_empty : pairSupport (∅ : Finset (Sym2 Pos)) = ∅ := rfl

theorem pairSupport_union (N N' : Finset (Sym2 Pos)) :
    pairSupport (N ∪ N') = pairSupport N ∪ pairSupport N' :=
  union_biUnion

theorem pairSupport_singleton (P : Sym2 Pos) : pairSupport {P} = P.toFinset :=
  singleton_biUnion

theorem pairSupport_image_map (π : Equiv.Perm Pos) (N : Finset (Sym2 Pos)) :
    pairSupport (N.image (Sym2.map π)) = (pairSupport N).map π.toEmbedding := by
  ext p
  simp only [mem_pairSupport, mem_image, mem_map_equiv]
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, hp⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hp
    exact ⟨Q, hQ, by simpa using ha⟩
  · rintro ⟨Q, hQ, hp⟩
    exact ⟨_, ⟨Q, hQ, rfl⟩, Sym2.mem_map.2 ⟨_, hp, by simp⟩⟩

theorem pairSupport_nonempty_iff {N : Finset (Sym2 Pos)} :
    (pairSupport N).Nonempty ↔ N.Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨P, hP, -⟩ := mem_pairSupport.1 hp
    exact ⟨P, hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨_, mem_pairSupport.2 ⟨P, hP, Sym2.out_fst_mem P⟩⟩

/-- The positions of the pairs of a matching are positions of the configuration. -/
theorem IsMatchingOf.pairSupport_subset {Ty : Type*} {Compl : Ty → Ty → Prop} {S : Finset Pos}
    {t : Pos → Ty} {N : Finset (Sym2 Pos)} (hN : IsMatchingOf Compl S t N) : pairSupport N ⊆ S := by
  intro p hp
  obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
  exact (hN.1 P hP).2.1 p hpP

/-- The positions of two disjoint parts of a matching are disjoint. -/
theorem disjoint_pairSupport_of_isMatchingOf {Ty : Type*} {Compl : Ty → Ty → Prop} {S : Finset Pos}
    {t : Pos → Ty} {N N' : Finset (Sym2 Pos)} (hdisj : Disjoint N N')
    (h : IsMatchingOf Compl S t (N ∪ N')) : Disjoint (pairSupport N) (pairSupport N') := by
  rw [disjoint_left]
  intro p hp hp'
  obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
  obtain ⟨Q, hQ, hpQ⟩ := mem_pairSupport.1 hp'
  have hPQ : P ≠ Q := fun e => disjoint_left.1 hdisj hP (e ▸ hQ)
  exact disjoint_left.1 (h.2 P (mem_union_left _ hP) Q (mem_union_right _ hQ) hPQ)
    (Sym2.mem_toFinset.2 hpP) (Sym2.mem_toFinset.2 hpQ)

end PairSupport

/-! ## Typed sets -/

/-- A *typed set*: a finite set of positions in `Pos` with a type at each. Off its positions the
type is the default one, so that a typed set is determined by its positions and its types there. -/
@[ext]
structure TypedSet (Ty Pos : Type*) [Inhabited Ty] where
  /-- The positions. -/
  positions : Finset Pos
  /-- The type at each position. -/
  typ : Pos → Ty
  typ_of_notMem : ∀ p ∉ positions, typ p = default

namespace TypedSet

variable {Ty Pos : Type*} [Inhabited Ty]

/-- The typed set on no position. -/
def empty : TypedSet Ty Pos := ⟨∅, fun _ => default, fun _ _ => rfl⟩

/-- Transport along a permutation of `Pos`: the type at `p` moves to `π p`. -/
def transport (π : Equiv.Perm Pos) (C : TypedSet Ty Pos) : TypedSet Ty Pos where
  positions := C.positions.map π.toEmbedding
  typ p := C.typ (π.symm p)
  typ_of_notMem _ hp := C.typ_of_notMem _ fun h => hp (mem_map_equiv.2 h)

instance : MulAction (Equiv.Perm Pos) (TypedSet Ty Pos) where
  smul := transport
  one_smul C := by
    ext p
    · exact mem_map_equiv
    · rfl
  mul_smul π σ C := by
    ext p
    · change p ∈ C.positions.map (π * σ).toEmbedding ↔
        p ∈ (C.positions.map σ.toEmbedding).map π.toEmbedding
      rw [mem_map_equiv, mem_map_equiv, mem_map_equiv]
      rfl
    · rfl

theorem smul_def (π : Equiv.Perm Pos) (C : TypedSet Ty Pos) : π • C = C.transport π := rfl

@[simp] theorem positions_smul (π : Equiv.Perm Pos) (C : TypedSet Ty Pos) :
    (π • C).positions = C.positions.map π.toEmbedding := rfl

@[simp] theorem typ_smul (π : Equiv.Perm Pos) (C : TypedSet Ty Pos) (p : Pos) :
    (π • C).typ p = C.typ (π.symm p) := rfl

theorem smul_eq_self {π : Equiv.Perm Pos} {C : TypedSet Ty Pos}
    (h : ∀ p ∈ C.positions, π p = p) : π • C = C := by
  have hsymm : ∀ p ∈ C.positions, π.symm p = p := fun p hp => by
    rw [Equiv.symm_apply_eq, h p hp]
  have hmem : ∀ p, π.symm p ∈ C.positions ↔ p ∈ C.positions := fun p => by
    constructor
    · intro hp
      have hp' := h _ hp
      rw [Equiv.apply_symm_apply] at hp'
      rw [hp']
      exact hp
    · intro hp
      rwa [hsymm p hp]
  ext p
  · exact mem_map_equiv.trans (hmem p)
  · change C.typ (π.symm p) = C.typ p
    by_cases hp : p ∈ C.positions
    · rw [hsymm p hp]
    · rw [C.typ_of_notMem _ fun h' => hp ((hmem p).1 h'), C.typ_of_notMem _ hp]

/-- A typed set on no position is the empty one. -/
theorem eq_empty_of_positions_eq_empty {C : TypedSet Ty Pos}
    (h : C.positions = ∅) : C = empty := by
  ext p
  · simp [h, empty]
  · exact C.typ_of_notMem p (by simp [h])

variable [DecidableEq Pos]

/-- The typed set with the one position `p`, of type `a`. -/
def single (p : Pos) (a : Ty) : TypedSet Ty Pos where
  positions := {p}
  typ q := if q = p then a else default
  typ_of_notMem _ hq := ite_eq_right (notMem_singleton.1 hq)

/-- The union of two typed sets; on a shared position the type of the first is kept. -/
def union (C C' : TypedSet Ty Pos) : TypedSet Ty Pos where
  positions := C.positions ∪ C'.positions
  typ p := if p ∈ C.positions then C.typ p else C'.typ p
  typ_of_notMem p hp := by
    rw [mem_union, not_or] at hp
    rw [ite_eq_right hp.1, C'.typ_of_notMem p hp.2]

/-- The typed set with the positions of `T` removed. -/
def erase (C : TypedSet Ty Pos) (T : Finset Pos) : TypedSet Ty Pos where
  positions := C.positions \ T
  typ p := if p ∈ T then default else C.typ p
  typ_of_notMem p hp := by
    split_ifs with h
    · rfl
    · exact C.typ_of_notMem p fun hp' => hp (mem_sdiff.2 ⟨hp', h⟩)

theorem smul_union (π : Equiv.Perm Pos) (C C' : TypedSet Ty Pos) :
    π • C.union C' = (π • C).union (π • C') := by
  ext p
  · simp [union, map_union]
  · simp [union, mem_map_equiv]

theorem union_comm_of_disjoint {C C' : TypedSet Ty Pos}
    (h : Disjoint C.positions C'.positions) : C.union C' = C'.union C := by
  ext p
  · simp [union, or_comm]
  · simp only [union]
    by_cases hp : p ∈ C.positions
    · rw [ite_eq_left hp, ite_eq_right (disjoint_left.1 h hp)]
    · rw [ite_eq_right hp]
      by_cases hp' : p ∈ C'.positions
      · rw [ite_eq_left hp']
      · rw [ite_eq_right hp', C.typ_of_notMem p hp, C'.typ_of_notMem p hp']

theorem union_assoc (C C' C'' : TypedSet Ty Pos) :
    (C.union C').union C'' = C.union (C'.union C'') := by
  ext p
  · simp [union]
  · simp only [union, mem_union]
    by_cases hp : p ∈ C.positions <;> by_cases hp' : p ∈ C'.positions <;> simp [hp, hp']

theorem empty_union (C : TypedSet Ty Pos) : empty.union C = C := by
  ext p
  · simp [union, empty]
  · simp [union, empty]

theorem union_empty (C : TypedSet Ty Pos) : C.union empty = C := by
  ext p
  · simp [union, empty]
  · simp only [union, empty]
    split_ifs with hp
    · rfl
    · exact (C.typ_of_notMem p hp).symm

theorem erase_empty (C : TypedSet Ty Pos) : C.erase ∅ = C := by
  ext p
  · simp [erase]
  · simp [erase]

theorem erase_erase (C : TypedSet Ty Pos) (T T' : Finset Pos) :
    (C.erase T).erase T' = C.erase (T ∪ T') := by
  ext p
  · simp [erase, sdiff_sdiff_left]
  · simp only [erase, mem_union]
    by_cases hp : p ∈ T <;> by_cases hp' : p ∈ T' <;> simp [hp, hp']

theorem smul_erase (π : Equiv.Perm Pos) (C : TypedSet Ty Pos) (T : Finset Pos) :
    π • C.erase T = (π • C).erase (T.map π.toEmbedding) := by
  ext p
  · simp [erase, map_sdiff]
  · simp [erase, mem_map_equiv]

/-- Removing positions of the first factor commutes with the product. -/
theorem union_erase_of_disjoint {C C' : TypedSet Ty Pos} {T : Finset Pos}
    (h : Disjoint T C'.positions) : (C.union C').erase T = (C.erase T).union C' := by
  ext p
  · simp only [erase, union, mem_sdiff, mem_union]
    by_cases hp : p ∈ T
    · simp [hp, disjoint_left.1 h hp]
    · simp [hp]
  · simp only [erase, union, mem_sdiff]
    by_cases hp : p ∈ T
    · rw [ite_eq_left hp, ite_eq_right (fun h' => h'.2 hp),
        C'.typ_of_notMem p (disjoint_left.1 h hp)]
    · simp [hp]

theorem erase_eq_empty {C : TypedSet Ty Pos} {T : Finset Pos} (h : C.positions ⊆ T) :
    C.erase T = empty := by
  ext p
  · simp only [erase, empty, mem_sdiff, notMem_empty, iff_false, not_and, not_not]
    exact fun hp => h hp
  · simp only [erase, empty]
    split_ifs with hp
    · rfl
    · exact C.typ_of_notMem p fun hp' => hp (h hp')

/-- A typed set is the union of its restriction to `T` and of what is left outside `T`. -/
theorem erase_sdiff_union_erase (C : TypedSet Ty Pos) (T : Finset Pos) :
    (C.erase (C.positions \ T)).union (C.erase T) = C := by
  ext p
  · simp only [union, erase, mem_union, mem_sdiff]
    tauto
  · simp only [union, erase, mem_sdiff]
    by_cases hC : p ∈ C.positions <;> by_cases hT : p ∈ T
    · simp [hC, hT]
    · simp [hC, hT]
    · simp [hC, hT, C.typ_of_notMem p hC]
    · simp [hC, hT]

end TypedSet

/-! ## The types `a⁺`, `a⁻` and `e` -/

/-- The three types of the witnesses: `a⁺` and `a⁻`, the only complementary pair, with one symbol,
and `e`, complementary to no type and with no symbol. -/
inductive WitnessType
  /-- The type `a⁺`. -/
  | plus
  /-- The type `a⁻`. -/
  | minus
  /-- The type `e`. -/
  | e
  deriving DecidableEq

namespace WitnessType

instance : Inhabited WitnessType := ⟨e⟩

/-- Complementarity: `a⁺` and `a⁻` form the only complementary pair. -/
def Compl (a b : WitnessType) : Prop := a ≠ e ∧ b ≠ e ∧ a ≠ b

theorem compl_symm {a b : WitnessType} (h : Compl a b) : Compl b a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem compl_plus_minus : Compl plus minus := ⟨by decide, by decide, by decide⟩

theorem compl_minus_plus : Compl minus plus := compl_symm compl_plus_minus

/-- The symbol of a type: the one symbol for `a⁺` and `a⁻`, none for `e`. -/
def sym (a : WitnessType) : Option Unit := if a = e then none else some ()

end WitnessType

open WitnessType

/-! ## Weighted systems on typed sets -/

section Weighted

variable (k : Type*) [Field k] (Pos : Type*) [DecidableEq Pos]

/-- The *weighted system on typed sets* of the weight `w`: one configuration on each typed set over
the types `a⁺`, `a⁻` and `e`, transported along permutations, with the union as product, and the
contraction of `C` along `N` equal to the typed set left outside `⋃N`, with the coefficient
`w C N`. -/
noncomputable def typedSetSystem (w : TypedSet WitnessType Pos → Finset (Sym2 Pos) → k) :
    LinearContractionSystem k Unit WitnessType Pos (TypedSet WitnessType Pos) where
  Compl := Compl
  compl_symm := compl_symm
  sym := sym
  isSome_sym h := by simp [sym, h.1]
  sym_eq h := by simp [sym, h.1, h.2.1]
  positions := TypedSet.positions
  typ := TypedSet.typ
  positions_smul _ _ := rfl
  typ_smul π C p := by simp
  smul_eq_self := TypedSet.smul_eq_self
  mul := TypedSet.union
  one := TypedSet.empty
  positions_one := rfl
  positions_mul _ := rfl
  typ_mul_left _ hp := ite_eq_left hp
  typ_mul_right h hp := ite_eq_right (disjoint_right.1 h hp)
  smul_mul := TypedSet.smul_union
  mul_comm_of_disjoint := TypedSet.union_comm_of_disjoint
  mul_assoc_of_disjoint _ _ _ := TypedSet.union_assoc _ _ _
  one_mul_eq := TypedSet.empty_union
  contract C N := Finsupp.single (C.erase (pairSupport N)) (w C N)
  positions_contract {C N} _ D hD := by
    rw [Finsupp.mem_support_single] at hD
    rw [hD.1]
    rfl

variable {k Pos} {w : TypedSet WitnessType Pos → Finset (Sym2 Pos) → k}

@[simp] theorem typedSetSystem_positions (C : TypedSet WitnessType Pos) :
    (typedSetSystem k Pos w).positions C = C.positions := rfl

@[simp] theorem typedSetSystem_typ (C : TypedSet WitnessType Pos) (p : Pos) :
    (typedSetSystem k Pos w).typ C p = C.typ p := rfl

@[simp] theorem typedSetSystem_mul (C C' : TypedSet WitnessType Pos) :
    (typedSetSystem k Pos w).mul C C' = C.union C' := rfl

@[simp] theorem typedSetSystem_one : (typedSetSystem k Pos w).one = TypedSet.empty := rfl

theorem typedSetSystem_contract (C : TypedSet WitnessType Pos) (N : Finset (Sym2 Pos)) :
    (typedSetSystem k Pos w).contract C N = Finsupp.single (C.erase (pairSupport N)) (w C N) :=
  rfl

theorem typedSetSystem_isMatching {C : TypedSet WitnessType Pos} {N : Finset (Sym2 Pos)} :
    (typedSetSystem k Pos w).IsMatching C N ↔ IsMatchingOf Compl C.positions C.typ N := Iff.rfl

/-- Every weighted system keeps types: (C1). -/
theorem typedSetSystem_typesKept : (typedSetSystem k Pos w).TypesKept := by
  intro C N _ D hD p hp
  rw [typedSetSystem_contract, Finsupp.mem_support_single] at hD
  obtain ⟨rfl, -⟩ := hD
  exact ite_eq_right (mem_sdiff.1 hp).2

/-- A weighted system whose weights are `0` or `1` is unitary: (U). -/
theorem typedSetSystem_unitary (hw : ∀ C N, w C N = 0 ∨ w C N = 1) :
    (typedSetSystem k Pos w).Unitary := by
  intro C N _
  rcases hw C N with h | h
  · exact Or.inl (by rw [typedSetSystem_contract, h, Finsupp.single_zero])
  · exact Or.inr ⟨_, by rw [typedSetSystem_contract, h]⟩

/-- Weights kept by transport give naturality: (C2). -/
theorem typedSetSystem_natural
    (hw : ∀ (π : Equiv.Perm Pos) (C : TypedSet WitnessType Pos) (N : Finset (Sym2 Pos)),
      IsMatchingOf Compl C.positions C.typ N → w (π • C) (N.image (Sym2.map π)) = w C N) :
    (typedSetSystem k Pos w).Natural := by
  intro π C N hN
  rw [typedSetSystem_contract, typedSetSystem_contract, Finsupp.mapDomain_single, hw π C N hN,
    pairSupport_image_map, TypedSet.smul_erase]

/-- The positions of the pairs of a matching are positions of the configuration. -/
theorem pairSupport_subset_of_isMatchingOf {C : TypedSet WitnessType Pos} {N : Finset (Sym2 Pos)}
    (hN : IsMatchingOf Compl C.positions C.typ N) : pairSupport N ⊆ C.positions := by
  intro p hp
  obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
  exact (hN.1 P hP).2.1 p hpP

/-- Weights that do not see a second factor give locality: (C3). -/
theorem typedSetSystem_local
    (hw : ∀ (C C' : TypedSet WitnessType Pos) (N : Finset (Sym2 Pos)),
      Disjoint C.positions C'.positions → IsMatchingOf Compl C.positions C.typ N →
        w (C.union C') N = w C N) :
    (typedSetSystem k Pos w).Local := by
  intro C C' N hdisj hN
  simp only [typedSetSystem_mul, typedSetSystem_contract, Finsupp.mapDomain_single,
    hw C C' N hdisj hN]
  rw [TypedSet.union_erase_of_disjoint
    (disjoint_of_subset_left (pairSupport_subset_of_isMatchingOf hN) hdisj)]

/-- Weights that multiply along stages give staging: (C4). -/
theorem typedSetSystem_staged (h0 : ∀ C, w C ∅ = 1)
    (h : ∀ (C : TypedSet WitnessType Pos) (N N' : Finset (Sym2 Pos)), Disjoint N N' →
      IsMatchingOf Compl C.positions C.typ (N ∪ N') →
        w C (N ∪ N') = w C N * w (C.erase (pairSupport N)) N') :
    (typedSetSystem k Pos w).Staged := by
  refine ⟨fun C => ?_, fun C N N' hdisj hNN' => ?_⟩
  · rw [typedSetSystem_contract, h0, pairSupport_empty, TypedSet.erase_empty]
  · simp only [typedSetSystem_contract]
    rw [Finsupp.sum_single_index (by rw [zero_smul]), Finsupp.smul_single, smul_eq_mul,
      ← h C N N' hdisj hNN', TypedSet.erase_erase, pairSupport_union]

/-- Weights not zero on the configurations with complementary types on two positions `p` and `q`
give realisation: (R). -/
theorem typedSetSystem_realised {p q : Pos} (hpq : p ≠ q)
    (hw : ∀ a b, Compl a b →
      w ((TypedSet.single p a).union (TypedSet.single q b)) {s(p, q)} ≠ 0) :
    (typedSetSystem k Pos w).Realised := by
  refine ⟨fun a => ⟨TypedSet.single p a, p, rfl, ite_eq_left rfl⟩, fun a b hab => ?_⟩
  refine ⟨(TypedSet.single p a).union (TypedSet.single q b), p, q, hpq, (insert_eq p {q}).symm,
    ?_, ?_, ?_⟩
  · simp [TypedSet.union, TypedSet.single]
  · simp [TypedSet.union, TypedSet.single, hpq.symm]
  · rw [typedSetSystem_contract, Finsupp.single_ne_zero]
    exact hw a b hab

end Weighted

/-! ## Pairs of typed sets -/

section Pairs

variable {Pos : Type*} [DecidableEq Pos]

omit [DecidableEq Pos] in
/-- The two positions of a pair have the types `a⁺` and `a⁻`, never `e`. -/
theorem typ_ne_e_of_mem_pair {C : TypedSet WitnessType Pos} {P : Sym2 Pos}
    (hP : IsPairOf Compl C.positions C.typ P) {p : Pos} (hp : p ∈ P) : C.typ p ≠ e := by
  induction P using Sym2.ind with
  | mk x y =>
    have hxy : x ≠ y := fun h => hP.1 (Sym2.mk_isDiag_iff.2 h)
    rcases Sym2.mem_iff.1 hp with rfl | rfl
    · exact (hP.2.2 p (Sym2.mem_mk_left _ _) y (Sym2.mem_mk_right _ _) hxy).1
    · exact (hP.2.2 p (Sym2.mem_mk_right _ _) x (Sym2.mem_mk_left _ _) hxy.symm).1

/-- One pair of two positions with complementary types is a matching. -/
theorem isMatchingOf_pair {C : TypedSet WitnessType Pos} {p q : Pos} (hpq : p ≠ q)
    (hp : p ∈ C.positions) (hq : q ∈ C.positions) (h : Compl (C.typ p) (C.typ q)) :
    IsMatchingOf Compl C.positions C.typ {s(p, q)} := by
  refine ⟨fun P hP => ?_, fun P hP Q hQ hPQ => ?_⟩
  · rw [mem_singleton.1 hP]
    refine ⟨fun hd => hpq (Sym2.mk_isDiag_iff.1 hd), fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
    · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact absurd rfl hxy
      · exact h
      · exact compl_symm h
      · exact absurd rfl hxy
  · rw [mem_singleton.1 hP, mem_singleton.1 hQ] at hPQ
    exact absurd rfl hPQ

/-- The configuration `[a⁺, a⁻]` on the positions `p` and `q`. -/
def plusMinus (p q : Pos) : TypedSet WitnessType Pos :=
  (TypedSet.single p plus).union (TypedSet.single q minus)

theorem isMatchingOf_plusMinus {p q : Pos} (hpq : p ≠ q) :
    IsMatchingOf Compl (plusMinus p q).positions (plusMinus p q).typ {s(p, q)} :=
  isMatchingOf_pair hpq (by simp [plusMinus, TypedSet.union, TypedSet.single])
    (by simp [plusMinus, TypedSet.union, TypedSet.single])
    (by simpa [plusMinus, TypedSet.union, TypedSet.single, hpq.symm] using compl_plus_minus)

end Pairs

end Contraction
