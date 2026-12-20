import TranscendentalSyntaxMathlib.ContractionSystems.Classes
import TranscendentalSyntaxMathlib.ContractionSystems.TypedSets

/-!
# Types are kept is independent of the other axioms

Paper II (Algebra) at main 1bc4e5e9, Definition 3.1 (ALG-013): a linear contraction system that
satisfies (C2), (C3), (C4), (U) and (R) but not (C1). With the witnesses for the other axioms
(`TranscendentalSyntaxMathlib/ContractionSystems/Independence.lean` and
`TranscendentalSyntaxMathlib/ContractionSystems/Witnesses.lean`), each of (C1), (C2), (C3), (C4),
(U) and (R) is independent of the others.

**The reading of (C4) without (C1).** Definition 3.1 defines `C/N` only for the matchings `N` of
`C`, and the paragraph after it says that in (C4) the right side contracts each configuration of
`C/N` along `N'`, "which is a matching of it by (C1)". Without (C1) a pair of `N'` may no longer
be complementary in a configuration of `C/N`. Paper I (Structure) at main 1bc4e5e9, Proposition
4.41 (STR-084), item (1), reads `(C/N)/N'` as undefined if `N'` is not a matching of `C/N`, and
Paper II reads Paper I's undefined values as `0` (the paragraph after Definition 3.1). So a
configuration of `C/N` of which `N'` is not a matching contributes `0`. In the package,
contraction is a total map and `Staged` contracts every configuration of `C/N` along `N'`; for a
system that vanishes off matchings (`VanishesOffMatchings`), `Staged` is (C4) in this reading.
That reading asks the most of a system: a system that satisfies (C4) in it also satisfies (C4)
asked only where `N'` is a matching of every configuration of `C/N`.

* `VanishesOffMatchings`: contraction along a set of pairs that is not a matching is `0`;
  `isMatching_smul_iff`: transport carries matchings to matchings.
* `BondedSet Ty Pos`: a *bonded set*, a typed set with *bonds*, unordered pairs of its positions;
  transport moves positions, types and bonds together, and the product is the union of the
  positions and of the bonds.
* `bondedSystem k Pos`: on the types `a⁺`, `a⁻` and `e`, the contraction of a bonded set `X` along
  a matching `N` is `0` when a bond joins two distinct pairs of `N` (`JoinsPairs`), and otherwise
  the bonded set left (`BondedSet.rest`): the positions outside `⋃N`, those bonded to `⋃N`
  retyped to `e`, and the bonds outside `⋃N`. Off matchings it is `0`.
* `bondedSystem_axioms`: the system vanishes off matchings and satisfies (C2), (C3), (C4), (U)
  and (R), but not (C1), when `Pos` has three distinct elements; `bondedSystem_contract_retypes`
  is the computation: contracting `[a⁺, a⁻, a⁺]`, with a bond between its last two positions,
  along its first two, retypes the third to `e`.

A bonded set does not split as the product of its restriction to the pairs of a matching and of
what is left, which on typed sets forces (C1) (`typesKept_of_local`). A bond plays the part of a
variable shared by two positions of a list in Paper I's item (1), where the type of a position is
its value: contracting a pair instantiates the variable, which changes the value at the other
end. Without the condition on bonds that join two pairs, staging fails in this reading: on
`[a⁺, a⁻, a⁺, a⁻]` with a bond between the second and third positions, contracting both pairs at
once would give `[ ]`, while contracting the first pair retypes the third position and leaves no
matching for the second.

The package declarations used are `LinearContractionSystem`, `pairSupport`, `mem_pairSupport`,
`IsPairOf`, `IsMatchingOf`, `IsPair`, `IsMatching`, `isMatching_empty`, `TypesKept`, `Natural`,
`Local`, `Staged`, `Unitary` and `Realised`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `isPair_smul_map`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); and `TypedSet` with
`TypedSet.union`, `TypedSet.erase`, `TypedSet.single`, `TypedSet.empty` and their lemmas,
`WitnessType`, `plusMinus`, `pairSupport_empty`, `pairSupport_union`, `pairSupport_singleton`,
`pairSupport_image_map`, `pairSupport_subset_of_isMatchingOf`, `typ_ne_e_of_mem_pair` and
`isMatchingOf_pair`
(`TranscendentalSyntaxMathlib/ContractionSystems/TypedSets.lean`). No core declaration is used.
-/

namespace Contraction

open Finset WitnessType

/-! ## Staging read with `0` off matchings -/

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- A system *vanishes off matchings* when its contraction along a set of pairs that is not a
matching of the configuration is `0`. For such a system `Staged` is the axiom (C4) of Paper II
(Algebra) at main 1bc4e5e9, Definition 3.1 (ALG-013), with a configuration of `C/N` of which `N'`
is not a matching contributing `0`: Paper I's "undefined" (Proposition 4.41(1), STR-084), read as
`0` as Paper II reads it. -/
def VanishesOffMatchings : Prop :=
  ∀ ⦃C : Conf⦄ ⦃N : Finset (Sym2 Pos)⦄, ¬ K.IsMatching C N → K.contract C N = 0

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

end LinearContractionSystem

/-! ## Retyping a typed set -/

namespace TypedSet

variable {Ty Pos : Type*} [Inhabited Ty] [DecidableEq Pos]

/-- The typed set `C` with the type `a` at the positions where `P` holds. -/
def retype (C : TypedSet Ty Pos) (P : Pos → Prop) [DecidablePred P] (a : Ty) :
    TypedSet Ty Pos where
  positions := C.positions
  typ p := if p ∈ C.positions ∧ P p then a else C.typ p
  typ_of_notMem p hp := by
    rw [ite_eq_right fun h => hp h.1]
    exact C.typ_of_notMem p hp

end TypedSet

/-! ## Bonded sets -/

/-- A *bonded set*: a typed set with *bonds*, unordered pairs of its positions. -/
@[ext]
structure BondedSet (Ty Pos : Type*) [Inhabited Ty] where
  /-- The positions, with their types. -/
  typed : TypedSet Ty Pos
  /-- The bonds. -/
  bonds : Finset (Sym2 Pos)
  mem_positions_of_mem_bonds : ∀ b ∈ bonds, ∀ p ∈ b, p ∈ typed.positions

namespace BondedSet

variable {Ty Pos : Type*} [Inhabited Ty] [DecidableEq Pos]

/-- Transport along a permutation of `Pos`: positions, types and bonds move together. -/
def transport (π : Equiv.Perm Pos) (X : BondedSet Ty Pos) : BondedSet Ty Pos where
  typed := π • X.typed
  bonds := X.bonds.image (Sym2.map π)
  mem_positions_of_mem_bonds b hb p hp := by
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
    obtain ⟨q, hq, rfl⟩ := Sym2.mem_map.1 hp
    exact mem_map_of_mem π.toEmbedding (X.mem_positions_of_mem_bonds b' hb' q hq)

instance : MulAction (Equiv.Perm Pos) (BondedSet Ty Pos) where
  smul := transport
  one_smul X := by
    ext1
    · exact one_smul _ X.typed
    · change X.bonds.image (Sym2.map ⇑(1 : Equiv.Perm Pos)) = X.bonds
      rw [Equiv.Perm.coe_one, Sym2.map_id, image_id]
  mul_smul π σ X := by
    ext1
    · exact mul_smul π σ X.typed
    · change X.bonds.image (Sym2.map ⇑(π * σ)) = (X.bonds.image (Sym2.map σ)).image (Sym2.map π)
      rw [image_image, Equiv.Perm.coe_mul, Sym2.map_comp]

@[simp] theorem typed_smul (π : Equiv.Perm Pos) (X : BondedSet Ty Pos) :
    (π • X).typed = π • X.typed := rfl

@[simp] theorem bonds_smul (π : Equiv.Perm Pos) (X : BondedSet Ty Pos) :
    (π • X).bonds = X.bonds.image (Sym2.map π) := rfl

theorem smul_eq_self {π : Equiv.Perm Pos} {X : BondedSet Ty Pos}
    (h : ∀ p ∈ X.typed.positions, π p = p) : π • X = X := by
  ext1
  · exact TypedSet.smul_eq_self h
  · rw [bonds_smul]
    conv_rhs => rw [← image_id (s := X.bonds)]
    refine image_congr fun b hb => ?_
    rw [id, Sym2.map_congr rfl fun p hp => h p (X.mem_positions_of_mem_bonds b hb p hp),
      Sym2.map_id', id]

/-- The product: the union of the positions, with their types, and of the bonds. -/
def mul (X Y : BondedSet Ty Pos) : BondedSet Ty Pos where
  typed := X.typed.union Y.typed
  bonds := X.bonds ∪ Y.bonds
  mem_positions_of_mem_bonds b hb p hp := by
    rcases mem_union.1 hb with hb | hb
    · exact mem_union_left _ (X.mem_positions_of_mem_bonds b hb p hp)
    · exact mem_union_right _ (Y.mem_positions_of_mem_bonds b hb p hp)

/-- The bonded set on no position. -/
def one : BondedSet Ty Pos := ⟨TypedSet.empty, ∅, fun _ h => absurd h (notMem_empty _)⟩

theorem smul_mul (π : Equiv.Perm Pos) (X Y : BondedSet Ty Pos) :
    π • X.mul Y = (π • X).mul (π • Y) := by
  ext1
  · exact TypedSet.smul_union π X.typed Y.typed
  · exact image_union _ _

theorem mul_comm_of_disjoint {X Y : BondedSet Ty Pos}
    (h : Disjoint X.typed.positions Y.typed.positions) : X.mul Y = Y.mul X := by
  ext1
  · exact TypedSet.union_comm_of_disjoint h
  · exact union_comm _ _

theorem mul_assoc (X Y Z : BondedSet Ty Pos) : (X.mul Y).mul Z = X.mul (Y.mul Z) := by
  ext1
  · exact TypedSet.union_assoc _ _ _
  · exact union_assoc _ _ _

theorem one_mul (X : BondedSet Ty Pos) : one.mul X = X := by
  ext1
  · exact TypedSet.empty_union _
  · exact empty_union _

/-! ## What a contraction leaves -/

/-- `p` is *bonded to* `T` when a bond joins it to a position of `T`. -/
def BondedTo (bonds : Finset (Sym2 Pos)) (T : Finset Pos) (p : Pos) : Prop :=
  ∃ q ∈ T, s(p, q) ∈ bonds

instance (bonds : Finset (Sym2 Pos)) (T : Finset Pos) : DecidablePred (BondedTo bonds T) :=
  fun p => inferInstanceAs (Decidable (∃ q ∈ T, s(p, q) ∈ bonds))

/-- A bond *joins two pairs* of `N` when its two ends lie in two distinct pairs of `N`. -/
def JoinsPairs (bonds N : Finset (Sym2 Pos)) : Prop :=
  ∃ P ∈ N, ∃ Q ∈ N, P ≠ Q ∧ ∃ p ∈ P, ∃ q ∈ Q, s(p, q) ∈ bonds

theorem bondedTo_union {bonds : Finset (Sym2 Pos)} {T T' : Finset Pos} {p : Pos} :
    BondedTo bonds (T ∪ T') p ↔ BondedTo bonds T p ∨ BondedTo bonds T' p := by
  simp only [BondedTo, mem_union]
  constructor
  · rintro ⟨q, hq | hq, hb⟩
    · exact Or.inl ⟨q, hq, hb⟩
    · exact Or.inr ⟨q, hq, hb⟩
  · rintro (⟨q, hq, hb⟩ | ⟨q, hq, hb⟩)
    · exact ⟨q, Or.inl hq, hb⟩
    · exact ⟨q, Or.inr hq, hb⟩

omit [DecidableEq Pos] in
theorem joinsPairs_mono {bonds bonds' N N' : Finset (Sym2 Pos)} (hb : bonds ⊆ bonds')
    (hN : N ⊆ N') (h : JoinsPairs bonds N) : JoinsPairs bonds' N' := by
  obtain ⟨P, hP, Q, hQ, hPQ, p, hp, q, hq, hpq⟩ := h
  exact ⟨P, hN hP, Q, hN hQ, hPQ, p, hp, q, hq, hb hpq⟩

/-- What a contraction along `N` leaves of `X`: the positions outside `⋃N`, those bonded to `⋃N`
retyped to `e`, and the bonds outside `⋃N`. -/
def rest (X : BondedSet WitnessType Pos) (N : Finset (Sym2 Pos)) : BondedSet WitnessType Pos where
  typed := (X.typed.erase (pairSupport N)).retype (BondedTo X.bonds (pairSupport N)) e
  bonds := X.bonds.filter fun b => Disjoint b.toFinset (pairSupport N)
  mem_positions_of_mem_bonds b hb p hp := by
    rw [mem_filter] at hb
    exact mem_sdiff.2 ⟨X.mem_positions_of_mem_bonds b hb.1 p hp,
      disjoint_left.1 hb.2 (Sym2.mem_toFinset.2 hp)⟩

theorem positions_rest (X : BondedSet WitnessType Pos) (N : Finset (Sym2 Pos)) :
    (X.rest N).typed.positions = X.typed.positions \ pairSupport N := rfl

theorem bonds_rest (X : BondedSet WitnessType Pos) (N : Finset (Sym2 Pos)) :
    (X.rest N).bonds = X.bonds.filter fun b => Disjoint b.toFinset (pairSupport N) := rfl

theorem typ_rest (X : BondedSet WitnessType Pos) (N : Finset (Sym2 Pos)) (p : Pos) :
    (X.rest N).typed.typ p =
      if p ∈ X.typed.positions \ pairSupport N ∧ BondedTo X.bonds (pairSupport N) p then e
      else if p ∈ pairSupport N then default else X.typed.typ p := rfl

/-- A position left by a contraction and not bonded to `⋃N` keeps its type. -/
theorem typ_rest_of_not_bondedTo {X : BondedSet WitnessType Pos} {N : Finset (Sym2 Pos)} {p : Pos}
    (hp : p ∉ pairSupport N) (hb : ¬ BondedTo X.bonds (pairSupport N) p) :
    (X.rest N).typed.typ p = X.typed.typ p := by
  rw [typ_rest, ite_eq_right fun h => hb h.2, ite_eq_right hp]

/-- A position left by a contraction and bonded to `⋃N` is retyped to `e`. -/
theorem typ_rest_of_bondedTo {X : BondedSet WitnessType Pos} {N : Finset (Sym2 Pos)} {p : Pos}
    (hp : p ∈ X.typed.positions \ pairSupport N) (hb : BondedTo X.bonds (pairSupport N) p) :
    (X.rest N).typed.typ p = e := by
  rw [typ_rest, ite_eq_left ⟨hp, hb⟩]

theorem rest_empty (X : BondedSet WitnessType Pos) : X.rest ∅ = X := by
  ext1
  · ext p
    · rw [positions_rest, pairSupport_empty, sdiff_empty]
    · rw [typ_rest_of_not_bondedTo (by simp) (by simp [BondedTo])]
  · rw [bonds_rest, pairSupport_empty]
    exact filter_true_of_mem fun b _ => disjoint_empty_right _

/-- Staging of what is left: removing `⋃N` and then `⋃N'` is removing `⋃(N ∪ N')`, when the two
are disjoint. -/
theorem rest_rest (X : BondedSet WitnessType Pos) {N N' : Finset (Sym2 Pos)}
    (h : Disjoint (pairSupport N) (pairSupport N')) : (X.rest N).rest N' = X.rest (N ∪ N') := by
  ext1
  · ext p
    · rw [positions_rest, positions_rest, positions_rest, pairSupport_union, sdiff_sdiff_left]
    · have hb : p ∉ pairSupport N → (BondedTo (X.rest N).bonds (pairSupport N') p ↔
          BondedTo X.bonds (pairSupport N') p) := fun hp => by
        refine ⟨fun ⟨q, hq, hb⟩ => ⟨q, hq, (mem_filter.1 hb).1⟩, fun ⟨q, hq, hb⟩ =>
          ⟨q, hq, mem_filter.2 ⟨hb, disjoint_left.2 fun x hx hxN => ?_⟩⟩⟩
        rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 hx) with rfl | rfl
        · exact hp hxN
        · exact disjoint_left.1 h hxN hq
      rw [typ_rest, typ_rest, typ_rest, positions_rest]
      by_cases hN : p ∈ pairSupport N
      · have hN' : p ∉ pairSupport N' := disjoint_left.1 h hN
        simp [pairSupport_union, hN, hN']
      · by_cases hp : p ∈ X.typed.positions <;> by_cases hN' : p ∈ pairSupport N' <;>
          by_cases h1 : BondedTo X.bonds (pairSupport N) p <;>
          by_cases h2 : BondedTo X.bonds (pairSupport N') p <;>
          simp [pairSupport_union, bondedTo_union, hb hN, hp, hN, hN', h1, h2]
  · rw [bonds_rest, bonds_rest, bonds_rest, filter_filter, pairSupport_union]
    exact filter_congr fun b _ => disjoint_union_right.symm

/-- Contraction in the first factor leaves the second alone: the bonds of the second factor do
not reach the first. -/
theorem rest_mul {X Y : BondedSet WitnessType Pos} {N : Finset (Sym2 Pos)}
    (hXY : Disjoint X.typed.positions Y.typed.positions) (hN : pairSupport N ⊆ X.typed.positions) :
    (X.mul Y).rest N = (X.rest N).mul Y := by
  have hY : ∀ b ∈ Y.bonds, ∀ p ∈ b, p ∉ X.typed.positions := fun b hb p hp =>
    disjoint_right.1 hXY (Y.mem_positions_of_mem_bonds b hb p hp)
  have hbond : ∀ p, BondedTo (X.mul Y).bonds (pairSupport N) p ↔
      BondedTo X.bonds (pairSupport N) p := fun p => by
    refine ⟨fun ⟨q, hq, hb⟩ => ⟨q, hq, ?_⟩, fun ⟨q, hq, hb⟩ => ⟨q, hq, mem_union_left _ hb⟩⟩
    rcases mem_union.1 hb with hb | hb
    · exact hb
    · exact absurd (hN hq) (hY _ hb q (Sym2.mem_mk_right p q))
  ext1
  · ext p
    · change p ∈ (X.typed.positions ∪ Y.typed.positions) \ pairSupport N ↔
        p ∈ (X.typed.positions \ pairSupport N) ∪ Y.typed.positions
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hp | hp, hpN⟩
        · exact Or.inl ⟨hp, hpN⟩
        · exact Or.inr hp
      · rintro (⟨hp, hpN⟩ | hp)
        · exact ⟨Or.inl hp, hpN⟩
        · exact ⟨Or.inr hp, fun h => disjoint_right.1 hXY hp (hN h)⟩
    · change ((X.mul Y).rest N).typed.typ p =
        if p ∈ (X.rest N).typed.positions then (X.rest N).typed.typ p else Y.typed.typ p
      rw [typ_rest, positions_rest, typ_rest]
      change (if p ∈ (X.typed.positions ∪ Y.typed.positions) \ pairSupport N ∧
          BondedTo (X.mul Y).bonds (pairSupport N) p then e else
            if p ∈ pairSupport N then default else
              if p ∈ X.typed.positions then X.typed.typ p else Y.typed.typ p) = _
      by_cases hpN : p ∈ pairSupport N
      · have hpY : p ∉ Y.typed.positions := disjoint_left.1 hXY (hN hpN)
        simp [hpN, Y.typed.typ_of_notMem p hpY]
      · by_cases hpX : p ∈ X.typed.positions
        · simp [hbond, hpX, hpN]
        · have hnb : ¬ BondedTo X.bonds (pairSupport N) p := fun ⟨q, _, hb⟩ =>
            hpX (X.mem_positions_of_mem_bonds _ hb p (Sym2.mem_mk_left p q))
          simp [hbond, hpX, hpN, hnb]
  · change (X.bonds ∪ Y.bonds).filter (fun b => Disjoint b.toFinset (pairSupport N)) =
      X.bonds.filter (fun b => Disjoint b.toFinset (pairSupport N)) ∪ Y.bonds
    rw [filter_union, filter_true_of_mem fun b hb => disjoint_left.2 fun p hp hpN =>
      hY b hb p (Sym2.mem_toFinset.1 hp) (hN hpN)]

/-- Transport commutes with what a contraction leaves. -/
theorem rest_smul (π : Equiv.Perm Pos) (X : BondedSet WitnessType Pos) (N : Finset (Sym2 Pos)) :
    (π • X).rest (N.image (Sym2.map π)) = π • X.rest N := by
  have hT : pairSupport (N.image (Sym2.map π)) = (pairSupport N).map π.toEmbedding :=
    pairSupport_image_map π N
  have hbond : ∀ p, BondedTo (π • X).bonds ((pairSupport N).map π.toEmbedding) p ↔
      BondedTo X.bonds (pairSupport N) (π.symm p) := fun p => by
    rw [bonds_smul]
    constructor
    · rintro ⟨q, hq, hb⟩
      obtain ⟨b, hb, hbq⟩ := mem_image.1 hb
      refine ⟨π.symm q, mem_map_equiv.1 hq, ?_⟩
      have hbe : b = s(π.symm p, π.symm q) := by
        have h1 := congrArg (Sym2.map π.symm) hbq
        rw [Sym2.map_map, Sym2.map_mk] at h1
        rw [← h1, show (⇑π.symm ∘ ⇑π) = id from funext π.symm_apply_apply, Sym2.map_id, id_eq]
      exact hbe ▸ hb
    · rintro ⟨q, hq, hb⟩
      refine ⟨π q, mem_map_of_mem π.toEmbedding hq, mem_image.2 ⟨_, hb, ?_⟩⟩
      rw [Sym2.map_mk, Equiv.apply_symm_apply]
  ext1
  · ext p
    · change p ∈ (X.typed.positions.map π.toEmbedding) \ pairSupport (N.image (Sym2.map π)) ↔
        p ∈ (X.typed.positions \ pairSupport N).map π.toEmbedding
      rw [hT, map_sdiff]
    · rw [typ_rest]
      change _ = (X.rest N).typed.typ (π.symm p)
      rw [typ_rest]
      simp only [hT, hbond, mem_sdiff, typed_smul, TypedSet.positions_smul, TypedSet.typ_smul,
        mem_map_equiv]
  · rw [bonds_rest, bonds_smul, bonds_smul, bonds_rest, filter_image, hT]
    congr 1
    refine filter_congr fun b _ => ?_
    simp only [disjoint_left, Sym2.mem_toFinset, Sym2.mem_map, mem_map_equiv]
    constructor
    · intro h p hp hpN
      exact h ⟨p, hp, rfl⟩ (by simpa using hpN)
    · rintro h _ ⟨p, hp, rfl⟩ hpN
      exact h hp (by simpa using hpN)

omit [DecidableEq Pos] in
theorem joinsPairs_smul_iff (π : Equiv.Perm Pos) (bonds N : Finset (Sym2 Pos)) [DecidableEq Pos] :
    JoinsPairs (bonds.image (Sym2.map π)) (N.image (Sym2.map π)) ↔ JoinsPairs bonds N := by
  constructor
  · rintro ⟨P', hP', Q', hQ', hPQ, p', hp', q', hq', hb⟩
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hP'
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hQ'
    obtain ⟨p, hp, rfl⟩ := Sym2.mem_map.1 hp'
    obtain ⟨q, hq, rfl⟩ := Sym2.mem_map.1 hq'
    obtain ⟨b, hb, hbe⟩ := mem_image.1 hb
    refine ⟨P, hP, Q, hQ, fun h => hPQ (h ▸ rfl), p, hp, q, hq, ?_⟩
    rw [← Sym2.map_mk] at hbe
    exact Sym2.map.injective π.injective hbe ▸ hb
  · rintro ⟨P, hP, Q, hQ, hPQ, p, hp, q, hq, hb⟩
    exact ⟨_, mem_image_of_mem _ hP, _, mem_image_of_mem _ hQ,
      fun h => hPQ (Sym2.map.injective π.injective h), π p, Sym2.mem_map.2 ⟨p, hp, rfl⟩, π q,
      Sym2.mem_map.2 ⟨q, hq, rfl⟩, mem_image.2 ⟨_, hb, Sym2.map_mk _ _ _⟩⟩

end BondedSet

/-! ## The system -/

open BondedSet

section System

variable (k : Type*) [Field k] (Pos : Type*) [DecidableEq Pos]

open Classical in
/-- **The bonded system**: one configuration on each bonded set over the types `a⁺`, `a⁻` and `e`,
transported along permutations, with the union as product. The contraction of `X` along a
matching `N` is `0` when a bond joins two distinct pairs of `N`, and otherwise the bonded set left
(`BondedSet.rest`): the positions outside `⋃N`, those bonded to `⋃N` retyped to `e`, and the bonds
outside `⋃N`. Off matchings it is `0`. -/
noncomputable def bondedSystem :
    LinearContractionSystem k Unit WitnessType Pos (BondedSet WitnessType Pos) where
  Compl := Compl
  compl_symm := compl_symm
  sym := sym
  isSome_sym h := by simp [sym, h.1]
  sym_eq h := by simp [sym, h.1, h.2.1]
  positions X := X.typed.positions
  typ X := X.typed.typ
  positions_smul _ _ := rfl
  typ_smul π X p := by simp
  smul_eq_self := BondedSet.smul_eq_self
  mul := BondedSet.mul
  one := BondedSet.one
  positions_one := rfl
  positions_mul _ := rfl
  typ_mul_left _ hp := ite_eq_left hp
  typ_mul_right h hp := ite_eq_right (disjoint_right.1 h hp)
  smul_mul := BondedSet.smul_mul
  mul_comm_of_disjoint := BondedSet.mul_comm_of_disjoint
  mul_assoc_of_disjoint _ _ _ := BondedSet.mul_assoc _ _ _
  one_mul_eq := BondedSet.one_mul
  contract X N := if IsMatchingOf Compl X.typed.positions X.typed.typ N ∧ ¬ JoinsPairs X.bonds N
    then Finsupp.single (X.rest N) 1 else 0
  positions_contract {X N} _ D hD := by
    split_ifs at hD with h
    · rw [Finsupp.mem_support_single] at hD
      rw [hD.1]
      rfl
    · simp at hD

variable {k Pos}

@[simp] theorem bondedSystem_positions (X : BondedSet WitnessType Pos) :
    (bondedSystem k Pos).positions X = X.typed.positions := rfl

@[simp] theorem bondedSystem_typ (X : BondedSet WitnessType Pos) (p : Pos) :
    (bondedSystem k Pos).typ X p = X.typed.typ p := rfl

@[simp] theorem bondedSystem_mul (X Y : BondedSet WitnessType Pos) :
    (bondedSystem k Pos).mul X Y = X.mul Y := rfl

theorem bondedSystem_contract_of_joinsPairs {X : BondedSet WitnessType Pos}
    {N : Finset (Sym2 Pos)} (h : JoinsPairs X.bonds N) : (bondedSystem k Pos).contract X N = 0 :=
  ite_eq_right fun h' => h'.2 h

theorem bondedSystem_contract_of_not_isMatching {X : BondedSet WitnessType Pos}
    {N : Finset (Sym2 Pos)} (h : ¬ (bondedSystem k Pos).IsMatching X N) :
    (bondedSystem k Pos).contract X N = 0 :=
  ite_eq_right fun h' => h h'.1

theorem bondedSystem_contract_of_isMatching {X : BondedSet WitnessType Pos}
    {N : Finset (Sym2 Pos)} (hN : (bondedSystem k Pos).IsMatching X N)
    (h : ¬ JoinsPairs X.bonds N) :
    (bondedSystem k Pos).contract X N = Finsupp.single (X.rest N) 1 :=
  ite_eq_left ⟨hN, h⟩

/-- The bonded system vanishes off matchings. -/
theorem bondedSystem_vanishesOffMatchings : (bondedSystem k Pos).VanishesOffMatchings :=
  fun _ _ h => bondedSystem_contract_of_not_isMatching h

theorem bondedSystem_unitary : (bondedSystem k Pos).Unitary := by
  intro X N _
  by_cases h : JoinsPairs X.bonds N
  · exact Or.inl (bondedSystem_contract_of_joinsPairs h)
  · by_cases hN : (bondedSystem k Pos).IsMatching X N
    · exact Or.inr ⟨_, bondedSystem_contract_of_isMatching hN h⟩
    · exact Or.inl (bondedSystem_contract_of_not_isMatching hN)

/-- (C2): transport moves positions, types and bonds together. -/
theorem bondedSystem_natural : (bondedSystem k Pos).Natural := by
  intro π X N hN
  have hN' : (bondedSystem k Pos).IsMatching (π • X) (N.image (Sym2.map π)) :=
    ((bondedSystem k Pos).isMatching_smul_iff π X N).2 hN
  by_cases h : JoinsPairs X.bonds N
  · rw [bondedSystem_contract_of_joinsPairs h, Finsupp.mapDomain_zero,
      bondedSystem_contract_of_joinsPairs ((joinsPairs_smul_iff π X.bonds N).2 h)]
  · rw [bondedSystem_contract_of_isMatching hN h, Finsupp.mapDomain_single,
      bondedSystem_contract_of_isMatching hN'
        (fun h' => h ((joinsPairs_smul_iff π X.bonds N).1 h')), rest_smul]

/-- (C3): the bonds of the second factor do not reach the first. -/
theorem bondedSystem_local : (bondedSystem k Pos).Local := by
  intro X Y N hXY hN
  have hsub := pairSupport_subset_of_isMatchingOf (C := X.typed) hN
  have hNXY : (bondedSystem k Pos).IsMatching (X.mul Y) N := by
    refine ⟨fun P hP => ⟨(hN.1 P hP).1, fun p hp => mem_union_left _ ((hN.1 P hP).2.1 p hp),
      fun p hp q hq hpq => ?_⟩, hN.2⟩
    have hpX : p ∈ X.typed.positions := (hN.1 P hP).2.1 p hp
    have hqX : q ∈ X.typed.positions := (hN.1 P hP).2.1 q hq
    change Compl (if p ∈ X.typed.positions then X.typed.typ p else Y.typed.typ p)
      (if q ∈ X.typed.positions then X.typed.typ q else Y.typed.typ q)
    rw [ite_eq_left hpX, ite_eq_left hqX]
    exact (hN.1 P hP).2.2 p hp q hq hpq
  have hjoin : JoinsPairs (X.mul Y).bonds N ↔ JoinsPairs X.bonds N := by
    refine ⟨fun ⟨P, hP, Q, hQ, hPQ, p, hp, q, hq, hb⟩ => ⟨P, hP, Q, hQ, hPQ, p, hp, q, hq, ?_⟩,
      joinsPairs_mono subset_union_left subset_rfl⟩
    rcases mem_union.1 hb with hb | hb
    · exact hb
    · exact absurd ((hN.1 P hP).2.1 p hp)
        (disjoint_right.1 hXY (Y.mem_positions_of_mem_bonds _ hb p (Sym2.mem_mk_left p q)))
  simp only [bondedSystem_mul]
  by_cases h : JoinsPairs X.bonds N
  · rw [bondedSystem_contract_of_joinsPairs h, Finsupp.mapDomain_zero,
      bondedSystem_contract_of_joinsPairs (hjoin.2 h)]
  · rw [bondedSystem_contract_of_isMatching hN h, Finsupp.mapDomain_single,
      bondedSystem_contract_of_isMatching hNXY (fun h' => h (hjoin.1 h')), rest_mul hXY hsub]

/-- In a matching `N ∪ N'` of `X` with `N` and `N'` disjoint, the positions of `N'` lie outside
`⋃N`. -/
theorem bondedSystem_pairSupport_disjoint {X : BondedSet WitnessType Pos}
    {N N' : Finset (Sym2 Pos)} (hdisj : Disjoint N N')
    (h : (bondedSystem k Pos).IsMatching X (N ∪ N')) :
    Disjoint (pairSupport N) (pairSupport N') := by
  rw [disjoint_left]
  intro p hp hp'
  obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
  obtain ⟨Q, hQ, hpQ⟩ := mem_pairSupport.1 hp'
  have hPQ : P ≠ Q := fun hPQ => disjoint_left.1 hdisj hP (hPQ ▸ hQ)
  exact disjoint_left.1 (h.2 P (mem_union_left _ hP) Q (mem_union_right _ hQ) hPQ)
    (Sym2.mem_toFinset.2 hpP) (Sym2.mem_toFinset.2 hpQ)

/-- (C4), read with `0` off matchings: a bond that joins a pair of `N` to a pair of `N'` retypes
an end of the second, so that `N'` is no longer a matching of what `N` leaves. -/
theorem bondedSystem_staged : (bondedSystem k Pos).Staged := by
  refine ⟨fun X => ?_, fun X N N' hdisj h => ?_⟩
  · rw [bondedSystem_contract_of_isMatching ((bondedSystem k Pos).isMatching_empty X)
      (fun ⟨P, hP, _⟩ => notMem_empty P hP), rest_empty]
  have hN : (bondedSystem k Pos).IsMatching X N := h.subset subset_union_left
  have hT := bondedSystem_pairSupport_disjoint hdisj h
  by_cases hJ : JoinsPairs X.bonds N
  · rw [bondedSystem_contract_of_joinsPairs hJ, Finsupp.sum_zero_index,
      bondedSystem_contract_of_joinsPairs (joinsPairs_mono subset_rfl subset_union_left hJ)]
  rw [bondedSystem_contract_of_isMatching hN hJ, Finsupp.sum_single_index (by rw [zero_smul]),
    one_smul]
  -- the positions of the pairs of `N'` lie outside `⋃N`
  have hout : ∀ P ∈ N', ∀ p ∈ P, p ∈ X.typed.positions \ pairSupport N := fun P hP p hp =>
    mem_sdiff.2 ⟨(h.1 P (mem_union_right _ hP)).2.1 p hp,
      fun hpN => disjoint_left.1 hT hpN (mem_pairSupport.2 ⟨P, hP, hp⟩)⟩
  by_cases hJ' : JoinsPairs X.bonds (N ∪ N')
  · rw [bondedSystem_contract_of_joinsPairs hJ']
    symm
    obtain ⟨P, hP, Q, hQ, hPQ, p, hp, q, hq, hb⟩ := hJ'
    rcases mem_union.1 hP with hP | hP <;> rcases mem_union.1 hQ with hQ | hQ
    · exact (hJ ⟨P, hP, Q, hQ, hPQ, p, hp, q, hq, hb⟩).elim
    · -- `q` lies in a pair of `N'` and is bonded to `p ∈ ⋃N`: it is retyped to `e`
      refine bondedSystem_contract_of_not_isMatching fun hm => ?_
      have he := typ_rest_of_bondedTo (hout Q hQ q hq)
        ⟨p, mem_pairSupport.2 ⟨P, hP, hp⟩, by rwa [Sym2.eq_swap]⟩
      exact typ_ne_e_of_mem_pair (hm.1 Q hQ) hq he
    · refine bondedSystem_contract_of_not_isMatching fun hm => ?_
      have he := typ_rest_of_bondedTo (hout P hP p hp) ⟨q, mem_pairSupport.2 ⟨Q, hQ, hq⟩, hb⟩
      exact typ_ne_e_of_mem_pair (hm.1 P hP) hp he
    · -- the bond joins two pairs of `N'`, and it survives the first contraction
      refine bondedSystem_contract_of_joinsPairs ⟨P, hP, Q, hQ, hPQ, p, hp, q, hq, ?_⟩
      refine mem_filter.2 ⟨hb, disjoint_left.2 fun x hx hxN => ?_⟩
      rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 hx) with rfl | rfl
      · exact (mem_sdiff.1 (hout P hP x hp)).2 hxN
      · exact (mem_sdiff.1 (hout Q hQ x hq)).2 hxN
  · -- no bond reaches from `N'` to `⋃N`, so `N'` is a matching of what `N` leaves
    have hkeep : ∀ P ∈ N', ∀ p ∈ P, (X.rest N).typed.typ p = X.typed.typ p := by
      intro P hP p hp
      refine typ_rest_of_not_bondedTo (mem_sdiff.1 (hout P hP p hp)).2 fun ⟨q, hq, hb⟩ => hJ' ?_
      obtain ⟨Q, hQ, hqQ⟩ := mem_pairSupport.1 hq
      exact ⟨P, mem_union_right _ hP, Q, mem_union_left _ hQ,
        fun hPQ => disjoint_left.1 hdisj hQ (hPQ ▸ hP), p, hp, q, hqQ, hb⟩
    have hm : (bondedSystem k Pos).IsMatching (X.rest N) N' := by
      refine ⟨fun P hP => ⟨(h.1 P (mem_union_right _ hP)).1, fun p hp => hout P hP p hp,
        fun p hp q hq hpq => ?_⟩, fun P hP Q hQ hPQ =>
          h.2 P (mem_union_right _ hP) Q (mem_union_right _ hQ) hPQ⟩
      change Compl ((X.rest N).typed.typ p) ((X.rest N).typed.typ q)
      rw [hkeep P hP p hp, hkeep P hP q hq]
      exact (h.1 P (mem_union_right _ hP)).2.2 p hp q hq hpq
    rw [bondedSystem_contract_of_isMatching h hJ', bondedSystem_contract_of_isMatching hm
      (fun h' => hJ' (joinsPairs_mono (filter_subset _ _) subset_union_right h')),
      rest_rest X hT]

/-- (R): a configuration on one position of each type, and `[a⁺, a⁻]` without bonds contracts to
the configuration on no position. -/
theorem bondedSystem_realised {p q : Pos} (hpq : p ≠ q) : (bondedSystem k Pos).Realised := by
  refine ⟨fun a => ⟨⟨TypedSet.single p a, ∅, fun _ h => absurd h (notMem_empty _)⟩, p, rfl,
    ite_eq_left rfl⟩, fun a b hab => ?_⟩
  let X : BondedSet WitnessType Pos :=
    ⟨(TypedSet.single p a).union (TypedSet.single q b), ∅, fun _ h => absurd h (notMem_empty _)⟩
  have hpX : p ∈ X.typed.positions := by simp [X, TypedSet.union, TypedSet.single]
  have hqX : q ∈ X.typed.positions := by simp [X, TypedSet.union, TypedSet.single]
  have hta : X.typed.typ p = a := by simp [X, TypedSet.union, TypedSet.single]
  have htb : X.typed.typ q = b := by simp [X, TypedSet.union, TypedSet.single, hpq.symm]
  refine ⟨X, p, q, hpq, (insert_eq p {q}).symm, hta, htb, ?_⟩
  rw [bondedSystem_contract_of_isMatching (isMatchingOf_pair hpq hpX hqX (by rwa [hta, htb]))
    fun ⟨_, _, _, _, _, _, _, _, _, hb⟩ => notMem_empty _ hb]
  exact Finsupp.single_ne_zero.2 one_ne_zero

/-- The configuration `[a⁺, a⁻, a⁺]` on the positions `p`, `q` and `r`, with a bond between `q`
and `r`. -/
def bondedPlusMinusPlus (p q r : Pos) : BondedSet WitnessType Pos :=
  ⟨(plusMinus p q).union (TypedSet.single r plus), {s(q, r)}, fun b hb x hx => by
    rw [mem_singleton.1 hb] at hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;>
      simp [plusMinus, TypedSet.union, TypedSet.single]⟩

/-- **Types are kept fails**: contracting `[a⁺, a⁻, a⁺]`, with a bond between its last two
positions, along the pair of its first two retypes the third position from `a⁺` to `e`. -/
theorem bondedSystem_contract_retypes {p q r : Pos} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (bondedSystem k Pos).contract (bondedPlusMinusPlus p q r) {s(p, q)} =
        Finsupp.single ((bondedPlusMinusPlus p q r).rest {s(p, q)}) 1 ∧
      ((bondedPlusMinusPlus p q r).rest {s(p, q)}).typed.positions = {r} ∧
      ((bondedPlusMinusPlus p q r).rest {s(p, q)}).typed.typ r = e ∧
      (bondedPlusMinusPlus p q r).typed.typ r = plus := by
  have hX : ∀ x, x ∈ (bondedPlusMinusPlus p q r).typed.positions ↔ x = p ∨ x = q ∨ x = r := by
    intro x
    simp [bondedPlusMinusPlus, plusMinus, TypedSet.union, TypedSet.single]
  have hN : (bondedSystem k Pos).IsMatching (bondedPlusMinusPlus p q r) {s(p, q)} := by
    refine isMatchingOf_pair hpq ((hX p).2 (Or.inl rfl)) ((hX q).2 (Or.inr (Or.inl rfl))) ?_
    simpa [bondedPlusMinusPlus, plusMinus, TypedSet.union, TypedSet.single, hpq.symm] using
      compl_plus_minus
  have hJ : ¬ JoinsPairs (bondedPlusMinusPlus p q r).bonds {s(p, q)} :=
    fun ⟨P, hP, Q, hQ, hPQ, _⟩ => hPQ (by rw [mem_singleton.1 hP, mem_singleton.1 hQ])
  have hT : pairSupport {s(p, q)} = {p, q} := by rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
  have hr : r ∈ (bondedPlusMinusPlus p q r).typed.positions \ pairSupport {s(p, q)} := by
    rw [hT, mem_sdiff, hX, mem_insert, mem_singleton]
    exact ⟨Or.inr (Or.inr rfl), by rintro (h | h) <;> [exact hpr h.symm; exact hqr h.symm]⟩
  refine ⟨bondedSystem_contract_of_isMatching hN hJ, ?_, ?_, ?_⟩
  · rw [positions_rest]
    ext x
    constructor
    · intro hx
      rw [hT, mem_sdiff, hX, mem_insert, mem_singleton] at hx
      rcases hx with ⟨h | h | h, h'⟩
      · exact absurd (Or.inl h) h'
      · exact absurd (Or.inr h) h'
      · exact mem_singleton.2 h
    · intro hx
      rw [mem_singleton.1 hx]
      exact hr
  · refine typ_rest_of_bondedTo hr ⟨q, ?_, ?_⟩
    · rw [hT]
      simp
    · simp [bondedPlusMinusPlus, Sym2.eq_swap]
  · simp [bondedPlusMinusPlus, plusMinus, TypedSet.union, TypedSet.single, hpr.symm, hqr.symm]

/-- With three distinct positions, the bonded system does not keep types: (C1) fails. -/
theorem bondedSystem_not_typesKept {p q r : Pos} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ (bondedSystem k Pos).TypesKept := by
  intro h1
  obtain ⟨hc, hpos, he, hplus⟩ := bondedSystem_contract_retypes (k := k) hpq hpr hqr
  have hN : (bondedSystem k Pos).IsMatching (bondedPlusMinusPlus p q r) {s(p, q)} := by
    by_contra hN
    rw [bondedSystem_contract_of_not_isMatching hN] at hc
    exact Finsupp.single_ne_zero.2 one_ne_zero hc.symm
  have := h1 hN ((bondedPlusMinusPlus p q r).rest {s(p, q)}) (by
    rw [hc, Finsupp.mem_support_single]
    exact ⟨rfl, one_ne_zero⟩) r (by rw [bondedSystem_positions, hpos]; exact mem_singleton_self r)
  rw [bondedSystem_typ, bondedSystem_typ, he, hplus] at this
  exact absurd this (by decide)

/-- **(C1) is independent of the other axioms** (Paper II (Algebra) at main 1bc4e5e9, Definition
3.1, ALG-013): with three distinct positions, the bonded system vanishes off matchings, so that
`Staged` is (C4) with `0` off matchings, and satisfies (C2), (C3), (C4), (U) and (R), but not
(C1). -/
theorem bondedSystem_axioms {p q r : Pos} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (bondedSystem k Pos).VanishesOffMatchings ∧ (bondedSystem k Pos).Natural ∧
      (bondedSystem k Pos).Local ∧ (bondedSystem k Pos).Staged ∧
      (bondedSystem k Pos).Unitary ∧ (bondedSystem k Pos).Realised ∧
      ¬ (bondedSystem k Pos).TypesKept :=
  ⟨bondedSystem_vanishesOffMatchings, bondedSystem_natural, bondedSystem_local,
    bondedSystem_staged, bondedSystem_unitary, bondedSystem_realised hpq,
    bondedSystem_not_typesKept hpq hpr hqr⟩

end System

end Contraction
