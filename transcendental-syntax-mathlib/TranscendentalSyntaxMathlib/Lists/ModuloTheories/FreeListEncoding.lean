import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ListContractionSystem
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.FreeLists

/-!
# Ranked lists modulo the free theory, encoded as lists on positions

Paper II (Algebra) at main c21fa109 ends Corollary 3.54(2) (*Property (F) and the kinds of
unification*, ALG-196) with the free theory, whose indicator rule gives, on ranked lists, the
contraction of Proposition 3.17(2). The library builds that contraction on the core's `Term`
(`listSystem`), and the indicator system on ranked lists modulo a theory
(`IndicatorSystem.lean`), which `FreeLists.lean` computes for the free theory. This module
relates the two by the core's encoding of ranked terms as terms (`RankedTerm.encode`), for any
symbol `nil` at the end of each list of arguments. It writes `f` as `(f, nil)` and `f(t)` as
`(f, (t, nil))`, where Section 3.6 writes `f` and `(f, t)`, and agrees with Section 3.6 on terms
whose applications all have two or more arguments; so ranked lists are read as lists through an
encoding that differs from Section 3.6's for constants and single arguments:

* the encoding of a ranked item is a term when it has no head, and otherwise the literal of its
  head, with the encoding of its argument (`RankedItem.encode`); it is injective
  (`RankedItem.encode_injective`) and commutes with substitutions (`RankedItem.encode_subst`);
* the encoding of a ranked list keeps its positions (`RankedList.encode`), and the equations of
  its pairs are the encodings of those of the ranked list (`RankedList.equations_encode`);
* modulo the free theory, variants are encoded as variants (`RankedList.VariantMod.encode`), so
  the encoding passes to configurations (`RankedConfiguration.encode`), where it is injective
  (`RankedConfiguration.encode_injective`);
* along pairs on its positions, the encoding takes the contraction of a configuration by the
  indicator system of the free theory to its contraction in `listSystem`, over a field of
  characteristic `0` and a signature with infinitely many constants
  (`RankedConfiguration.free_indicatorContract_encode`): both are `0` when the equations of the
  pairs have no solution, and otherwise the list of the other positions instantiated by a
  principal unifier, whose encoding is a principal solution of the encoded equations
  (`RankedTerm.principal_encodeSubst`).

Uses, from the core: from `Interactions/Literals.lean`, `Item` with `term`, `literal`, `term.injEq`,
`literal.injEq`, `subst` and `rename`, and `Literal.mk.injEq` and `Literal.subst`; from
`Sources/RankedTerms.lean`, `RankedTerm` with `var`, `subst`, `encode`, `encode_injective`,
`encode_subst`, `encodeSubst`, `encodeSystem`, `principal_encodeSubst` and `solvable_iff`. From this
package: from `ContractionSystems/ContractionSystem.lean`, `pairSupport` and, in
`LinearContractionSystem`, `contract`; from `EquationalTheories/Theories.lean`, in
`EquationalTheory`, `Eqv.refl`; from `EquationalTheories/FreeTheory.lean`, in `EquationalTheory`,
`free` and `free_eqv_iff_eq`; from `Lists/ConfigurationAlgebra/Matching.lean`, `Item.arg`; from
`Lists/ConfigurationAlgebra/PlacedConfiguration.lean`, `PlacedList` with `positions` and `Variant`,
and `PlacedConfiguration` with `mk`; from `Lists/ConfigurationAlgebra/PlacedContraction.lean`, in
`PlacedList`, `equations`, `contractWith`, `contractRep_of_principal` and
`contractRep_of_not_solvable`, and, in `PlacedConfiguration`, `contract_mk`; from
`Lists/ConfigurationAlgebra/ListContractionSystem.lean`, `listSystem`, `listSystem_contract`,
`optionSingle_none` and `optionSingle_some`; from `RankedLists.lean`, `RankedItem` with `head` and
`arg`, and `RankedList` with `positions`, `item`, `Ranked`, `VariantMod`, `subst` and `sdiff`; from
`Configurations.lean`, `RankedConfiguration` with `mk`, `ind`, `mk_eq_mk`, `positions`,
`positions_mk` and `inst`; from `IndicatorSystem.lean`, `RankedList.equations` and, in
`RankedConfiguration`, `indicatorContract`; from `FreeLists.lean`, in `RankedConfiguration`,
`free_indicatorContract_eq_zero_or_single`.

From Mathlib, the main notions only: `Finsupp.mapDomain`, `Sym2`, `Function.Injective` and
`CharZero`.
-/

namespace Contraction

open TranscendentalSyntax

universe u v

variable {Symbol : Type u} {ar : Symbol → ℕ} {k : Type*} [Field k] {Pos : Type v}

namespace RankedItem

/-- The encoding of a ranked item: a term for no head, and otherwise the literal of the head,
with the encoding of the argument. -/
def encode (nil : Symbol) : RankedItem Symbol → Item Symbol
  | ⟨none, a⟩ => .term (RankedTerm.encode nil a)
  | ⟨some (s, f), a⟩ => .literal ⟨s, f, RankedTerm.encode nil a⟩

/-- The argument of an encoded item is the encoding of the argument. -/
theorem arg_encode (nil : Symbol) (x : RankedItem Symbol) :
    Item.arg (x.encode nil) = RankedTerm.encode nil x.arg := by
  rcases x with ⟨_ | ⟨s, f⟩, a⟩ <;> rfl

/-- The encoding of items is injective, as the core's encoding of ranked terms is
(`RankedTerm.encode_injective`). -/
theorem encode_injective (nil : Symbol) {x y : RankedItem Symbol}
    (h : x.encode nil = y.encode nil) : x = y := by
  rcases x with ⟨_ | ⟨s, f⟩, a⟩ <;> rcases y with ⟨_ | ⟨s', f'⟩, b⟩ <;>
    simp only [RankedItem.encode, Item.term.injEq, Item.literal.injEq, Literal.mk.injEq,
      reduceCtorEq] at h
  · rw [RankedTerm.encode_injective nil h]
  · obtain ⟨rfl, rfl, h⟩ := h
    rw [RankedTerm.encode_injective nil h]

/-- Encoding the instance of an item under `θ` gives the instance of its encoding under the
encoding of `θ` (`RankedTerm.encode_subst`). -/
theorem encode_subst (nil : Symbol) (θ : ℕ → RankedTerm Symbol) (x : RankedItem Symbol) :
    RankedItem.encode nil ⟨x.head, RankedTerm.subst θ x.arg⟩ =
      (x.encode nil).subst (RankedTerm.encodeSubst nil θ) := by
  rcases x with ⟨_ | ⟨s, f⟩, a⟩ <;>
    simp only [RankedItem.encode, Item.subst, Literal.subst, RankedTerm.encode_subst]

end RankedItem

namespace RankedList

/-- The encoding of a ranked list: the same positions, with the encoding of the item at each. -/
def encode (nil : Symbol) (L : RankedList Symbol Pos) : PlacedList Symbol Pos :=
  ⟨L.positions, fun p => (L.item p).encode nil⟩

/-- The encoding of a ranked list keeps its positions. -/
@[simp] theorem positions_encode (nil : Symbol) (L : RankedList Symbol Pos) :
    (L.encode nil).positions = L.positions :=
  rfl

/-- The equations of the pairs of an encoded list are the encodings of the equations of the
pairs of the ranked list (`RankedTerm.encodeSystem`). -/
theorem equations_encode (nil : Symbol) (L : RankedList Symbol Pos) (N : Finset (Sym2 Pos)) :
    (L.encode nil).equations N = RankedTerm.encodeSystem nil (L.equations N) := by
  simp only [PlacedList.equations, RankedList.equations, RankedTerm.encodeSystem, List.map_map]
  congr 1
  funext P
  exact Prod.ext (RankedItem.arg_encode nil _) (RankedItem.arg_encode nil _)

/-- Modulo the free theory, a variant of a ranked list is encoded as a variant of its encoding:
equality modulo the free theory is syntactic (`EquationalTheory.free_eqv_iff_eq`), and the
encoding commutes with renamings (`RankedItem.encode_subst`). -/
theorem VariantMod.encode {L L' : RankedList Symbol Pos}
    (h : L.VariantMod (EquationalTheory.free Symbol ar) L') (nil : Symbol) :
    (L.encode nil).Variant (L'.encode nil) := by
  obtain ⟨hpos, σ, hσ⟩ := h
  refine ⟨hpos, σ, fun p hp => ?_⟩
  obtain ⟨hh, he⟩ := hσ p hp
  have hx : L'.item p =
      ⟨(L.item p).head, RankedTerm.subst (fun x => .var (σ x)) (L.item p).arg⟩ := by
    rw [← hh, ← EquationalTheory.free_eqv_iff_eq.1 he]
  show (L'.item p).encode nil = ((L.item p).encode nil).rename σ
  rw [hx, RankedItem.encode_subst]
  rfl

end RankedList

namespace RankedConfiguration

/-- The encoding of a configuration of ranked lists modulo the free theory: the configuration of
the encoding of any of its lists (`RankedList.VariantMod.encode`). -/
def encode (nil : Symbol) (C : RankedConfiguration (EquationalTheory.free Symbol ar) Pos) :
    PlacedConfiguration Symbol Pos :=
  Quotient.liftOn C (fun L => PlacedConfiguration.mk (L.1.encode nil)) fun _ _ h =>
    Quotient.sound (RankedList.VariantMod.encode h nil)

/-- The encoding of the configuration of a ranked list is the configuration of its encoding. -/
@[simp] theorem encode_mk (nil : Symbol) (L : RankedList Symbol Pos) (hL : L.Ranked ar) :
    (mk L hL : RankedConfiguration (EquationalTheory.free Symbol ar) Pos).encode nil =
      PlacedConfiguration.mk (L.encode nil) :=
  rfl

/-- The encoding of configurations is injective: encoded variants come from variants modulo the
free theory, as the encoding of items is injective (`RankedItem.encode_injective`). -/
theorem encode_injective (nil : Symbol) :
    Function.Injective (RankedConfiguration.encode (ar := ar) (Pos := Pos) nil) := by
  intro C C' h
  induction C using RankedConfiguration.ind with
  | h L hL =>
    induction C' using RankedConfiguration.ind with
    | h L' hL' =>
      rw [encode_mk, encode_mk] at h
      obtain ⟨hpos, σ, hσ⟩ := Quotient.exact h
      refine mk_eq_mk.2 ⟨hpos, σ, fun p hp => ?_⟩
      have hx := RankedItem.encode_injective nil
        ((hσ p hp).trans (RankedItem.encode_subst nil (fun x => .var (σ x)) (L.item p)).symm)
      rw [hx]
      exact ⟨rfl, EquationalTheory.Eqv.refl _⟩

variable [DecidableEq Pos]

/-- **Corollary 3.54(2)**, its last sentence, for the indicator system of the free theory (Paper
II at main c21fa109, ALG-196): over a field of characteristic `0` and a signature with infinitely
many constants, the encoding takes the contraction of a configuration of ranked lists by the
indicator system of the free theory, along pairs on its positions, to its contraction in
`listSystem`, the contraction of Proposition 3.17(2). Both are `0` when the equations of the
pairs have no solution (`RankedTerm.solvable_iff`), and otherwise the list of the other positions
instantiated by a principal unifier, whose encoding is a principal solution of the encoded
equations (`RankedTerm.principal_encodeSubst`). -/
theorem free_indicatorContract_encode [CharZero k] (hc : {c : Symbol | ar c = 0}.Infinite)
    (nil : Symbol) (C : RankedConfiguration (EquationalTheory.free Symbol ar) Pos)
    {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ C.positions) :
    (indicatorContract (EquationalTheory.free Symbol ar) k C N).mapDomain
        (RankedConfiguration.encode nil) =
      (listSystem k Symbol Pos).contract (C.encode nil) N := by
  induction C using RankedConfiguration.ind with
  | h M hM =>
    rw [positions_mk] at hN
    rw [encode_mk, listSystem_contract, PlacedConfiguration.contract_mk]
    rcases free_indicatorContract_eq_zero_or_single (k := k) hc hM hN with
      ⟨hns, h0⟩ | ⟨θ, hθ, h1⟩
    · rw [h0, Finsupp.mapDomain_zero, PlacedList.contractRep_of_not_solvable, optionSingle_none]
      rw [RankedList.equations_encode, RankedTerm.solvable_iff]
      exact hns
    · have hθ' := RankedTerm.principal_encodeSubst nil hθ
      rw [← RankedList.equations_encode] at hθ'
      rw [h1, Finsupp.mapDomain_single, PlacedList.contractRep_of_principal hN hθ',
        optionSingle_some, inst, encode_mk]
      simp only [RankedList.encode, RankedList.subst, RankedList.sdiff, PlacedList.contractWith,
        RankedItem.encode_subst]

end RankedConfiguration

end Contraction
