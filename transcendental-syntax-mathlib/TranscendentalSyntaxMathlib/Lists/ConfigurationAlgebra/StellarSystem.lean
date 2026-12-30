import TranscendentalSyntaxMathlib.ContractionSystems.PartialSystems
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.PositionMaps

/-!
# Stellar resolution as a contraction system

Paper I (Structure) at main 34894def, Lemma 4.5 (STR-048), *Stellar resolution is a contraction
system*, gives the data of a contraction system (Definition 4.2, STR-045):

1. the types are the expressions up to renaming, with complementarity and the symbol of a literal;
2. `Conf[S]` is the set of the labelled lists with the positions `S` up to variants fixing
   positions; the type of a position is its label, and `s_*` renumbers the positions;
3. the product puts two labelled lists side by side, the variables of the values of the second
   renamed apart from those of the first;
4. for a matching `N`, `C/N` contracts the values along `N` and keeps the labels, on the positions
   outside `⋃ N`.

Here a configuration on `S` is a labelled configuration on positions in `S` whose positions are all
of `S` (`StellarConfiguration`), and the operations are those of Paper II's labelled
configurations on positions (`PlacedLabelledConfiguration`), moved between types of positions
with the maps of `PositionMaps`: `s_*` is `map s`; the product of `C` and `C'` is
`C.map inl * C'.map inr`, Paper II's product on `S ⊕ S'`; and `C/N` is Paper II's contraction,
read on the positions outside `⋃ N` through `comap` (`contract_eq_some`, `contract_eq_none`).
`stellarSystem` collects the data with the laws that Definition 4.2 asks of them: transport along
the identity and along composites, the types under transport and product, and the product
natural, associative, commutative and unital. The axioms (C1)-(C4) are properties of the system
(`ContractionSystem.TypesKept` and the others), not part of its data.

The package declarations used are `pairSupport` and `mem_pairSupport`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `ContractionSystem`
with `ContractionSystem.mk` and the fields `Compl`, `typ`, `transport`, `mul` and `contract`, and
`Unmatched` (`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`); `Label` with
`Label.sym`, `Label.Complementary`, `Label.Complementary.symm`, `Label.Complementary.isSome_sym`
and `Label.Complementary.sym_eq`, and the labelled configurations, `PlacedLabelledConfiguration`
with the field `label`, and `positions`, `contract` and `positions_of_contract_eq_some`, and their
product and unit (`instMul`, `instOne`) with `positions_mul`, `label_mul_of_mem_left`,
`label_mul_of_mem_right`, `mul_assoc`, `mul_comm_of_disjoint` and `one_mul`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`); and
`PlacedLabelledConfiguration.map` with `positions_map`, `label_map_apply`, `map_refl`, `map_map`,
`map_one` and `map_mul`, and `PlacedLabelledConfiguration.comap` with `mem_positions_comap`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PositionMaps.lean`). No core declaration
is used.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification

universe u v

/-- The positions outside `⋃ N`, read as positions of `S`: Mathlib's
`Function.Embedding.subtype`, under a name that says which positions it embeds. -/
def Unmatched.embedding {S : Type v} (N : Finset (Sym2 S)) : Unmatched N ↪ S :=
  Function.Embedding.subtype _

/-- A position outside `⋃ N`, read as a position of `S`, is itself. -/
@[simp] theorem Unmatched.embedding_apply {S : Type v} (N : Finset (Sym2 S)) (r : Unmatched N) :
    Unmatched.embedding N r = r.1 := rfl

/-- A configuration of stellar resolution on the positions `S` (Paper I at main 34894def,
Lemma 4.5(2), STR-048): a labelled configuration on positions in `S`, that is, a labelled list
up to variants fixing positions, whose positions are all of `S`. -/
@[ext] structure StellarConfiguration (Symbol : Type u) (S : Type v) where
  /-- The labelled configuration. -/
  config : PlacedLabelledConfiguration Symbol S
  /-- Every element of `S` is a position. -/
  mem_positions : ∀ p, p ∈ config.positions

namespace StellarConfiguration

variable {Symbol : Type u} {S S' S'' T T' : Type v}

/-! ## Renumbering -/

/-- `s_*` (Paper I, Lemma 4.5(2)): the configuration renumbered along a bijection `s`. -/
noncomputable def transport (s : S ≃ T) (C : StellarConfiguration Symbol S) :
    StellarConfiguration Symbol T where
  config := C.config.map s.toEmbedding
  mem_positions q := by
    rw [PlacedLabelledConfiguration.positions_map, Finset.mem_map]
    exact ⟨s.symm q, C.mem_positions _, s.apply_symm_apply q⟩

/-- The labelled configuration of `s_* C` is that of `C` moved along `s`. -/
@[simp] theorem transport_config (s : S ≃ T) (C : StellarConfiguration Symbol S) :
    (C.transport s).config = C.config.map s.toEmbedding := rfl

/-- Renumbering along the identity changes nothing. -/
theorem transport_refl (C : StellarConfiguration Symbol S) : C.transport (Equiv.refl S) = C := by
  ext1
  rw [transport_config, Equiv.refl_toEmbedding, PlacedLabelledConfiguration.map_refl]

/-- Renumbering along `s` and then along `s'` is renumbering along their composite. -/
theorem transport_trans (s : S ≃ S') (s' : S' ≃ S'') (C : StellarConfiguration Symbol S) :
    C.transport (s.trans s') = (C.transport s).transport s' := by
  ext1
  simp only [transport_config, Equiv.trans_toEmbedding, PlacedLabelledConfiguration.map_map]

/-- The types of `s_* C` are those of `C` read through `s⁻¹`. -/
theorem label_transport (s : S ≃ T) (C : StellarConfiguration Symbol S) :
    (C.transport s).config.label = C.config.label ∘ s.symm := by
  funext q
  have h := PlacedLabelledConfiguration.label_map_apply s.toEmbedding C.config (s.symm q)
  rw [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at h
  exact h

/-! ## The product and the unit -/

/-- Two labelled configurations moved along the two tags of `S ⊕ S'` have disjoint positions. -/
theorem disjoint_positions_inl_inr (C : PlacedLabelledConfiguration Symbol S)
    (C' : PlacedLabelledConfiguration Symbol S') :
    Disjoint (C.map Function.Embedding.inl).positions
      (C'.map Function.Embedding.inr).positions := by
  rw [PlacedLabelledConfiguration.positions_map, PlacedLabelledConfiguration.positions_map,
    Finset.disjoint_left]
  rintro _ ha hb
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hb
  exact Sum.inr_ne_inl hb

/-- The unit (Paper I, Definition 4.2(3)): the empty labelled list, on no positions. -/
def one : StellarConfiguration Symbol PEmpty.{v + 1} where
  config := 1
  mem_positions p := p.elim

/-- The labelled configuration of the unit is Paper II's unit. -/
@[simp] theorem one_config : (one : StellarConfiguration Symbol PEmpty.{v + 1}).config = 1 := rfl

section Product

open scoped Classical

/- Inside this section every decidable equality is `Classical.decEq`, also on sums: instance
search then never takes a sum apart, so the products of nested sums carry the same instances
in the definitions and in the proofs. Only the bodies of `mul` and `contract` keep it: the
lemmas that state them (`mul_config`, `contract_eq_some`, `contract_eq_none`) hold for every
decidable equality. -/
attribute [local instance 2000] Classical.decEq

/-- The product (Paper I, Lemma 4.5(3)): the two labelled lists side by side on `S ⊕ S'`, the
first through the first tag and the second through the second, with the variables of the values
of the second renamed apart from those of the first (Paper II's product). -/
noncomputable def mul (C : StellarConfiguration Symbol S) (C' : StellarConfiguration Symbol S') :
    StellarConfiguration Symbol (S ⊕ S') where
  config := C.config.map Function.Embedding.inl * C'.config.map Function.Embedding.inr
  mem_positions p := by
    rw [PlacedLabelledConfiguration.positions_mul, Finset.mem_union,
      PlacedLabelledConfiguration.positions_map, PlacedLabelledConfiguration.positions_map]
    rcases p with p | p
    · exact Or.inl (Finset.mem_map_of_mem _ (C.mem_positions p))
    · exact Or.inr (Finset.mem_map_of_mem _ (C'.mem_positions p))

/-- The labelled configuration of a product is Paper II's product of the two factors moved along
the two tags, for every decidable equality on `S ⊕ S'`. -/
@[simp] theorem mul_config [inst : DecidableEq (S ⊕ S')] (C : StellarConfiguration Symbol S)
    (C' : StellarConfiguration Symbol S') :
    (C.mul C').config =
      C.config.map Function.Embedding.inl * C'.config.map Function.Embedding.inr := by
  obtain rfl : inst = Classical.decEq _ := Subsingleton.elim _ _
  rfl

/-- The types of a product are those of the first factor through the first tag and those of the
second through the second. -/
theorem label_mul (C : StellarConfiguration Symbol S) (C' : StellarConfiguration Symbol S') :
    (C.mul C').config.label = Sum.elim C.config.label C'.config.label := by
  funext p
  rcases p with p | p
  · have hp : (Sum.inl p : S ⊕ S') ∈
        (C.config.map (Function.Embedding.inl : S ↪ S ⊕ S')).positions := by
      rw [PlacedLabelledConfiguration.positions_map]
      exact Finset.mem_map_of_mem _ (C.mem_positions p)
    rw [mul_config, PlacedLabelledConfiguration.label_mul_of_mem_left hp]
    exact PlacedLabelledConfiguration.label_map_apply _ C.config p
  · have hp : (Sum.inr p : S ⊕ S') ∈
        (C'.config.map (Function.Embedding.inr : S' ↪ S ⊕ S')).positions := by
      rw [PlacedLabelledConfiguration.positions_map]
      exact Finset.mem_map_of_mem _ (C'.mem_positions p)
    rw [mul_config, PlacedLabelledConfiguration.label_mul_of_mem_right
      (Finset.disjoint_right.1 (disjoint_positions_inl_inr C.config C'.config) hp)]
    exact PlacedLabelledConfiguration.label_map_apply _ C'.config p

/-- The product is natural: renumbering a product along `s ⊕ s'` is the product of the
renumbered factors. -/
theorem transport_mul (s : S ≃ T) (s' : S' ≃ T') (C : StellarConfiguration Symbol S)
    (C' : StellarConfiguration Symbol S') :
    (C.mul C').transport (s.sumCongr s') = (C.transport s).mul (C'.transport s') := by
  ext1
  simp only [transport_config, mul_config, PlacedLabelledConfiguration.map_mul,
    PlacedLabelledConfiguration.map_map]
  rfl

/-- The product is associative, up to the bijection that moves the tags. -/
theorem mul_assoc (C : StellarConfiguration Symbol S) (C' : StellarConfiguration Symbol S')
    (C'' : StellarConfiguration Symbol S'') :
    ((C.mul C').mul C'').transport (Equiv.sumAssoc S S' S'') = C.mul (C'.mul C'') := by
  ext1
  simp only [transport_config, mul_config, PlacedLabelledConfiguration.map_mul,
    PlacedLabelledConfiguration.map_map, PlacedLabelledConfiguration.mul_assoc]
  rfl

/-- The product is commutative, up to the bijection that swaps the tags. -/
theorem mul_comm (C : StellarConfiguration Symbol S) (C' : StellarConfiguration Symbol S') :
    (C.mul C').transport (Equiv.sumComm S S') = C'.mul C := by
  ext1
  simp only [transport_config, mul_config, PlacedLabelledConfiguration.map_mul,
    PlacedLabelledConfiguration.map_map]
  exact PlacedLabelledConfiguration.mul_comm_of_disjoint
    (disjoint_positions_inl_inr C'.config C.config).symm

/-- The empty labelled list is a unit for the product, up to the bijection that drops the empty
tag. -/
theorem one_mul (C : StellarConfiguration Symbol S) :
    (one.mul C).transport (Equiv.emptySum PEmpty.{v + 1} S) = C := by
  ext1
  simp only [transport_config, mul_config, one_config, PlacedLabelledConfiguration.map_one,
    PlacedLabelledConfiguration.map_map, PlacedLabelledConfiguration.one_mul]
  exact PlacedLabelledConfiguration.map_refl C.config

/-! ## Contraction -/

/-- Every position outside `⋃ N` is a position of Paper II's contraction of a configuration
along `N`, for every decidable equality on `S`. -/
theorem mem_positions_of_contract_eq_some [DecidableEq S] {C : StellarConfiguration Symbol S}
    {N : Finset (Sym2 S)} {D : PlacedLabelledConfiguration Symbol S}
    (h : C.config.contract N = some D) (r : Unmatched N) : r.1 ∈ D.positions := by
  rw [PlacedLabelledConfiguration.positions_of_contract_eq_some h, Finset.mem_sdiff,
    mem_pairSupport]
  exact ⟨C.mem_positions _, fun ⟨t, ht, hr⟩ => r.2 t ht hr⟩

/-- `C/N` (Paper I, Lemma 4.5(4)): Paper II's contraction of the labelled configuration along `N`,
undefined when the equations of the pairs have no unifier, read on the positions outside `⋃ N`.
The test in the definition only makes the reading well typed: it always holds
(`mem_positions_of_contract_eq_some`). -/
noncomputable def contract (C : StellarConfiguration Symbol S) (N : Finset (Sym2 S)) :
    Option (StellarConfiguration Symbol (Unmatched N)) :=
  (C.config.contract N).bind fun D =>
    if h : ∀ r : Unmatched N, r.1 ∈ D.positions then
      some ⟨D.comap (Unmatched.embedding N), fun r =>
        PlacedLabelledConfiguration.mem_positions_comap.2 (h r)⟩
    else none

/-- `C/N` is undefined when Paper II's contraction is, for every decidable equality on `S`. -/
theorem contract_eq_none [inst : DecidableEq S] {C : StellarConfiguration Symbol S}
    {N : Finset (Sym2 S)} (h : C.config.contract N = none) : C.contract N = none := by
  obtain rfl : inst = Classical.decEq S := Subsingleton.elim _ _
  rw [contract, h, Option.bind_none]

/-- When Paper II's contraction of `C` along `N` is `D`, `C/N` is `D` read on the positions
outside `⋃ N`, for every decidable equality on `S`. -/
theorem contract_eq_some [inst : DecidableEq S] {C : StellarConfiguration Symbol S}
    {N : Finset (Sym2 S)} {D : PlacedLabelledConfiguration Symbol S}
    (h : C.config.contract N = some D) :
    C.contract N = some ⟨D.comap (Unmatched.embedding N), fun r =>
      PlacedLabelledConfiguration.mem_positions_comap.2
        (mem_positions_of_contract_eq_some h r)⟩ := by
  obtain rfl : inst = Classical.decEq S := Subsingleton.elim _ _
  rw [contract, h, Option.bind_some, dite_eq_left (mem_positions_of_contract_eq_some h)]

end Product

end StellarConfiguration

/-- **Stellar resolution as a contraction system** (Paper I at main 34894def, Lemma 4.5(1)-(4),
STR-048, with the data and laws of Definition 4.2, STR-045): the types are the expressions up to
renaming (`Label`), with the complementarity of literals and the symbol of a literal; a
configuration on `S` is a labelled configuration whose positions are all of `S`
(`StellarConfiguration`), with its labels as types; `s_*` renumbers the positions; the product
puts two labelled lists side by side, renamed apart; and `C/N` is Paper II's contraction, read on
the positions outside `⋃ N`. -/
noncomputable def stellarSystem (Symbol : Type u) :
    ContractionSystem Symbol (Label Symbol) (StellarConfiguration.{u, v} Symbol) where
  Compl := Label.Complementary
  compl_symm _ _ h := h.symm
  sym := Label.sym
  isSome_sym _ _ h := h.isSome_sym
  sym_eq _ _ h := h.sym_eq
  typ C := C.config.label
  transport := StellarConfiguration.transport
  transport_refl := StellarConfiguration.transport_refl
  transport_trans := StellarConfiguration.transport_trans
  typ_transport := StellarConfiguration.label_transport
  mul := StellarConfiguration.mul
  typ_mul := StellarConfiguration.label_mul
  transport_mul := StellarConfiguration.transport_mul
  one := StellarConfiguration.one
  mul_assoc := StellarConfiguration.mul_assoc
  mul_comm := StellarConfiguration.mul_comm
  one_mul := StellarConfiguration.one_mul
  contract := StellarConfiguration.contract

variable {Symbol : Type u} {S T : Type v}

/-- The types of stellar resolution are the labels. -/
@[simp] theorem stellarSystem_typ (C : StellarConfiguration Symbol S) :
    (stellarSystem Symbol).typ C = C.config.label := rfl

/-- `s_*` in stellar resolution is `StellarConfiguration.transport`. -/
@[simp] theorem stellarSystem_transport (s : S ≃ T) (C : StellarConfiguration Symbol S) :
    (stellarSystem Symbol).transport s C = C.transport s := rfl

/-- The product of stellar resolution is `StellarConfiguration.mul`. -/
@[simp] theorem stellarSystem_mul (C : StellarConfiguration Symbol S)
    (C' : StellarConfiguration Symbol T) : (stellarSystem Symbol).mul C C' = C.mul C' := rfl

/-- The contraction of stellar resolution is `StellarConfiguration.contract`. -/
@[simp] theorem stellarSystem_contract (C : StellarConfiguration Symbol S) (N : Finset (Sym2 S)) :
    (stellarSystem Symbol).contract C N = C.contract N := rfl

/-- Complementarity in stellar resolution is that of labels. -/
@[simp] theorem stellarSystem_compl :
    (stellarSystem.{u, v} Symbol).Compl = Label.Complementary := rfl

end Contraction
