import TranscendentalSyntaxMathlib.ContractionSystems.Realisation
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledLists
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.StellarSystem

/-!
# Stellar resolution satisfies the axioms of contraction systems

Paper I (Structure) at main 34894def, Lemma 4.5 (STR-048), *Stellar resolution is a contraction
system*: the data of `stellarSystem` satisfy (C1)–(C4) and (R), no type is complementary to
itself, and the functor `E : R_c → R_k` that sends a labelled list to its class and a morphism to
its bijection is full, faithful and surjective on objects (`stellarSystem_isContractionSystem`).

The readings are those of `stellarSystem`: the finite sets of positions are finite types, the
disjoint union is `⊕` and the empty set `PEmpty`, and the positions outside `⋃ N` are the
subtype `Unmatched N`; `s_*` moves a labelled configuration along `s` (`map`), the product puts
the two factors side by side through the two tags, and `C/N` reads Paper II's contraction back on
`Unmatched N` (`comap`), with "undefined" read as `none`. The axioms hold up to the canonical
identifications `Unmatched.emptyEquiv`, `Unmatched.unionEquiv` and `Unmatched.inlEquiv`. The
groupoid `R_c` is read on finite types of positions: an object is a finite type `S` with a
labelled list whose positions are all of `S` (`StellarList`). The last sentence is also in the
package on positions in one type, with `R_k` the configurations of Paper II's linear contraction
system of labelled configurations (`Contraction.toConfigurations`).

(C1), (C3) and (C4) come from Paper II's laws for labelled configurations on positions in one type
(`PlacedLabelledConfiguration.label_of_contract_eq_some`, `contract_mul`, `contract_empty` and
`contract_union`), and (C2) from `PlacedLabelledConfiguration.map_contract`, which moves a
contraction along an embedding of positions; all are moved to finite types of positions with `map`
and `comap`. The paper's proof takes (C2) from Lemma 3.13 (*Transport*) and (C3) from Lemma 2.8
(*Locality*); this proof uses neither, so it does not depend on Lemma 3.13. (C4) rests on Fact 2.4
(*Staged unification*) through Paper II's `contract_union`, as in the paper.

* `StellarConfiguration.label_contract`: (C1).
* `StellarConfiguration.contract_transport`: (C2).
* `StellarConfiguration.contract_mul`: (C3).
* `StellarConfiguration.contract_empty`, `StellarConfiguration.contract_union`: (C4).
* `stellarSystem_realisedOn`: (R).
* `stellarSystem_not_compl_self`: no type is complementary to itself.
* `StellarList`, `StellarList.Hom`: the groupoid `R_c`; `StellarList.toConfigurations`: the
  functor `E`, full and faithful (`StellarList.toConfigurationsFullyFaithful`) and surjective on
  objects (`StellarList.toConfigurations_surjective`).

The package declarations used are `pairSupport` and `mem_pairSupport`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); the fields `Compl`,
`typ`, `transport` and `contract` of `ContractionSystem`, the laws `TypesKept`, `Natural`, `Local`
and `Staged` with `IsMatching`, `Configurations` with `Configurations.mk` and the fields `S`,
`finite` and `C`, `ConfigurationHom.mk` with the fields `toEquiv` and `transport_eq`,
`instGroupoidConfigurations` and `hom_ext`, `sym2Equiv`, and `Unmatched` with `Unmatched.mapEquiv`,
`Unmatched.mapEquiv_apply_val`, `Unmatched.emptyEquiv`, `Unmatched.unionEquiv`, `Unmatched.inl`,
`Unmatched.inlEquiv`, `Unmatched.lift` and `Unmatched.lift_apply`
(`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`);
`ContractionSystem.RealisedOn` and `ContractionSystem.RealisedZeroOn`
(`TranscendentalSyntaxMathlib/ContractionSystems/Realisation.lean`); `Item.rename_id`,
`Item.rename_perm_symm` and `Item.rename_rename`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Configuration.lean`);
`PlacedLabelledConfiguration.single` with `positions_single`, `label_single` and
`contract_single_mul_single_isSome`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledContractionSystem.lean`);
`PlacedLabelledList.label_toConfiguration_of_mem`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledLists.lean`); `PlacedConfiguration`
with `PlacedConfiguration.mk` and `PlacedConfiguration.mk_eq_mk`, and `PlacedList.Variant`,
`PlacedList.item` and `PlacedList.positions`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`); `Item.Renaming`
with `Item.Renaming.refl`, `Item.Renaming.symm` and `Item.Renaming.trans`, `Label` with `Label.mk`,
`Label.ind`, `Label.mk_eq_mk` and `Label.Complementary`, the labelled configurations,
`PlacedLabelledConfiguration` with the fields `values` and `label`, and `positions`, `contract`,
`contract_empty`, `contract_mul`, `contract_union`, `positions_of_contract_eq_some` and
`label_of_contract_eq_some`, and their product (`instMul`) with `positions_mul`,
`label_mul_of_mem_left` and `label_mul_of_mem_right`, and `PlacedLabelledList` with the fields
`values` and `label`, `PlacedLabelledList.toConfiguration` and
`PlacedLabelledList.exists_toConfiguration_eq`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`);
`PlacedList.map` with `PlacedList.positions_map` and `PlacedList.item_map_apply`,
`PlacedConfiguration.map_mk`, `pairSupport_map`, `PlacedLabelledConfiguration.map` with
`positions_map`, `label_map_apply`, `map_refl`, `map_map`, `map_mul`, `map_contract` and
`map_comap`, `PlacedLabelledConfiguration.comap` with `mem_positions_comap`, `comap_refl`,
`comap_mul` and `comap_contract`, `map_comap_comm` and `ext_of_eqOn`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PositionMaps.lean`); and
`StellarConfiguration` with `StellarConfiguration.mk`, `StellarConfiguration.ext` and the fields
`config` and `mem_positions`, `transport` with `transport_config`, `mul` with `mul_config`,
`disjoint_positions_inl_inr`, `contract` with `contract_eq_some`, `contract_eq_none` and
`mem_positions_of_contract_eq_some`, `Unmatched.embedding` with `Unmatched.embedding_apply`, and
`stellarSystem` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/StellarSystem.lean`). The
core declarations used are `Item`, `Item.literal` and `Item.rename`, and `Literal`,
`Literal.Complementary` and `Literal.not_complementary_self`
(`TranscendentalSyntax/Interactions/Literals.lean`).
-/

namespace Contraction

open TranscendentalSyntax CategoryTheory

open scoped Classical

universe u v

variable {Symbol : Type u}

namespace StellarConfiguration

variable {S S' T : Type v}

/-- `C/N` is `some` of Paper II's contraction read on the positions outside `⋃ N`. -/
theorem exists_contract_eq_some [DecidableEq S] {C : StellarConfiguration Symbol S}
    {N : Finset (Sym2 S)} {D : PlacedLabelledConfiguration Symbol S}
    (h : C.config.contract N = some D) :
    ∃ D' : StellarConfiguration Symbol (Unmatched N),
      C.contract N = some D' ∧ D'.config = D.comap (Unmatched.embedding N) :=
  ⟨_, contract_eq_some h, rfl⟩

/-- **(C1)** for stellar resolution (Paper I at main 34894def, Lemma 4.5, STR-048): a contraction
keeps the labels of the positions outside the pairs. -/
theorem label_contract {C : StellarConfiguration Symbol S} {N : Finset (Sym2 S)}
    {D : StellarConfiguration Symbol (Unmatched N)} (hD : C.contract N = some D) :
    D.config.label = C.config.label ∘ Subtype.val := by
  rcases h : C.config.contract N with _ | E
  · rw [contract_eq_none h] at hD
    exact (Option.some_ne_none D hD.symm).elim
  · obtain ⟨D', hD', hE⟩ := exists_contract_eq_some h
    obtain rfl := Option.some_injective _ (hD.symm.trans hD')
    funext r
    rw [hE]
    exact PlacedLabelledConfiguration.label_of_contract_eq_some h
      (mem_positions_of_contract_eq_some h r)

/-- **(C2)** for stellar resolution (Paper I at main 34894def, Lemma 4.5, STR-048): renumbering
the positions along a bijection `s` commutes with contraction, the positions outside the pairs
renumbered along `s`. -/
theorem contract_transport (s : S ≃ T) (C : StellarConfiguration Symbol S)
    (N : Finset (Sym2 S)) :
    (C.transport s).contract (N.map (sym2Equiv s).toEmbedding) =
      (C.contract N).map (·.transport (Unmatched.mapEquiv s N)) := by
  have hm := PlacedLabelledConfiguration.map_contract s.toEmbedding C.config N
  have hN : N.map (sym2Equiv s).toEmbedding = N.map s.toEmbedding.sym2Map := rfl
  rcases h : C.config.contract N with _ | E
  · rw [h, Option.map_none] at hm
    rw [contract_eq_none h, Option.map_none]
    exact contract_eq_none (by rw [transport_config, hN]; exact hm)
  · rw [h, Option.map_some] at hm
    have h' : (C.transport s).config.contract (N.map (sym2Equiv s).toEmbedding) =
        some (E.map s.toEmbedding) := by
      rw [transport_config, hN, hm]
    obtain ⟨D, hD, hDE⟩ := exists_contract_eq_some h
    obtain ⟨D', hD', hDE'⟩ := exists_contract_eq_some h'
    rw [hD, hD', Option.map_some]
    refine congrArg some (StellarConfiguration.ext ?_)
    rw [hDE', transport_config, hDE]
    refine (PlacedLabelledConfiguration.map_comap_comm (i := Unmatched.embedding N)
      (k := (Unmatched.mapEquiv s N).toEmbedding) (g := s.toEmbedding)
      (j := Unmatched.embedding (N.map (sym2Equiv s).toEmbedding)) (fun _ => rfl)
      fun x _ b hb => ⟨(Unmatched.mapEquiv s N).symm b, s.injective ?_⟩).symm
    rw [Unmatched.embedding_apply, ← Unmatched.mapEquiv_apply_val, Equiv.apply_symm_apply]
    exact hb.symm

/-- **(C3)** for stellar resolution (Paper I at main 34894def, Lemma 4.5, STR-048): contracting
the first factor of a product along `N` is contracting the product along `N` read through the
first tag, the second factor kept. -/
theorem contract_mul (C : StellarConfiguration Symbol S) (C' : StellarConfiguration Symbol S')
    (N : Finset (Sym2 S)) :
    (C.mul C').contract (Unmatched.inl S' N) =
      (C.contract N).map fun D => (D.mul C').transport (Unmatched.inlEquiv S' N) := by
  have hM : Unmatched.inl S' N = N.map (Function.Embedding.inl : S ↪ S ⊕ S').sym2Map := rfl
  have hN : pairSupport (Unmatched.inl S' N) ⊆
      (C.config.map (Function.Embedding.inl : S ↪ S ⊕ S')).positions := by
    rw [hM, pairSupport_map, PlacedLabelledConfiguration.positions_map]
    exact Finset.map_subset_map.2 fun p _ => C.mem_positions p
  have hP := PlacedLabelledConfiguration.contract_mul
    (disjoint_positions_inl_inr C.config C'.config) hN
  have hm := PlacedLabelledConfiguration.map_contract
    (Function.Embedding.inl : S ↪ S ⊕ S') C.config N
  rw [← hM] at hm
  rcases h : C.config.contract N with _ | E
  · rw [h, Option.map_none] at hm
    rw [hm, Option.map_none] at hP
    rw [contract_eq_none h, Option.map_none]
    exact contract_eq_none (by rw [mul_config]; exact hP)
  · rw [h, Option.map_some] at hm
    rw [hm, Option.map_some] at hP
    have h' : (C.mul C').config.contract (Unmatched.inl S' N) =
        some (E.map Function.Embedding.inl * C'.config.map Function.Embedding.inr) := by
      rw [mul_config, hP]
    obtain ⟨D, hD, hDE⟩ := exists_contract_eq_some h
    obtain ⟨D', hD', hDE'⟩ := exists_contract_eq_some h'
    rw [hD, hD', Option.map_some]
    refine congrArg some (StellarConfiguration.ext ?_)
    rw [hDE', transport_config, mul_config, hDE, PlacedLabelledConfiguration.comap_mul,
      PlacedLabelledConfiguration.map_mul, PlacedLabelledConfiguration.map_map,
      PlacedLabelledConfiguration.map_map]
    have hC : ∀ x ∈ E.positions, ∀ b : Unmatched (Unmatched.inl S' N),
        Function.Embedding.inl x = Unmatched.embedding _ b →
          ∃ a : Unmatched N, Unmatched.embedding N a = x := by
      intro x _ b hb
      refine ⟨⟨x, fun t ht hxt => b.2 (Sym2.map Sum.inl t) (Finset.mem_map_of_mem _ ht) ?_⟩, rfl⟩
      rw [Unmatched.embedding_apply] at hb
      rw [← hb]
      exact Sym2.mem_map.2 ⟨x, hxt, rfl⟩
    have h1 := PlacedLabelledConfiguration.map_comap_comm (i := Unmatched.embedding N)
      (k := Function.Embedding.inl.trans (Unmatched.inlEquiv S' N).toEmbedding)
      (g := Function.Embedding.inl) (j := Unmatched.embedding (Unmatched.inl S' N)) (C := E)
      (fun _ => rfl) hC
    have h2 := PlacedLabelledConfiguration.map_comap_comm (i := Function.Embedding.refl S')
      (k := Function.Embedding.inr.trans (Unmatched.inlEquiv S' N).toEmbedding)
      (g := Function.Embedding.inr) (j := Unmatched.embedding (Unmatched.inl S' N))
      (C := C'.config) (fun _ => rfl) fun x _ _ _ => ⟨x, rfl⟩
    rw [PlacedLabelledConfiguration.comap_refl] at h2
    rw [← h1, ← h2]

/-- **(C4)**, its first half, for stellar resolution (Paper I at main 34894def, Lemma 4.5,
STR-048): the contraction along no pair is the configuration, read on the positions outside no
pair. -/
theorem contract_empty (C : StellarConfiguration Symbol S) :
    C.contract ∅ = some (C.transport (Unmatched.emptyEquiv S)) := by
  obtain ⟨D, hD, hDC⟩ :=
    exists_contract_eq_some (PlacedLabelledConfiguration.contract_empty C.config)
  rw [hD]
  refine congrArg some (StellarConfiguration.ext ?_)
  have h := PlacedLabelledConfiguration.map_comap_comm (i := Function.Embedding.refl S)
    (k := (Unmatched.emptyEquiv S).toEmbedding) (g := Function.Embedding.refl S)
    (j := Unmatched.embedding (∅ : Finset (Sym2 S))) (C := C.config) (fun _ => rfl)
    fun x _ _ _ => ⟨x, rfl⟩
  rw [PlacedLabelledConfiguration.comap_refl, PlacedLabelledConfiguration.map_refl] at h
  rw [hDC, transport_config, h]

/-- **(C4)**, its second half, for stellar resolution (Paper I at main 34894def, Lemma 4.5,
STR-048): contracting along `N` and then along pairs `N'` of the positions outside `⋃ N` is
contracting along their union, the positions outside both identified by `unionEquiv`. No
matching is needed. -/
theorem contract_union (C : StellarConfiguration Symbol S) (N : Finset (Sym2 S))
    (N' : Finset (Sym2 (Unmatched N))) :
    C.contract (N ∪ N'.map (Unmatched.lift N)) =
      (C.contract N).bind fun D =>
        (D.contract N').map (·.transport (Unmatched.unionEquiv N N')) := by
  have hd : Disjoint (pairSupport N) (pairSupport (N'.map (Unmatched.lift N))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, hxt⟩ := mem_pairSupport.1 hx'
    obtain ⟨t', -, rfl⟩ := Finset.mem_map.1 ht
    rw [Unmatched.lift_apply] at hxt
    obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hxt
    obtain ⟨t'', ht'', hyt''⟩ := mem_pairSupport.1 hx
    exact y.2 t'' ht'' hyt''
  have hU := PlacedLabelledConfiguration.contract_union C.config hd
  have hL : N'.map (Unmatched.lift N) = N'.map (Unmatched.embedding N).sym2Map := rfl
  rcases h : C.config.contract N with _ | F
  · rw [h, Option.bind_none] at hU
    rw [contract_eq_none h, Option.bind_none]
    exact contract_eq_none hU
  · rw [h, Option.bind_some] at hU
    obtain ⟨D, hD, hDF⟩ := exists_contract_eq_some h
    rw [hD, Option.bind_some]
    have hc := PlacedLabelledConfiguration.comap_contract (Unmatched.embedding N) F N'
    rw [← hDF, ← hL] at hc
    rcases hG : F.contract (N'.map (Unmatched.lift N)) with _ | G
    · rw [hG, Option.map_none] at hc
      rw [contract_eq_none (hU.trans hG), contract_eq_none hc, Option.map_none]
    · rw [hG, Option.map_some] at hc
      obtain ⟨D', hD', hDG⟩ := exists_contract_eq_some (hU.trans hG)
      obtain ⟨D'', hD'', hDG'⟩ := exists_contract_eq_some hc
      rw [hD', hD'', Option.map_some]
      refine congrArg some (StellarConfiguration.ext ?_)
      have hpos : ∀ q ∈ G.positions, ∃ p, Unmatched.embedding N p = q := by
        intro q hq
        rw [PlacedLabelledConfiguration.positions_of_contract_eq_some hG, Finset.mem_sdiff,
          PlacedLabelledConfiguration.positions_of_contract_eq_some h, Finset.mem_sdiff] at hq
        exact ⟨⟨q, fun t ht hqt => hq.1.2 (mem_pairSupport.2 ⟨t, ht, hqt⟩)⟩, rfl⟩
      have h1 := PlacedLabelledConfiguration.map_comap_comm (i := Unmatched.embedding N')
        (k := (Unmatched.unionEquiv N N').toEmbedding) (g := Unmatched.embedding N)
        (j := Unmatched.embedding (N ∪ N'.map (Unmatched.lift N)))
        (C := G.comap (Unmatched.embedding N)) (fun _ => rfl)
        fun _ _ b hb => ⟨(Unmatched.unionEquiv N N').symm b, Subtype.ext hb.symm⟩
      rw [PlacedLabelledConfiguration.map_comap hpos] at h1
      rw [hDG, transport_config, hDG', h1]

end StellarConfiguration

/-- **(C1)** for stellar resolution (Paper I at main 34894def, Lemma 4.5, STR-048). -/
theorem stellarSystem_typesKept : (stellarSystem.{u, v} Symbol).TypesKept := by
  intro S _ C N _ D hD
  exact StellarConfiguration.label_contract hD

/-- **(C2)** for stellar resolution (Paper I at main 34894def, Lemma 4.5, STR-048). -/
theorem stellarSystem_natural : (stellarSystem.{u, v} Symbol).Natural := by
  intro S S' _ s C N _
  exact StellarConfiguration.contract_transport s C N

/-- **(C3)** for stellar resolution (Paper I at main 34894def, Lemma 4.5, STR-048). -/
theorem stellarSystem_local : (stellarSystem.{u, v} Symbol).Local := by
  intro S S' _ _ C C' N _
  exact StellarConfiguration.contract_mul C C' N

/-- **(C4)** for stellar resolution (Paper I at main 34894def, Lemma 4.5, STR-048). -/
theorem stellarSystem_staged : (stellarSystem.{u, v} Symbol).Staged := by
  constructor
  · intro S _ C
    exact StellarConfiguration.contract_empty C
  · intro S _ C N N' _
    exact StellarConfiguration.contract_union C N N'

open PlacedLabelledConfiguration in
/-- **(R)** for stellar resolution (Paper I at main 34894def, Lemma 4.5, STR-048): every label is
the type of a configuration on one position, the expression labelled by itself; and two
complementary labels are the types of a configuration on two positions, the two literals each
labelled by itself, that contracts along its pair. -/
theorem stellarSystem_realisedOn : (stellarSystem.{u, v} Symbol).RealisedOn Set.univ := by
  have hpair : ∀ a b : Label Symbol, a.Complementary b →
      ∃ (C : (stellarSystem.{u, v} Symbol).Configurations) (r q : C.S), r ≠ q ∧
        (∀ r' : C.S, r' = r ∨ r' = q) ∧ (stellarSystem Symbol).typ C.C r = a ∧
          (stellarSystem Symbol).typ C.C q = b ∧
            ∃ D, (stellarSystem Symbol).contract C.C {s(r, q)} = some D := by
    intro a b hab
    induction a using Label.ind with
    | h e =>
      induction b using Label.ind with
      | h e' =>
        obtain ⟨la, lb, rfl, rfl, hl⟩ := hab
        have hrq : (Sum.inl PUnit.unit : PUnit.{v + 1} ⊕ PUnit.{v + 1}) ≠ Sum.inr PUnit.unit :=
          Sum.inl_ne_inr
        obtain ⟨X, hX⟩ : ∃ X : PlacedLabelledConfiguration Symbol (PUnit.{v + 1} ⊕ PUnit.{v + 1}),
            X = single (Sum.inl PUnit.unit) (.literal la) *
              single (Sum.inr PUnit.unit) (.literal lb) := ⟨_, rfl⟩
        have hE : ∀ p, p ∈ X.positions := by
          intro p
          rw [hX, positions_mul, positions_single, positions_single]
          rcases p with ⟨⟩ | ⟨⟩
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        have hcover : ∀ r' : PUnit.{v + 1} ⊕ PUnit.{v + 1},
            r' = Sum.inl PUnit.unit ∨ r' = Sum.inr PUnit.unit := by
          rintro (⟨⟩ | ⟨⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hlr : X.label (Sum.inl PUnit.unit) = Label.mk (.literal la) := by
          rw [hX, label_mul_of_mem_left (by
              rw [positions_single]
              exact Finset.mem_singleton_self _),
            label_single]
        have hlq : X.label (Sum.inr PUnit.unit) = Label.mk (.literal lb) := by
          rw [hX, label_mul_of_mem_right (by
              rw [positions_single, Finset.mem_singleton]
              exact Sum.inr_ne_inl),
            label_single]
        have hXs : (X.contract {s(Sum.inl PUnit.unit, Sum.inr PUnit.unit)}).isSome := by
          rw [hX]
          exact contract_single_mul_single_isSome hrq hl
        obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 hXs
        exact ⟨⟨PUnit.{v + 1} ⊕ PUnit.{v + 1}, ⟨X, hE⟩⟩, Sum.inl PUnit.unit, Sum.inr PUnit.unit,
          hrq, hcover, hlr, hlq, _, StellarConfiguration.contract_eq_some (C := ⟨X, hE⟩) hD⟩
  refine ⟨⟨fun a _ => ?_, fun a _ b _ hab => ?_⟩, fun a _ b _ hab => hpair a b hab⟩
  · induction a using Label.ind with
    | h e =>
      exact ⟨⟨PUnit.{v + 1}, ⟨single PUnit.unit e, fun _ => Finset.mem_singleton_self _⟩⟩,
        PUnit.unit, fun _ => rfl, label_single PUnit.unit.{v + 1} e⟩
  · obtain ⟨C, r, q, hrq, hC, ha, hb, -⟩ := hpair a b hab
    exact ⟨C, r, q, hrq, hC, ha, hb⟩

/-- **No type is complementary to itself** in stellar resolution (Paper I at main 34894def,
Lemma 4.5, STR-048): a term is complementary to nothing, and no literal to itself. -/
theorem stellarSystem_not_compl_self (a : Label Symbol) :
    ¬ (stellarSystem.{u, v} Symbol).Compl a a := by
  induction a using Label.ind with
  | h e =>
    rintro ⟨la, lb, rfl, h, hl⟩
    cases h
    exact Literal.not_complementary_self _ hl

/-! ## The groupoid `R_c` on finite types and the functor `E` -/

/-- **An object of `R_c`** (Paper I at main 34894def, Definition 3.3, STR-020), on a finite type
of positions: a finite type `S` with a labelled list whose positions are all of `S`. -/
structure StellarList (Symbol : Type u) where
  /-- The positions. -/
  S : Type v
  [finite : Finite S]
  /-- The labelled list. -/
  list : PlacedLabelledList Symbol S
  /-- Every element of `S` is a position. -/
  mem_positions : ∀ p, p ∈ list.values.positions

attribute [instance] StellarList.finite

namespace StellarList

/-- **A morphism of `R_c`** (Paper I at main 34894def, Definition 3.3, STR-020): a bijection `s`
of the positions such that one renaming of the variables carries the value of `K` at each
position `r` to the value of `K'` at `s r`, and the label of `K'` at `s r` is a renaming of the
label of `K` at `r`, for each `r` separately. -/
structure Hom (K K' : StellarList.{u, v} Symbol) where
  /-- The bijection of positions. -/
  toEquiv : K.S ≃ K'.S
  /-- One renaming carries the value of `K` at each position to that of `K'` at its image. -/
  exists_rename : ∃ σ : Equiv.Perm ℕ, ∀ r,
    K'.list.values.item (toEquiv r) = (K.list.values.item r).rename σ
  /-- The label of `K'` at the image of a position is a renaming of the label of `K` there. -/
  label_renaming : ∀ r, Item.Renaming (K.list.label r) (K'.list.label (toEquiv r))

namespace Hom

variable {K K' K'' : StellarList.{u, v} Symbol}

/-- Being a morphism is a property of the bijection. -/
theorem ext {f g : Hom K K'} (h : f.toEquiv = g.toEquiv) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  cases h
  rfl

/-- The identity, with the identity renaming. -/
def id (K : StellarList.{u, v} Symbol) : Hom K K :=
  ⟨Equiv.refl _, ⟨1, fun _ => by simp only [Equiv.refl_apply, Equiv.Perm.coe_one, Item.rename_id]⟩,
    fun _ => Item.Renaming.refl _⟩

/-- The composite of two morphisms, with the composite renamings. -/
def comp (f : Hom K K') (g : Hom K' K'') : Hom K K'' :=
  ⟨f.toEquiv.trans g.toEquiv, by
    obtain ⟨σ, hσ⟩ := f.exists_rename
    obtain ⟨τ, hτ⟩ := g.exists_rename
    refine ⟨τ * σ, fun r => ?_⟩
    rw [Equiv.trans_apply, hτ, hσ, Item.rename_rename, Equiv.Perm.coe_mul],
    fun r => (f.label_renaming r).trans (g.label_renaming (f.toEquiv r))⟩

/-- The inverse of a morphism, with the inverse renamings. -/
def symm (f : Hom K K') : Hom K' K :=
  ⟨f.toEquiv.symm, by
    obtain ⟨σ, hσ⟩ := f.exists_rename
    refine ⟨σ.symm, fun r => ?_⟩
    have h := hσ (f.toEquiv.symm r)
    rw [Equiv.apply_symm_apply] at h
    rw [h, Item.rename_perm_symm],
    fun r => by
      have h := f.label_renaming (f.toEquiv.symm r)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm⟩

end Hom

/-- **The groupoid `R_c`** on finite types of positions (Paper I at main 34894def,
Definition 3.3, STR-020). -/
instance instGroupoid : Groupoid (StellarList.{u, v} Symbol) where
  Hom K K' := Hom K K'
  id K := Hom.id K
  comp f g := f.comp g
  id_comp _ := Hom.ext (Equiv.refl_trans _)
  comp_id _ := Hom.ext (Equiv.trans_refl _)
  assoc _ _ _ := Hom.ext (Equiv.trans_assoc _ _ _)
  inv f := f.symm
  inv_comp _ := Hom.ext (Equiv.symm_trans_self _)
  comp_inv _ := Hom.ext (Equiv.self_trans_symm _)

/-- The configuration of stellar resolution of a labelled list: its labelled configuration, whose
positions are all of `S`. -/
noncomputable def toStellarConfiguration (K : StellarList.{u, v} Symbol) :
    StellarConfiguration Symbol K.S :=
  ⟨K.list.toConfiguration, K.mem_positions⟩

/-- A bijection of positions carries the configuration of one labelled list to that of another
exactly when it is a morphism of `R_c`. -/
theorem transport_toStellarConfiguration_iff {K K' : StellarList.{u, v} Symbol} (s : K.S ≃ K'.S) :
    K.toStellarConfiguration.transport s = K'.toStellarConfiguration ↔
      (∃ σ : Equiv.Perm ℕ, ∀ r, K'.list.values.item (s r) = (K.list.values.item r).rename σ) ∧
        ∀ r, Item.Renaming (K.list.label r) (K'.list.label (s r)) := by
  have hitem : ∀ r, (K.list.values.map s.toEmbedding).item (s r) = K.list.values.item r :=
    PlacedList.item_map_apply s.toEmbedding K.list.values
  have hlabel : ∀ r, (K.list.toConfiguration.map s.toEmbedding).label (s r) =
      Label.mk (K.list.label r) := fun r =>
    (PlacedLabelledConfiguration.label_map_apply s.toEmbedding _ r).trans
      (PlacedLabelledList.label_toConfiguration_of_mem _ (K.mem_positions r))
  have hlabel' : ∀ r, K'.list.toConfiguration.label (s r) = Label.mk (K'.list.label (s r)) :=
    fun r => PlacedLabelledList.label_toConfiguration_of_mem _ (K'.mem_positions (s r))
  have hval : (K.list.toConfiguration.map s.toEmbedding).values =
      PlacedConfiguration.mk (K.list.values.map s.toEmbedding) :=
    PlacedConfiguration.map_mk s.toEmbedding K.list.values
  constructor
  · intro h
    have h' : K.list.toConfiguration.map s.toEmbedding = K'.list.toConfiguration :=
      congrArg StellarConfiguration.config h
    have hv := congrArg PlacedLabelledConfiguration.values h'
    rw [hval] at hv
    obtain ⟨-, σ, hσ⟩ := PlacedConfiguration.mk_eq_mk.1 hv
    refine ⟨⟨σ, fun r => ?_⟩, fun r => ?_⟩
    · have hmem : s r ∈ (K.list.values.map s.toEmbedding).positions := by
        rw [PlacedList.positions_map]
        exact Finset.mem_map_of_mem _ (K.mem_positions r)
      rw [hσ (s r) hmem, hitem]
    · have hl : (K.list.toConfiguration.map s.toEmbedding).label (s r) =
          K'.list.toConfiguration.label (s r) := by rw [h']
      rw [hlabel, hlabel'] at hl
      exact Label.mk_eq_mk.1 hl
  · rintro ⟨⟨σ, hσ⟩, hl⟩
    refine StellarConfiguration.ext ?_
    show K.list.toConfiguration.map s.toEmbedding = K'.list.toConfiguration
    refine PlacedLabelledConfiguration.ext_of_eqOn ?_ fun p _ => ?_
    · rw [hval]
      refine PlacedConfiguration.mk_eq_mk.2 ⟨?_, σ, fun p _ => ?_⟩
      · ext q
        rw [PlacedList.positions_map]
        refine ⟨fun _ => K'.mem_positions q, fun _ => ?_⟩
        exact Finset.mem_map.2 ⟨s.symm q, K.mem_positions _, s.apply_symm_apply q⟩
      · obtain ⟨r, rfl⟩ := s.surjective p
        rw [hitem]
        exact hσ r
    · obtain ⟨r, rfl⟩ := s.surjective p
      rw [hlabel, hlabel']
      exact Label.mk_eq_mk.2 (hl r)

/-- **The functor `E : R_c → R_k`** (Paper I at main 34894def, Lemma 4.5, STR-048), on finite
types of positions: a labelled list goes to its class, and a morphism to its bijection. -/
noncomputable def toConfigurations :
    StellarList.{u, v} Symbol ⥤ (stellarSystem.{u, v} Symbol).Configurations where
  obj K := ⟨K.S, K.toStellarConfiguration⟩
  map {K K'} f := ⟨Hom.toEquiv f, (transport_toStellarConfiguration_iff (K := K) (K' := K')
    (Hom.toEquiv f)).2 ⟨Hom.exists_rename f, Hom.label_renaming f⟩⟩
  map_id _ := ContractionSystem.hom_ext rfl
  map_comp _ _ := ContractionSystem.hom_ext rfl

/-- **`E` is full and faithful** (Paper I at main 34894def, Lemma 4.5, STR-048): the morphisms of
two labelled lists are the morphisms of their classes, with the same bijections. -/
noncomputable def toConfigurationsFullyFaithful :
    (toConfigurations.{u, v} (Symbol := Symbol)).FullyFaithful where
  preimage {K K'} g :=
    ⟨g.toEquiv, ((transport_toStellarConfiguration_iff (K := K) (K' := K') g.toEquiv).1
        g.transport_eq).1,
      ((transport_toStellarConfiguration_iff (K := K) (K' := K') g.toEquiv).1 g.transport_eq).2⟩
  map_preimage _ := ContractionSystem.hom_ext rfl
  preimage_map _ := Hom.ext rfl

/-- **`E` is surjective on objects** (Paper I at main 34894def, Lemma 4.5, STR-048): every
configuration of stellar resolution is the class of a labelled list. -/
theorem toConfigurations_surjective (C : (stellarSystem.{u, v} Symbol).Configurations) :
    ∃ K : StellarList.{u, v} Symbol, toConfigurations.obj K = C := by
  obtain ⟨L, hL⟩ := PlacedLabelledList.exists_toConfiguration_eq C.C.config
  have hmem : ∀ p, p ∈ L.values.positions := fun p => by
    have h := C.C.mem_positions p
    rw [← hL] at h
    exact h
  refine ⟨⟨C.S, L, hmem⟩, ?_⟩
  have h : (⟨L.toConfiguration, hmem⟩ : StellarConfiguration Symbol C.S) = C.C :=
    StellarConfiguration.ext hL
  show (⟨C.S, ⟨L.toConfiguration, hmem⟩⟩ : (stellarSystem.{u, v} Symbol).Configurations) = C
  rw [h]

/-- `E` is full. -/
instance toConfigurations_full : (toConfigurations.{u, v} (Symbol := Symbol)).Full :=
  toConfigurationsFullyFaithful.full

/-- `E` is faithful. -/
instance toConfigurations_faithful : (toConfigurations.{u, v} (Symbol := Symbol)).Faithful :=
  toConfigurationsFullyFaithful.faithful

/-- `E` is essentially surjective, since it is surjective on objects. -/
instance toConfigurations_essSurj : (toConfigurations.{u, v} (Symbol := Symbol)).EssSurj :=
  ⟨fun C => by
    obtain ⟨K, hK⟩ := toConfigurations_surjective C
    exact ⟨K, ⟨eqToIso hK⟩⟩⟩

end StellarList

/-- **Stellar resolution is a contraction system** (Paper I at main 34894def, Lemma 4.5,
STR-048): the data of `stellarSystem` satisfy (C1)–(C4) and (R), no type is complementary to
itself, and the functor `E : R_c → R_k`, on finite types of positions, is full, faithful and
surjective on objects. -/
theorem stellarSystem_isContractionSystem :
    (stellarSystem.{u, v} Symbol).TypesKept ∧ (stellarSystem.{u, v} Symbol).Natural ∧
      (stellarSystem.{u, v} Symbol).Local ∧ (stellarSystem.{u, v} Symbol).Staged ∧
        (stellarSystem.{u, v} Symbol).RealisedOn Set.univ ∧
          (∀ a, ¬ (stellarSystem.{u, v} Symbol).Compl a a) ∧
            (StellarList.toConfigurations.{u, v} (Symbol := Symbol)).Full ∧
              (StellarList.toConfigurations.{u, v} (Symbol := Symbol)).Faithful ∧
                ∀ C, ∃ K, (StellarList.toConfigurations.{u, v} (Symbol := Symbol)).obj K = C :=
  ⟨stellarSystem_typesKept, stellarSystem_natural, stellarSystem_local, stellarSystem_staged,
    stellarSystem_realisedOn, stellarSystem_not_compl_self.{u, v}, inferInstance, inferInstance,
    StellarList.toConfigurations_surjective⟩

end Contraction
