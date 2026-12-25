import TranscendentalSyntaxMathlib.ContractionSystems.ConfigurationGroupoid
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledContractionSystem

/-!
# The groupoid of labelled lists

Paper I (Structure) at main 67ceca11, Definition 3.3 (STR-020), *The groupoid `ℛ`*, which Paper II
(Algebra) at main 67ceca11 writes `Rcat` (Section 4.2, before Definition 4.6, ALG-030); and the
last sentence of Paper I's Lemma 4.5 (STR-048), *Stellar resolution is a contraction system*: the
functor `E : Rcat → R_k` that sends a labelled list to its class and a morphism to its bijection
is full, faithful and surjective on objects. The labelled lists are those on positions in one type
`Pos` (`PlacedLabelledList`, Paper II's Definition 2.2, ALG-003), and `R_k` is the groupoid of
configurations of stellar resolution as a linear contraction system, `labelledSystem k Symbol Pos`
(Paper II's Proposition 3.17(1), ALG-023).

* `PlacedLabelledList.label_toConfiguration_of_mem`: at a position of a labelled list, its
  labelled configuration has the class of its label.
* `PlacedLabelledList.transport`: a permutation of `Pos` moves the values and the labels together,
  and the labelled configuration moves with them (`toConfiguration_transport`).
* `PlacedLabelledList.Hom`: a morphism `s : K → K'`, a bijection from the positions of `K` to those
  of `K'` such that `K'` read through `s` is a variant of `K`: one renaming of the variables carries
  the value of `K` at `r` to the value of `K'` at `s r`, for every `r`, and the label of `K'` at
  `s r` is a renaming of the label of `K` at `r`, for each `r` separately. Being a morphism is a
  property of the bijection (`Hom.ext`).
* `LabelledLists`: the groupoid `Rcat`, with finite hom-sets. Morphisms compose as bijections, with
  the composite renamings (`Hom.comp`), and the inverse bijection has the inverse renamings
  (`Hom.symm`).
* `toConfigurations`: the functor `E`, which sends `K` to its labelled configuration on positions
  and a morphism to its bijection of positions. A permutation of `Pos` that extends the bijection
  of a morphism transports the labelled configurations (`smul_toConfiguration_of_hom`), and a
  bijection that such a permutation extends is a morphism (`homOfExists`), so `E` is full and
  faithful (`toConfigurationsFullyFaithful`); it is surjective on objects
  (`toConfigurations_surjective`).

The package declarations used are `PlacedList.transport` and `PlacedList.mem_transport_positions`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`);
`Item.Renaming` with `refl`, `symm` and `trans`, `PlacedLabelledConfiguration` with `ext` and
`smul_label`, and `PlacedLabelledList` with `toConfiguration`, `toConfiguration_eq_iff` and
`exists_toConfiguration_eq`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`);
`Item.rename_id`, `Item.rename_rename` and `Item.rename_perm_symm`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Configuration.lean`); `exists_perm_eqOn`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `Configurations` and
`ConfigurationHom` with `ext`
(`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`); and `labelledSystem`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledContractionSystem.lean`). The core
declaration used is `Item.rename`.
-/

namespace Contraction

open TranscendentalSyntax CategoryTheory

universe u v

variable {Symbol : Type u} {Pos : Type v}

/-- A bijection between two finite sets of positions is the restriction of a permutation. -/
theorem exists_perm_extends_equiv {S T : Finset Pos} (s : S ≃ T) :
    ∃ π : Equiv.Perm Pos, ∀ r : S, π r = s r := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_eqOn S
    (f := fun p => if h : p ∈ S then (s ⟨p, h⟩ : Pos) else p) (by
      intro p hp q hq h
      simp only [Finset.mem_coe] at hp hq
      simp only [hp, hq, ↓reduceDIte] at h
      exact congrArg Subtype.val (s.injective (Subtype.ext h)))
  exact ⟨π, fun r => (hπ r r.2).trans (by simp only [r.2, ↓reduceDIte, Subtype.coe_eta])⟩

namespace PlacedLabelledList

/-- At a position of a labelled list, its labelled configuration has the class of its label. -/
theorem label_toConfiguration_of_mem (L : PlacedLabelledList Symbol Pos) {p : Pos}
    (hp : p ∈ L.values.positions) : L.toConfiguration.label p = Label.mk (L.label p) := by
  simp only [toConfiguration, hp, ↓reduceIte]

/-- Transport along a permutation of `Pos`: the value and the label at `p` move to `π p`. -/
def transport (π : Equiv.Perm Pos) (L : PlacedLabelledList Symbol Pos) :
    PlacedLabelledList Symbol Pos :=
  ⟨L.values.transport π, fun p => L.label (π.symm p),
    fun _ hp => L.isInstance _ (PlacedList.mem_transport_positions.1 hp)⟩

/-- Transporting a labelled list transports its labelled configuration. -/
theorem toConfiguration_transport (π : Equiv.Perm Pos) (L : PlacedLabelledList Symbol Pos) :
    (L.transport π).toConfiguration = π • L.toConfiguration := by
  refine PlacedLabelledConfiguration.ext rfl (funext fun p => ?_)
  by_cases hp : π.symm p ∈ L.values.positions
  · have hp' : p ∈ (L.transport π).values.positions := PlacedList.mem_transport_positions.2 hp
    simp only [toConfiguration, PlacedLabelledConfiguration.smul_label, hp, hp', ↓reduceIte]
    rfl
  · have hp' : p ∉ (L.transport π).values.positions := fun h =>
      hp (PlacedList.mem_transport_positions.1 h)
    simp only [toConfiguration, PlacedLabelledConfiguration.smul_label, hp, hp', ↓reduceIte]

/-- **A morphism of labelled lists** `s : K → K'` (Paper I at main 67ceca11, Definition 3.3,
STR-020): a bijection `s` from the positions of `K` to those of `K'` such that `K'` read through `s`
is a variant of `K`: one renaming of the variables carries the value of `K` at each position `r` to
the value of `K'` at `s r`, and the label of `K'` at `s r` is a renaming of the label of `K` at `r`,
for each `r` separately. -/
structure Hom (K K' : PlacedLabelledList Symbol Pos) where
  /-- The bijection of positions. -/
  toEquiv : K.values.positions ≃ K'.values.positions
  /-- One renaming carries the value of `K` at each position to that of `K'` at its image. -/
  exists_rename : ∃ σ : Equiv.Perm ℕ, ∀ r : K.values.positions,
    K'.values.item (toEquiv r) = (K.values.item r).rename σ
  /-- The label of `K'` at the image of a position is a renaming of the label of `K` there. -/
  label_renaming : ∀ r : K.values.positions, Item.Renaming (K.label r) (K'.label (toEquiv r))

namespace Hom

variable {K K' K'' : PlacedLabelledList Symbol Pos}

/-- Being a morphism is a property of the bijection. -/
theorem ext {f g : Hom K K'} (h : f.toEquiv = g.toEquiv) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  cases h
  rfl

/-- The identity, with the identity renaming. -/
def id (K : PlacedLabelledList Symbol Pos) : Hom K K :=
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

end PlacedLabelledList

/-- **The groupoid `Rcat` of labelled lists** (Paper I at main 67ceca11, Definition 3.3, STR-020;
Paper II at main 67ceca11, Section 4.2): the labelled lists on positions in `Pos` as objects, and
as morphisms the bijections of positions that carry a labelled list to a variant of another. -/
def LabelledLists (Symbol : Type u) (Pos : Type v) : Type (max u v) :=
  PlacedLabelledList Symbol Pos

instance LabelledLists.instGroupoid : Groupoid (LabelledLists Symbol Pos) where
  Hom K K' := PlacedLabelledList.Hom K K'
  id K := PlacedLabelledList.Hom.id K
  comp f g := f.comp g
  id_comp _ := PlacedLabelledList.Hom.ext (Equiv.refl_trans _)
  comp_id _ := PlacedLabelledList.Hom.ext (Equiv.trans_refl _)
  assoc _ _ _ := PlacedLabelledList.Hom.ext (Equiv.trans_assoc _ _ _)
  inv f := f.symm
  inv_comp _ := PlacedLabelledList.Hom.ext (Equiv.symm_trans_self _)
  comp_inv _ := PlacedLabelledList.Hom.ext (Equiv.self_trans_symm _)

/-- `Rcat` has finite hom-sets. -/
instance LabelledLists.instFiniteHom (K K' : LabelledLists Symbol Pos) : Finite (K ⟶ K') :=
  Finite.of_injective (fun f : PlacedLabelledList.Hom K K' => f.toEquiv) fun _ _ h =>
    PlacedLabelledList.Hom.ext h

namespace LabelledLists

theorem id_toEquiv (K : LabelledLists Symbol Pos) :
    PlacedLabelledList.Hom.toEquiv (𝟙 K) = Equiv.refl _ :=
  rfl

theorem comp_toEquiv {K K' K'' : LabelledLists Symbol Pos} (f : K ⟶ K') (g : K' ⟶ K'') :
    PlacedLabelledList.Hom.toEquiv (f ≫ g) = f.toEquiv.trans g.toEquiv :=
  rfl

end LabelledLists

/-! ## The functor to the groupoid of configurations -/

namespace PlacedLabelledList

variable {K K' : PlacedLabelledList Symbol Pos}

/-- A permutation of `Pos` that extends the bijection of a morphism transports the labelled
configuration of its source to that of its target. -/
theorem smul_toConfiguration_of_hom (f : Hom K K') {π : Equiv.Perm Pos}
    (hπ : ∀ r : K.values.positions, π r = f.toEquiv r) :
    π • K.toConfiguration = K'.toConfiguration := by
  rw [← toConfiguration_transport]
  have hpos : ∀ p, p ∈ (K.transport π).values.positions →
      ∃ r : K.values.positions, (f.toEquiv r : Pos) = p ∧ π.symm p = r := fun p hp => by
    refine ⟨⟨π.symm p, PlacedList.mem_transport_positions.1 hp⟩, ?_, rfl⟩
    rw [← hπ, Equiv.apply_symm_apply]
  obtain ⟨σ, hσ⟩ := f.exists_rename
  refine toConfiguration_eq_iff.2 ⟨⟨?_, σ, fun p hp => ?_⟩, fun p hp => ?_⟩
  · ext q
    refine ⟨fun hq => ?_, fun hq => PlacedList.mem_transport_positions.2 ?_⟩
    · obtain ⟨r, rfl, -⟩ := hpos q hq
      exact (f.toEquiv r).2
    · have h : π (f.toEquiv.symm ⟨q, hq⟩) = q := by
        rw [hπ, Equiv.apply_symm_apply]
      rw [← h, Equiv.symm_apply_apply]
      exact (f.toEquiv.symm ⟨q, hq⟩).2
  · obtain ⟨r, rfl, hr⟩ := hpos p hp
    rw [hσ r]
    change _ = (K.values.item (π.symm (f.toEquiv r))).rename σ
    rw [hr]
  · obtain ⟨r, rfl, hr⟩ := hpos p hp
    change Item.Renaming (K.label (π.symm (f.toEquiv r))) _
    rw [hr]
    exact f.label_renaming r

/-- A bijection of positions that a permutation of `Pos` transporting the labelled
configurations extends is a morphism. -/
def homOfExists (s : K.values.positions ≃ K'.values.positions)
    (h : ∃ π : Equiv.Perm Pos, (∀ r : K.values.positions, π r = s r) ∧
      π • K.toConfiguration = K'.toConfiguration) : Hom K K' :=
  ⟨s, by
    obtain ⟨π, hπ, h⟩ := h
    rw [← toConfiguration_transport] at h
    obtain ⟨⟨-, σ, hσ⟩, -⟩ := toConfiguration_eq_iff.1 h
    refine ⟨σ, fun r => ?_⟩
    have hr : π r ∈ (K.transport π).values.positions :=
      PlacedList.mem_transport_positions.2 (by rw [Equiv.symm_apply_apply]; exact r.2)
    have h' := hσ _ hr
    rw [hπ r] at h'
    rw [h']
    change (K.values.item (π.symm (s r))).rename σ = _
    rw [← hπ r, Equiv.symm_apply_apply],
  by
    obtain ⟨π, hπ, h⟩ := h
    rw [← toConfiguration_transport] at h
    obtain ⟨-, hl⟩ := toConfiguration_eq_iff.1 h
    intro r
    have hr : π r ∈ (K.transport π).values.positions :=
      PlacedList.mem_transport_positions.2 (by rw [Equiv.symm_apply_apply]; exact r.2)
    have h' := hl _ hr
    change Item.Renaming (K.label (π.symm (π r))) (K'.label (π r)) at h'
    rw [Equiv.symm_apply_apply, hπ r] at h'
    exact h'⟩

theorem homOfExists_toEquiv (s : K.values.positions ≃ K'.values.positions)
    (h : ∃ π : Equiv.Perm Pos, (∀ r : K.values.positions, π r = s r) ∧
      π • K.toConfiguration = K'.toConfiguration) : (homOfExists s h).toEquiv = s :=
  rfl

end PlacedLabelledList

section Configurations

variable (k : Type*) [Field k] [DecidableEq Pos]

/-- **The functor `E : Rcat → R_k`** (Paper I at main 67ceca11, Lemma 4.5, STR-048, its last
sentence), for stellar resolution as a linear contraction system: a labelled list goes to its
labelled configuration on positions, and a morphism to its bijection of positions. -/
noncomputable def toConfigurations :
    LabelledLists Symbol Pos ⥤ (labelledSystem k Symbol Pos).Configurations where
  obj K := ⟨PlacedLabelledList.toConfiguration K⟩
  map {K K'} f := ⟨PlacedLabelledList.Hom.toEquiv f, by
    obtain ⟨π, hπ⟩ := exists_perm_extends_equiv (PlacedLabelledList.Hom.toEquiv f)
    exact ⟨π, hπ, PlacedLabelledList.smul_toConfiguration_of_hom f hπ⟩⟩
  map_id _ := LinearContractionSystem.ConfigurationHom.ext rfl
  map_comp _ _ := LinearContractionSystem.ConfigurationHom.ext rfl

variable {k}

theorem toConfigurations_obj_conf (K : LabelledLists Symbol Pos) :
    ((toConfigurations k).obj K).conf = PlacedLabelledList.toConfiguration K :=
  rfl

theorem toConfigurations_map_toEquiv {K K' : LabelledLists Symbol Pos} (f : K ⟶ K') :
    ((toConfigurations k).map f).toEquiv = PlacedLabelledList.Hom.toEquiv f :=
  rfl

variable (k) in
/-- **`E` is full and faithful** (Paper I at main 67ceca11, Lemma 4.5, STR-048): the morphisms of
two labelled lists are the morphisms of their labelled configurations, with the same
bijections. -/
noncomputable def toConfigurationsFullyFaithful :
    (toConfigurations k (Symbol := Symbol) (Pos := Pos)).FullyFaithful where
  preimage {K K'} g := PlacedLabelledList.homOfExists (K := K) (K' := K') g.toEquiv g.exists_perm
  map_preimage _ := LinearContractionSystem.ConfigurationHom.ext rfl
  preimage_map _ := PlacedLabelledList.Hom.ext rfl

/-- **`E` is surjective on objects** (Paper I at main 67ceca11, Lemma 4.5, STR-048): every labelled
configuration on positions is that of a labelled list. -/
theorem toConfigurations_surjective (C : (labelledSystem k Symbol Pos).Configurations) :
    ∃ K : LabelledLists Symbol Pos, (toConfigurations k).obj K = C := by
  obtain ⟨C⟩ := C
  obtain ⟨L, hL⟩ := PlacedLabelledList.exists_toConfiguration_eq C
  exact ⟨L, congrArg (fun D => (⟨D⟩ : (labelledSystem k Symbol Pos).Configurations)) hL⟩

instance toConfigurations_full :
    (toConfigurations k (Symbol := Symbol) (Pos := Pos)).Full :=
  (toConfigurationsFullyFaithful k).full

instance toConfigurations_faithful :
    (toConfigurations k (Symbol := Symbol) (Pos := Pos)).Faithful :=
  (toConfigurationsFullyFaithful k).faithful

instance toConfigurations_essSurj :
    (toConfigurations k (Symbol := Symbol) (Pos := Pos)).EssSurj :=
  ⟨fun C => by
    obtain ⟨K, hK⟩ := toConfigurations_surjective C
    exact ⟨K, ⟨eqToIso hK⟩⟩⟩

end Configurations

end Contraction
