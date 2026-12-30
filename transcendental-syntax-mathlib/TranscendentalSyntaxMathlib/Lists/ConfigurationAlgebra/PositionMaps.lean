import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.PlacedLabelledConfiguration

/-!
# Maps of positions

Paper I (Structure) at main 34894def, Lemma 4.5 (STR-048), *Stellar resolution is a contraction
system*, has a configuration on every finite set of positions `S`: `s_*` renumbers the positions
along a bijection `s`, the product puts two labelled lists side by side on the tagged union
`S ⊔ S'`, and a contraction along a matching `N` leaves a labelled list on the positions
`S \ ⋃ N`. Paper II's lists, configurations and labelled configurations on positions
(`PlacedList`, `PlacedConfiguration`, `PlacedLabelledConfiguration`) have all their positions in
one type. This file moves them from one type of positions to another along an embedding
`f : S ↪ T`.

* `map f` moves the item and the label at `p` to `f p`; `comap f` moves those at `f p` back to
  `p`, for the positions in the range of `f`.
* `map` keeps the unit and the product (`map_one`, `map_mul`), composes (`map_refl`, `map_map`),
  is the transport along a permutation when `f` is one (`map_perm`), and commutes with
  contraction: `(f C)/(f N) = f (C/N)` for every set of pairs `N` (`map_contract`). `comap`
  keeps the product (`comap_mul`) and commutes with contraction: `(f⁻¹ C)/N = f⁻¹ (C/(f N))`
  for every set of pairs `N` (`comap_contract`).
* `map_comap_comm`: `comap` and `map` commute along a commuting square of embeddings
  `g ∘ i = j ∘ k`, on configurations whose positions that `g` sends into the range of `j` lie in
  the range of `i`; on a pullback square, every configuration is one. Hence `comap f` undoes
  `map f` (`comap_map`), and `map f` undoes `comap f` on configurations whose positions lie in
  the range of `f` (`map_comap`).

The package declarations used are `pairSupport` and `mem_pairSupport`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); the lists on positions,
`PlacedList` with `mk` and the fields `positions` and `item`, and `transport`, `glue`, `Apart`,
`Variant`, `Variant.of_eqOn` and `variantSetoid`, and their configurations, `PlacedConfiguration`
with `mk`, `mk_eq_mk`, `ind`, `positions`, `smul_mk`, `exists_apart` and `mk_mul_mk_of_apart`, and
their product, unit and action of permutations (`instMul`, `instOne`, `instMulActionPerm`)
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`); `Item.arg`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`); `principal_congr_solves`,
`PlacedList.equations`, `PlacedList.solves_equations_iff`, `PlacedList.unifier`,
`PlacedList.principal_unifier`, `PlacedList.contractWith`, `PlacedList.contractRep` with
`contractRep_of_principal`, `contractRep_of_not_solvable` and `contractRep_of_not_subset`, and
`PlacedConfiguration.contract` with `contract_mk`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedContraction.lean`); and `Label` with
`Label.off` and `Label.IsInstance`, `PlacedConfiguration.LabelledBy`, and the labelled
configurations, `PlacedLabelledConfiguration` with `mk`, `ext`, the fields `values`, `label`,
`label_eq_off` and `labelledBy`, and `positions`, `positions_one`, `label_mul_of_mem_left`,
`label_mul_of_mem_right`, `label_smul`, `residual`, `contract`, `contract_of_values_eq_some` and
`contract_of_values_eq_none`, and their product, unit and action of permutations
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`). The
core declarations used are `FiniteUnification.Solves` and `Principal`; `Item`, `Item.term`,
`Item.rename`, `Item.subst` and `Item.vars`; and `Term`, `Term.var` and `Term.subst`.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification

universe u v w x

variable {Symbol : Type u} {S : Type v} {T : Type w}

/-- The positions of the pairs of `N` moved along an embedding `f` are those of `N` moved along
`f`. -/
theorem pairSupport_map [DecidableEq S] [DecidableEq T] (f : S ↪ T) (N : Finset (Sym2 S)) :
    pairSupport (N.map f.sym2Map) = (pairSupport N).map f := by
  ext q
  simp only [mem_pairSupport, Finset.mem_map, Function.Embedding.sym2Map_apply]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, hq⟩
    obtain ⟨p, hp, rfl⟩ := Sym2.mem_map.1 hq
    exact ⟨p, ⟨P, hP, hp⟩, rfl⟩
  · rintro ⟨p, ⟨P, hP, hp⟩, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, Sym2.mem_map.2 ⟨p, hp, rfl⟩⟩

namespace PlacedList

/-- The list moved along an embedding `f : S ↪ T`: the item at `p` moves to `f p`. The positions
outside the range of `f` play no part; they get the item `.term (.var 0)`. By `rfl`, this is
`PlacedList.ofEmbedding f L.positions L.item` (CommutativeConfiguration.lean, which this file
does not import), and `positions_map` and `item_map_apply` restate its two lemmas. -/
noncomputable def map (f : S ↪ T) (L : PlacedList Symbol S) : PlacedList Symbol T :=
  ⟨L.positions.map f, Function.extend f L.item fun _ => .term (.var 0)⟩

/-- The positions of a list moved along `f` are its positions moved along `f`. -/
@[simp] theorem positions_map (f : S ↪ T) (L : PlacedList Symbol S) :
    (L.map f).positions = L.positions.map f := rfl

/-- The item of a list moved along `f` at `f p` is its item at `p`. -/
@[simp] theorem item_map_apply (f : S ↪ T) (L : PlacedList Symbol S) (p : S) :
    (L.map f).item (f p) = L.item p := by
  simp only [map]
  exact f.injective.extend_apply _ _ p

/-- Moving along an embedding keeps variants. -/
theorem Variant.map {L L' : PlacedList Symbol S} (f : S ↪ T) (h : Variant L L') :
    Variant (L.map f) (L'.map f) := by
  obtain ⟨hpos, σ, hσ⟩ := h
  refine ⟨congrArg (Finset.map f) hpos, σ, fun q hq => ?_⟩
  rw [positions_map, Finset.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  rw [item_map_apply, item_map_apply]
  exact hσ p hp

/-- Moving along an embedding keeps lists apart. -/
theorem Apart.map {L L' : PlacedList Symbol S} (h : L.Apart L') (f : S ↪ T) :
    (L.map f).Apart (L'.map f) := by
  intro q hq q' hq' y hy hy'
  rw [positions_map, Finset.mem_map] at hq hq'
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨p', hp', rfl⟩ := hq'
  rw [item_map_apply] at hy hy'
  exact h p hp p' hp' y hy hy'

/-- A substitution solves the equations of the pairs of `N` moved along `f` in the list moved
along `f` exactly when it solves those of `N`. -/
theorem solves_equations_map (f : S ↪ T) (L : PlacedList Symbol S) (N : Finset (Sym2 S))
    (ρ : ℕ → Term Symbol) :
    Solves ((L.map f).equations (N.map f.sym2Map)) ρ ↔ Solves (L.equations N) ρ := by
  rw [solves_equations_iff, solves_equations_iff]
  constructor
  · intro h P hP a ha b hb
    have hab := h _ (Finset.mem_map_of_mem _ hP) (f a) (Sym2.mem_map.2 ⟨a, ha, rfl⟩) (f b)
      (Sym2.mem_map.2 ⟨b, hb, rfl⟩)
    rwa [item_map_apply, item_map_apply] at hab
  · intro h P' hP' p hp q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hP'
    rw [Function.Embedding.sym2Map_apply] at hp hq
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hp
    obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.1 hq
    rw [item_map_apply, item_map_apply]
    exact h P hP a ha b hb

/-- The list moved back along an embedding `f : S ↪ T`: the item at `f p` moves to `p`, for the
positions in the range of `f`. -/
noncomputable def comap (f : S ↪ T) (L : PlacedList Symbol T) : PlacedList Symbol S :=
  ⟨L.positions.preimage f f.injective.injOn, fun p => L.item (f p)⟩

/-- The positions of a list moved back along `f` are those whose image is a position. -/
@[simp] theorem mem_positions_comap {f : S ↪ T} {L : PlacedList Symbol T} {p : S} :
    p ∈ (L.comap f).positions ↔ f p ∈ L.positions := by
  simp only [comap, Finset.mem_preimage]

/-- The item of a list moved back along `f` at `p` is its item at `f p`. -/
@[simp] theorem item_comap_apply (f : S ↪ T) (L : PlacedList Symbol T) (p : S) :
    (L.comap f).item p = L.item (f p) := rfl

/-- Moving back along an embedding keeps variants. -/
theorem Variant.comap {L L' : PlacedList Symbol T} (f : S ↪ T) (h : Variant L L') :
    Variant (L.comap f) (L'.comap f) := by
  obtain ⟨hpos, σ, hσ⟩ := h
  refine ⟨?_, σ, fun p hp => hσ (f p) (mem_positions_comap.1 hp)⟩
  ext p
  rw [mem_positions_comap, mem_positions_comap, hpos]

/-- Moving back along an embedding keeps lists apart. -/
theorem Apart.comap {L L' : PlacedList Symbol T} (h : L.Apart L') (f : S ↪ T) :
    (L.comap f).Apart (L'.comap f) := fun p hp q hq =>
  h (f p) (mem_positions_comap.1 hp) (f q) (mem_positions_comap.1 hq)

/-- A substitution solves the equations of the pairs of `N` in the list moved back along `f`
exactly when it solves those of the pairs of `N` moved along `f` in the list. -/
theorem solves_equations_comap (f : S ↪ T) (L : PlacedList Symbol T) (N : Finset (Sym2 S))
    (ρ : ℕ → Term Symbol) :
    Solves ((L.comap f).equations N) ρ ↔ Solves (L.equations (N.map f.sym2Map)) ρ := by
  rw [solves_equations_iff, solves_equations_iff]
  constructor
  · intro h P' hP' p hp q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hP'
    rw [Function.Embedding.sym2Map_apply] at hp hq
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hp
    obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.1 hq
    have hab := h P hP a ha b hb
    rwa [item_comap_apply, item_comap_apply] at hab
  · intro h P hP a ha b hb
    rw [item_comap_apply, item_comap_apply]
    exact h _ (Finset.mem_map_of_mem _ hP) (f a) (Sym2.mem_map.2 ⟨a, ha, rfl⟩) (f b)
      (Sym2.mem_map.2 ⟨b, hb, rfl⟩)

variable [DecidableEq S] [DecidableEq T]

/-- Moving along an embedding commutes with gluing, up to variants. -/
theorem variant_map_glue (f : S ↪ T) (L L' : PlacedList Symbol S) :
    ((L.glue L').map f).Variant ((L.map f).glue (L'.map f)) := by
  refine Variant.of_eqOn (Finset.map_union _ _) fun q hq => ?_
  rw [positions_map, Finset.mem_map] at hq
  obtain ⟨p, -, rfl⟩ := hq
  by_cases hp : p ∈ L.positions <;> simp [glue, hp]

/-- Moving back along an embedding commutes with gluing, up to variants. -/
theorem variant_comap_glue (f : S ↪ T) (L L' : PlacedList Symbol T) :
    ((L.glue L').comap f).Variant ((L.comap f).glue (L'.comap f)) := by
  refine Variant.of_eqOn ?_ fun p _ => ?_
  · ext p
    simp only [mem_positions_comap, glue, Finset.mem_union]
  · by_cases hp : f p ∈ L.positions <;> simp [glue, hp]

end PlacedList

namespace PlacedConfiguration

/-- The configuration moved along an embedding `f : S ↪ T`: the item at `p` moves to `f p`. -/
noncomputable def map (f : S ↪ T) (C : PlacedConfiguration Symbol S) :
    PlacedConfiguration Symbol T :=
  Quotient.map (sa := PlacedList.variantSetoid) (sb := PlacedList.variantSetoid)
    (PlacedList.map f) (fun _ _ h => h.map f) C

/-- Moving along `f` on the class of a list. -/
@[simp] theorem map_mk (f : S ↪ T) (L : PlacedList Symbol S) : (mk L).map f = mk (L.map f) :=
  rfl

/-- The positions of a configuration moved along `f` are its positions moved along `f`. -/
@[simp] theorem positions_map (f : S ↪ T) (C : PlacedConfiguration Symbol S) :
    (C.map f).positions = C.positions.map f := by
  induction C using ind with
  | h L => rfl

/-- The configuration moved back along an embedding `f : S ↪ T`: the item at `f p` moves to `p`,
for the positions in the range of `f`. -/
noncomputable def comap (f : S ↪ T) (C : PlacedConfiguration Symbol T) :
    PlacedConfiguration Symbol S :=
  Quotient.map (sa := PlacedList.variantSetoid) (sb := PlacedList.variantSetoid)
    (PlacedList.comap f) (fun _ _ h => h.comap f) C

/-- Moving back along `f` on the class of a list. -/
@[simp] theorem comap_mk (f : S ↪ T) (L : PlacedList Symbol T) :
    (mk L).comap f = mk (L.comap f) :=
  rfl

/-- The positions of a configuration moved back along `f` are those whose image is a
position. -/
@[simp] theorem mem_positions_comap {f : S ↪ T} {C : PlacedConfiguration Symbol T} {p : S} :
    p ∈ (C.comap f).positions ↔ f p ∈ C.positions := by
  induction C using ind with
  | h L => exact PlacedList.mem_positions_comap

/-- Moving along the identity changes nothing. -/
theorem map_refl (C : PlacedConfiguration Symbol S) : C.map (Function.Embedding.refl S) = C := by
  induction C using ind with
  | h L =>
    rw [map_mk]
    exact mk_eq_mk.2 (PlacedList.Variant.of_eqOn Finset.map_refl fun p _ =>
      (PlacedList.item_map_apply (Function.Embedding.refl S) L p).symm)

/-- Moving back along the identity changes nothing. -/
theorem comap_refl (C : PlacedConfiguration Symbol S) :
    C.comap (Function.Embedding.refl S) = C := by
  induction C using ind with
  | h L =>
    rw [comap_mk]
    exact mk_eq_mk.2 (PlacedList.Variant.of_eqOn (by ext; exact PlacedList.mem_positions_comap)
      fun _ _ => rfl)

/-- Moving along `f` and then along `g` is moving along `g ∘ f`. -/
theorem map_map {U : Type x} (f : S ↪ T) (g : T ↪ U) (C : PlacedConfiguration Symbol S) :
    (C.map f).map g = C.map (f.trans g) := by
  induction C using ind with
  | h L =>
    rw [map_mk, map_mk, map_mk]
    refine mk_eq_mk.2 (PlacedList.Variant.of_eqOn (Finset.map_map f g L.positions) fun q hq => ?_)
    rw [PlacedList.positions_map, PlacedList.positions_map, Finset.map_map, Finset.mem_map] at hq
    obtain ⟨p, -, rfl⟩ := hq
    exact (PlacedList.item_map_apply (f.trans g) L p).trans
      ((PlacedList.item_map_apply f L p).symm.trans
        (PlacedList.item_map_apply g (L.map f) (f p)).symm)

/-- Moving along an embedding keeps the unit. -/
theorem map_one (f : S ↪ T) : (1 : PlacedConfiguration Symbol S).map f = 1 :=
  mk_eq_mk.2 (PlacedList.Variant.of_eqOn (Finset.map_empty f) fun q hq => by simp at hq)

/-- Moving along a permutation of the positions is the transport along it. -/
theorem map_perm (π : Equiv.Perm S) (C : PlacedConfiguration Symbol S) :
    C.map π.toEmbedding = π • C := by
  induction C using ind with
  | h L =>
    rw [map_mk, smul_mk]
    refine mk_eq_mk.2 (PlacedList.Variant.of_eqOn rfl fun q hq => ?_)
    rw [PlacedList.positions_map, Finset.mem_map] at hq
    obtain ⟨p, -, rfl⟩ := hq
    rw [PlacedList.item_map_apply]
    exact congrArg L.item (π.symm_apply_apply p)

/-- **Moving along a commuting square.** For embeddings with `g ∘ i = j ∘ k`, moving back along
`i` and then along `k` is moving along `g` and then back along `j`, on every configuration whose
positions that `g` sends into the range of `j` lie in the range of `i`. On a pullback square,
such as that of a bijection and its restriction, every configuration is one. -/
theorem map_comap_comm {A : Type*} {B : Type*} {i : A ↪ S} {k : A ↪ B} {g : S ↪ T} {j : B ↪ T}
    (hsq : ∀ a, g (i a) = j (k a)) {C : PlacedConfiguration Symbol S}
    (hC : ∀ s ∈ C.positions, ∀ b, g s = j b → ∃ a, i a = s) :
    (C.comap i).map k = (C.map g).comap j := by
  induction C using ind with
  | h L =>
    rw [comap_mk, map_mk, map_mk, comap_mk]
    refine mk_eq_mk.2 (PlacedList.Variant.of_eqOn ?_ fun b hb => ?_)
    · ext b
      simp only [PlacedList.positions_map, Finset.mem_map, PlacedList.mem_positions_comap]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨i a, ha, hsq a⟩
      · rintro ⟨s, hs, hsb⟩
        obtain ⟨a, rfl⟩ := hC s hs b hsb
        exact ⟨a, hs, j.injective ((hsq a).symm.trans hsb)⟩
    · rw [PlacedList.positions_map, Finset.mem_map] at hb
      obtain ⟨a, -, rfl⟩ := hb
      rw [PlacedList.item_comap_apply, ← hsq, PlacedList.item_map_apply,
        PlacedList.item_map_apply, PlacedList.item_comap_apply]

/-- Moving back along `f` undoes moving along `f`. -/
theorem comap_map (f : S ↪ T) (C : PlacedConfiguration Symbol S) : (C.map f).comap f = C := by
  have h := map_comap_comm (i := Function.Embedding.refl S) (k := Function.Embedding.refl S)
    (g := f) (j := f) (fun _ => rfl) (C := C) fun s _ _ _ => ⟨s, rfl⟩
  rw [comap_refl, map_refl] at h
  exact h.symm

/-- Moving along `f` undoes moving back along `f`, on a configuration whose positions lie in the
range of `f`. -/
theorem map_comap {f : S ↪ T} {C : PlacedConfiguration Symbol T}
    (hC : ∀ q ∈ C.positions, ∃ p, f p = q) : (C.comap f).map f = C := by
  have h := map_comap_comm (i := f) (k := f) (g := Function.Embedding.refl T)
    (j := Function.Embedding.refl T) (fun _ => rfl) fun q hq _ _ => hC q hq
  rwa [map_refl, comap_refl] at h

/-- Moving along an embedding keeps (W1), with the labels moved along it. -/
theorem LabelledBy.map {C : PlacedConfiguration Symbol S} {ℓ : S → Label Symbol}
    (h : C.LabelledBy ℓ) (f : S ↪ T) {ℓ' : T → Label Symbol}
    (hℓ : ∀ p ∈ C.positions, ℓ' (f p) = ℓ p) : (C.map f).LabelledBy ℓ' := by
  induction C using ind with
  | h L =>
    intro q hq
    rw [PlacedList.positions_map, Finset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [PlacedList.item_map_apply, hℓ p hp]
    exact h p hp

/-- Moving back along an embedding keeps (W1), with the labels moved back along it. -/
theorem LabelledBy.comap {C : PlacedConfiguration Symbol T} {ℓ : T → Label Symbol}
    (h : C.LabelledBy ℓ) (f : S ↪ T) : (C.comap f).LabelledBy (ℓ ∘ f) := by
  induction C using ind with
  | h L => exact fun p hp => h (f p) (PlacedList.mem_positions_comap.1 hp)

variable [DecidableEq S] [DecidableEq T]

/-- Moving along an embedding keeps the product. -/
theorem map_mul (f : S ↪ T) (C C' : PlacedConfiguration Symbol S) :
    (C * C').map f = C.map f * C'.map f := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L₀ =>
      obtain ⟨L', hL', hap⟩ := exists_apart L L₀
      rw [← hL', mk_mul_mk_of_apart hap, map_mk, map_mk, map_mk,
        mk_mul_mk_of_apart (hap.map f)]
      exact mk_eq_mk.2 (PlacedList.variant_map_glue f L L')

/-- Moving back along an embedding keeps the product. -/
theorem comap_mul (f : S ↪ T) (C C' : PlacedConfiguration Symbol T) :
    (C * C').comap f = C.comap f * C'.comap f := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L₀ =>
      obtain ⟨L', hL', hap⟩ := exists_apart L L₀
      rw [← hL', mk_mul_mk_of_apart hap, comap_mk, comap_mk, comap_mk,
        mk_mul_mk_of_apart (hap.comap f)]
      exact mk_eq_mk.2 (PlacedList.variant_comap_glue f L L')

/-- **Contraction commutes with moving along an embedding**: `(f C)/(f N) = f (C/N)`, for every
set of pairs `N`. -/
theorem map_contract (f : S ↪ T) (C : PlacedConfiguration Symbol S) (N : Finset (Sym2 S)) :
    (C.map f).contract (N.map f.sym2Map) = (C.contract N).map (·.map f) := by
  induction C using ind with
  | h L =>
    rw [map_mk, contract_mk, contract_mk]
    have hsub : pairSupport (N.map f.sym2Map) ⊆ (L.map f).positions ↔
        pairSupport N ⊆ L.positions := by
      rw [pairSupport_map, PlacedList.positions_map]
      exact Finset.map_subset_map
    have hsolves := PlacedList.solves_equations_map f L N
    by_cases hN : pairSupport N ⊆ L.positions
    · by_cases hs : ∃ ρ, Solves (L.equations N) ρ
      · have hθ := PlacedList.principal_unifier hs
        have hθ' : Principal ((L.map f).equations (N.map f.sym2Map)) (L.unifier N) :=
          (principal_congr_solves hsolves _).2 hθ
        rw [PlacedList.contractRep_of_principal hN hθ,
          PlacedList.contractRep_of_principal (hsub.2 hN) hθ', Option.map_some, map_mk]
        refine congrArg some (mk_eq_mk.2 (PlacedList.Variant.of_eqOn ?_ fun q hq => ?_))
        · simp only [PlacedList.contractWith, PlacedList.positions_map, pairSupport_map,
            Finset.map_sdiff]
        · have hq' : q ∈ L.positions.map f := (Finset.mem_sdiff.1 hq).1
          obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hq'
          simp only [PlacedList.contractWith, PlacedList.item_map_apply]
      · have hs' : ¬ ∃ ρ, Solves ((L.map f).equations (N.map f.sym2Map)) ρ :=
          fun ⟨ρ, hρ⟩ => hs ⟨ρ, (hsolves ρ).1 hρ⟩
        rw [PlacedList.contractRep_of_not_solvable hs,
          PlacedList.contractRep_of_not_solvable hs', Option.map_none]
    · rw [PlacedList.contractRep_of_not_subset hN,
        PlacedList.contractRep_of_not_subset (fun h => hN (hsub.1 h)), Option.map_none]

/-- **Contraction commutes with moving back along an embedding**: `(f⁻¹ C)/N = f⁻¹ (C/(f N))`, for
every set of pairs `N`. -/
theorem comap_contract (f : S ↪ T) (C : PlacedConfiguration Symbol T) (N : Finset (Sym2 S)) :
    (C.comap f).contract N = (C.contract (N.map f.sym2Map)).map (·.comap f) := by
  induction C using ind with
  | h L =>
    rw [comap_mk, contract_mk, contract_mk]
    have hsub : pairSupport N ⊆ (L.comap f).positions ↔
        pairSupport (N.map f.sym2Map) ⊆ L.positions := by
      rw [pairSupport_map, Finset.map_subset_iff_subset_preimage]
      rfl
    have hsolves := PlacedList.solves_equations_comap f L N
    by_cases hN : pairSupport (N.map f.sym2Map) ⊆ L.positions
    · by_cases hs : ∃ ρ, Solves (L.equations (N.map f.sym2Map)) ρ
      · have hθ := PlacedList.principal_unifier hs
        have hθ' : Principal ((L.comap f).equations N) (L.unifier (N.map f.sym2Map)) :=
          (principal_congr_solves hsolves _).2 hθ
        rw [PlacedList.contractRep_of_principal (hsub.2 hN) hθ',
          PlacedList.contractRep_of_principal hN hθ, Option.map_some, comap_mk]
        refine congrArg some (mk_eq_mk.2 (PlacedList.Variant.of_eqOn ?_ fun q _ => rfl))
        ext q
        simp only [PlacedList.contractWith, PlacedList.mem_positions_comap, Finset.mem_sdiff,
          pairSupport_map, Finset.mem_map' f]
      · have hs' : ¬ ∃ ρ, Solves ((L.comap f).equations N) ρ :=
          fun ⟨ρ, hρ⟩ => hs ⟨ρ, (hsolves ρ).1 hρ⟩
        rw [PlacedList.contractRep_of_not_solvable hs',
          PlacedList.contractRep_of_not_solvable hs, Option.map_none]
    · rw [PlacedList.contractRep_of_not_subset (fun h => hN (hsub.1 h)),
        PlacedList.contractRep_of_not_subset hN, Option.map_none]

end PlacedConfiguration

namespace PlacedLabelledConfiguration

/-- Two labelled configurations with the same values and the same labels at their positions are
equal: off the positions, both labels are `Label.off`. -/
theorem ext_of_eqOn {C C' : PlacedLabelledConfiguration Symbol S} (hv : C.values = C'.values)
    (hl : ∀ p ∈ C.positions, C.label p = C'.label p) : C = C' := by
  refine PlacedLabelledConfiguration.ext hv (funext fun p => ?_)
  by_cases hp : p ∈ C.positions
  · exact hl p hp
  · have hp' : p ∉ C'.values.positions := by
      rw [← hv]
      exact hp
    rw [C.label_eq_off p hp, C'.label_eq_off p hp']

/-- The labelled configuration moved along an embedding `f : S ↪ T`: the value and the label at
`p` move to `f p`, and the positions outside the range of `f` are off. -/
noncomputable def map (f : S ↪ T) (C : PlacedLabelledConfiguration Symbol S) :
    PlacedLabelledConfiguration Symbol T where
  values := C.values.map f
  label := Function.extend f C.label fun _ => Label.off
  label_eq_off q hq := by
    by_cases h : ∃ p, f p = q
    · obtain ⟨p, rfl⟩ := h
      rw [f.injective.extend_apply]
      refine C.label_eq_off p fun hp => hq ?_
      rw [PlacedConfiguration.positions_map]
      exact Finset.mem_map_of_mem f hp
    · exact Function.extend_apply' _ _ q h
  labelledBy := C.labelledBy.map f fun p _ => f.injective.extend_apply _ _ p

/-- The values of a labelled configuration moved along `f` are its values moved along `f`. -/
@[simp] theorem map_values (f : S ↪ T) (C : PlacedLabelledConfiguration Symbol S) :
    (C.map f).values = C.values.map f := rfl

/-- The positions of a labelled configuration moved along `f` are its positions moved along
`f`. -/
@[simp] theorem positions_map (f : S ↪ T) (C : PlacedLabelledConfiguration Symbol S) :
    (C.map f).positions = C.positions.map f :=
  PlacedConfiguration.positions_map f C.values

/-- The label of a labelled configuration moved along `f` at `f p` is its label at `p`. -/
@[simp] theorem label_map_apply (f : S ↪ T) (C : PlacedLabelledConfiguration Symbol S) (p : S) :
    (C.map f).label (f p) = C.label p := by
  simp only [map]
  exact f.injective.extend_apply _ _ p

/-- The labelled configuration moved back along an embedding `f : S ↪ T`: the value and the label
at `f p` move to `p`, for the positions in the range of `f`. -/
noncomputable def comap (f : S ↪ T) (C : PlacedLabelledConfiguration Symbol T) :
    PlacedLabelledConfiguration Symbol S where
  values := C.values.comap f
  label := C.label ∘ f
  label_eq_off p hp :=
    C.label_eq_off (f p) fun h => hp (PlacedConfiguration.mem_positions_comap.2 h)
  labelledBy := C.labelledBy.comap f

/-- The values of a labelled configuration moved back along `f` are its values moved back along
`f`. -/
@[simp] theorem comap_values (f : S ↪ T) (C : PlacedLabelledConfiguration Symbol T) :
    (C.comap f).values = C.values.comap f := rfl

/-- The label of a labelled configuration moved back along `f` at `p` is its label at `f p`. -/
@[simp] theorem label_comap_apply (f : S ↪ T) (C : PlacedLabelledConfiguration Symbol T) (p : S) :
    (C.comap f).label p = C.label (f p) := rfl

/-- The positions of a labelled configuration moved back along `f` are those whose image is a
position. -/
@[simp] theorem mem_positions_comap {f : S ↪ T} {C : PlacedLabelledConfiguration Symbol T}
    {p : S} : p ∈ (C.comap f).positions ↔ f p ∈ C.positions :=
  PlacedConfiguration.mem_positions_comap

/-- Moving along the identity changes nothing. -/
theorem map_refl (C : PlacedLabelledConfiguration Symbol S) :
    C.map (Function.Embedding.refl S) = C :=
  ext_of_eqOn (PlacedConfiguration.map_refl C.values) fun p _ =>
    label_map_apply (Function.Embedding.refl S) C p

/-- Moving back along the identity changes nothing. -/
theorem comap_refl (C : PlacedLabelledConfiguration Symbol S) :
    C.comap (Function.Embedding.refl S) = C :=
  ext_of_eqOn (PlacedConfiguration.comap_refl C.values) fun _ _ => rfl

/-- Moving along `f` and then along `g` is moving along `g ∘ f`. -/
theorem map_map {U : Type x} (f : S ↪ T) (g : T ↪ U) (C : PlacedLabelledConfiguration Symbol S) :
    (C.map f).map g = C.map (f.trans g) := by
  refine ext_of_eqOn (PlacedConfiguration.map_map f g C.values) fun q hq => ?_
  rw [positions_map, positions_map, Finset.map_map, Finset.mem_map] at hq
  obtain ⟨p, -, rfl⟩ := hq
  exact (label_map_apply g (C.map f) (f p)).trans
    ((label_map_apply f C p).trans (label_map_apply (f.trans g) C p).symm)

/-- Moving along an embedding keeps the unit. -/
theorem map_one (f : S ↪ T) : (1 : PlacedLabelledConfiguration Symbol S).map f = 1 :=
  ext_of_eqOn (PlacedConfiguration.map_one f) fun q hq => by
    rw [positions_map, positions_one, Finset.map_empty] at hq
    exact absurd hq (Finset.notMem_empty q)

/-- Moving along a permutation of the positions is the transport along it. -/
theorem map_perm (π : Equiv.Perm S) (C : PlacedLabelledConfiguration Symbol S) :
    C.map π.toEmbedding = π • C := by
  refine ext_of_eqOn (PlacedConfiguration.map_perm π C.values) fun q hq => ?_
  rw [positions_map, Finset.mem_map] at hq
  obtain ⟨p, -, rfl⟩ := hq
  exact (label_map_apply π.toEmbedding C p).trans (label_smul π C p).symm

/-- **Moving along a commuting square.** For embeddings with `g ∘ i = j ∘ k`, moving back along
`i` and then along `k` is moving along `g` and then back along `j`, on every labelled
configuration whose positions that `g` sends into the range of `j` lie in the range of `i`, as
on a pullback square. -/
theorem map_comap_comm {A : Type*} {B : Type*} {i : A ↪ S} {k : A ↪ B} {g : S ↪ T} {j : B ↪ T}
    (hsq : ∀ a, g (i a) = j (k a)) {C : PlacedLabelledConfiguration Symbol S}
    (hC : ∀ s ∈ C.positions, ∀ b, g s = j b → ∃ a, i a = s) :
    (C.comap i).map k = (C.map g).comap j := by
  refine ext_of_eqOn (PlacedConfiguration.map_comap_comm hsq hC) fun b hb => ?_
  rw [positions_map, Finset.mem_map] at hb
  obtain ⟨a, -, rfl⟩ := hb
  rw [label_map_apply]
  show C.label (i a) = (C.map g).label (j (k a))
  rw [← hsq, label_map_apply]

/-- Moving back along `f` undoes moving along `f`. -/
theorem comap_map (f : S ↪ T) (C : PlacedLabelledConfiguration Symbol S) :
    (C.map f).comap f = C := by
  have h := map_comap_comm (i := Function.Embedding.refl S) (k := Function.Embedding.refl S)
    (g := f) (j := f) (fun _ => rfl) (C := C) fun s _ _ _ => ⟨s, rfl⟩
  rw [comap_refl, map_refl] at h
  exact h.symm

/-- Moving along `f` undoes moving back along `f`, on a labelled configuration whose positions lie
in the range of `f`. -/
theorem map_comap {f : S ↪ T} {C : PlacedLabelledConfiguration Symbol T}
    (hC : ∀ q ∈ C.positions, ∃ p, f p = q) : (C.comap f).map f = C := by
  have h := map_comap_comm (i := f) (k := f) (g := Function.Embedding.refl T)
    (j := Function.Embedding.refl T) (fun _ => rfl) fun q hq _ _ => hC q hq
  rwa [map_refl, comap_refl] at h

variable [DecidableEq S] [DecidableEq T]

/-- Moving along an embedding keeps the product. -/
theorem map_mul (f : S ↪ T) (C C' : PlacedLabelledConfiguration Symbol S) :
    (C * C').map f = C.map f * C'.map f := by
  refine ext_of_eqOn (PlacedConfiguration.map_mul f C.values C'.values) fun q hq => ?_
  rw [positions_map, Finset.mem_map] at hq
  obtain ⟨p, -, rfl⟩ := hq
  by_cases hp : p ∈ C.positions
  · have hp' : f p ∈ (C.map f).positions := by
      rw [positions_map]
      exact Finset.mem_map_of_mem f hp
    rw [label_map_apply, label_mul_of_mem_left hp, label_mul_of_mem_left hp', label_map_apply]
  · have hp' : f p ∉ (C.map f).positions := by
      rw [positions_map, Finset.mem_map']
      exact hp
    rw [label_map_apply, label_mul_of_mem_right hp, label_mul_of_mem_right hp', label_map_apply]

/-- Moving back along an embedding keeps the product. -/
theorem comap_mul (f : S ↪ T) (C C' : PlacedLabelledConfiguration Symbol T) :
    (C * C').comap f = C.comap f * C'.comap f := by
  refine ext_of_eqOn (PlacedConfiguration.comap_mul f C.values C'.values) fun p _ => ?_
  by_cases h : f p ∈ C.positions
  · rw [label_mul_of_mem_left (mem_positions_comap.2 h)]
    exact label_mul_of_mem_left (C' := C') h
  · have h' : p ∉ (C.comap f).positions := fun h' => h (mem_positions_comap.1 h')
    rw [label_mul_of_mem_right h']
    exact label_mul_of_mem_right (C' := C') h

/-- **Contraction commutes with moving along an embedding**: `(f C)/(f N) = f (C/N)`, for every
set of pairs `N`. -/
theorem map_contract (f : S ↪ T) (C : PlacedLabelledConfiguration Symbol S)
    (N : Finset (Sym2 S)) :
    (C.map f).contract (N.map f.sym2Map) = (C.contract N).map (·.map f) := by
  have hv := PlacedConfiguration.map_contract f C.values N
  cases hD : C.values.contract N with
  | none =>
    rw [hD, Option.map_none] at hv
    rw [contract_of_values_eq_none (C := C.map f) hv, contract_of_values_eq_none hD,
      Option.map_none]
  | some D =>
    rw [hD, Option.map_some] at hv
    rw [contract_of_values_eq_some (C := C.map f) hv, contract_of_values_eq_some hD,
      Option.map_some]
    refine congrArg some (ext_of_eqOn rfl fun q hq => ?_)
    have hq' : q ∈ D.positions.map f := by
      rw [← PlacedConfiguration.positions_map]
      exact hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hq'
    have hp' : f p ∈ (D.map f).positions := by
      rw [PlacedConfiguration.positions_map]
      exact Finset.mem_map_of_mem f hp
    rw [label_map_apply]
    exact (ite_eq_left hp').trans ((label_map_apply f C p).trans (ite_eq_left hp).symm)

/-- **Contraction commutes with moving back along an embedding**: `(f⁻¹ C)/N = f⁻¹ (C/(f N))`, for
every set of pairs `N`. -/
theorem comap_contract (f : S ↪ T) (C : PlacedLabelledConfiguration Symbol T)
    (N : Finset (Sym2 S)) :
    (C.comap f).contract N = (C.contract (N.map f.sym2Map)).map (·.comap f) := by
  have hv := PlacedConfiguration.comap_contract f C.values N
  cases hD : C.values.contract (N.map f.sym2Map) with
  | none =>
    rw [hD, Option.map_none] at hv
    rw [contract_of_values_eq_none (C := C.comap f) hv, contract_of_values_eq_none hD,
      Option.map_none]
  | some D =>
    rw [hD, Option.map_some] at hv
    rw [contract_of_values_eq_some (C := C.comap f) hv, contract_of_values_eq_some hD,
      Option.map_some]
    refine congrArg some (ext_of_eqOn rfl fun q hq => ?_)
    have hq0 : q ∈ (D.comap f).positions := hq
    have hq' : f q ∈ D.positions := PlacedConfiguration.mem_positions_comap.1 hq0
    rw [label_comap_apply]
    exact (ite_eq_left hq0).trans ((label_comap_apply f C q).trans (ite_eq_left hq').symm)

end PlacedLabelledConfiguration

end Contraction
