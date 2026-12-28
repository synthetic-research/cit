import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Matching

/-!
# Configurations on positions

Paper II (Algebra) at main bf83d994, Proposition 3.11(2) (ALG-023): in the list model as a linear
contraction system (Definition 3.1, ALG-013), "the configurations on `S` are the lists on `S` up to
variants fixing positions". Positions are taken in one fixed type `Pos`, as in
`LinearContractionSystem`.

* `PlacedList`: a *list on positions*, a finite set of positions with an item at each.
* `PlacedList.Variant`: two lists on positions are *variants fixing positions* when they have the
  same positions and one renaming of the variables takes the item of one to the item of the other
  at every position.
* `PlacedList.itemVars`: the variables of the items of a list (`mem_itemVars`), the same for
  lists with the same items (`itemVars_congr`), kept by transport (`itemVars_transport`), and
  renamed with the substitution (`itemVars_subst_of_rename`, from
  `Item.mem_vars_subst_of_rename` and `Term.mem_vars_rename`, the variables after a
  renaming).
* `PlacedConfiguration`: a *configuration on positions*, a list on positions up to variants fixing
  positions. Its `positions`, and its type at a position (`typ`): the sign and the symbol of the
  literal there (`Item.head`), nothing for a term, and nothing off the positions.
* The permutations of `Pos` act by moving the items (`PlacedList.transport`): `positions_smul`,
  `typ_smul` and `smul_eq_self`.
* The product: the two lists side by side, after renaming the variables of the second apart from
  those of the first (`mk_mul_mk_of_apart`, from the gluing lemma `PlacedList.Variant.glue`, which
  rests on `exists_perm_glue`). With `positions_mul`, `typ_mul_of_mem_left`,
  `typ_mul_of_mem_right`, `smul_mul`, `mul_comm_of_disjoint`, `mul_assoc` and `one_mul`.

Paper II defines the product on configurations with disjoint positions, and the laws of
`LinearContractionSystem` ask for nothing else. Here the product is defined on all configurations:
on a shared position the item of the first factor is kept. Associativity holds on all
configurations, commutativity only on disjoint positions.

The package declarations used are `exists_perm_extend`, `swapBlocks`, `swapBlocks_of_lt`, `bound`,
`lt_bound`, `Item.rename_rename`, `Item.rename_id`, `Item.rename_perm_symm`, `Item.rename_congr` and
`Item.mem_vars_rename` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Configuration.lean`),
and `Item.head` and `Item.head_rename`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`). The core declarations
used are `Item`, `Item.mem_vars_subst`, `Item.rename`, `Item.subst`, `Item.term`, `Item.vars`,
`Term`, `Term.mem_vars_subst`, `Term.rename`, `Term.var`, `Term.vars` and `Sign`.
-/

namespace Contraction

open TranscendentalSyntax

universe u v

variable {Symbol : Type u}

/-! ## Gluing two renamings -/

/-- Two renamings glue into one: on disjoint finite sets of variables `V` and `W`, with `σ` on `V`
and `τ` on `W` taking no common value, some renaming acts as `σ` on `V` and as `τ` on `W`. -/
theorem exists_perm_glue {V W : Finset ℕ} (σ τ : Equiv.Perm ℕ) (hVW : Disjoint V W)
    (h : ∀ x ∈ V, ∀ y ∈ W, σ x ≠ τ y) :
    ∃ μ : Equiv.Perm ℕ, (∀ x ∈ V, μ x = σ x) ∧ ∀ y ∈ W, μ y = τ y := by
  classical
  let f : ℕ → ℕ := fun x => if x ∈ V then σ x else τ x
  have hinj : Set.InjOn f ↑(V ∪ W) := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    by_cases hxV : x ∈ V <;> by_cases hyV : y ∈ V <;>
      simp only [f, hxV, hyV, ↓reduceIte] at hxy
    · exact σ.injective hxy
    · exact absurd hxy (h x hxV y (hy.resolve_left hyV))
    · exact absurd hxy.symm (h y hyV x (hx.resolve_left hxV))
    · exact τ.injective hxy
  obtain ⟨μ, hμ, -⟩ :=
    exists_perm_extend (S := V ∪ W) (V := (V ∪ W) ∪ (V ∪ W).image f)
    Finset.subset_union_left
    (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem f hx)) hinj
  refine ⟨μ, fun x hx => ?_, fun y hy => ?_⟩
  · rw [hμ x (Finset.mem_union_left _ hx)]
    simp [f, hx]
  · rw [hμ y (Finset.mem_union_right _ hy)]
    simp [f, Finset.disjoint_right.1 hVW hy]

/-! ## Variables after a renaming -/

/-- The variables of a renamed term are the images of its variables. The core's
`TranscendentalSyntax.Term.mem_vars_rename` states the same with `y = f x`, in
`Staging/Locations.lean`, outside the imports that `Lists/ConfigurationAlgebra` may reach. -/
theorem Term.mem_vars_rename {f : ℕ → ℕ} {t : Term Symbol} {y : ℕ} :
    y ∈ (t.rename f).vars ↔ ∃ x ∈ t.vars, f x = y := by
  simp only [TranscendentalSyntax.Term.rename, Term.mem_vars_subst, Term.vars,
    List.mem_singleton]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩

/-- When `θ'` is `θ` followed by a renaming `σ` on the variables of an expression `e`, the
variables of `e[θ']` are the images under `σ` of those of `e[θ]`. -/
theorem Item.mem_vars_subst_of_rename {θ θ' : ℕ → Term Symbol} {σ : ℕ → ℕ} {e : Item Symbol}
    (h : ∀ x ∈ e.vars, θ' x = (θ x).rename σ) {y : ℕ} :
    y ∈ (e.subst θ').vars ↔ ∃ z ∈ (e.subst θ).vars, σ z = y := by
  simp only [Item.mem_vars_subst]
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [h x hx, Term.mem_vars_rename] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, ⟨x, hx, hz⟩, rfl⟩
  · rintro ⟨z, ⟨x, hx, hz⟩, rfl⟩
    exact ⟨x, hx, by rw [h x hx, Term.mem_vars_rename]; exact ⟨z, hz, rfl⟩⟩

/-! ## Lists on positions -/

/-- A *list on positions*: an item at each position of a finite set of positions in `Pos`. The
values of `item` outside `positions` play no part. -/
structure PlacedList (Symbol : Type u) (Pos : Type v) where
  /-- The positions. -/
  positions : Finset Pos
  /-- The item at each position. -/
  item : Pos → Item Symbol

namespace PlacedList

variable {Pos : Type v}

/-- Rename the variables of every item. -/
def rename (σ : Equiv.Perm ℕ) (L : PlacedList Symbol Pos) : PlacedList Symbol Pos :=
  ⟨L.positions, fun p => (L.item p).rename σ⟩

/-- Apply a substitution to every item. -/
def subst (θ : ℕ → Term Symbol) (L : PlacedList Symbol Pos) : PlacedList Symbol Pos :=
  ⟨L.positions, fun p => (L.item p).subst θ⟩

/-- Two lists on positions are *variants fixing positions* when they have the same positions and
one is the other renamed, at each position. -/
def Variant (L L' : PlacedList Symbol Pos) : Prop :=
  L.positions = L'.positions ∧
    ∃ σ : Equiv.Perm ℕ, ∀ p ∈ L.positions, L'.item p = (L.item p).rename σ

theorem Variant.refl (L : PlacedList Symbol Pos) : Variant L L :=
  ⟨rfl, 1, fun p _ => by simp only [Equiv.Perm.coe_one, Item.rename_id]⟩

theorem Variant.symm {L L' : PlacedList Symbol Pos} (h : Variant L L') : Variant L' L := by
  obtain ⟨hpos, σ, hσ⟩ := h
  refine ⟨hpos.symm, σ.symm, fun p hp => ?_⟩
  rw [hσ p (hpos ▸ hp), Item.rename_perm_symm]

theorem Variant.trans {L L' L'' : PlacedList Symbol Pos} (h : Variant L L') (h' : Variant L' L'') :
    Variant L L'' := by
  obtain ⟨hpos, σ, hσ⟩ := h
  obtain ⟨hpos', τ, hτ⟩ := h'
  refine ⟨hpos.trans hpos', τ * σ, fun p hp => ?_⟩
  rw [hτ p (hpos ▸ hp), hσ p hp, Item.rename_rename, Equiv.Perm.coe_mul]

theorem variant_rename (σ : Equiv.Perm ℕ) (L : PlacedList Symbol Pos) :
    Variant L (L.rename σ) :=
  ⟨rfl, σ, fun _ _ => rfl⟩

/-- Two lists on positions with the same positions and the same items there are variants. -/
theorem Variant.of_eqOn {L L' : PlacedList Symbol Pos} (hpos : L.positions = L'.positions)
    (h : ∀ p ∈ L.positions, L'.item p = L.item p) : Variant L L' :=
  ⟨hpos, 1, fun p hp => by rw [h p hp, Equiv.Perm.coe_one, Item.rename_id]⟩

/-- The setoid of variants fixing positions. -/
instance variantSetoid : Setoid (PlacedList Symbol Pos) where
  r := Variant
  iseqv := ⟨Variant.refl, Variant.symm, Variant.trans⟩

/-! ### Transport along a permutation of positions -/

/-- Transport along a permutation of the positions: the item at `p` moves to `π p`. -/
def transport (π : Equiv.Perm Pos) (L : PlacedList Symbol Pos) : PlacedList Symbol Pos :=
  ⟨L.positions.map π.toEmbedding, fun p => L.item (π.symm p)⟩

theorem mem_transport_positions {π : Equiv.Perm Pos} {L : PlacedList Symbol Pos} {p : Pos} :
    p ∈ (L.transport π).positions ↔ π.symm p ∈ L.positions :=
  Finset.mem_map_equiv

theorem Variant.transport {L L' : PlacedList Symbol Pos} (π : Equiv.Perm Pos) (h : Variant L L') :
    Variant (L.transport π) (L'.transport π) := by
  obtain ⟨hpos, σ, hσ⟩ := h
  refine ⟨by rw [PlacedList.transport, PlacedList.transport, hpos], σ, fun p hp => ?_⟩
  exact hσ _ (mem_transport_positions.1 hp)

theorem transport_one (L : PlacedList Symbol Pos) : L.transport 1 = L := by
  cases L
  simp only [transport, mk.injEq]
  refine ⟨?_, rfl⟩
  ext p
  rw [Finset.mem_map_equiv]
  rfl

theorem transport_mul (π π' : Equiv.Perm Pos) (L : PlacedList Symbol Pos) :
    L.transport (π * π') = (L.transport π').transport π := by
  simp only [transport, mk.injEq]
  constructor
  · rw [Finset.map_map]
    rfl
  · rfl

/-! ### The variables of the items -/

/-- The variables of the items of a list on positions. Read on the list of a configuration `C`
after a principal unifier `θ` of the equations of `N`, they are `Par(C, N)`
(`mem_itemVars_subst`, `ConfigurationHiddenParameters.lean`); read on the list of its
contraction along `N`, `Par_res(C, N)` (Paper II, Section 6.2). The variables of the values of
a labelled list (`PlacedLabelledList.valueVars`, `Grounding.lean`) and those at the positions
in a given set (`PlacedList.varsOn`, `CommutativeConfiguration.lean`) are read through it. -/
def itemVars (L : PlacedList Symbol Pos) : Finset ℕ :=
  L.positions.biUnion fun p => (L.item p).vars.toFinset

/-- The variables of a list are those of its items. -/
theorem mem_itemVars {L : PlacedList Symbol Pos} {y : ℕ} :
    y ∈ L.itemVars ↔ ∃ p ∈ L.positions, y ∈ (L.item p).vars := by
  simp only [itemVars, Finset.mem_biUnion, List.mem_toFinset]

/-- Two lists with the same positions and the same items there have the same variables. -/
theorem itemVars_congr {L L' : PlacedList Symbol Pos} (hpos : L.positions = L'.positions)
    (h : ∀ p ∈ L.positions, L'.item p = L.item p) : L'.itemVars = L.itemVars := by
  ext y
  simp only [mem_itemVars, ← hpos]
  constructor
  · rintro ⟨p, hp, hy⟩
    refine ⟨p, hp, ?_⟩
    rw [← h p hp]
    exact hy
  · rintro ⟨p, hp, hy⟩
    refine ⟨p, hp, ?_⟩
    rw [h p hp]
    exact hy

/-- Transport keeps the variables of the items. -/
theorem itemVars_transport (π : Equiv.Perm Pos) (L : PlacedList Symbol Pos) :
    (L.transport π).itemVars = L.itemVars := by
  ext y
  simp only [mem_itemVars, PlacedList.transport, Finset.mem_map_equiv]
  constructor
  · rintro ⟨p, hp, hy⟩
    exact ⟨_, hp, hy⟩
  · rintro ⟨p, hp, hy⟩
    refine ⟨π p, ?_, ?_⟩
    · rw [Equiv.symm_apply_apply]
      exact hp
    · rw [Equiv.symm_apply_apply]
      exact hy

/-- Two substitutions that agree, up to a renaming `σ`, on the variables of `L` give lists whose
variables correspond under `σ`: `Item.mem_vars_subst_of_rename` at each position. -/
theorem itemVars_subst_of_rename {L : PlacedList Symbol Pos} {θ θ' : ℕ → Term Symbol}
    {σ : Equiv.Perm ℕ} (h : ∀ x ∈ L.itemVars, θ' x = (θ x).rename σ) :
    (L.subst θ').itemVars = (L.subst θ).itemVars.map σ.toEmbedding := by
  have key : ∀ p ∈ L.positions, ∀ {y : ℕ}, y ∈ ((L.item p).subst θ').vars ↔
      ∃ z ∈ ((L.item p).subst θ).vars, σ z = y := fun p hp =>
    Item.mem_vars_subst_of_rename fun x hx => h x (mem_itemVars.2 ⟨p, hp, hx⟩)
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_itemVars, PlacedList.subst]
  constructor
  · rintro ⟨p, hp, hy⟩
    obtain ⟨z, hz, rfl⟩ := (key p hp).1 hy
    exact ⟨z, ⟨p, hp, hz⟩, rfl⟩
  · rintro ⟨z, ⟨p, hp, hz⟩, rfl⟩
    exact ⟨p, hp, (key p hp).2 ⟨z, hz, rfl⟩⟩

/-! ### Variables and renaming apart -/

/-- A strict upper bound for the variables of the items at the positions. -/
def bound (L : PlacedList Symbol Pos) : ℕ := L.positions.sup fun p => Contraction.bound [L.item p]

theorem lt_bound {L : PlacedList Symbol Pos} {p : Pos} (hp : p ∈ L.positions) {x : ℕ}
    (hx : x ∈ (L.item p).vars) : x < L.bound :=
  lt_of_lt_of_le (Contraction.lt_bound ⟨L.item p, List.mem_singleton_self _, hx⟩)
    (Finset.le_sup (f := fun p => Contraction.bound [L.item p]) hp)

/-- Two lists on positions are *apart* when no item of one has a variable of an item of the
other. -/
def Apart (L L' : PlacedList Symbol Pos) : Prop :=
  ∀ p ∈ L.positions, ∀ q ∈ L'.positions, ∀ x ∈ (L.item p).vars, x ∉ (L'.item q).vars

theorem Apart.symm {L L' : PlacedList Symbol Pos} (h : Apart L L') : Apart L' L :=
  fun p hp q hq x hx hx' => h q hq p hp x hx' hx

/-- The renaming that puts a list apart from another: it sends every variable of `L'` above every
variable of `L`. -/
def apartPerm (L L' : PlacedList Symbol Pos) : Equiv.Perm ℕ := swapBlocks (L.bound + L'.bound)

/-- Renaming by `swapBlocks (M + L'.bound)` puts `L'` apart from every list whose bound is at most
`M`. -/
theorem apart_rename_swapBlocks {L L' : PlacedList Symbol Pos} {M : ℕ} (hM : L.bound ≤ M) :
    Apart L (L'.rename (swapBlocks (M + L'.bound))) := by
  intro p hp q hq x hx hx'
  obtain ⟨y, hy, rfl⟩ := Item.mem_vars_rename.1 hx'
  have h₁ := lt_bound hp hx
  have h₂ := lt_bound (L := L') hq hy
  rw [swapBlocks_of_lt (by omega)] at h₁
  omega

theorem apart_rename_apartPerm (L L' : PlacedList Symbol Pos) :
    Apart L (L'.rename (apartPerm L L')) :=
  apart_rename_swapBlocks le_rfl

theorem Apart.transport {L L' : PlacedList Symbol Pos} (h : Apart L L') (π : Equiv.Perm Pos) :
    Apart (L.transport π) (L'.transport π) := fun _ hp _ hq =>
  h _ (mem_transport_positions.1 hp) _ (mem_transport_positions.1 hq)

/-! ### Side by side -/

variable [DecidableEq Pos]

/-- Two lists on positions side by side: the items of `L` at its positions, those of `L'` at the
others. -/
def glue (L L' : PlacedList Symbol Pos) : PlacedList Symbol Pos :=
  ⟨L.positions ∪ L'.positions, fun p => if p ∈ L.positions then L.item p else L'.item p⟩

theorem glue_assoc (L L' L'' : PlacedList Symbol Pos) :
    (L.glue L').glue L'' = L.glue (L'.glue L'') := by
  simp only [glue, mk.injEq, Finset.union_assoc, true_and]
  funext p
  by_cases h : p ∈ L.positions
  · simp [h]
  · by_cases h' : p ∈ L'.positions <;> simp [h, h']

theorem transport_glue (π : Equiv.Perm Pos) (L L' : PlacedList Symbol Pos) :
    (L.glue L').transport π = (L.transport π).glue (L'.transport π) := by
  simp only [transport, glue, mk.injEq, Finset.map_union, true_and]
  funext p
  simp only [Finset.mem_map_equiv]

/-- **Gluing.** Variants of two lists apart from each other glue into a variant, when the variants
are apart from each other too. -/
theorem Variant.glue {L₁ L₁' L₂ L₂' : PlacedList Symbol Pos} (h₁ : Variant L₁ L₁')
    (h₂ : Variant L₂ L₂') (h : Apart L₁ L₂) (h' : Apart L₁' L₂') :
    Variant (L₁.glue L₂) (L₁'.glue L₂') := by
  classical
  obtain ⟨hpos₁, σ, hσ⟩ := h₁
  obtain ⟨hpos₂, τ, hτ⟩ := h₂
  have hVW : Disjoint L₁.itemVars L₂.itemVars := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, hxp⟩ := mem_itemVars.1 hx
    obtain ⟨q, hq, hxq⟩ := mem_itemVars.1 hx'
    exact h p hp q hq x hxp hxq
  obtain ⟨μ, hμσ, hμτ⟩ := exists_perm_glue σ τ hVW (by
    intro x hx y hy hxy
    obtain ⟨p, hp, hxp⟩ := mem_itemVars.1 hx
    obtain ⟨q, hq, hyq⟩ := mem_itemVars.1 hy
    have hx' : σ x ∈ (L₁'.item p).vars := by
      rw [hσ p hp]
      exact Item.mem_vars_rename.2 ⟨x, hxp, rfl⟩
    have hy' : τ y ∈ (L₂'.item q).vars := by
      rw [hτ q hq]
      exact Item.mem_vars_rename.2 ⟨y, hyq, rfl⟩
    rw [hxy] at hx'
    exact h' p (hpos₁ ▸ hp) q (hpos₂ ▸ hq) _ hx' hy')
  refine ⟨by rw [PlacedList.glue, PlacedList.glue, hpos₁, hpos₂], μ, fun p hp => ?_⟩
  simp only [PlacedList.glue]
  by_cases hp₁ : p ∈ L₁.positions
  · have hp₁' : p ∈ L₁'.positions := hpos₁ ▸ hp₁
    simp only [hp₁, hp₁', ↓reduceIte]
    rw [hσ p hp₁]
    exact Item.rename_congr fun x hx =>
      (hμσ x (mem_itemVars.2 ⟨p, hp₁, hx⟩)).symm
  · have hp₁' : p ∉ L₁'.positions := hpos₁ ▸ hp₁
    have hp₂ : p ∈ L₂.positions := (Finset.mem_union.1 hp).resolve_left hp₁
    simp only [hp₁, hp₁', ↓reduceIte]
    rw [hτ p hp₂]
    exact Item.rename_congr fun x hx =>
      (hμτ x (mem_itemVars.2 ⟨p, hp₂, hx⟩)).symm

theorem Apart.glue_left {L L' L'' : PlacedList Symbol Pos} (h : Apart L L'') (h' : Apart L' L'') :
    Apart (L.glue L') L'' := by
  intro p hp q hq x hx
  simp only [PlacedList.glue] at hp hx
  by_cases hpL : p ∈ L.positions
  · simp only [hpL, ↓reduceIte] at hx
    exact h p hpL q hq x hx
  · simp only [hpL, ↓reduceIte] at hx
    exact h' p ((Finset.mem_union.1 hp).resolve_left hpL) q hq x hx

theorem Apart.glue_right {L L' L'' : PlacedList Symbol Pos} (h : Apart L L') (h' : Apart L L'') :
    Apart L (L'.glue L'') :=
  (Apart.glue_left h.symm h'.symm).symm

/-- The representative of the product: side by side, after renaming apart. -/
def mulRep (L L' : PlacedList Symbol Pos) : PlacedList Symbol Pos :=
  L.glue (L'.rename (apartPerm L L'))

theorem variant_mulRep_of_apart {L L' : PlacedList Symbol Pos} (h : Apart L L') :
    Variant (L.mulRep L') (L.glue L') :=
  Variant.glue (Variant.refl L) (variant_rename _ L').symm (apart_rename_apartPerm L L') h

end PlacedList

/-! ## Configurations on positions -/

variable (Symbol) in
/-- A *configuration on positions in `Pos`* (Paper II, Proposition 3.11(2), ALG-023): a list on
positions up to variants fixing positions. -/
def PlacedConfiguration (Pos : Type v) : Type (max u v) :=
  Quotient (PlacedList.variantSetoid (Symbol := Symbol) (Pos := Pos))

namespace PlacedConfiguration

variable {Pos : Type v}

/-- The configuration of a list on positions. -/
def mk (L : PlacedList Symbol Pos) : PlacedConfiguration Symbol Pos := Quotient.mk _ L

theorem mk_eq_mk {L L' : PlacedList Symbol Pos} : mk L = mk L' ↔ L.Variant L' :=
  Quotient.eq

@[elab_as_elim]
theorem ind {motive : PlacedConfiguration Symbol Pos → Prop} (h : ∀ L, motive (mk L))
    (C : PlacedConfiguration Symbol Pos) : motive C :=
  Quotient.ind h C

theorem mk_rename (σ : Equiv.Perm ℕ) (L : PlacedList Symbol Pos) : mk (L.rename σ) = mk L :=
  (mk_eq_mk.2 (PlacedList.variant_rename σ L)).symm

/-- Every list on positions has a variant apart from any given one. -/
theorem exists_apart (L₀ L : PlacedList Symbol Pos) : ∃ L', mk L' = mk L ∧ L₀.Apart L' :=
  ⟨L.rename (PlacedList.apartPerm L₀ L), mk_rename _ L,
    PlacedList.apart_rename_apartPerm L₀ L⟩

/-- Every list on positions has a variant apart from any two given ones. -/
theorem exists_apart₂ (L₁ L₂ L : PlacedList Symbol Pos) :
    ∃ L', mk L' = mk L ∧ L₁.Apart L' ∧ L₂.Apart L' :=
  ⟨L.rename (swapBlocks (L₁.bound + L₂.bound + L.bound)), mk_rename _ L,
    PlacedList.apart_rename_swapBlocks (by omega), PlacedList.apart_rename_swapBlocks (by omega)⟩

/-- The positions of a configuration. -/
def positions (C : PlacedConfiguration Symbol Pos) : Finset Pos :=
  Quotient.liftOn C PlacedList.positions fun _ _ h => h.1

@[simp] theorem positions_mk (L : PlacedList Symbol Pos) : (mk L).positions = L.positions := rfl

/-- The configuration on no position, the unit of the product. -/
instance : One (PlacedConfiguration Symbol Pos) := ⟨mk ⟨∅, fun _ => .term (.var 0)⟩⟩

theorem positions_one : (1 : PlacedConfiguration Symbol Pos).positions = ∅ := rfl

/-! ### Transport -/

/-- Permutations of `Pos` transport configurations. -/
instance : MulAction (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) where
  smul π := Quotient.map (PlacedList.transport π) fun _ _ h => h.transport π
  one_smul C := by
    induction C using ind with
    | h L => exact congrArg mk (PlacedList.transport_one L)
  mul_smul π π' C := by
    induction C using ind with
    | h L => exact congrArg mk (PlacedList.transport_mul π π' L)

theorem smul_mk (π : Equiv.Perm Pos) (L : PlacedList Symbol Pos) :
    π • mk L = mk (L.transport π) := rfl

theorem positions_smul (π : Equiv.Perm Pos) (C : PlacedConfiguration Symbol Pos) :
    (π • C).positions = C.positions.map π.toEmbedding := by
  induction C using ind with
  | h L => rfl

theorem smul_eq_self {π : Equiv.Perm Pos} {C : PlacedConfiguration Symbol Pos}
    (h : ∀ p ∈ C.positions, π p = p) : π • C = C := by
  induction C using ind with
  | h L =>
    rw [smul_mk]
    have hsymm : ∀ p ∈ L.positions, π.symm p = p := fun p hp => by
      rw [Equiv.symm_apply_eq]
      exact (h p hp).symm
    refine mk_eq_mk.2 (PlacedList.Variant.symm (PlacedList.Variant.of_eqOn ?_ fun p hp => ?_))
    · ext p
      rw [PlacedList.mem_transport_positions]
      constructor
      · intro hp
        rwa [hsymm p hp]
      · intro hp
        have hfix := h _ hp
        rw [Equiv.apply_symm_apply] at hfix
        rwa [← hfix] at hp
    · show L.item (π.symm p) = L.item p
      rw [hsymm p hp]

variable [DecidableEq Pos]

/-- The type of a configuration at a position: the head of its item there, the sign and the symbol
of a literal or `none` for a term (Paper II, Proposition 3.11(2)), and `none` off the
positions. -/
def typ (C : PlacedConfiguration Symbol Pos) (p : Pos) : Option (Sign × Symbol) :=
  Quotient.liftOn C (fun L => if p ∈ L.positions then Item.head (L.item p) else none)
    fun L L' h => by
      obtain ⟨hpos, σ, hσ⟩ := h
      by_cases hp : p ∈ L.positions
      · have hp' : p ∈ L'.positions := hpos ▸ hp
        simp only [hp, hp', ↓reduceIte, hσ p hp, Item.head_rename]
      · have hp' : p ∉ L'.positions := hpos ▸ hp
        simp only [hp, hp', ↓reduceIte]

theorem typ_mk_of_mem {L : PlacedList Symbol Pos} {p : Pos} (hp : p ∈ L.positions) :
    (mk L).typ p = Item.head (L.item p) := by
  simp only [typ, mk, Quotient.liftOn_mk, hp, ↓reduceIte]

theorem typ_mk_of_not_mem {L : PlacedList Symbol Pos} {p : Pos} (hp : p ∉ L.positions) :
    (mk L).typ p = none := by
  simp only [typ, mk, Quotient.liftOn_mk, hp, ↓reduceIte]

theorem typ_smul (π : Equiv.Perm Pos) (C : PlacedConfiguration Symbol Pos) (p : Pos) :
    (π • C).typ (π p) = C.typ p := by
  induction C using ind with
  | h L =>
    rw [smul_mk]
    by_cases hp : p ∈ L.positions
    · rw [typ_mk_of_mem (PlacedList.mem_transport_positions.2 (by simpa using hp)),
        typ_mk_of_mem hp]
      simp [PlacedList.transport]
    · rw [typ_mk_of_not_mem (fun h => hp (by simpa using PlacedList.mem_transport_positions.1 h)),
        typ_mk_of_not_mem hp]

/-! ### The product -/

/-- The product of two configurations: their lists side by side, after renaming apart. On
configurations with disjoint positions it is Paper II's product; on others the items of the first
win. -/
instance : Mul (PlacedConfiguration Symbol Pos) where
  mul := Quotient.map₂ PlacedList.mulRep fun L₁ L₂ h L₁' L₂' h' =>
    PlacedList.Variant.glue h
      ((PlacedList.variant_rename _ L₁').symm.trans
        (h'.trans (PlacedList.variant_rename _ L₂')))
      (PlacedList.apart_rename_apartPerm L₁ L₁') (PlacedList.apart_rename_apartPerm L₂ L₂')

theorem mk_mul_mk (L L' : PlacedList Symbol Pos) : mk L * mk L' = mk (L.mulRep L') := rfl

theorem mk_mul_mk_of_apart {L L' : PlacedList Symbol Pos} (h : L.Apart L') :
    mk L * mk L' = mk (L.glue L') :=
  mk_eq_mk.2 (PlacedList.variant_mulRep_of_apart h)

theorem positions_mul (C C' : PlacedConfiguration Symbol Pos) :
    (C * C').positions = C.positions ∪ C'.positions := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L' => rfl

theorem typ_mul_of_mem_left {C C' : PlacedConfiguration Symbol Pos} {p : Pos}
    (hp : p ∈ C.positions) : (C * C').typ p = C.typ p := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L' =>
      have hp' : p ∈ L.positions := hp
      rw [mk_mul_mk, typ_mk_of_mem (Finset.mem_union_left _ hp'), typ_mk_of_mem hp']
      simp only [PlacedList.mulRep, PlacedList.glue, hp', ↓reduceIte]

theorem typ_mul_of_mem_right {C C' : PlacedConfiguration Symbol Pos} {p : Pos}
    (hp : p ∉ C.positions) (hp' : p ∈ C'.positions) : (C * C').typ p = C'.typ p := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L' =>
      have hpL : p ∉ L.positions := hp
      have hpL' : p ∈ L'.positions := hp'
      rw [mk_mul_mk, typ_mk_of_mem (Finset.mem_union_right _ hpL'), typ_mk_of_mem hpL']
      simp only [PlacedList.mulRep, PlacedList.glue, PlacedList.rename, hpL, ↓reduceIte,
        Item.head_rename]

theorem smul_mul (π : Equiv.Perm Pos) (C C' : PlacedConfiguration Symbol Pos) :
    π • (C * C') = π • C * π • C' := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L₀ =>
      obtain ⟨L', hL', hap⟩ := exists_apart L L₀
      rw [← hL', mk_mul_mk_of_apart hap, smul_mk, smul_mk, smul_mk, PlacedList.transport_glue,
        mk_mul_mk_of_apart (hap.transport π)]

theorem mul_comm_of_disjoint {C C' : PlacedConfiguration Symbol Pos}
    (h : Disjoint C.positions C'.positions) : C * C' = C' * C := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L₀ =>
      obtain ⟨L', hL', hap⟩ := exists_apart L L₀
      rw [← hL'] at h ⊢
      rw [mk_mul_mk_of_apart hap, mk_mul_mk_of_apart hap.symm]
      refine mk_eq_mk.2 (PlacedList.Variant.of_eqOn (Finset.union_comm _ _) fun p hp => ?_)
      simp only [PlacedList.glue]
      by_cases hpL : p ∈ L.positions
      · have hpL' : p ∉ L'.positions := Finset.disjoint_left.1 h hpL
        simp only [hpL, hpL', ↓reduceIte]
      · have hpL' : p ∈ L'.positions := (Finset.mem_union.1 hp).resolve_left hpL
        simp only [hpL, hpL', ↓reduceIte]

/-- The product is associative, on all configurations. -/
theorem mul_assoc (C C' C'' : PlacedConfiguration Symbol Pos) : C * C' * C'' = C * (C' * C'') := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L₀ =>
      induction C'' using ind with
      | h L₀' =>
        obtain ⟨L', hL', hap⟩ := exists_apart L L₀
        obtain ⟨L'', hL'', hap₁, hap₂⟩ := exists_apart₂ L L' L₀'
        rw [← hL', ← hL'', mk_mul_mk_of_apart hap, mk_mul_mk_of_apart (hap₁.glue_left hap₂),
          mk_mul_mk_of_apart hap₂, mk_mul_mk_of_apart (hap.glue_right hap₁),
          PlacedList.glue_assoc]

theorem one_mul (C : PlacedConfiguration Symbol Pos) : 1 * C = C := by
  induction C using ind with
  | h L =>
    refine mk_eq_mk.2 (PlacedList.Variant.symm
      ⟨?_, PlacedList.apartPerm ⟨∅, fun _ => .term (.var 0)⟩ L, fun p _ => ?_⟩)
    · simp [PlacedList.mulRep, PlacedList.glue, PlacedList.rename]
    · simp [PlacedList.mulRep, PlacedList.glue, PlacedList.rename]

end PlacedConfiguration

end Contraction
