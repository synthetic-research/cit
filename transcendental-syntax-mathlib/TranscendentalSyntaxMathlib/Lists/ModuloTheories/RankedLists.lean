import TranscendentalSyntaxMathlib.EquationalTheories.Theories
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Configuration
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Ranked lists on positions, and their variants modulo an equational theory

Paper II (Algebra) at main c21fa109, Section 3.6 (*Separating instances*), the paragraph before
Definition 3.41 (ALG-191): "Configurations are ranked lists up to variants modulo `E`, with
positions fixed, as in commutative contraction." This module defines the lists and the variants;
`Lists/ModuloTheories/Configurations.lean` takes the quotient.

* `RankedItem`: an item of a list, its head and its argument, a term of the core's `RankedTerm`
  (ES2022's terms). The head is the sign and the symbol of a literal, or `none` for a term. The
  symbols of literals, their colours, are taken in the type `Symbol` of the symbols of terms.
* `RankedList`: an item at each position of a finite set of positions in `Pos`, with its variables
  (`vars`), its instances under a substitution (`subst`), the list of the positions outside a set
  (`sdiff`), one position more (`extend`), transport along a permutation of the positions
  (`transport`) and two lists side by side (`glue`). A list is *ranked* (`Ranked`) when its
  arguments respect the arities.
* `RankedList.VariantMod E`: two lists are *variants modulo `E` fixing positions* when they have
  the same positions and one renaming of the variables takes the argument at each position of the
  first to an argument equal modulo `E` to that of the second there, under the same head. It is an
  equivalence (`VariantMod.refl`, `VariantMod.symm`, `VariantMod.trans`).
* `VariantMod.glue`: variants of two lists apart from each other glue into a variant when the
  variants are apart from each other too, for every theory, regular or not. Where the two
  renamings send variables of the two lists to one variable, that variable is missing from the
  variant on one side; renaming it there to a fresh variable keeps that side's equalities, since
  `=_E` is stable under substitution (`EquationalTheory.eqv_subst`).

The lists are a type of their own, and not `PlacedList`
(`Lists/ConfigurationAlgebra/PlacedConfiguration.lean`) through an encoding of ranked terms:
variants modulo `E` compare arguments by `=_E`, which is defined on `RankedTerm`, while the variant
lemmas of `PlacedList` use the equality of items. The operations follow those of `PlacedList`.

Uses, from the core: from `Interactions/Sign.lean`, `Sign`; from `Sources/RankedTerms.lean`,
`RankedTerm` with `var`, `subst` with `subst_var`, and `RespectsArity` with `respectsArity_subst`.
From this package: from `EquationalTheories/Terms.lean`, `vars` with `vars_var` and
`mem_vars_subst`, `subst_subst`, `subst_congr` and `subst_var_self`; from
`EquationalTheories/Theories.lean`, `EquationalTheory`, `Eqv` with `Eqv.refl`, `Eqv.symm`,
`Eqv.trans` and `Eqv.respectsArity_iff`, and `eqv_subst`; from
`Lists/ConfigurationAlgebra/Configuration.lean`, `exists_perm_extend`, `swapBlocks` and
`swapBlocks_of_lt`.

From Mathlib, the main notions only: `Finset.biUnion`, `Finset.sup`, `Finset.map` and
`Function.update`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm

universe u v

variable {Symbol : Type u} {ar : Symbol → ℕ}

/-- An item of a ranked list (Paper II, Section 3.6, with the items of Section 3.5): its head, the
sign and the symbol of a literal, or `none` for a term, and its argument. The symbol of a literal,
its colour, is taken in the type `Symbol` of the symbols of terms. -/
structure RankedItem (Symbol : Type u) where
  /-- The head: the sign and the symbol of a literal, or `none` for a term. -/
  head : Option (Sign × Symbol)
  /-- The argument. -/
  arg : RankedTerm Symbol

/-- A list on positions over ranked terms: an item at each position of a finite set of positions
in `Pos`. The values of `item` outside `positions` play no part. -/
structure RankedList (Symbol : Type u) (Pos : Type v) where
  /-- The positions. -/
  positions : Finset Pos
  /-- The item at each position. -/
  item : Pos → RankedItem Symbol

/-- Renaming the variables by `σ` and then by `τ` renames them by `τ ∘ σ`. -/
theorem subst_rename_rename (σ τ : ℕ → ℕ) (t : RankedTerm Symbol) :
    subst (fun x => .var (τ x)) (subst (fun x => .var (σ x)) t) = subst (fun x => .var (τ (σ x))) t
    := by
  rw [RankedTerm.subst_subst]
  rfl

/-- A renaming that fixes the variables of a term fixes the term. -/
theorem subst_rename_of_forall {σ : ℕ → ℕ} {t : RankedTerm Symbol}
    (h : ∀ x ∈ RankedTerm.vars t, σ x = x) : subst (fun x => .var (σ x)) t = t := by
  conv_rhs => rw [← subst_var_self t]
  exact subst_congr fun x hx => by rw [h x hx]

/-- The variables of a renamed term are the images of its variables. -/
theorem mem_vars_subst_rename {σ : ℕ → ℕ} {t : RankedTerm Symbol} {x : ℕ} :
    x ∈ RankedTerm.vars (subst (fun y => .var (σ y)) t) ↔ ∃ y ∈ RankedTerm.vars t, σ y = x := by
  rw [mem_vars_subst]
  simp only [vars_var, Finset.mem_singleton]
  exact exists_congr fun y => and_congr_right fun _ => eq_comm

namespace RankedList

variable {Pos : Type v}

/-! ## Variables, ranked lists and substitution -/

/-- The variables of the arguments at the positions. -/
def vars (L : RankedList Symbol Pos) : Finset ℕ :=
  L.positions.biUnion fun p => RankedTerm.vars (L.item p).arg

theorem mem_vars {L : RankedList Symbol Pos} {x : ℕ} :
    x ∈ L.vars ↔ ∃ p ∈ L.positions, x ∈ RankedTerm.vars (L.item p).arg :=
  Finset.mem_biUnion

/-- The variables of the argument at a position are variables of the list. -/
theorem vars_subset {L : RankedList Symbol Pos} {p : Pos} (hp : p ∈ L.positions) :
    RankedTerm.vars (L.item p).arg ⊆ L.vars :=
  fun _ hx => mem_vars.2 ⟨p, hp, hx⟩

/-- A list is *ranked* (Paper II, Section 3.6) when its arguments respect the arities `ar`. -/
def Ranked (ar : Symbol → ℕ) (L : RankedList Symbol Pos) : Prop :=
  ∀ p ∈ L.positions, RespectsArity ar (L.item p).arg

/-- The instance of a list under a substitution: the substitution applied to every argument, with
the heads kept. -/
def subst (θ : ℕ → RankedTerm Symbol) (L : RankedList Symbol Pos) : RankedList Symbol Pos :=
  ⟨L.positions, fun p => ⟨(L.item p).head, RankedTerm.subst θ (L.item p).arg⟩⟩

@[simp] theorem positions_subst (θ : ℕ → RankedTerm Symbol) (L : RankedList Symbol Pos) :
    (L.subst θ).positions = L.positions :=
  rfl

@[simp] theorem head_subst (θ : ℕ → RankedTerm Symbol) (L : RankedList Symbol Pos) (p : Pos) :
    ((L.subst θ).item p).head = (L.item p).head :=
  rfl

@[simp] theorem arg_subst (θ : ℕ → RankedTerm Symbol) (L : RankedList Symbol Pos) (p : Pos) :
    ((L.subst θ).item p).arg = RankedTerm.subst θ (L.item p).arg :=
  rfl

/-- Substituting `τ` and then `σ` substitutes the values of `τ` under `σ`. -/
theorem subst_subst (σ τ : ℕ → RankedTerm Symbol) (L : RankedList Symbol Pos) :
    (L.subst τ).subst σ = L.subst fun x => RankedTerm.subst σ (τ x) := by
  simp only [subst, RankedTerm.subst_subst]

/-- The variables of an instance: those of the values of the variables of the list. -/
theorem mem_vars_subst {θ : ℕ → RankedTerm Symbol} {L : RankedList Symbol Pos} {x : ℕ} :
    x ∈ (L.subst θ).vars ↔ ∃ y ∈ L.vars, x ∈ RankedTerm.vars (θ y) := by
  simp only [mem_vars, positions_subst, arg_subst, RankedTerm.mem_vars_subst]
  constructor
  · rintro ⟨p, hp, y, hy, hx⟩
    exact ⟨y, ⟨p, hp, hy⟩, hx⟩
  · rintro ⟨y, ⟨p, hp, hy⟩, hx⟩
    exact ⟨p, hp, y, hy, hx⟩

/-- The variables of a renamed list are the images of its variables. -/
theorem mem_vars_subst_rename {σ : ℕ → ℕ} {L : RankedList Symbol Pos} {x : ℕ} :
    x ∈ (L.subst fun y => .var (σ y)).vars ↔ ∃ y ∈ L.vars, σ y = x := by
  rw [mem_vars_subst]
  simp only [vars_var, Finset.mem_singleton]
  exact exists_congr fun y => and_congr_right fun _ => eq_comm

/-- An instance of a ranked list under a substitution of ranked terms is ranked. -/
theorem Ranked.subst {L : RankedList Symbol Pos} (hL : L.Ranked ar) {θ : ℕ → RankedTerm Symbol}
    (hθ : ∀ x, RespectsArity ar (θ x)) : (L.subst θ).Ranked ar :=
  fun p hp => respectsArity_subst ar hθ _ (hL p hp)

/-! ## Positions outside a set, one position more, and transport -/

/-- Transport along a permutation of the positions: the item at `p` moves to `π p`. -/
def transport (π : Equiv.Perm Pos) (L : RankedList Symbol Pos) : RankedList Symbol Pos :=
  ⟨L.positions.map π.toEmbedding, fun p => L.item (π.symm p)⟩

theorem mem_transport_positions {π : Equiv.Perm Pos} {L : RankedList Symbol Pos} {p : Pos} :
    p ∈ (L.transport π).positions ↔ π.symm p ∈ L.positions :=
  Finset.mem_map_equiv

theorem transport_one (L : RankedList Symbol Pos) : L.transport 1 = L := by
  cases L
  simp only [transport, mk.injEq]
  refine ⟨?_, rfl⟩
  ext p
  rw [Finset.mem_map_equiv]
  rfl

theorem transport_mul (π π' : Equiv.Perm Pos) (L : RankedList Symbol Pos) :
    L.transport (π * π') = (L.transport π').transport π := by
  simp only [transport, mk.injEq]
  constructor
  · rw [Finset.map_map]
    rfl
  · rfl

/-- Transport keeps the variables. -/
theorem vars_transport (π : Equiv.Perm Pos) (L : RankedList Symbol Pos) :
    (L.transport π).vars = L.vars := by
  ext x
  simp only [mem_vars, mem_transport_positions]
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨_, hp, hx⟩
  · rintro ⟨p, hp, hx⟩
    refine ⟨π p, ?_, ?_⟩
    · rwa [Equiv.symm_apply_apply]
    · show x ∈ RankedTerm.vars (L.item (π.symm (π p))).arg
      rwa [Equiv.symm_apply_apply]

theorem Ranked.transport {L : RankedList Symbol Pos} (hL : L.Ranked ar) (π : Equiv.Perm Pos) :
    (L.transport π).Ranked ar :=
  fun _ hp => hL _ (mem_transport_positions.1 hp)

variable [DecidableEq Pos]

/-- The list of the positions outside `S`. -/
def sdiff (L : RankedList Symbol Pos) (S : Finset Pos) : RankedList Symbol Pos :=
  ⟨L.positions \ S, L.item⟩

@[simp] theorem positions_sdiff (L : RankedList Symbol Pos) (S : Finset Pos) :
    (L.sdiff S).positions = L.positions \ S :=
  rfl

@[simp] theorem item_sdiff (L : RankedList Symbol Pos) (S : Finset Pos) :
    (L.sdiff S).item = L.item :=
  rfl

/-- Taking the positions outside a set commutes with substitution. -/
theorem sdiff_subst (θ : ℕ → RankedTerm Symbol) (L : RankedList Symbol Pos) (S : Finset Pos) :
    (L.subst θ).sdiff S = (L.sdiff S).subst θ :=
  rfl

/-- The positions outside `S` and then outside `S'` are those outside `S ∪ S'`. -/
theorem sdiff_sdiff (L : RankedList Symbol Pos) (S S' : Finset Pos) :
    (L.sdiff S).sdiff S' = L.sdiff (S ∪ S') := by
  simp only [sdiff, mk.injEq, and_true]
  exact sdiff_sdiff_left

theorem vars_sdiff_subset (L : RankedList Symbol Pos) (S : Finset Pos) :
    (L.sdiff S).vars ⊆ L.vars :=
  fun _ hx => by
    obtain ⟨p, hp, hx⟩ := mem_vars.1 hx
    exact mem_vars.2 ⟨p, (Finset.mem_sdiff.1 hp).1, hx⟩

theorem Ranked.sdiff {L : RankedList Symbol Pos} (hL : L.Ranked ar) (S : Finset Pos) :
    (L.sdiff S).Ranked ar :=
  fun p hp => hL p (Finset.mem_sdiff.1 hp).1

/-- The list with one position more, `r`, holding the item `e`. -/
def extend (L : RankedList Symbol Pos) (r : Pos) (e : RankedItem Symbol) : RankedList Symbol Pos :=
  ⟨Insert.insert r L.positions, Function.update L.item r e⟩

@[simp] theorem positions_extend (L : RankedList Symbol Pos) (r : Pos) (e : RankedItem Symbol) :
    (L.extend r e).positions = Insert.insert r L.positions :=
  rfl

theorem item_extend_self (L : RankedList Symbol Pos) (r : Pos) (e : RankedItem Symbol) :
    (L.extend r e).item r = e := by
  simp only [extend, Function.update_self]

theorem item_extend_of_ne (L : RankedList Symbol Pos) {r p : Pos} (e : RankedItem Symbol)
    (h : p ≠ r) : (L.extend r e).item p = L.item p := by
  simp only [extend, Function.update_of_ne h]

theorem Ranked.extend {L : RankedList Symbol Pos} (hL : L.Ranked ar) (r : Pos)
    {e : RankedItem Symbol} (he : RespectsArity ar e.arg) : (L.extend r e).Ranked ar := by
  intro p hp
  by_cases hpr : p = r
  · rw [hpr, item_extend_self]
    exact he
  · rw [item_extend_of_ne L e hpr]
    exact hL p ((Finset.mem_insert.1 hp).resolve_left hpr)

/-! ## Side by side -/

/-- Two lists on positions side by side: the items of `L` at its positions, those of `L'` at the
others. -/
def glue (L L' : RankedList Symbol Pos) : RankedList Symbol Pos :=
  ⟨L.positions ∪ L'.positions, fun p => if p ∈ L.positions then L.item p else L'.item p⟩

@[simp] theorem positions_glue (L L' : RankedList Symbol Pos) :
    (L.glue L').positions = L.positions ∪ L'.positions :=
  rfl

theorem item_glue_of_mem {L L' : RankedList Symbol Pos} {p : Pos} (hp : p ∈ L.positions) :
    (L.glue L').item p = L.item p :=
  ite_eq_left hp

theorem item_glue_of_not_mem {L L' : RankedList Symbol Pos} {p : Pos} (hp : p ∉ L.positions) :
    (L.glue L').item p = L'.item p :=
  ite_eq_right hp

theorem glue_assoc (L L' L'' : RankedList Symbol Pos) :
    (L.glue L').glue L'' = L.glue (L'.glue L'') := by
  simp only [glue, mk.injEq, Finset.union_assoc, true_and]
  funext p
  by_cases h : p ∈ L.positions
  · simp [h]
  · by_cases h' : p ∈ L'.positions <;> simp [h, h']

theorem transport_glue (π : Equiv.Perm Pos) (L L' : RankedList Symbol Pos) :
    (L.glue L').transport π = (L.transport π).glue (L'.transport π) := by
  simp only [transport, glue, mk.injEq, Finset.map_union, true_and]
  funext p
  simp only [Finset.mem_map_equiv]

theorem vars_glue_subset (L L' : RankedList Symbol Pos) : (L.glue L').vars ⊆ L.vars ∪ L'.vars :=
  fun x hx => by
    obtain ⟨p, hp, hx⟩ := mem_vars.1 hx
    by_cases hpL : p ∈ L.positions
    · rw [item_glue_of_mem hpL] at hx
      exact Finset.mem_union_left _ (mem_vars.2 ⟨p, hpL, hx⟩)
    · rw [item_glue_of_not_mem hpL] at hx
      exact Finset.mem_union_right _
        (mem_vars.2 ⟨p, (Finset.mem_union.1 hp).resolve_left hpL, hx⟩)

theorem Ranked.glue {L L' : RankedList Symbol Pos} (hL : L.Ranked ar) (hL' : L'.Ranked ar) :
    (L.glue L').Ranked ar := by
  intro p hp
  by_cases hpL : p ∈ L.positions
  · rw [item_glue_of_mem hpL]
    exact hL p hpL
  · rw [item_glue_of_not_mem hpL]
    exact hL' p ((Finset.mem_union.1 hp).resolve_left hpL)

end RankedList

namespace RankedList

variable {Pos : Type v}

/-! ## Renaming apart -/

/-- Two lists are *apart* when they have no variable in common. -/
def Apart (L L' : RankedList Symbol Pos) : Prop :=
  Disjoint L.vars L'.vars

theorem Apart.symm {L L' : RankedList Symbol Pos} (h : L.Apart L') : L'.Apart L :=
  Disjoint.symm h

theorem Apart.transport {L L' : RankedList Symbol Pos} (h : L.Apart L') (π : Equiv.Perm Pos) :
    (L.transport π).Apart (L'.transport π) := by
  rw [Apart, vars_transport, vars_transport]
  exact h

/-- A strict upper bound for the variables. -/
def bound (L : RankedList Symbol Pos) : ℕ :=
  L.vars.sup id + 1

theorem lt_bound {L : RankedList Symbol Pos} {x : ℕ} (hx : x ∈ L.vars) : x < L.bound :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)

/-- The renaming that puts a list apart from another: it sends every variable of `L'` above every
variable of `L`. -/
def apartPerm (L L' : RankedList Symbol Pos) : Equiv.Perm ℕ :=
  swapBlocks (L.bound + L'.bound)

/-- Renaming by `swapBlocks (M + L'.bound)` puts `L'` apart from every list whose bound is at most
`M`. -/
theorem apart_rename_swapBlocks {L L' : RankedList Symbol Pos} {M : ℕ} (hM : L.bound ≤ M) :
    L.Apart (L'.subst fun x => .var (swapBlocks (M + L'.bound) x)) := by
  rw [Apart, Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨y, hy, rfl⟩ := mem_vars_subst_rename.1 hx'
  have h₁ := lt_bound hx
  have h₂ := lt_bound hy
  rw [swapBlocks_of_lt (by omega)] at h₁
  omega

theorem apart_rename_apartPerm (L L' : RankedList Symbol Pos) :
    L.Apart (L'.subst fun x => .var (apartPerm L L' x)) :=
  apart_rename_swapBlocks le_rfl

variable [DecidableEq Pos]

theorem Apart.glue_left {L L' L'' : RankedList Symbol Pos} (h : L.Apart L'') (h' : L'.Apart L'') :
    (L.glue L').Apart L'' :=
  Finset.disjoint_of_subset_left (vars_glue_subset L L') (Finset.disjoint_union_left.2 ⟨h, h'⟩)

theorem Apart.glue_right {L L' L'' : RankedList Symbol Pos} (h : L.Apart L') (h' : L.Apart L'') :
    L.Apart (L'.glue L'') :=
  (Apart.glue_left h.symm h'.symm).symm

end RankedList

/-! ## Variants modulo a theory -/

namespace RankedList

variable {Pos : Type v} (E : EquationalTheory Symbol ar)

/-- Two lists on positions are *variants modulo `E` fixing positions* (Paper II, Section 3.6):
they have the same positions, and one renaming `σ` of the variables takes the argument at each
position of the first to an argument equal modulo `E` to the argument of the second there, which
has the same head. -/
def VariantMod (L L' : RankedList Symbol Pos) : Prop :=
  L.positions = L'.positions ∧ ∃ σ : Equiv.Perm ℕ, ∀ p ∈ L.positions,
    (L'.item p).head = (L.item p).head ∧
      E.Eqv (L'.item p).arg (RankedTerm.subst (fun x => .var (σ x)) (L.item p).arg)

variable {E}

theorem VariantMod.refl (L : RankedList Symbol Pos) : L.VariantMod E L :=
  ⟨rfl, 1, fun _ _ => ⟨rfl, by
    rw [subst_rename_of_forall (σ := ⇑(1 : Equiv.Perm ℕ)) fun _ _ => rfl]
    exact EquationalTheory.Eqv.refl _⟩⟩

theorem VariantMod.symm {L L' : RankedList Symbol Pos} (h : L.VariantMod E L') :
    L'.VariantMod E L := by
  obtain ⟨hpos, σ, hσ⟩ := h
  refine ⟨hpos.symm, σ.symm, fun p hp => ?_⟩
  obtain ⟨hhead, harg⟩ := hσ p (hpos ▸ hp)
  refine ⟨hhead.symm, ?_⟩
  have h' := EquationalTheory.eqv_subst harg (σ := fun x => .var (σ.symm x)) fun _ => trivial
  rw [subst_rename_rename, subst_rename_of_forall fun x _ => σ.symm_apply_apply x] at h'
  exact h'.symm

theorem VariantMod.trans {L L' L'' : RankedList Symbol Pos} (h : L.VariantMod E L')
    (h' : L'.VariantMod E L'') : L.VariantMod E L'' := by
  obtain ⟨hpos, σ, hσ⟩ := h
  obtain ⟨hpos', τ, hτ⟩ := h'
  refine ⟨hpos.trans hpos', τ * σ, fun p hp => ?_⟩
  obtain ⟨hh, ha⟩ := hσ p hp
  obtain ⟨hh', ha'⟩ := hτ p (hpos ▸ hp)
  refine ⟨hh'.trans hh, ha'.trans ?_⟩
  have h₁ := EquationalTheory.eqv_subst ha (σ := fun x => .var (τ x)) fun _ => trivial
  rw [subst_rename_rename] at h₁
  exact h₁

/-- Two lists with the same positions, and at each the same head and arguments equal modulo `E`,
are variants. -/
theorem VariantMod.of_eqv {L L' : RankedList Symbol Pos} (hpos : L.positions = L'.positions)
    (h : ∀ p ∈ L.positions, (L'.item p).head = (L.item p).head ∧
      E.Eqv (L'.item p).arg (L.item p).arg) : L.VariantMod E L' :=
  ⟨hpos, 1, fun p hp => ⟨(h p hp).1, by
    rw [subst_rename_of_forall (σ := ⇑(1 : Equiv.Perm ℕ)) fun _ _ => rfl]
    exact (h p hp).2⟩⟩

/-- Two lists with the same positions and the same items there are variants. -/
theorem VariantMod.of_eqOn {L L' : RankedList Symbol Pos} (hpos : L.positions = L'.positions)
    (h : ∀ p ∈ L.positions, L'.item p = L.item p) : L.VariantMod E L' :=
  VariantMod.of_eqv hpos fun p hp => by
    rw [h p hp]
    exact ⟨rfl, EquationalTheory.Eqv.refl _⟩

/-- A list renamed by a permutation of the variables is a variant of it. -/
theorem variantMod_subst_rename (σ : Equiv.Perm ℕ) (L : RankedList Symbol Pos) :
    L.VariantMod E (L.subst fun x => .var (σ x)) :=
  ⟨rfl, σ, fun _ _ => ⟨rfl, EquationalTheory.Eqv.refl _⟩⟩

/-- A variant of a ranked list is ranked. -/
theorem VariantMod.ranked {L L' : RankedList Symbol Pos} (h : L.VariantMod E L')
    (hL : L.Ranked ar) : L'.Ranked ar := by
  obtain ⟨hpos, σ, hσ⟩ := h
  intro p hp
  have hpL : p ∈ L.positions := hpos ▸ hp
  exact ((hσ p hpL).2.respectsArity_iff).2
    (respectsArity_subst ar (θ := fun x => .var (σ x)) (fun _ => trivial) _ (hL p hpL))

theorem VariantMod.transport {L L' : RankedList Symbol Pos} (π : Equiv.Perm Pos)
    (h : L.VariantMod E L') : (L.transport π).VariantMod E (L'.transport π) := by
  obtain ⟨hpos, σ, hσ⟩ := h
  refine ⟨by rw [RankedList.transport, RankedList.transport, hpos], σ, fun p hp => ?_⟩
  exact hσ _ (mem_transport_positions.1 hp)

variable [DecidableEq Pos]

theorem VariantMod.sdiff {L L' : RankedList Symbol Pos} (h : L.VariantMod E L') (S : Finset Pos) :
    (L.sdiff S).VariantMod E (L'.sdiff S) := by
  obtain ⟨hpos, σ, hσ⟩ := h
  refine ⟨by rw [positions_sdiff, positions_sdiff, hpos], σ, fun p hp => ?_⟩
  exact hσ p (Finset.mem_sdiff.1 hp).1

/-- **Gluing.** Variants of two lists apart from each other glue into a variant, when the variants
are apart from each other too. This holds for every theory: where the two renamings meet, the
variable they share is missing from one of the variants, and that side is renamed again to a fresh
variable, which keeps its equalities modulo `E`. -/
theorem VariantMod.glue {L₁ L₁' L₂ L₂' : RankedList Symbol Pos} (h₁ : L₁.VariantMod E L₁')
    (h₂ : L₂.VariantMod E L₂') (h : L₁.Apart L₂) (h' : L₁'.Apart L₂') :
    (L₁.glue L₂).VariantMod E (L₁'.glue L₂') := by
  classical
  obtain ⟨hpos₁, σ, hσ⟩ := h₁
  obtain ⟨hpos₂, τ, hτ⟩ := h₂
  -- the fresh variables lie above those of the variants
  set F := L₁'.bound + L₂'.bound with hF
  let f : ℕ → ℕ := fun x =>
    if x ∈ L₁.vars then (if σ x ∈ L₁'.vars then σ x else F + x)
    else (if τ x ∈ L₂'.vars then τ x else F + x)
  have hlt₁ : ∀ z ∈ L₁'.vars, z < F := fun z hz => by
    have := lt_bound hz
    omega
  have hlt₂ : ∀ z ∈ L₂'.vars, z < F := fun z hz => by
    have := lt_bound hz
    omega
  have hinj : Set.InjOn f ↑(L₁.vars ∪ L₂.vars) := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    have hx₂ : x ∈ L₁.vars ∨ (x ∉ L₁.vars ∧ x ∈ L₂.vars) := by
      by_cases hx₁ : x ∈ L₁.vars
      · exact Or.inl hx₁
      · exact Or.inr ⟨hx₁, hx.resolve_left hx₁⟩
    have hy₂ : y ∈ L₁.vars ∨ (y ∉ L₁.vars ∧ y ∈ L₂.vars) := by
      by_cases hy₁ : y ∈ L₁.vars
      · exact Or.inl hy₁
      · exact Or.inr ⟨hy₁, hy.resolve_left hy₁⟩
    rcases hx₂ with hx₁ | ⟨hx₁, hx₂⟩ <;> rcases hy₂ with hy₁ | ⟨hy₁, hy₂⟩ <;>
      simp only [f, hx₁, hy₁, ↓reduceIte] at hxy
    · by_cases hσx : σ x ∈ L₁'.vars <;> by_cases hσy : σ y ∈ L₁'.vars <;>
        simp only [hσx, hσy, ↓reduceIte] at hxy
      · exact σ.injective hxy
      · have := hlt₁ _ hσx
        omega
      · have := hlt₁ _ hσy
        omega
      · omega
    · by_cases hσx : σ x ∈ L₁'.vars <;> by_cases hτy : τ y ∈ L₂'.vars <;>
        simp only [hσx, hτy, ↓reduceIte] at hxy
      · exact ((Finset.disjoint_left.1 h' hσx) (hxy.symm ▸ hτy)).elim
      · have := hlt₁ _ hσx
        omega
      · have := hlt₂ _ hτy
        omega
      · omega
    · by_cases hτx : τ x ∈ L₂'.vars <;> by_cases hσy : σ y ∈ L₁'.vars <;>
        simp only [hτx, hσy, ↓reduceIte] at hxy
      · exact ((Finset.disjoint_left.1 h' hσy) (hxy ▸ hτx)).elim
      · have := hlt₂ _ hτx
        omega
      · have := hlt₁ _ hσy
        omega
      · omega
    · by_cases hτx : τ x ∈ L₂'.vars <;> by_cases hτy : τ y ∈ L₂'.vars <;>
        simp only [hτx, hτy, ↓reduceIte] at hxy
      · exact τ.injective hxy
      · have := hlt₂ _ hτx
        omega
      · have := hlt₂ _ hτy
        omega
      · omega
  obtain ⟨μ, hμ, -⟩ :=
    exists_perm_extend (S := L₁.vars ∪ L₂.vars)
      (V := (L₁.vars ∪ L₂.vars) ∪ (L₁.vars ∪ L₂.vars).image f) Finset.subset_union_left
      (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem f hx)) hinj
  -- one side: `ρ` renames to fresh variables the values of `σ` outside the variant
  have side : ∀ {L L' : RankedList Symbol Pos} (σ : Equiv.Perm ℕ), (∀ x ∈ L.vars, μ x =
      if σ x ∈ L'.vars then σ x else F + x) → ∀ p ∈ L.positions, p ∈ L'.positions →
      E.Eqv (L'.item p).arg (RankedTerm.subst (fun x => .var (σ x)) (L.item p).arg) →
      E.Eqv (L'.item p).arg (RankedTerm.subst (fun x => .var (μ x)) (L.item p).arg) := by
    intro L L' σ hμσ p hp hp' harg
    let ρ : ℕ → RankedTerm Symbol := fun z =>
      if z ∈ L'.vars then .var z else .var (F + σ.symm z)
    have h₁ := EquationalTheory.eqv_subst harg (σ := ρ) fun z => by
      simp only [ρ]
      split <;> trivial
    have hl : RankedTerm.subst ρ (L'.item p).arg = (L'.item p).arg := by
      conv_rhs => rw [← subst_var_self (L'.item p).arg]
      exact subst_congr fun z hz => by
        simp only [ρ, vars_subset hp' hz, ↓reduceIte]
    have hr : RankedTerm.subst ρ (RankedTerm.subst (fun x => .var (σ x)) (L.item p).arg) =
        RankedTerm.subst (fun x => .var (μ x)) (L.item p).arg := by
      rw [RankedTerm.subst_subst]
      refine subst_congr fun x hx => ?_
      rw [hμσ x (vars_subset hp hx), subst_var]
      by_cases hσx : σ x ∈ L'.vars
      · simp only [ρ, hσx, ↓reduceIte]
      · simp only [ρ, hσx, ↓reduceIte, Equiv.symm_apply_apply]
    rw [hl, hr] at h₁
    exact h₁
  have hμ₁ : ∀ x ∈ L₁.vars, μ x = if σ x ∈ L₁'.vars then σ x else F + x := fun x hx => by
    rw [hμ x (Finset.mem_union_left _ hx)]
    simp only [f, hx, ↓reduceIte]
  have hμ₂ : ∀ x ∈ L₂.vars, μ x = if τ x ∈ L₂'.vars then τ x else F + x := fun x hx => by
    rw [hμ x (Finset.mem_union_right _ hx)]
    simp only [f, Finset.disjoint_right.1 h hx, ↓reduceIte]
  refine ⟨by rw [positions_glue, positions_glue, hpos₁, hpos₂], μ, fun p hp => ?_⟩
  by_cases hp₁ : p ∈ L₁.positions
  · have hp₁' : p ∈ L₁'.positions := hpos₁ ▸ hp₁
    rw [item_glue_of_mem hp₁, item_glue_of_mem hp₁']
    exact ⟨(hσ p hp₁).1, side σ hμ₁ p hp₁ hp₁' (hσ p hp₁).2⟩
  · have hp₁' : p ∉ L₁'.positions := hpos₁ ▸ hp₁
    have hp₂ : p ∈ L₂.positions := (Finset.mem_union.1 hp).resolve_left hp₁
    have hp₂' : p ∈ L₂'.positions := hpos₂ ▸ hp₂
    rw [item_glue_of_not_mem hp₁, item_glue_of_not_mem hp₁']
    exact ⟨(hτ p hp₂).1, side τ hμ₂ p hp₂ hp₂' (hτ p hp₂).2⟩

end RankedList

end Contraction
