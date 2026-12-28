import TranscendentalSyntaxMathlib.Lists.ModuloTheories.RankedLists
import TranscendentalSyntaxMathlib.EquationalTheories.Substitutions
import Mathlib.Algebra.Group.Action.Defs

/-!
# Configurations of ranked lists modulo an equational theory

Paper II (Algebra) at main c21fa109, Section 3.6 (*Separating instances*), the paragraph before
Definition 3.41 (ALG-191): "Configurations are ranked lists up to variants modulo `E`, with
positions fixed, as in commutative contraction."

* `RankedConfiguration E Pos`: the ranked lists on positions in `Pos` up to variants modulo `E`
  fixing positions (`RankedList.VariantMod`), with the configuration `mk L hL` of a ranked list
  `L`. Its positions (`positions`), and its type at a position (`typ`): the head of the item there,
  and `none` off the positions.
* The permutations of `Pos` act by moving the items (`RankedList.transport`): `positions_smul`,
  `typ_smul` and `smul_eq_self`.
* The product: the two lists side by side, after renaming the variables of the second apart from
  those of the first (`mk_mul_mk_of_apart`, from `RankedList.VariantMod.glue`), with the unit `1`
  on no position: `positions_mul`, `typ_mul_of_mem_left`, `typ_mul_of_mem_right`, `smul_mul`,
  `mul_comm_of_disjoint`, `mul_assoc` and `one_mul`, the laws that a linear contraction system
  asks of its products (Definition 3.1, ALG-013). As for `PlacedConfiguration`, the product is
  defined on all configurations; on a shared position the item of the first factor is kept.
* `sdiff`: the configuration of the positions outside a set. The deletion `δ` of a position `r` in
  Lemma A.13 (ALG-203) is `sdiff {r}`, extended linearly.
* `inst L hL θ`, the paper's `[Lθ]`: the configuration of the instance of a ranked list under a
  substitution of ranked terms. It depends only on the class of `θ` up to renaming on a set of
  variables that holds those of `L` (`inst_eq_of_renaming`); so it is defined on these classes
  (`instClass`), as the paper's "renamings give the same configuration `[Lθ]`" says.

Uses, from the core: from `Interactions/Sign.lean`, `Sign`; from `Sources/RankedTerms.lean`,
`RankedTerm.var` and `RankedTerm.subst`. From this package: from
`EquationalTheories/Terms.lean`, `subst_subst`, `subst_congr` and `subst_var_self`; from
`EquationalTheories/Theories.lean`, `EquationalTheory`, `Eqv` with `Eqv.refl` and `Eqv.trans`,
and `eqv_subst_of_vars`; from `EquationalTheories/Substitutions.lean`, `RankedSubst` with `id`,
`respectsArity`, `newVars` and `vars_subset_newVars`, and, in `EquationalTheory`, `Renaming` and
`RenamingClass`; from `Lists/ConfigurationAlgebra/Configuration.lean`, `exists_perm_extend` and
`swapBlocks`; from `RankedLists.lean`, `RankedItem.head` and `RankedItem.arg`, and `RankedList`
with `positions`, `item`, `vars` with `vars_subset`, `subst` with `head_subst`, `sdiff`, `glue`
with `glue_assoc`, `item_glue_of_mem` and `item_glue_of_not_mem`, `transport` with
`transport_one`, `transport_mul`, `transport_glue` and `mem_transport_positions`, `bound`,
`apartPerm` with `apart_rename_apartPerm` and `apart_rename_swapBlocks`,
`variantMod_subst_rename`, `Ranked` with `Ranked.subst`, `Ranked.sdiff`, `Ranked.glue` and
`Ranked.transport`, `Apart` with `Apart.symm`, `Apart.transport`, `Apart.glue_left` and
`Apart.glue_right`, and `VariantMod` with `VariantMod.refl`, `VariantMod.symm`,
`VariantMod.trans`, `VariantMod.of_eqv`, `VariantMod.of_eqOn`, `VariantMod.sdiff`,
`VariantMod.transport` and `VariantMod.glue`.

From Mathlib, the main notions only: `Quotient`, `Quot.lift` and `Finset.map`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm
open RankedSubst (newVars vars_subset_newVars)

universe u v

variable {Symbol : Type u} {ar : Symbol → ℕ}

namespace EquationalTheory

variable (E : EquationalTheory Symbol ar) (Pos : Type v)

/-- Variants modulo `E` fixing positions, on the ranked lists on positions in `Pos`. -/
def variantSetoid : Setoid {L : RankedList Symbol Pos // L.Ranked ar} where
  r L L' := L.1.VariantMod E L'.1
  iseqv := ⟨fun L => RankedList.VariantMod.refl L.1, fun h => h.symm, fun h h' => h.trans h'⟩

end EquationalTheory

/-- The configurations of ranked lists modulo `E` on positions in `Pos` (Paper II, Section 3.6):
ranked lists up to variants modulo `E` fixing positions. -/
def RankedConfiguration (E : EquationalTheory Symbol ar) (Pos : Type v) : Type (max u v) :=
  Quotient (E.variantSetoid Pos)

namespace RankedList

variable {Pos : Type v} [DecidableEq Pos]

/-- The representative of a product: side by side, after renaming apart. -/
def mulRep (L L' : RankedList Symbol Pos) : RankedList Symbol Pos :=
  L.glue (L'.subst fun x => .var (apartPerm L L' x))

theorem Ranked.mulRep {L L' : RankedList Symbol Pos} (hL : L.Ranked ar) (hL' : L'.Ranked ar) :
    (L.mulRep L').Ranked ar :=
  hL.glue (hL'.subst (θ := fun x => .var (apartPerm L L' x)) fun _ => trivial)

theorem variantMod_mulRep_of_apart {E : EquationalTheory Symbol ar} {L L' : RankedList Symbol Pos}
    (h : L.Apart L') : (L.mulRep L').VariantMod E (L.glue L') :=
  VariantMod.glue (VariantMod.refl L) (variantMod_subst_rename _ L').symm
    (apart_rename_apartPerm L L') h

end RankedList

namespace RankedConfiguration

variable {E : EquationalTheory Symbol ar} {Pos : Type v}

/-- The configuration `[L]` of a ranked list `L`. -/
def mk (L : RankedList Symbol Pos) (hL : L.Ranked ar) : RankedConfiguration E Pos :=
  Quotient.mk _ ⟨L, hL⟩

theorem mk_eq_mk {L L' : RankedList Symbol Pos} {hL : L.Ranked ar} {hL' : L'.Ranked ar} :
    (mk L hL : RankedConfiguration E Pos) = mk L' hL' ↔ L.VariantMod E L' :=
  Quotient.eq

@[elab_as_elim]
theorem ind {motive : RankedConfiguration E Pos → Prop} (h : ∀ L hL, motive (mk L hL))
    (C : RankedConfiguration E Pos) : motive C :=
  Quotient.ind (fun L => h L.1 L.2) C

/-- Two ranked lists with the same positions, and at each the same head and arguments equal
modulo `E`, have the same configuration. -/
theorem mk_eq_mk_of_eqv {L L' : RankedList Symbol Pos} {hL : L.Ranked ar} {hL' : L'.Ranked ar}
    (hpos : L.positions = L'.positions)
    (h : ∀ p ∈ L.positions, (L'.item p).head = (L.item p).head ∧
      E.Eqv (L'.item p).arg (L.item p).arg) :
    (mk L hL : RankedConfiguration E Pos) = mk L' hL' :=
  mk_eq_mk.2 (RankedList.VariantMod.of_eqv hpos h)

/-- Two ranked lists with the same positions and the same items there have the same
configuration. -/
theorem mk_eq_mk_of_eqOn {L L' : RankedList Symbol Pos} {hL : L.Ranked ar} {hL' : L'.Ranked ar}
    (hpos : L.positions = L'.positions) (h : ∀ p ∈ L.positions, L'.item p = L.item p) :
    (mk L hL : RankedConfiguration E Pos) = mk L' hL' :=
  mk_eq_mk.2 (RankedList.VariantMod.of_eqOn hpos h)

theorem mk_subst_rename (σ : Equiv.Perm ℕ) {L : RankedList Symbol Pos} (hL : L.Ranked ar)
    (hL' : (L.subst fun x => .var (σ x)).Ranked ar) :
    (mk (L.subst fun x => .var (σ x)) hL' : RankedConfiguration E Pos) = mk L hL :=
  (mk_eq_mk.2 (RankedList.variantMod_subst_rename σ L)).symm

/-- Every ranked list has a variant apart from any given list. -/
theorem exists_apart (L₀ : RankedList Symbol Pos) {L : RankedList Symbol Pos} (hL : L.Ranked ar) :
    ∃ (L' : RankedList Symbol Pos) (hL' : L'.Ranked ar),
      (mk L' hL' : RankedConfiguration E Pos) = mk L hL ∧ L₀.Apart L' :=
  ⟨L.subst fun x => .var (RankedList.apartPerm L₀ L x),
    hL.subst (θ := fun x => .var (RankedList.apartPerm L₀ L x)) fun _ => trivial,
    mk_subst_rename _ hL _, RankedList.apart_rename_apartPerm L₀ L⟩

/-- Every ranked list has a variant apart from any two given lists. -/
theorem exists_apart₂ (L₁ L₂ : RankedList Symbol Pos) {L : RankedList Symbol Pos}
    (hL : L.Ranked ar) : ∃ (L' : RankedList Symbol Pos) (hL' : L'.Ranked ar),
      (mk L' hL' : RankedConfiguration E Pos) = mk L hL ∧ L₁.Apart L' ∧ L₂.Apart L' :=
  ⟨L.subst fun x => .var (swapBlocks (L₁.bound + L₂.bound + L.bound) x),
    hL.subst (θ := fun x => .var (swapBlocks (L₁.bound + L₂.bound + L.bound) x)) fun _ => trivial,
    mk_subst_rename _ hL _, RankedList.apart_rename_swapBlocks (by omega),
    RankedList.apart_rename_swapBlocks (by omega)⟩

/-- The positions of a configuration. -/
def positions (C : RankedConfiguration E Pos) : Finset Pos :=
  Quotient.liftOn C (fun L => L.1.positions) fun _ _ h => h.1

@[simp] theorem positions_mk (L : RankedList Symbol Pos) (hL : L.Ranked ar) :
    (mk L hL : RankedConfiguration E Pos).positions = L.positions :=
  rfl

/-- The configuration on no position, the unit of the product. -/
instance : One (RankedConfiguration E Pos) :=
  ⟨mk ⟨∅, fun _ => ⟨none, .var 0⟩⟩ fun _ h => absurd h (Finset.notMem_empty _)⟩

theorem positions_one : (1 : RankedConfiguration E Pos).positions = ∅ :=
  rfl

/-! ## Transport -/

/-- Permutations of `Pos` transport configurations. -/
instance : MulAction (Equiv.Perm Pos) (RankedConfiguration E Pos) where
  smul π := Quotient.map (fun L => ⟨L.1.transport π, L.2.transport π⟩)
    fun L L' (h : L.1.VariantMod E L'.1) => h.transport π
  one_smul C := by
    induction C using ind with
    | h L hL => exact congrArg (Quotient.mk _) (Subtype.ext (RankedList.transport_one L))
  mul_smul π π' C := by
    induction C using ind with
    | h L hL => exact congrArg (Quotient.mk _) (Subtype.ext (RankedList.transport_mul π π' L))

theorem smul_mk (π : Equiv.Perm Pos) (L : RankedList Symbol Pos) (hL : L.Ranked ar) :
    π • (mk L hL : RankedConfiguration E Pos) = mk (L.transport π) (hL.transport π) :=
  rfl

theorem positions_smul (π : Equiv.Perm Pos) (C : RankedConfiguration E Pos) :
    (π • C).positions = C.positions.map π.toEmbedding := by
  induction C using ind with
  | h L hL => rfl

theorem smul_eq_self {π : Equiv.Perm Pos} {C : RankedConfiguration E Pos}
    (h : ∀ p ∈ C.positions, π p = p) : π • C = C := by
  induction C using ind with
  | h L hL =>
    rw [smul_mk]
    have hfix : ∀ p, π.symm p ∈ L.positions → π.symm p = p := fun p hp => by
      have h' := h _ hp
      rw [Equiv.apply_symm_apply] at h'
      exact h'.symm
    refine mk_eq_mk_of_eqOn ?_ fun p hp => ?_
    · ext p
      rw [RankedList.mem_transport_positions]
      constructor
      · intro hp
        rwa [hfix p hp] at hp
      · intro hp
        have hsymm : π.symm p = p := by
          rw [Equiv.symm_apply_eq]
          exact (h p hp).symm
        rwa [hsymm]
    · show L.item p = L.item (π.symm p)
      rw [hfix p (RankedList.mem_transport_positions.1 hp)]

/-! ## Instances `[Lθ]` -/

/-- `[Lθ]`: the configuration of the instance of a ranked list `L` under a substitution `θ` of
ranked terms. -/
def inst (L : RankedList Symbol Pos) (hL : L.Ranked ar) (θ : RankedSubst ar) :
    RankedConfiguration E Pos :=
  mk (L.subst θ) (hL.subst θ.respectsArity)

theorem positions_inst (L : RankedList Symbol Pos) (hL : L.Ranked ar) (θ : RankedSubst ar) :
    (inst L hL θ : RankedConfiguration E Pos).positions = L.positions :=
  rfl

/-- The identity substitution gives the configuration of the list. -/
theorem inst_id (L : RankedList Symbol Pos) (hL : L.Ranked ar) :
    (inst L hL RankedSubst.id : RankedConfiguration E Pos) = mk L hL :=
  mk_eq_mk_of_eqOn rfl fun p _ => by
    show L.item p = ⟨(L.item p).head, RankedTerm.subst RankedTerm.var (L.item p).arg⟩
    rw [subst_var_self]

/-- **Renamings give the same configuration** (Paper II, Section 3.6): if `θ'` is a renaming of `θ`
on a set `V` of variables that holds those of `L`, then `[Lθ] = [Lθ']`. -/
theorem inst_eq_of_renaming {V : Finset ℕ} {θ θ' : RankedSubst ar} (h : E.Renaming V θ θ')
    {L : RankedList Symbol Pos} (hL : L.Ranked ar) (hV : L.vars ⊆ V) :
    (inst L hL θ : RankedConfiguration E Pos) = inst L hL θ' := by
  obtain ⟨π, hπ, hθ'⟩ := h
  obtain ⟨σ, hσ, -⟩ := exists_perm_extend (S := newVars V θ)
    (V := newVars V θ ∪ (newVars V θ).image π) Finset.subset_union_left
    (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem π hx)) hπ
  refine mk_eq_mk.2 ⟨rfl, σ, fun p hp => ⟨rfl, ?_⟩⟩
  show E.Eqv (RankedTerm.subst θ' (L.item p).arg)
    (RankedTerm.subst (fun x => .var (σ x)) (RankedTerm.subst θ (L.item p).arg))
  rw [RankedTerm.subst_subst]
  refine EquationalTheory.eqv_subst_of_vars _ fun x hx => ?_
  have hxV : x ∈ V := hV (RankedList.vars_subset (L := L) hp hx)
  refine (hθ' x hxV).trans ?_
  have heq : RankedTerm.subst (fun z => .var (π z)) (θ x) =
      RankedTerm.subst (fun z => .var (σ z)) (θ x) :=
    subst_congr fun z hz => by simp only [hσ z (vars_subset_newVars hxV hz)]
  rw [heq]
  exact EquationalTheory.Eqv.refl _

/-- `[Lθ]` on classes of substitutions up to renaming on `V`, for a ranked list `L` with its
variables in `V`. -/
def instClass {V : Finset ℕ} (L : RankedList Symbol Pos) (hL : L.Ranked ar) (hV : L.vars ⊆ V)
    (c : E.RenamingClass V) : RankedConfiguration E Pos :=
  Quot.lift (fun θ => inst L hL θ) (fun _ _ h => inst_eq_of_renaming h hL hV) c

theorem instClass_mk {V : Finset ℕ} (L : RankedList Symbol Pos) (hL : L.Ranked ar)
    (hV : L.vars ⊆ V) (θ : RankedSubst ar) :
    (instClass L hL hV (Quot.mk _ θ) : RankedConfiguration E Pos) = inst L hL θ :=
  rfl

variable [DecidableEq Pos]

/-! ## Types -/

/-- The type of a configuration at a position: the head of its item there, the sign and the symbol
of a literal or `none` for a term, and `none` off the positions. -/
def typ (C : RankedConfiguration E Pos) (p : Pos) : Option (Sign × Symbol) :=
  Quotient.liftOn C (fun L => if p ∈ L.1.positions then (L.1.item p).head else none)
    fun L L' h => by
      obtain ⟨hpos, σ, hσ⟩ := h
      by_cases hp : p ∈ L.1.positions
      · have hp' : p ∈ L'.1.positions := hpos ▸ hp
        simp only [hp, hp', ↓reduceIte, (hσ p hp).1]
      · have hp' : p ∉ L'.1.positions := hpos ▸ hp
        simp only [hp, hp', ↓reduceIte]

theorem typ_mk_of_mem {L : RankedList Symbol Pos} {hL : L.Ranked ar} {p : Pos}
    (hp : p ∈ L.positions) : (mk L hL : RankedConfiguration E Pos).typ p = (L.item p).head :=
  ite_eq_left hp

theorem typ_mk_of_not_mem {L : RankedList Symbol Pos} {hL : L.Ranked ar} {p : Pos}
    (hp : p ∉ L.positions) : (mk L hL : RankedConfiguration E Pos).typ p = none :=
  ite_eq_right hp

theorem typ_smul (π : Equiv.Perm Pos) (C : RankedConfiguration E Pos) (p : Pos) :
    (π • C).typ (π p) = C.typ p := by
  induction C using ind with
  | h L hL =>
    rw [smul_mk]
    by_cases hp : p ∈ L.positions
    · rw [typ_mk_of_mem (RankedList.mem_transport_positions.2 (by simpa using hp)),
        typ_mk_of_mem hp]
      simp [RankedList.transport]
    · rw [typ_mk_of_not_mem (fun h => hp (by simpa using RankedList.mem_transport_positions.1 h)),
        typ_mk_of_not_mem hp]

theorem typ_inst (L : RankedList Symbol Pos) (hL : L.Ranked ar) (θ : RankedSubst ar) (p : Pos) :
    (inst L hL θ : RankedConfiguration E Pos).typ p = (mk L hL : RankedConfiguration E Pos).typ p :=
  rfl

/-! ## The product -/

/-- The product of two configurations: their lists side by side, after renaming apart. On
configurations with disjoint positions it is the product of Paper II's Definition 3.1; on others
the items of the first win. -/
instance : Mul (RankedConfiguration E Pos) where
  mul := Quotient.map₂ (fun L L' => ⟨L.1.mulRep L'.1, L.2.mulRep L'.2⟩)
    fun L₁ L₂ h L₁' L₂' h' =>
      RankedList.VariantMod.glue h
        ((RankedList.variantMod_subst_rename _ L₁'.1).symm.trans
          (h'.trans (RankedList.variantMod_subst_rename _ L₂'.1)))
        (RankedList.apart_rename_apartPerm L₁.1 L₁'.1)
        (RankedList.apart_rename_apartPerm L₂.1 L₂'.1)

theorem mk_mul_mk (L L' : RankedList Symbol Pos) (hL : L.Ranked ar) (hL' : L'.Ranked ar) :
    (mk L hL : RankedConfiguration E Pos) * mk L' hL' = mk (L.mulRep L') (hL.mulRep hL') :=
  rfl

/-- The product of the configurations of two lists apart from each other is the configuration of
the two lists side by side. -/
theorem mk_mul_mk_of_apart {L L' : RankedList Symbol Pos} {hL : L.Ranked ar} {hL' : L'.Ranked ar}
    (h : L.Apart L') :
    (mk L hL : RankedConfiguration E Pos) * mk L' hL' = mk (L.glue L') (hL.glue hL') :=
  mk_eq_mk.2 (RankedList.variantMod_mulRep_of_apart h)

theorem positions_mul (C C' : RankedConfiguration E Pos) :
    (C * C').positions = C.positions ∪ C'.positions := by
  induction C using ind with
  | h L hL =>
    induction C' using ind with
    | h L' hL' => rfl

theorem typ_mul_of_mem_left {C C' : RankedConfiguration E Pos} {p : Pos}
    (hp : p ∈ C.positions) : (C * C').typ p = C.typ p := by
  induction C using ind with
  | h L hL =>
    induction C' using ind with
    | h L' hL' =>
      have hp' : p ∈ L.positions := hp
      rw [mk_mul_mk, typ_mk_of_mem (Finset.mem_union_left _ hp'), typ_mk_of_mem hp']
      simp only [RankedList.mulRep, RankedList.item_glue_of_mem hp']

theorem typ_mul_of_mem_right {C C' : RankedConfiguration E Pos} {p : Pos}
    (hp : p ∉ C.positions) (hp' : p ∈ C'.positions) : (C * C').typ p = C'.typ p := by
  induction C using ind with
  | h L hL =>
    induction C' using ind with
    | h L' hL' =>
      have hpL : p ∉ L.positions := hp
      have hpL' : p ∈ L'.positions := hp'
      rw [mk_mul_mk, typ_mk_of_mem (Finset.mem_union_right _ hpL'), typ_mk_of_mem hpL']
      simp only [RankedList.mulRep, RankedList.item_glue_of_not_mem hpL, RankedList.head_subst]

theorem smul_mul (π : Equiv.Perm Pos) (C C' : RankedConfiguration E Pos) :
    π • (C * C') = π • C * π • C' := by
  induction C using ind with
  | h L hL =>
    induction C' using ind with
    | h L₀ hL₀ =>
      obtain ⟨L', hL', hL'eq, hap⟩ := exists_apart L hL₀
      rw [← hL'eq, mk_mul_mk_of_apart hap, smul_mk, smul_mk, smul_mk,
        mk_mul_mk_of_apart (hap.transport π)]
      exact mk_eq_mk_of_eqOn (by rw [RankedList.transport_glue]) fun p _ => by
        rw [RankedList.transport_glue]

theorem mul_comm_of_disjoint {C C' : RankedConfiguration E Pos}
    (h : Disjoint C.positions C'.positions) : C * C' = C' * C := by
  induction C using ind with
  | h L hL =>
    induction C' using ind with
    | h L₀ hL₀ =>
      obtain ⟨L', hL', hL'eq, hap⟩ := exists_apart L hL₀
      rw [← hL'eq] at h ⊢
      rw [mk_mul_mk_of_apart hap, mk_mul_mk_of_apart hap.symm]
      refine mk_eq_mk_of_eqOn (Finset.union_comm _ _) fun p hp => ?_
      by_cases hpL : p ∈ L.positions
      · have hpL' : p ∉ L'.positions := Finset.disjoint_left.1 h hpL
        rw [RankedList.item_glue_of_mem hpL, RankedList.item_glue_of_not_mem hpL']
      · have hpL' : p ∈ L'.positions := (Finset.mem_union.1 hp).resolve_left hpL
        rw [RankedList.item_glue_of_not_mem hpL, RankedList.item_glue_of_mem hpL']

/-- The product is associative, on all configurations. -/
theorem mul_assoc (C C' C'' : RankedConfiguration E Pos) : C * C' * C'' = C * (C' * C'') := by
  induction C using ind with
  | h L hL =>
    induction C' using ind with
    | h L₀ hL₀ =>
      induction C'' using ind with
      | h L₀' hL₀' =>
        obtain ⟨L', hL', hL'eq, hap⟩ := exists_apart L hL₀
        obtain ⟨L'', hL'', hL''eq, hap₁, hap₂⟩ := exists_apart₂ L L' hL₀'
        rw [← hL'eq, ← hL''eq, mk_mul_mk_of_apart hap, mk_mul_mk_of_apart (hap₁.glue_left hap₂),
          mk_mul_mk_of_apart hap₂, mk_mul_mk_of_apart (hap.glue_right hap₁)]
        exact mk_eq_mk_of_eqOn (by rw [RankedList.glue_assoc]) fun p _ => by
          rw [RankedList.glue_assoc]

theorem one_mul (C : RankedConfiguration E Pos) : 1 * C = C := by
  induction C using ind with
  | h L hL =>
    refine mk_eq_mk.2 (RankedList.VariantMod.symm ?_)
    refine ⟨?_, RankedList.apartPerm ⟨∅, fun _ => ⟨none, .var 0⟩⟩ L, fun p _ => ?_⟩
    · simp [RankedList.mulRep, RankedList.glue, RankedList.subst]
    · refine ⟨?_, ?_⟩
      · simp [RankedList.mulRep, RankedList.glue, RankedList.subst]
      · simp only [RankedList.mulRep, RankedList.glue, RankedList.subst, Finset.notMem_empty,
          ↓reduceIte]
        exact EquationalTheory.Eqv.refl _

/-! ## The positions outside a set -/

/-- The configuration of the positions outside `S`. -/
def sdiff (C : RankedConfiguration E Pos) (S : Finset Pos) : RankedConfiguration E Pos :=
  Quotient.map (fun L => ⟨L.1.sdiff S, L.2.sdiff S⟩)
    (fun L L' (h : L.1.VariantMod E L'.1) => h.sdiff S) C

theorem sdiff_mk (L : RankedList Symbol Pos) (hL : L.Ranked ar) (S : Finset Pos) :
    (mk L hL : RankedConfiguration E Pos).sdiff S = mk (L.sdiff S) (hL.sdiff S) :=
  rfl

theorem positions_sdiff (C : RankedConfiguration E Pos) (S : Finset Pos) :
    (C.sdiff S).positions = C.positions \ S := by
  induction C using ind with
  | h L hL => rfl

end RankedConfiguration

end Contraction
