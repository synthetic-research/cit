import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype
import TranscendentalSyntax.Interactions.Renaming

/-!
# Configurations

The contraction paper at a38b294d, Section 2: Definition 2.2 (configurations, their product and
the empty configuration). The syntax of Definition 2.1 is the core library's: terms
(`TranscendentalSyntax.Term`), literals (`Literal`), items (`Item`) and lists of items
(`Clause`), with substitutions `ℕ → Term Symbol`.

* A *renaming* is a bijection of the variables, `Equiv.Perm ℕ`, acting on items by
  `Item.rename`.
* Two lists are *variants* (`Variant`) when one is a permutation of the other renamed: in the
  paper's words, `e'ᵢ = ρ(e_{β(i)})` for a renaming `ρ` and a permutation `β`.
* A *configuration* (`Configuration`) is a class of lists under variants.
* The *product* of two configurations is the class of the concatenation of representatives with
  no variable in common (`Configuration.mk_mul_mk_of_apart`), and the empty configuration `[ ]` is
  its unit: configurations form a commutative monoid (`Configuration.instCommMonoid`).

A configuration can also be given by items indexed by any finite type (`Configuration.ofFamily`),
which is how positions are handled from Section 2 on: two families give the same configuration
exactly when a bijection of their positions and a renaming carry one onto the other
(`Configuration.ofFamily_eq_ofFamily_iff`).

Renaming is the core's `Item.rename`, which takes any function on variables; the variants here
use bijections, as the paper does. A variant here is a variant in the core's sense, each list an
instance of the other up to order (`Variant.clauseVariant`).
-/

namespace Contraction

open TranscendentalSyntax

universe u

variable {Symbol : Type u}

/-! ## Renamings -/

/-- A partial injection on a finite set `S` of variables, with values in a finite set `V ⊇ S`,
extends to a renaming that fixes every variable outside `V`. -/
theorem exists_perm_extend {S V : Finset ℕ} {f : ℕ → ℕ} (hSV : S ⊆ V) (hfV : ∀ x ∈ S, f x ∈ V)
    (hf : Set.InjOn f S) : ∃ σ : Equiv.Perm ℕ, (∀ x ∈ S, σ x = f x) ∧ ∀ x ∉ V, σ x = x := by
  classical
  let e : {a : V // (a : ℕ) ∈ S} ≃ {a : V // (a : ℕ) ∈ S.image f} :=
    Equiv.ofBijective (fun a => ⟨⟨f a.1, hfV _ a.2⟩, Finset.mem_image_of_mem f a.2⟩)
      ⟨fun a b h => by
        have h' : f a.1.1 = f b.1.1 := congrArg (fun c : {a : V // (a : ℕ) ∈ S.image f} => c.1.1) h
        exact Subtype.ext (Subtype.ext (hf a.2 b.2 h')),
       fun b => by
        obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 b.2
        exact ⟨⟨⟨x, hSV hx⟩, hx⟩, Subtype.ext (Subtype.ext hfx)⟩⟩
  refine ⟨Equiv.Perm.ofSubtype e.extendSubtype, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ (hSV hx),
      Equiv.extendSubtype_apply_of_mem e ⟨x, hSV hx⟩ hx]
    rfl
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

/-- The permutation of `ℕ` that exchanges the blocks `[0, N)` and `[N, 2N)`. -/
def swapBlocks (N : ℕ) : Equiv.Perm ℕ :=
  Function.Involutive.toPerm (fun x => if x < N then x + N else if x < 2 * N then x - N else x)
    (fun x => by dsimp only; split_ifs <;> omega)

theorem swapBlocks_of_lt {N x : ℕ} (h : x < N) : swapBlocks N x = x + N := by
  show (if x < N then x + N else if x < 2 * N then x - N else x) = x + N
  simp only [h, ↓reduceIte]

namespace Item

theorem rename_rename (f g : ℕ → ℕ) (e : Item Symbol) :
    (e.rename f).rename g = e.rename (g ∘ f) := by
  simp only [TranscendentalSyntax.Item.rename, TranscendentalSyntax.Item.subst_comp,
    Term.subst_var, Function.comp_apply]

@[simp] theorem rename_id (e : Item Symbol) : e.rename id = e := by
  simp only [TranscendentalSyntax.Item.rename, id]
  exact TranscendentalSyntax.Item.subst_var e

@[simp] theorem rename_id' : (TranscendentalSyntax.Item.rename (Symbol := Symbol) id) = id :=
  funext rename_id

theorem rename_congr {f g : ℕ → ℕ} {e : Item Symbol} (h : ∀ x ∈ e.vars, f x = g x) :
    e.rename f = e.rename g :=
  TranscendentalSyntax.Item.subst_congr fun x hx => by rw [h x hx]

theorem mem_vars_rename {f : ℕ → ℕ} {e : Item Symbol} {y : ℕ} :
    y ∈ (e.rename f).vars ↔ ∃ x ∈ e.vars, f x = y := by
  simp only [TranscendentalSyntax.Item.rename, TranscendentalSyntax.Item.mem_vars_subst,
    Term.vars, List.mem_singleton]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩

@[simp] theorem rename_perm_symm (σ : Equiv.Perm ℕ) (e : Item Symbol) :
    (e.rename σ).rename σ.symm = e := by
  rw [rename_rename]
  have : (σ.symm ∘ σ : ℕ → ℕ) = id := funext fun x => by simp
  rw [this, rename_id]

@[simp] theorem rename_symm_perm (σ : Equiv.Perm ℕ) (e : Item Symbol) :
    (e.rename σ.symm).rename σ = e := by
  simpa using rename_perm_symm σ.symm e

end Item

/-! ## Variables of lists -/

/-- `x` is a variable of the list `L`. -/
def VarOf (x : ℕ) (L : List (Item Symbol)) : Prop := ∃ e ∈ L, x ∈ e.vars

theorem varOf_append {x : ℕ} {L L' : List (Item Symbol)} :
    VarOf x (L ++ L') ↔ VarOf x L ∨ VarOf x L' := by
  simp only [VarOf, List.mem_append]
  constructor
  · rintro ⟨e, he | he, hx⟩
    · exact Or.inl ⟨e, he, hx⟩
    · exact Or.inr ⟨e, he, hx⟩
  · rintro (⟨e, he, hx⟩ | ⟨e, he, hx⟩)
    · exact ⟨e, Or.inl he, hx⟩
    · exact ⟨e, Or.inr he, hx⟩

theorem List.Perm.varOf_iff {x : ℕ} {L L' : List (Item Symbol)} (h : L.Perm L') :
    VarOf x L ↔ VarOf x L' := by
  simp only [VarOf, h.mem_iff]

theorem varOf_map_rename {f : ℕ → ℕ} {L : List (Item Symbol)} {y : ℕ} :
    VarOf y (L.map (Item.rename f)) ↔ ∃ x, VarOf x L ∧ f x = y := by
  simp only [VarOf, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hy⟩
    obtain ⟨x, hx, rfl⟩ := Item.mem_vars_rename.1 hy
    exact ⟨x, ⟨e, he, hx⟩, rfl⟩
  · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, Item.mem_vars_rename.2 ⟨x, hx, rfl⟩⟩

/-- The variables of a list, as a finite set. -/
def varSet (L : List (Item Symbol)) : Finset ℕ := (L.flatMap Item.vars).toFinset

theorem mem_varSet {x : ℕ} {L : List (Item Symbol)} : x ∈ varSet L ↔ VarOf x L := by
  simp [varSet, VarOf]

private theorem le_sum_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

/-- A strict upper bound for the variables of a list. -/
def bound (L : List (Item Symbol)) : ℕ := (L.flatMap Item.vars).sum + 1

theorem lt_bound {x : ℕ} {L : List (Item Symbol)} (h : VarOf x L) : x < bound L := by
  obtain ⟨e, he, hx⟩ := h
  have := le_sum_of_mem (List.mem_flatMap.2 ⟨e, he, hx⟩)
  unfold bound
  omega

/-- Two lists are *apart* when they have no variable in common. -/
def Apart (L L' : List (Item Symbol)) : Prop := ∀ x, VarOf x L → ¬ VarOf x L'

theorem Apart.symm {L L' : List (Item Symbol)} (h : Apart L L') : Apart L' L :=
  fun x hx hx' => h x hx' hx

theorem apart_nil (L : List (Item Symbol)) : Apart [] L := by
  intro x hx
  simp [VarOf] at hx

/-- Renaming a list apart from another: the renaming `swapBlocks` sends every variable of `L'`
above every variable of `L`. -/
def renameApart (L L' : List (Item Symbol)) : Equiv.Perm ℕ := swapBlocks (bound L + bound L')

theorem apart_renameApart (L L' : List (Item Symbol)) :
    Apart L (L'.map (Item.rename (renameApart L L'))) := by
  intro x hx hx'
  obtain ⟨y, hy, rfl⟩ := varOf_map_rename.1 hx'
  have h₁ := lt_bound hx
  have h₂ := lt_bound hy
  rw [renameApart, swapBlocks_of_lt (by omega)] at h₁
  omega

/-! ## Variants -/

/-- Two lists are *variants* when one is a permutation of the other renamed by a bijection of
the variables (Definition 2.2). -/
def Variant (L L' : List (Item Symbol)) : Prop :=
  ∃ σ : Equiv.Perm ℕ, (L.map (Item.rename σ)).Perm L'

theorem Variant.refl (L : List (Item Symbol)) : Variant L L :=
  ⟨1, by simp only [Equiv.Perm.coe_one, Item.rename_id', List.map_id, List.Perm.refl]⟩

theorem Variant.symm {L L' : List (Item Symbol)} (h : Variant L L') : Variant L' L := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, ?_⟩
  have := hσ.map (Item.rename σ.symm)
  simp only [List.map_map] at this
  have h' : (Item.rename (⇑σ.symm) ∘ Item.rename (⇑σ) : Item Symbol → Item Symbol) = id :=
    funext fun e => Item.rename_perm_symm σ e
  rw [h', List.map_id] at this
  exact this.symm

theorem Variant.trans {L L' L'' : List (Item Symbol)} (h : Variant L L') (h' : Variant L' L'') :
    Variant L L'' := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  refine ⟨τ * σ, ?_⟩
  have := hσ.map (Item.rename τ)
  simp only [List.map_map] at this
  have h'' : (Item.rename (⇑τ) ∘ Item.rename (⇑σ) : Item Symbol → Item Symbol) =
      Item.rename ⇑(τ * σ) :=
    funext fun e => by simp [Item.rename_rename, Equiv.Perm.coe_mul]
  rw [h''] at this
  exact this.trans hτ

theorem Variant.of_perm {L L' : List (Item Symbol)} (h : L.Perm L') : Variant L L' :=
  ⟨1, by simpa only [Equiv.Perm.coe_one, Item.rename_id', List.map_id] using h⟩

theorem variant_map_rename (σ : Equiv.Perm ℕ) (L : List (Item Symbol)) :
    Variant L (L.map (Item.rename σ)) :=
  ⟨σ, List.Perm.refl _⟩

/-- Variants in the sense of this package are variants in the core's sense: each list is, up to
the order of its items, an instance of the other. -/
theorem Variant.clauseVariant {L L' : List (Item Symbol)} (h : Variant L L') :
    Clause.Variant L L' := by
  have inst : ∀ {L L' : List (Item Symbol)}, Variant L L' → Clause.InstanceOf L L' := by
    rintro L L' ⟨σ, hσ⟩
    exact ⟨fun x => .var (σ x), hσ⟩
  exact ⟨inst h, inst h.symm⟩

/-- **Gluing.** Variants of two lists apart from each other concatenate to a variant, when the
variants are apart from each other too. -/
theorem Variant.append {A A' B B' : List (Item Symbol)} (hA : Variant A A') (hB : Variant B B')
    (h : Apart A B) (h' : Apart A' B') : Variant (A ++ B) (A' ++ B') := by
  classical
  obtain ⟨σ, hσ⟩ := hA
  obtain ⟨τ, hτ⟩ := hB
  let f : ℕ → ℕ := fun x => if VarOf x A then σ x else τ x
  have hσV : ∀ x, VarOf x A → VarOf (σ x) A' := fun x hx =>
    (List.Perm.varOf_iff hσ).1 (varOf_map_rename.2 ⟨x, hx, rfl⟩)
  have hτV : ∀ x, VarOf x B → VarOf (τ x) B' := fun x hx =>
    (List.Perm.varOf_iff hτ).1 (varOf_map_rename.2 ⟨x, hx, rfl⟩)
  let S := varSet (A ++ B)
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_coe, mem_varSet, varOf_append] at hx hy
    by_cases hxA : VarOf x A <;> by_cases hyA : VarOf y A <;>
      simp only [f, hxA, hyA, ↓reduceIte] at hxy
    · exact σ.injective (by simpa using hxy)
    · have hyB : VarOf y B := hy.resolve_left hyA
      exact absurd (hτV y hyB) (h' _ (hxy ▸ hσV x hxA))
    · have hxB : VarOf x B := hx.resolve_left hxA
      exact absurd (hτV x hxB) (h' _ (hxy.symm ▸ hσV y hyA))
    · exact τ.injective (by simpa using hxy)
  obtain ⟨ρ, hρ, -⟩ := exists_perm_extend (S := S) (V := S ∪ S.image f) Finset.subset_union_left
    (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem f hx)) hinj
  refine ⟨ρ, ?_⟩
  rw [List.map_append]
  have hA' : A.map (Item.rename ρ) = A.map (Item.rename σ) := by
    refine List.map_congr_left fun e he => Item.rename_congr fun x hx => ?_
    have hxA : VarOf x A := ⟨e, he, hx⟩
    rw [hρ x (mem_varSet.2 (varOf_append.2 (Or.inl hxA)))]
    simp [f, hxA]
  have hB' : B.map (Item.rename ρ) = B.map (Item.rename τ) := by
    refine List.map_congr_left fun e he => Item.rename_congr fun x hx => ?_
    have hxB : VarOf x B := ⟨e, he, hx⟩
    rw [hρ x (mem_varSet.2 (varOf_append.2 (Or.inr hxB)))]
    simp [f, h.symm x hxB]
  rw [hA', hB']
  exact hσ.append hτ

/-- The setoid of variants. -/
instance variantSetoid : Setoid (List (Item Symbol)) where
  r := Variant
  iseqv := ⟨Variant.refl, Variant.symm, Variant.trans⟩

/-! ## Configurations -/

variable (Symbol) in
/-- A *configuration* is a class of lists under variants (Definition 2.2). -/
def Configuration : Type u := Quotient (variantSetoid (Symbol := Symbol))

namespace Configuration

/-- The configuration of a list. -/
def mk (L : List (Item Symbol)) : Configuration Symbol := Quotient.mk _ L

theorem mk_eq_mk {L L' : List (Item Symbol)} : mk L = mk L' ↔ Variant L L' :=
  Quotient.eq

theorem mk_surjective : Function.Surjective (mk : List (Item Symbol) → Configuration Symbol) :=
  Quotient.mk_surjective

@[elab_as_elim]
theorem ind {motive : Configuration Symbol → Prop} (h : ∀ L, motive (mk L))
    (C : Configuration Symbol) : motive C :=
  Quotient.ind h C

theorem mk_map_rename (σ : Equiv.Perm ℕ) (L : List (Item Symbol)) :
    mk (L.map (Item.rename σ)) = mk L :=
  (mk_eq_mk.2 (variant_map_rename σ L)).symm

theorem mk_perm {L L' : List (Item Symbol)} (h : L.Perm L') : mk L = mk L' :=
  mk_eq_mk.2 (Variant.of_perm h)

/-- Every list has a variant apart from any given list. -/
theorem exists_apart (L K : List (Item Symbol)) : ∃ L', mk L' = mk L ∧ Apart K L' :=
  ⟨L.map (Item.rename (renameApart K L)), mk_map_rename _ _, apart_renameApart K L⟩

/-- The representative of the product on lists: concatenate after renaming apart. -/
def mulRep (L L' : List (Item Symbol)) : List (Item Symbol) :=
  L ++ L'.map (Item.rename (renameApart L L'))

theorem variant_mulRep_of_apart {L L' : List (Item Symbol)} (h : Apart L L') :
    Variant (mulRep L L') (L ++ L') :=
  Variant.append (Variant.refl L) (variant_map_rename _ L').symm (apart_renameApart L L') h

/-- The product of two configurations: the configuration of the concatenation of
representatives with no variable in common (Definition 2.2). -/
instance : Mul (Configuration Symbol) where
  mul := Quotient.map₂ mulRep fun L₁ L₂ h L₁' L₂' h' =>
    Variant.append h ((variant_map_rename _ L₁').symm.trans (h'.trans (variant_map_rename _ L₂')))
      (apart_renameApart L₁ L₁') (apart_renameApart L₂ L₂')

/-- The empty configuration `[ ]`, the unit of the product. -/
instance : One (Configuration Symbol) := ⟨mk []⟩

theorem one_def : (1 : Configuration Symbol) = mk [] := rfl

theorem mk_mul_mk (L L' : List (Item Symbol)) : mk L * mk L' = mk (mulRep L L') := rfl

/-- The product of the configurations of two lists with no variable in common is the
configuration of their concatenation. -/
theorem mk_mul_mk_of_apart {L L' : List (Item Symbol)} (h : Apart L L') :
    mk L * mk L' = mk (L ++ L') :=
  mk_eq_mk.2 (variant_mulRep_of_apart h)

/-- Configurations form a commutative monoid under the product, with unit `[ ]`. -/
instance instCommMonoid : CommMonoid (Configuration Symbol) where
  mul_assoc C D K := by
    induction C using ind with | h A => ?_
    induction D using ind with | h B => ?_
    induction K using ind with | h E => ?_
    obtain ⟨B', hB', hAB⟩ := exists_apart B A
    obtain ⟨E', hE', hABE⟩ := exists_apart E (A ++ B')
    rw [← hB', ← hE', mk_mul_mk_of_apart hAB, mk_mul_mk_of_apart hABE]
    have hBE : Apart B' E' := fun x hx => hABE x (varOf_append.2 (Or.inr hx))
    have hAE : Apart A (B' ++ E') := fun x hx hx' => by
      rcases varOf_append.1 hx' with hx' | hx'
      · exact hAB x hx hx'
      · exact hABE x (varOf_append.2 (Or.inl hx)) hx'
    rw [mk_mul_mk_of_apart hBE, mk_mul_mk_of_apart hAE, List.append_assoc]
  one_mul C := by
    induction C using ind with | h L => ?_
    rw [one_def, mk_mul_mk_of_apart (apart_nil L), List.nil_append]
  mul_one C := by
    induction C using ind with | h L => ?_
    rw [one_def, mk_mul_mk_of_apart (apart_nil L).symm, List.append_nil]
  mul_comm C D := by
    induction C using ind with | h A => ?_
    induction D using ind with | h B => ?_
    obtain ⟨B', hB', hAB⟩ := exists_apart B A
    rw [← hB', mk_mul_mk_of_apart hAB, mk_mul_mk_of_apart hAB.symm]
    exact mk_perm List.perm_append_comm

/-! ## Configurations of multisets and of indexed families -/

/-- The configuration of a multiset of items: the order of a list does not matter. -/
def ofMultiset (m : Multiset (Item Symbol)) : Configuration Symbol :=
  Quotient.liftOn m mk fun _ _ h => mk_perm h

@[simp] theorem ofMultiset_coe (L : List (Item Symbol)) : ofMultiset (L : Multiset _) = mk L :=
  rfl

theorem ofMultiset_eq_ofMultiset_iff {m m' : Multiset (Item Symbol)} :
    ofMultiset m = ofMultiset m' ↔ ∃ σ : Equiv.Perm ℕ, m.map (Item.rename σ) = m' := by
  refine Quotient.inductionOn₂ m m' fun L L' => ?_
  change mk L = mk L' ↔ ∃ σ : Equiv.Perm ℕ,
    Multiset.map (Item.rename σ) (L : Multiset (Item Symbol)) = (L' : Multiset (Item Symbol))
  rw [mk_eq_mk]
  simp only [Multiset.map_coe, Multiset.coe_eq_coe]
  rfl

theorem ofMultiset_map_rename (σ : Equiv.Perm ℕ) (m : Multiset (Item Symbol)) :
    ofMultiset (m.map (Item.rename σ)) = ofMultiset m :=
  (ofMultiset_eq_ofMultiset_iff.2 ⟨σ, rfl⟩).symm

/-- The variables of a multiset of items. -/
def MVarOf (x : ℕ) (m : Multiset (Item Symbol)) : Prop := ∃ e ∈ m, x ∈ e.vars

/-- The product of the configurations of two multisets with no variable in common is the
configuration of their sum. -/
theorem ofMultiset_add_of_apart {m m' : Multiset (Item Symbol)}
    (h : ∀ x, MVarOf x m → ¬ MVarOf x m') :
    ofMultiset (m + m') = ofMultiset m * ofMultiset m' := by
  revert h
  refine Quotient.inductionOn₂ m m' fun L L' h => ?_
  change mk (L ++ L') = mk L * mk L'
  exact (mk_mul_mk_of_apart fun x hx hx' => h x hx hx').symm

/-- The configuration of items indexed by a finite type: the positions are the indices. -/
noncomputable def ofFamily {ι : Type*} [Fintype ι] (e : ι → Item Symbol) :
    Configuration Symbol :=
  ofMultiset (Finset.univ.val.map e)

theorem ofFamily_fin (L : List (Item Symbol)) : ofFamily L.get = mk L := by
  rw [ofFamily, Fin.univ_val_map, List.ofFn_get]
  rfl

/-- Reindexing a family does not change its configuration. -/
theorem ofFamily_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (β : ι ≃ κ)
    (e : κ → Item Symbol) : ofFamily (e ∘ β) = ofFamily e := by
  rw [ofFamily, ofFamily, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Renaming a family does not change its configuration. -/
theorem ofFamily_rename {ι : Type*} [Fintype ι] (σ : Equiv.Perm ℕ) (e : ι → Item Symbol) :
    ofFamily (fun i => (e i).rename σ) = ofFamily e := by
  rw [ofFamily, ofFamily, ← ofMultiset_map_rename σ (Finset.univ.val.map e), Multiset.map_map]
  rfl

private theorem card_fibre_eq_count {α ι : Type*} [Fintype ι] [DecidableEq α] (f : ι → α)
    (c : α) : Fintype.card {i // f i = c} = Multiset.count c (Finset.univ.val.map f) := by
  classical
  rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

/-- Two finite families with the same image multiset are related by a bijection of indices. -/
theorem exists_equiv_of_map_univ_eq {α ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → α}
    {g : κ → α} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ β : ι ≃ κ, ∀ i, g (β i) = f i := by
  classical
  have hcard : ∀ c, Fintype.card {i // f i = c} = Fintype.card {k // g k = c} := fun c => by
    have h₁ := card_fibre_eq_count f c
    have h₂ := card_fibre_eq_count g c
    rw [h] at h₁
    convert h₁.trans h₂.symm
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hcard c),
    Equiv.ofFiberEquiv_map _⟩

/-- **Families of one configuration.** Two finite families give the same configuration exactly
when a bijection of their positions and a renaming carry one onto the other. -/
theorem ofFamily_eq_ofFamily_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → Item Symbol}
    {e' : κ → Item Symbol} :
    ofFamily e = ofFamily e' ↔
      ∃ (β : ι ≃ κ) (σ : Equiv.Perm ℕ), ∀ i, e' (β i) = (e i).rename σ := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := ofMultiset_eq_ofMultiset_iff.1 h
    rw [Multiset.map_map] at hσ
    obtain ⟨β, hβ⟩ := exists_equiv_of_map_univ_eq hσ
    exact ⟨β, σ, hβ⟩
  · rintro ⟨β, σ, h⟩
    rw [← ofFamily_rename σ e, ← ofFamily_comp_equiv β e']
    congr 1
    funext i
    exact (h i).symm

/-- Every configuration is the configuration of a family indexed by `Fin n`. -/
theorem exists_ofFamily (C : Configuration Symbol) :
    ∃ (n : ℕ) (e : Fin n → Item Symbol), ofFamily e = C := by
  induction C using ind with | h L => exact ⟨L.length, fun i => L[i], ofFamily_fin L⟩

/-- The variables of a family. -/
def FVarOf {ι : Type*} (x : ℕ) (e : ι → Item Symbol) : Prop := ∃ i, x ∈ (e i).vars

/-- The configuration of two families with no variable in common, side by side, is the product
of their configurations. -/
theorem ofFamily_sum_elim {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → Item Symbol}
    {e' : κ → Item Symbol} (h : ∀ x, FVarOf x e → ¬ FVarOf x e') :
    ofFamily (Sum.elim e e') = ofFamily e * ofFamily e' := by
  rw [ofFamily, ofFamily, ofFamily, ← ofMultiset_add_of_apart]
  · congr 1
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
    rfl
  · rintro x ⟨a, ha, hx⟩ ⟨b, hb, hx'⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hb
    exact h x ⟨i, hx⟩ ⟨k, hx'⟩

end Configuration

end Contraction
